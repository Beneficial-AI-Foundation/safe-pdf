#!/bin/sh
# Regenerates the X.509 fixtures of Tests/X509.lean (task 14.5) with OpenSSL >= 3.4
# (-not_before/-not_after). Keys are throwaway: made in a temporary directory and deleted;
# only the DER certificates are kept. Usage: Tests/fixtures-x509/generate.sh [outdir]
#
# Validity periods (the tests pick `now` against them):
#   root        2020-01-01 .. 2040-01-01   RSA-2048, CA, keyCertSign+cRLSign
#   inter       2022-01-01 .. 2035-01-01   RSA-2048, CA pathlen:0, keyCertSign, by root
#   leaf        2024-01-01 .. 2030-01-01   RSA-2048, digitalSignature+nonRepudiation,
#                                          EKU emailProtection, by inter
set -eu
command -v openssl >/dev/null 2>&1 || { echo "openssl missing; skipped"; exit 0; }
out=$(cd "${1:-$(dirname "$0")}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"

key() { openssl genpkey -quiet -algorithm RSA -pkeyopt rsa_keygen_bits:2048 -out "$1.key"; }
eckey() { openssl genpkey -quiet -algorithm EC -pkeyopt ec_paramgen_curve:"$2" -out "$1.key"; }

# ext NAME LINES...: an extension section file NAME.ext
ext() { n=$1; shift; printf '%s\n' "[x]" "$@" > "$n.ext"; }

# sign NAME KEY SUBJ CA CAKEY NB NA [extra x509 args]: certificate NAME.pem from a CSR
sign() {
  n=$1 k=$2 subj=$3 ca=$4 cakey=$5 nb=$6 na=$7; shift 7
  openssl req -new -key "$k.key" -subj "$subj" -out "$n.csr"
  openssl x509 -req -in "$n.csr" -CA "$ca.pem" -CAkey "$cakey.key" -set_serial "0x$(openssl rand -hex 8)" \
    -not_before "$nb" -not_after "$na" -extfile "$n.ext" -extensions x -out "$n.pem" "$@"
}

ROOT="/C=XX/O=safe-pdf test/CN=Test Root CA"
INTER="/C=XX/O=safe-pdf test/CN=Test Intermediate CA"

key root; key inter; key leaf; key inter2; key self
openssl req -new -x509 -key root.key -subj "$ROOT" -not_before 20200101000000Z \
  -not_after 20400101000000Z -addext "basicConstraints=critical,CA:TRUE" \
  -addext "keyUsage=critical,keyCertSign,cRLSign" -set_serial 1 -out root.pem

ext inter "basicConstraints=critical,CA:TRUE,pathlen:0" "keyUsage=critical,keyCertSign,cRLSign"
sign inter inter "$INTER" root root 20220101000000Z 20350101000000Z

LEAFEXT="keyUsage=critical,digitalSignature,nonRepudiation"
ext leaf "basicConstraints=CA:FALSE" "$LEAFEXT" "extendedKeyUsage=emailProtection"
sign leaf leaf "/C=XX/O=safe-pdf test/CN=Jane Doe, Signer" inter inter \
  20240101000000Z 20300101000000Z

# RSASSA-PSS signature (SHA-256, MGF1-SHA-256, salt 32)
cp leaf.ext leaf-pss.ext
sign leaf-pss leaf "/C=XX/O=safe-pdf test/CN=Jane Doe PSS" inter inter \
  20240101000000Z 20300101000000Z -sigopt rsa_padding_mode:pss -sigopt rsa_pss_saltlen:32 \
  -sigopt rsa_mgf1_md:sha256

# wrong issuer: names the root as issuer but is signed by the intermediate's key
cp leaf.ext leaf-wrongissuer.ext
openssl req -new -key leaf.key -subj "/C=XX/O=safe-pdf test/CN=Wrong Issuer" -out wi.csr
openssl req -new -x509 -key inter.key -subj "$ROOT" -set_serial 3 -out fakeroot.pem
openssl x509 -req -in wi.csr -CA fakeroot.pem -CAkey inter.key -set_serial 77 \
  -not_before 20240101000000Z -not_after 20300101000000Z -extfile leaf-wrongissuer.ext \
  -extensions x -out leaf-wrongissuer.pem

# same subject and key as inter, without the CA flag / without keyCertSign
ext inter-noca "basicConstraints=critical,CA:FALSE" "keyUsage=critical,keyCertSign,cRLSign"
sign inter-noca inter "$INTER" root root 20220101000000Z 20350101000000Z
ext inter-nokcs "basicConstraints=critical,CA:TRUE" "keyUsage=critical,digitalSignature"
sign inter-nokcs inter "$INTER" root root 20220101000000Z 20350101000000Z

# pathLen: inter (pathlen:0) -> inter2 (CA) -> leaf3
ext inter2 "basicConstraints=critical,CA:TRUE" "keyUsage=critical,keyCertSign"
sign inter2 inter2 "/C=XX/O=safe-pdf test/CN=Test Sub-Intermediate CA" inter inter \
  20220101000000Z 20350101000000Z
cp leaf.ext leaf3.ext
sign leaf3 leaf "/C=XX/O=safe-pdf test/CN=Deep Leaf" inter2 inter2 \
  20240101000000Z 20300101000000Z

# unknown critical extension
ext leaf-crit "basicConstraints=CA:FALSE" "$LEAFEXT" "1.3.6.1.4.1.55555.1=critical,ASN1:NULL"
sign leaf-crit leaf "/C=XX/O=safe-pdf test/CN=Critical Ext" inter inter \
  20240101000000Z 20300101000000Z

# signer EKU / keyUsage refused
ext leaf-server "basicConstraints=CA:FALSE" "$LEAFEXT" "extendedKeyUsage=serverAuth"
sign leaf-server leaf "/C=XX/O=safe-pdf test/CN=Server Only" inter inter \
  20240101000000Z 20300101000000Z
ext leaf-keyenc "basicConstraints=CA:FALSE" "keyUsage=critical,keyEncipherment"
sign leaf-keyenc leaf "/C=XX/O=safe-pdf test/CN=Key Encipherment" inter inter \
  20240101000000Z 20300101000000Z

# self-signed signer
openssl req -new -x509 -key self.key -subj "/C=XX/O=safe-pdf test/CN=Self Signed" \
  -not_before 20240101000000Z -not_after 20300101000000Z \
  -addext "keyUsage=critical,digitalSignature" -set_serial 5 -out self.pem

# EC: a P-256 leaf issued by the RSA intermediate; a P-384 root and a P-256 leaf under it
eckey ecleaf P-256; eckey ecroot P-384
cp leaf.ext ec-leaf.ext
sign ec-leaf ecleaf "/C=XX/O=safe-pdf test/CN=EC Leaf" inter inter \
  20240101000000Z 20300101000000Z
openssl req -new -x509 -key ecroot.key -sha384 -subj "/C=XX/O=safe-pdf test/CN=Test EC Root" \
  -not_before 20200101000000Z -not_after 20400101000000Z \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign" \
  -set_serial 9 -out ec-root.pem
cp leaf.ext ec-leaf2.ext
sign ec-leaf2 ecleaf "/C=XX/O=safe-pdf test/CN=EC Leaf 2" ec-root ecroot \
  20240101000000Z 20300101000000Z -sha256

for c in root inter leaf leaf-pss leaf-wrongissuer inter-noca inter-nokcs inter2 leaf3 \
    leaf-crit leaf-server leaf-keyenc self ec-leaf ec-root ec-leaf2; do
  openssl x509 -in "$c.pem" -outform DER -out "$out/$c.der"
done
# sanity: the good chain verifies with OpenSSL at a time inside every period
openssl verify -attime 1798761600 -CAfile root.pem -untrusted inter.pem -purpose smimesign leaf.pem
echo "wrote $(ls "$out"/*.der | wc -l) certificates to $out"
