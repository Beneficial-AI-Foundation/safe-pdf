import SafePdf.Shell.App.Xfdf
import SafePdf.Shell.Worker.Protocol
/-! Clean GUI module (task 13.16): what the GUI keeps by Decision 13.12 — the `bytes ++ update`
assembly, XFDF parsing (an exception) and the worker's facts — reaches no entry point. -/
namespace SafePdf.Shell.App.Planted

/-- A save's bytes: the bytes read, then the worker's update. -/
def assemble (bytes update : ByteArray) : ByteArray := bytes ++ update

/-- Whether XFDF bytes parse (under `Xfdf.Limits`). -/
def xfdfOk (lim : Xfdf.Limits) (bytes : ByteArray) : Bool :=
  (Xfdf.parse lim bytes).toBool

/-- The page count from the worker's facts. -/
def pages (f : Worker.Protocol.DocFacts) : Nat := f.pages.length

end SafePdf.Shell.App.Planted
