import SafePdf.Api
/-! Planted violation (task 13.16): a GUI module that parses the PDF in its own process. -/
namespace SafePdf.Shell.App.Planted

/-- The page count, by a parse in the GUI process (forbidden by Decision 13.12). -/
def pageCount (bytes : ByteArray) : Nat :=
  match SafePdf.Api.openBytes bytes {} with
  | .ok d => d.doc.pages.size
  | .error _ => 0

end SafePdf.Shell.App.Planted
