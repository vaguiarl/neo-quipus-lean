import Quipu
open Quipu.Plates

def main : IO Unit := do
  IO.FS.createDirAll "build"
  let drawings := [("ChainKnots",chain), ("ForkKnots",fork), ("SplicedKnots",bypassArt chain),
    ("MondayKnots",monday), ("TuesdayKnots",tuesday)]
  let lines := drawings.map fun (tag, d) =>
    "\\newcommand{\\" ++ tag ++ "}{" ++ commands d ++ "}\n"
  IO.FS.writeFile "build/plates.tex" (String.join lines)
