import BHM

open BHM.Engine

def parseTerm : String → Option (Option Data)
  | "-" => some none
  | "_" => some (some [])
  | s => ((s.splitOn ";").mapM (fun (c : String) => (c.splitOn ",").mapM String.toNat?)).map some

def showTerm : Option Data → String
  | none => "-"
  | some [] => "_"
  | some a => String.intercalate ";" (a.map fun c => String.intercalate "," (c.map toString))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [n,s] := line.trim.splitOn "|" | throw (IO.userError "expected n|matrix")
    let some k := n.toNat? | throw (IO.userError "invalid index")
    let some a := parseTerm s | throw (IO.userError "invalid matrix")
    IO.println (showTerm (step a k))
