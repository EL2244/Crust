/-!
# From the paper's data files to `Data.lean`

This program prints `Data.lean`, when it is run in the project's folder:

    lean --run BrokenDesigns/Transcribe.lean ../code > BrokenDesigns/Data.lean

No definition or proof imports this file. `Transcribed.lean` compares its output with the stored `Data.lean`.
-/

namespace BrokenDesigns.Transcribe

/-! ## Reading a file -/

/-- The cells of a line. A comma between quotation marks belongs to its cell, and the marks are dropped. -/
def cells (line : String) : List String := Id.run do
  let mut earlier : List String := []
  let mut cell := ""
  let mut quoted := false
  for c in line.toList do
    if c == '"' then quoted := !quoted
    else if c == ',' && !quoted then (earlier, cell) := (earlier ++ [cell], "")
    else cell := cell.push c
  return earlier ++ [cell]

/-- The cells of a line, each with the name of its column. -/
abbrev Line := List (String × String)

/-- The lines of a file, after the first, which names the columns. -/
def readLines (file : String) : List Line :=
  let lines := ((file.splitOn "\n").filter (· != "")).map cells
  lines.tail.map lines.head!.zip

/-! ## Writing a cell as a Lean term -/

abbrev Writer := String → String

def number : Writer := id
def text : Writer := String.quote
def isFilled : Writer := fun cell => toString (cell != "")
def isYes : Writer := fun cell => toString (cell == "yes")
def ifFilled (write : Writer) : Writer := fun cell => if cell == "" then "none" else s!"some {write cell}"

/-- The constructor that has the cell as its name. -/
def constant : Writer := fun cell => s!".{Lean.Name.mkSimple cell}"

/-- A list with a constructor for each word. -/
def constants : Writer := fun cell => toString (((cell.splitOn " ").filter (· != "")).map constant)

/-! ## Writing the records -/

/-- The columns of `designs.csv`, in the order of the fields of `Design`. -/
def designColumns : List (String × Writer) :=
  [("id", text), ("sample", constant), ("year", number), ("name", text), ("grade", number), ("outcome", constant),
    ("attack", constants), ("attack_year", ifFilled number), ("flaw", isFilled), ("remark", isFilled),
    ("analyzed", isYes), ("family", ifFilled constant)]

/-- One grader's columns of `grades.csv`, in the order of the fields of `Report`. -/
def reportColumns : List (String × Writer) :=
  [("STRUCT", number), ("RED", constant), ("NOISE", constant), ("DENSE", constant), ("PLANT", constant),
    ("RING", constant), ("HINT", constant), ("SYM", constant), ("LOWDEG", constant), ("AGE", number),
    ("rec", isFilled), ("knows", ifFilled constant), ("OTHER_STRUCT", ifFilled number)]

/-- The record for line `n` of the two files. -/
def record (n : Nat) (design grades : Line) : String :=
  let tuple (terms : List String) := "⟨" ++ ", ".intercalate terms ++ "⟩"
  let terms (line : Line) (columns : List (String × Writer)) (suffix : String) :=
    columns.map fun (name, write) => write (line.lookup (name ++ suffix)).get!
  tuple ([toString n] ++ terms design designColumns "" ++
    [tuple (terms grades reportColumns "_1"), tuple (terms grades reportColumns "_2")])

/-- The text of `Data.lean`, from the text of the two files. -/
def data (designsFile gradesFile : String) : Except String String := do
  let designs := readLines designsFile
  let grades := readLines gradesFile
  unless designs.map (·.lookup "id") == grades.map (·.lookup "id") do
    throw "The two files do not list the same designs in the same order."
  let records := ((designs.zip grades).zipIdx 2).map fun ((d, g), n) => "  " ++ record n d g
  return "import BrokenDesigns.Record\n\n" ++
    "/-! The paper's data, one design to a line. This file is written by `Transcribe.lean`. -/\n\n" ++
    "def BrokenDesigns.records : List BrokenDesigns.Design := [\n" ++ ",\n".intercalate records ++ "]\n"

end BrokenDesigns.Transcribe

def main : List String → IO Unit
  | [folder] => do
    let read (name : String) := IO.FS.readFile (System.FilePath.mk folder / name)
    IO.print (← IO.ofExcept (BrokenDesigns.Transcribe.data (← read "designs.csv") (← read "grades.csv")))
  | _ => throw (.userError "Give the folder that holds designs.csv and grades.csv.")
