import BrokenDesigns.Data
import BrokenDesigns.Transcribe

/-!
# The records are those of the paper's data files

This file compiles only if `Data.lean` is what `Transcribe.lean` writes from the two files in `code`. It is a test that runs the
program, not a proof.
-/

open BrokenDesigns.Transcribe in
#eval show IO Unit from do
  let written ← IO.ofExcept (data (include_str "../../code/designs.csv") (include_str "../../code/grades.csv"))
  unless written == include_str "Data.lean" do
    throw (.userError "Data.lean differs from what Transcribe.lean writes from designs.csv and grades.csv.")
