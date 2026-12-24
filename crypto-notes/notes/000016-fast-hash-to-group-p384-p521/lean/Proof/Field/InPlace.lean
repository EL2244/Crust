import Gen.Field
/-! # The reader accepts the calls in place that routines.h allows -/
open Lean Elab Command Isa

run_cmd do
  let mut text ← readSource "../../../code/c/field/portable.c"
  let mut i := 0
  for (c, n) in [(384, 6), (521, 9)] do
    for (f, args) in [("add", "r, a"), ("add", "a, r"), ("add", "r, r"), ("sub", "r, a"), ("sub", "a, r"), ("sub", "r, r"),
        ("tighten", "r"), ("from_words", "r")] ++ if c = 521 then [("to_words", "r")] else [] do
      i := i + 1
      text := text ++ s!"FASTP_STATIC void p0_{i}(u64 r[{n}], const u64 a[{n}]) \{ fastp{c}_fe_{f}_portable(r, {args}); }\n"
  if let .error e := HashToGroup.ReadC.readC (← readSource "../../../code/c/field/helpers.h")
      (← readSource "../../../code/c/field/routines.h") text [] [] then throwError e
