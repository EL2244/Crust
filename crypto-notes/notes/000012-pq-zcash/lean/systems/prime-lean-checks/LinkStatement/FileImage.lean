import LinkStatement.TablesRows
/-! A file read off the words that its digest under the key hashes (one lane). -/
namespace PrimeDesign.CircuitLink
variable (w : Nat → Nat)
/-- Row r of the matrix at place o (count, row ends, then column and three limbs an entry); blocks from tb on move by c. -/
def form (tb c o r : Nat) : F3 := let a := if r = 0 then 0 else w (o + r)
  let g := fun j => (List.range' a (w (o + r + 1) - a)).reverse.filterMap fun e => let p := o + 1 + w o + 4 * e
    if w (p + j) = 0 then none else some (if tb ≤ w p / 256 then w p + 256 * c else w p, .ofNat 64 (w (p + j)))
  ⟨g 1, g 2, g 3⟩
/-- Linear, product and dot rows of 32 matrices at places m. -/
def lane (tb c : Nat) (m : Nat → Nat) : List (List Row) := let f := fun s => form w tb c (m s); let n := fun s => List.range (w (m s))
  [(n 3).map fun r => ⟨[], f 3 r⟩, (n 0).map fun r => ⟨[(f 0 r, f 1 r)], f 2 r⟩,
    (n 8).map fun r => ⟨(List.range 8).map fun i => (f (16 + i) r, f (24 + i) r), f 8 r⟩]
/-- The shape; 2^kb copies of the first 32 matrices, then the other 32. -/
def lanes : List (List Row) := let s := 10 + 4 * w 7
  let m := (64).repeat (fun a : Array Nat => let o := a.back!; a.push (o + 1 + w o + 4 * w (o + w o))) #[s + 2]
  (List.range (2 ^ w s)).flatMap (lane w (w (s + 1)) · (m[·]!)) ++ lane w 0 0 (m[32 + ·]!)
def image (kid out : List Nat) (sig : List (Nat × Nat)) : File := let lo := 2 ^ (8 - w 8)
  ⟨w 3 % 2 * (if 64 < w 10 then 512 else 256) / lo * 256 + 168, w 6 % 2 ^ 32 * 2 ^ ((List.range (w 7 - 1)).map fun l => w (12 + 4 * l)).sum / lo,
    w 8 ≠ 7, kid, out, sig, (lanes w).flatten⟩
end PrimeDesign.CircuitLink
