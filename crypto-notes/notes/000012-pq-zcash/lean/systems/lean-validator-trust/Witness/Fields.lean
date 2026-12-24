import Validator.Spec
/-! How a form and a mint are read from their columns, on examples, and what makes a note live, written out again. -/
namespace ByteValidator.Witness
def cfg : Cfg := ⟨zero 31, 10, 2, 5, 1, ⟨0, zero 32, 1, 10⟩, []⟩
/-- Anchor, outputs, fee, size field, expiry, tail, balance, lengths of parts, and the numbers of words, commitments and names. -/
def fields (t : Nat) (head : Str) := ((form cfg t).run' [[], head, zero 64, zero 186, zero 192]).map fun x =>
  ([x.l, x.n, x.fee, x.x, x.ex, x.tl], x.vbal, x.pl, [x.as, x.cms, x.nf].map List.length)
/-- All optional fields, three outputs, a balance of 2^55 - 1, and an anchor that serves past its era. -/
theorem long_form : fields 40000 (le 9 (7230 + 2 ^ 15 * (2 ^ 51 - 1) + 2 ^ 66 * 3 + 2 ^ 68 + 2 ^ 69 + 2 ^ 70) ++ le 2 4099 ++
    le 7 (2 ^ 55 - 1) ++ le 4 (2 ^ 32 - 1) ++ [129, 1, 5, 128, 1, 0]) =
    some ([39998, 3, 2 ^ 51 - 1, 4099, 2 ^ 32 - 1, 129], 2 ^ 55 - 1, [5, 128, 0], [2, 3, 6]) := by decide +kernel
/-- The least balance; no other optional field; an anchor within its era. -/
theorem short_form : fields 33 (le 9 (32 + 2 ^ 15 * 7 + 2 ^ 70) ++ le 7 (2 ^ 55) ++ [1, 2]) =
    some ([32, 2, 7, 2, 0, 0], -2 ^ 55, [1, 2], [1, 2, 2]) := by decide +kernel
theorem one_mint : ((mints 4).run' [[1] ++ zero 52 ++ [1] ++ List.replicate 64 3 ++ zero 12 ++ le 7 (2 ^ 56 - 1)]).map
    (·.map fun m => (m.t, m.i, m.ow, m.v)) = some [(4, 0, List.replicate 64 3, 2 ^ 56 - 1)] := by decide +kernel
theorem live_iff (c : Cfg) (ch : Chain) (o : Note) : ch.Live c o ↔
    ∃ t < ch.len, o.cm c ∈ ch.born c t ∧ ∀ f, t / c.E ≤ f → f < 1024 → o.nf c f ∉ ch.file c f := .rfl
end ByteValidator.Witness
