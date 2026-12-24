import NextBlock.NextBlockStatement
/-! What Paid says of the new transaction: it spends every note of the wish and makes every output. Deleting either clause breaks a line. -/
namespace ByteValidator.Witness
variable {c : Cfg} {w : Wish} {ch ch' : Chain} (h : w.Paid c ch ch')
include h
theorem paid_spends {i} (m : i ∈ w.ins) : ∃ z ∈ ch'.txs.getLast?, ∃ j, z.1.Shows c j i.1 :=
  let ⟨x, s, e, _, a, _⟩ := h; ⟨(x, s), by simp [e], a i m⟩
theorem paid_pays {j o} (m : ((w.own, w.rest) :: w.outs)[j]? = some o) : ∃ z ∈ ch'.txs.getLast?,
    z.1.cms[j]? = some ((H (cmc c o.1 ((H (z.1.alc (j / 2))).take 32) (j % 2) o.2)).take 62) := by
  obtain ⟨x, s, e, -, -, -, t, a⟩ := h
  refine ⟨(x, s), by simp [e], ?_⟩
  have l := (List.getElem?_eq_some_iff.1 m).1
  rw [← a, List.getElem?_append_left (by simpa using l), List.getElem?_map, List.getElem?_zipIdx, m]
  simp
end ByteValidator.Witness
#print axioms ByteValidator.Witness.paid_pays
