import TowerProofs.OneProofDesignTheorem
/-! What the judge of judge_end_bound tests: the gates that it reads off the handle's vector, against the ideal cipher. -/
namespace OneProof
open TowerProofs BlakeCipher
/-- Each BLAKE3 gate of a tagged vector carries the output of the ideal cipher, whatever the hash circuits prove. -/
theorem tagged_ideal {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : ℕ} (j : JB π κ n0) [Fintype j.Mu] (hJ : π.J + 1 ≤ 2 ^ 40) (hK : κ.J + 1 ≤ 2 ^ 16) (A) {ω}
    (m : ω ∈ (j.I3 hJ hK).con j.D0) {g} (i : j.Iss hJ hK A ω g) : g.1.2 = enc π hJ ω.1.1 g.1.1 := by
  obtain ⟨x, a, b⟩ := i
  obtain ⟨e | _, p, q⟩ := ((j.judge.real_inv Build.Sh _ ω A j.D0).1 x a).2.1 _ b
  · have r : (two π hJ).fw ω.1.1 e.1 = e.2 := Ideal.log_gr _ ω _ _ ((Ideal.mem_con _).mp m) _ p
    have s := shows_fwd π hJ ω.1.1 g.1.1
    have t : (two π hJ).fw ω.1.1 ((ideal π hJ).ans ω.1.1 (.inl g.1.1)).1 = ((ideal π hJ).ans ω.1.1 (.inl g.1.1)).2 := (ideal π hJ).gr_ans _ _
    have q : Shows π e g.1 := q
    apply (outp g.1.1.cv).injective
    rw [← q.2, ← s.2, ← r, ← t, q.1, s.1]
  · exact q.elim
#print axioms tagged_ideal
end OneProof
