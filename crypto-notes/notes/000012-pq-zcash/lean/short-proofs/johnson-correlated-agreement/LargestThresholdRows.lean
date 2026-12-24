import CorrelatedAgreementBound
import ExceptionalChallengeCount
import InterleavedAgreement
/-! Parameter rows at the largest admissible threshold, and the interleaved bound without loss. -/
open Finset Polynomial Classical
namespace CorrAgreeCount
/-- ((A-1)/n)^t + (t+1) L / 2^lq ≤ 2^-bits -/
def Query (n A t bits lq L : ℕ) : Prop := ((A - 1) ^ t * 2 ^ lq + (t + 1) * L * n ^ t) * 2 ^ bits ≤ n ^ t * 2 ^ lq
instance (n A t bits lq L : ℕ) : Decidable (Query n A t bits lq L) := by unfold Query; infer_instance
-- certificate; bound / q ≤ 2^-(k/10) with 2^k the power on the left; the query round meets the target at A and misses it at A+1
theorem big1 : Cert 196608 8191 40156 933 4573 2739233 ∧ bound 196608 8191 40156 4573 2739233 ^ 10 * 2 ^ 1408 ≤ 2 ^ 1920 ∧ Query 196608 40156 48 110 192 820 ∧ ¬ Query 196608 40157 48 110 192 0 := by decide +kernel
theorem big2 : Cert 114688 511 7721 81 1223 68187 ∧ bound 114688 511 7721 1223 68187 ^ 10 * 2 ^ 1506 ≤ 2 ^ 1920 ∧ Query 114688 7721 28 109 192 1 ∧ ¬ Query 114688 7722 28 109 192 0 := by decide +kernel
theorem big3 : Cert 417792 16383 82901 299 1512 291813 ∧ bound 417792 16383 82901 1512 291813 ^ 10 * 2 ^ 2726 ≤ 2 ^ 3200 ∧ Query 417792 82901 102 238 320 512 ∧ ¬ Query 417792 82902 102 238 320 0 := by decide +kernel
theorem big4 : Cert 139264 1023 12061 65 766 34116 ∧ bound 139264 1023 12061 766 34116 ^ 10 * 2 ^ 2797 ≤ 2 ^ 3200 ∧ Query 139264 12061 68 240 320 1 ∧ ¬ Query 139264 12062 68 240 320 0 := by decide +kernel
-- one more opening at the same n
theorem nextOpening1 : Cert 196608 8191 41479 17 84 1155 ∧ bound 196608 8191 41479 84 1155 ^ 10 * 2 ^ 1579 ≤ 2 ^ 1920 ∧ Query 196608 41479 49 110 192 820 ∧ ¬ Query 196608 41480 49 110 192 0 := by decide +kernel
theorem nextOpening2 : Cert 114688 511 8474 6 97 548 ∧ bound 114688 511 8474 97 548 ^ 10 * 2 ^ 1614 ≤ 2 ^ 1920 ∧ Query 114688 8474 29 109 192 1 ∧ ¬ Query 114688 8475 29 109 192 0 := by decide +kernel
theorem nextOpening3 : Cert 417792 16383 84213 33 169 3992 ∧ bound 417792 16383 84213 169 3992 ^ 10 * 2 ^ 2820 ≤ 2 ^ 3200 ∧ Query 417792 84213 103 238 320 512 ∧ ¬ Query 417792 84214 103 238 320 0 := by decide +kernel
theorem nextOpening4 : Cert 139264 1023 12497 14 168 1866 ∧ bound 139264 1023 12497 168 1866 ^ 10 * 2 ^ 2861 ≤ 2 ^ 3200 ∧ Query 139264 12497 69 240 320 1 ∧ ¬ Query 139264 12498 69 240 320 0 := by decide +kernel
-- one opening fewer fails at every A with A^2 > nD (the least such A is shown; Query is monotone in A)
theorem fewer : (40129 ^ 2 ≤ 196608 * 8191 ∧ ¬ Query 196608 40130 47 110 192 0) ∧ (7655 ^ 2 ≤ 114688 * 511 ∧ ¬ Query 114688 7656 27 109 192 0) ∧
    (82732 ^ 2 ≤ 417792 * 16383 ∧ ¬ Query 417792 82733 101 238 320 0) ∧ (11935 ^ 2 ≤ 139264 * 1023 ∧ ¬ Query 139264 11936 67 240 320 0) := by decide +kernel

variable {F ι σ : Type} [Field F] [Fintype ι]
/-- the Reed-Solomon code: evaluations of polynomials of degree at most D -/
noncomputable def RS (w : ι → F) (D : ℕ) : Submodule F (ι → F) :=
  (degreeLE F D).map (LinearMap.pi fun i => leval (w i))
theorem mem_agree {w : ι → F} {D : ℕ} [Fintype F] {S : Finset ι} {u : ι → F} :
    u ∈ LeafProofGame.agree (RS w D) S ↔ ∃ p : F[X], p.natDegree ≤ D ∧ ∀ i ∈ S, p.eval (w i) = u i := by
  constructor
  · rintro ⟨c, ⟨p, hp, rfl⟩, h⟩
    exact ⟨p, natDegree_le_iff_degree_le.2 (mem_degreeLE.1 hp), fun i hi => by simpa using h i hi⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, ⟨p, mem_degreeLE.2 (natDegree_le_iff_degree_le.1 hp), rfl⟩, fun i hi => by simpa using h i hi⟩

/-- set-witness form implies the full-agreement-set form -/
theorem bad_of_set [Fintype F] {w f g : ι → F} {D A : ℕ} {z : F} (h : LeafProofGame.Bad (RS w D) A f g z) : ∃ p, Bad w f g D A z p := by
  obtain ⟨S, hS, h1, h2⟩ := h
  obtain ⟨p, hp, ha⟩ := mem_agree.1 h1
  have ha' : ∀ i ∈ S, p.eval (w i) = f i + z * g i := fun i hi => by simpa using ha i hi
  refine ⟨p, hp, hS.trans (card_le_card fun i hi => by simpa using ha' i hi), ?_⟩
  rintro ⟨p0, p1, d0, d1, h⟩
  exact h2 ⟨mem_agree.2 ⟨p0, d0, fun i hi => (h i (ha' i hi)).1⟩, mem_agree.2 ⟨p1, d1, fun i hi => (h i (ha' i hi)).2⟩⟩

/-- interleaved lines over a finite field, set-witness definition, no loss -/
theorem interleaved_count [Fintype F] [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP F p] {w : ι → F} (hw : Function.Injective w)
    {D A m B H : ℕ} (hD : D < A) (hA : A ≤ Fintype.card ι) (c : Cert (Fintype.card ι) D A m B H)
    (hq : bound (Fintype.card ι) D A B H + 1 < Fintype.card F) (f g : σ → ι → F) :
    #{z | LeafProofGame.BadI (RS w D) A f g z} ≤ bound (Fintype.card ι) D A B H := by
  have := LeafProofGame.mca_interleave (RS w D) A (bound (Fintype.card ι) D A B H)
    (fun f g => bad_count hw hD hA p m B H _ le_rfl c.count _ fun z hz => bad_of_set (mem_filter.1 hz).2) f g
  generalize bound (Fintype.card ι) D A B H = N at *
  obtain ⟨q, hq'⟩ : ∃ q, Fintype.card F = q + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [hq'] at this hq
  rw [Nat.add_sub_cancel] at this
  by_contra hn
  push Not at hn
  nlinarith [Nat.mul_le_mul_right q (Nat.succ_le_of_lt hn)]
#print axioms big1
#print axioms big2
#print axioms big3
#print axioms big4
#print axioms nextOpening1
#print axioms nextOpening2
#print axioms nextOpening3
#print axioms nextOpening4
#print axioms fewer
#print axioms bad_of_set
#print axioms interleaved_count
end CorrAgreeCount
