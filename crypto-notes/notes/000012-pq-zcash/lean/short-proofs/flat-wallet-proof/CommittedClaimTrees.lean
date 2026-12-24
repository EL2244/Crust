import ExplicitVerifierExtractor
import PinListTestFormula

/-! The part of a fraction on the rows that were committed first, as in part (b) of the lemma on the second table. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts PinRoundKnowledge Pt
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

section Gen
variable {F ι R J K G M Ω X St H Z Qs Nm : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [Field K] [Algebra F K] [Finite K] [AddCommGroup G] [Module F G] [Finite G]
  [AddCommGroup M] [Module F M] [Finite M] [Fintype Ω] [Fintype Z] [Fintype Qs]
  {B Cg : Z → Type} [∀ ζ, CommRing (B ζ)] [∀ ζ, Algebra F (B ζ)] [∀ ζ, Finite (B ζ)]
  [∀ ζ, Fintype (Cg ζ)] {κ : ℕ} (P : Back F R J K G M Ω X St H Z Qs B Cg κ)
  (ξ : Ω → J → K) (φ : Ω → J → R → K) (adm : F → (R → F) → Prop)

def Many (x : ι → F) (a : ℕ) (ok : ι → Prop) : Prop := ∃ E, Tr x E ∧ E.card = a ∧ ∀ i ∈ E, ok i

/-- π fits admissible points at a - u0 abscissas -/
def Fits (a u0 : ℕ) (π : PG F R) : Prop := ∃ S : Finset F, a ≤ S.card + u0 ∧
  ∀ u ∈ S, ∃ w, adm u w ∧ ∀ r, π.1.eval u * w r = (π.2 r).eval u

variable {ιe Re Rl J1 Ω1 : Type} [Fintype F] [Fintype ιe] [DecidableEq ιe] [Fintype Re] [Fintype Rl]
  [Fintype J1] [Fintype Ω1] {ξ1 : Ω1 → J1 → K} {φ1 : Ω1 → J1 → Re → K}

/-- the early part of a joint fraction, in lowest terms -/
noncomputable def early (π : PG F (Re ⊕ Rl)) : PG F Re :=
  Classical.epsilon fun π' => ∃ d, Red π' ∧ π.1 = d * π'.1 ∧ ∀ i, π.2 (.inl i) = d * π'.2 i
/-- the early half of an opened point is a point of the early table -/
def admE (x : ιe → F) (v : ιe → Re → F) (u : F) (w : Re ⊕ Rl → F) : Prop := ∃ i, x i = u ∧ ∀ r, v i r = w (.inl r)
def InvE (ξ : J1 → K) (φ : J1 → Re → K) (y : J1 → K) (π : PG F (Re ⊕ Rl)) : Prop :=
  ∀ j, Fit (ξ j) (φ j) (y j) (π.1, fun i => π.2 (.inl i))

lemma early_spec {κ a s0 u0 D : ℕ} {x : ιe → F} {v : ιe → Re → F} {ξ : J1 → K} {φ y}
    (hG : ∀ j, Gen F (ξ j) D) (hs : s0 < D) {π : PG F (Re ⊕ Rl)} (r : Red π) (n : nrm κ π ≤ s0)
    (i : InvE ξ φ y π) (f : Fits (admE x v) a u0 π) : Red (early π) ∧ nrm κ (early π) ≤ s0 ∧
      uu x v a (early π) ≤ u0 ∧ ∀ j, Fit (ξ j) (φ j) (y j) (early π) := by
  classical
  have p0 := r.1.ne_zero
  obtain ⟨d, r', e1, e2⟩ : ∃ d, Red (early π) ∧ π.1 = d * (early π).1 ∧ ∀ i, π.2 (.inl i) = d * (early π).2 i :=
    Classical.epsilon_spec (p := fun π' : PG F Re => ∃ d, Red π' ∧ π.1 = d * π'.1 ∧
      ∀ i, π.2 (.inl i) = d * π'.2 i) (exists_comm.1 (reduce (π.1, fun i => π.2 (.inl i)) p0))
  generalize early π = π' at *
  have d0 : d ≠ 0 := fun e => p0 (by rw [e1, e, zero_mul])
  obtain ⟨n1, n2⟩ := nrm_le.1 n
  rw [e1, natDegree_mul d0 r'.1.ne_zero] at n1
  refine ⟨r', nrm_le.2 ⟨by omega, fun k => ?_⟩, ?_, fun j => ?_⟩
  · by_cases g : π'.2 k = 0
    · simp [g]
    · have := n2 (.inl k)
      rw [e2, natDegree_mul d0 g] at this; omega
  · obtain ⟨S, s1, s2⟩ := f
    unfold uu
    refine Nat.sub_le_iff_le_add'.2 (s1.trans (Nat.add_le_add_right (card_le_card fun u hu => ?_) _))
    obtain ⟨w, ⟨k, rfl, k2⟩, w2⟩ := s2 u hu
    have : π.1.eval (x k) ≠ 0 := r.ne (x := x) (v := fun _ => w) (mem_Ag.2 w2)
    rw [e1, eval_mul] at this
    simp only [mem_image]
    refine ⟨k, mem_Ag.2 fun t => mul_left_cancel₀ (left_ne_zero_of_mul this) ?_, rfl⟩
    rw [← mul_assoc, ← eval_mul, ← eval_mul, ← e1, ← e2, k2, w2]
  · have := i j
    simp only [Fit, e1, e2, map_mul, mul_left_comm _ (aeval (ξ j) d), ← mul_sum] at this
    exact (hG j d d0 (by omega)).mul_left_cancel this

end Gen
end SampledLists
