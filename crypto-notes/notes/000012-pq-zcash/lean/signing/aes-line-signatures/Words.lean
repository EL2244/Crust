import AesEmInstance
/-! Words, the field E as pairs of words, the bits that the verifier reads, and the hash G'. -/
namespace AesLineSignature
open Line
variable {E K : Type} [Field E] [Field K] [Algebra B E] [CharP E 2] [CharP K 2]

/-- What the proofs use of the words K and the field E. ConcreteFields.lean has the instance of the page. -/
structure Env (E K : Type) [Field E] [Field K] [Algebra B E] where
  hW : Nat.card K = 2 ^ 64
  /-- the basis β_j, and unpacking into sixteen bytes -/
  be : Fin 16 → E
  hbe : LinearIndependent B be
  un : E → Fin 16 → B
  be_un : ∀ a, ∑ j, un a j • be j = a
  /-- bytes as words -/
  ι : B →+* K
  /-- an element of E is a pair of words -/
  pr : K × K ≃+ E
  pr_smul : ∀ x a b, pr (ι x * a, ι x * b) = x • pr (a, b)
  /-- the sixteen bytes of two words, as they lie in memory -/
  raw : K × K → (Fin 15 → B) × B
  raw_bij : Function.Bijective raw
  /-- the words whose n low bits are zero -/
  low : ℕ → Set K
  hlow : ∀ n ≤ 64, (low n).ncard = 2 ^ (64 - n)

namespace Env
variable (η : Env E K)
include η in
lemma card [Fintype K] : Fintype.card K = 2 ^ 64 := by rw [← Nat.card_eq_fintype_card, η.hW]
lemma un_pack (c : Fin 16 → B) : η.un (∑ j, c j • η.be j) = c :=
  funext (Fintype.linearIndependent_iffₛ.1 η.hbe _ _ (η.be_un _))
lemma un_line (a b : E) (x : B) : η.un (a + x • b) = η.un a + x • η.un b := by
  rw [← η.un_pack (η.un a + x • η.un b)]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum, η.be_un]
/-- G'(w) = (w_i + γ_i w_3)_(i<3) on the four words of w -/
def G' (γ : (K × K) × K) : E × E →+ (K × K) × K where
  toFun w := (((η.pr.symm w.1).1 + γ.1.1 * (η.pr.symm w.2).2, (η.pr.symm w.1).2 + γ.1.2 * (η.pr.symm w.2).2),
    (η.pr.symm w.2).1 + γ.2 * (η.pr.symm w.2).2)
  map_zero' := by simp
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
lemma hG' : ∀ w ≠ 0, ∀ γ γ', η.G' γ w = 0 → η.G' γ' w = 0 → γ = γ' := by
  rintro w hw ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h h'
  simp only [G', AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero] at h h'
  have n : (η.pr.symm w.2).2 ≠ 0 := fun e => hw <| by
    simp only [e, mul_zero, add_zero] at h
    exact Prod.ext (η.pr.symm.map_eq_zero_iff.1 (Prod.ext h.1.1 h.1.2)) (η.pr.symm.map_eq_zero_iff.1 (Prod.ext h.2 e))
  simp only [Prod.mk.injEq]
  exact ⟨⟨mul_right_cancel₀ n (by linear_combination h.1.1 - h'.1.1),
    mul_right_cancel₀ n (by linear_combination h.1.2 - h'.1.2)⟩, mul_right_cancel₀ n (by linear_combination h.2 - h'.2)⟩
lemma G'_surj (γ) : Function.Surjective (η.G' γ) := fun l =>
  ⟨(η.pr l.1, η.pr (l.2, 0)), by simp [G']⟩
/-- the parameters of the line signature -/
abbrev S := par η.be η.hbe η.G' η.hG'
end Env
end AesLineSignature
