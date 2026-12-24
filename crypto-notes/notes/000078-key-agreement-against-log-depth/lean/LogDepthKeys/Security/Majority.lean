import LogDepthKeys.Statements
import LogDepthKeys.Circuits.Depth
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-!
# An eavesdropper computes the hard function (Lemma 9.1)

If every input of `f` can be disguised as a transcript, then an eavesdropper guesses `f z` slightly better than chance,
for every `z`. The majority over many fixed disguises is right for all `z` at once.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Matrix Real

variable {ι ι' κ : Type} [Fintype ι] {μ : Law ((κ → F2) × F2)} {f : (ι → F2) → F2} {E : (κ → F2) → F2} {ε : ℝ} {m : ℕ}

/-- `f` is the majority of `m` values of `E`, at affine images of the input and with fixed bits added. -/
def IsMajorityOf (f : (ι → F2) → F2) (m : ℕ) (E : (κ → F2) → F2) : Prop :=
  ∃ (A : Fin m → Matrix κ ι F2) (b : Fin m → κ → F2) (γ : Fin m → F2),
    ∀ z, f z = majority fun i => E (A i *ᵥ z + b i) + γ i

/-- **Lemma 9.1.** -/
theorem Disguises.isMajorityOf (h : Disguises μ f ε) {q : ℕ} (hq : 0 < q) (hE : ε + 1 / q ≤ advantage μ E)
    (hm : (Fintype.card ι + 1) * q ^ 2 ≤ m) : IsMajorityOf f m E := by
  classical
  obtain ⟨ν, close⟩ := h
  let Right (z : ι → F2) (p : Matrix κ ι F2 × (κ → F2) × F2) : Prop := E (p.1 *ᵥ z + p.2.1) + p.2.2 = f z
  have unmask : ∀ a b c : F2, a = b + c ↔ a + c = b := by decide
  have once (z) : 1 / 2 + 1 / (q : ℝ) ≤ ν.pr (Right z) := by
    have guess := (close z).symm.pr_le fun s => E s.1 = s.2
    rw [Law.pr_map, ν.pr_congr (F := Right z) fun _ => unmask _ _ _] at guess
    rw [advantage] at hE
    linarith
  have often (z) := Law.hoeffding_majority (fun _ : Fin m => ν) (fun _ => Right z) (fun _ => once z) (by positivity)
  obtain ⟨p, hp⟩ := Law.exists_forall_not _ ((sum_le_sum fun z _ => often z).trans_lt <| by
    have enough : (Fintype.card ι : ℝ) + 1 ≤ m * (1 / q) ^ 2 := by
      rw [one_div, inv_pow, le_mul_inv_iff₀ (by positivity)]
      exact_mod_cast hm
    have inputs : (2 : ℝ) ^ Fintype.card ι ≤ exp (Fintype.card ι) :=
      exp_one_pow _ ▸ pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp 1]) _
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right inputs (exp_pos _).le).trans_lt ?_
    rw [← exp_add, exp_lt_one_iff]
    linarith [(Fintype.card ι).cast_nonneg (α := ℝ)])
  exact ⟨fun i => (p i).1, fun i => (p i).2.1, fun i => (p i).2.2,
    fun z => (majority_eq_of_card_lt (not_le.1 (hp z))).symm⟩

/-- Affine maps and majorities have logarithmic depth. -/
theorem IsMajorityOf.hasDepth (h : IsMajorityOf f m E) {v d k : ℕ} (hι : Fintype.card ι ≤ 2 ^ v)
    (hE : HasDepth (coords κ) d E) (hm : m ≤ 2 ^ k) : HasDepth (coords ι) (v + d + 10 * k + 6) f := by
  obtain ⟨A, b, γ, h⟩ := h
  have affine (i j) : HasDepth (coords ι) (0 + v + 1) fun z => (A i *ᵥ z + b i) j :=
    (HasDepth.sum_univ hι fun l => (HasDepth.coord l).const_mul (A i j l)).add (.const _)
  have guess (i) : HasDepth (coords ι) (0 + v + 1 + d + 1) fun z => E (A i *ᵥ z + b i) + γ i :=
    (hE.apply (affine i)).add (.const _)
  exact ((HasDepth.majority (k := k) (by simpa using hm) guess).congr h).mono (by omega)

/-- `g` is obtained from `f` by replacing each input with an input of `g` or a constant. -/
def IsRestriction (g : (ι' → F2) → F2) (f : (ι → F2) → F2) : Prop :=
  ∃ σ : ι → ι' ⊕ F2, ∀ z, g z = f fun i => (σ i).elim z id

theorem Disguises.restrict [Fintype ι'] {g : (ι' → F2) → F2} (h : Disguises μ f ε) (hg : IsRestriction g f) :
    Disguises μ g ε := by
  classical
  obtain ⟨σ, hσ⟩ := hg
  obtain ⟨ν, close⟩ := h
  obtain ⟨B, c, affine⟩ : ∃ (B : Matrix ι ι' F2) (c : ι → F2), ∀ z, (fun i => (σ i).elim z id) = B *ᵥ z + c :=
    ⟨of fun i j => if σ i = .inl j then 1 else 0, fun i => (σ i).elim 0 id, fun z => funext fun i => by
      cases h : σ i <;> simp [mulVec, dotProduct, h]⟩
  refine ⟨ν.map fun p => (p.1 * B, p.1 *ᵥ c + p.2.1, p.2.2), fun z => ?_⟩
  simpa only [Law.map_map, hσ, affine, mulVec_add, mulVec_mulVec, add_assoc] using close (B *ᵥ z + c)

end LogDepthKeys
