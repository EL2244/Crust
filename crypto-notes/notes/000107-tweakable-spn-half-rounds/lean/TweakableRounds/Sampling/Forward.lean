import TweakableRounds.Sampling.Setting
import TweakableRounds.Model.Universal

/-!
# The forward phase (Section 6.1)

All plaintexts run forward together, and each stops in front of its first round without a collision.
-/

noncomputable section
namespace TweakableRounds.Setting
open Finset Function Equiv

variable (τ : Setting)

/-- At the input of round `i + 1`, query `ℓ` collides with an entry of the attacker's, with itself, or with another query in `A`. -/
def Clashes (T : τ.Layers) (S : τ.SBoxes) (i : ℕ) (A : Finset τ.ι) (ℓ : τ.ι) : Prop :=
  let input ℓ := T i (τ.t ℓ) (τ.output T S ℓ i)
  ¬Fresh ((τ.asked (i + 1)).image (τ.Q (i + 1)).symm) (input ℓ) ∨ ∃ ℓ' ∈ A.erase ℓ, Hits (blocks (input ℓ')) (input ℓ)

open Classical in
/-- The set Aᵢ of the queries that collide in each of the first `i` rounds. -/
def active (T : τ.Layers) (S : τ.SBoxes) : ℕ → Finset τ.ι
  | 0 => univ
  | i + 1 => (active T S i).filter (τ.Clashes T S i (active T S i))

variable {τ} {T T' : τ.Layers} {S S' : τ.SBoxes} {A : Finset τ.ι} {ℓ : τ.ι} {i : ℕ}

theorem mem_active_zero : ℓ ∈ τ.active T S 0 := mem_univ ℓ

theorem mem_active_succ : ℓ ∈ τ.active T S (i + 1) ↔ ℓ ∈ τ.active T S i ∧ τ.Clashes T S i (τ.active T S i) ℓ := by
  simp [active]

theorem active_anti : Antitone (τ.active T S) := antitone_nat_of_succ_le fun _ _ h => (mem_active_succ.1 h).1

/-- A collision at the inputs is a collision at the outputs. -/
theorem clashes_iff (h : AgreeOn (τ.asked (i + 1)) (τ.Q (i + 1)) (S (i + 1))) :
    τ.Clashes T S i A ℓ ↔ ¬Fresh (τ.used T S (A.erase ℓ) (i + 1)) (τ.output T S ℓ (i + 1)) := by
  have asked (a : τ.X) : a ∈ (τ.asked (i + 1)).image (τ.Q (i + 1)).symm ↔ S (i + 1) a ∈ τ.asked (i + 1) := by
    rw [mem_image]
    exact ⟨fun ⟨b, hb, e⟩ => by rwa [← e, ← h hb, apply_symm_apply], fun ha => ⟨_, ha, by rw [← h ha, symm_apply_apply]⟩⟩
  simp only [Clashes, Fresh, Hits, asked, mem_used, mem_blocks, output_succ, comp_apply, Injective, (S _).injective.eq_iff]
  grind

private theorem active_succ_congr (hT : T' i = T i) (hA : τ.active T' S' i = τ.active T S i)
    (same : ∀ ℓ ∈ τ.active T S i, τ.output T' S' ℓ i = τ.output T S ℓ i) : τ.active T' S' (i + 1) = τ.active T S (i + 1) := by
  ext ℓ
  simp only [mem_active_succ, hA, Clashes, hT]
  refine and_congr_right fun hℓ => ?_
  rw [same ℓ hℓ]
  exact or_congr_right (exists_congr fun ℓ' => and_congr_right fun hℓ' => by rw [same ℓ' (mem_of_mem_erase hℓ')])

/-- **Lemma 6.1,** first part: Aᵢ is a function of T₀, …, Tᵢ₋₁ and S₁, …, Sᵢ₋₁. -/
theorem active_congr (hT : ∀ k < i, T' k = T k) (hS : ∀ k < i, S' k = S k) : τ.active T' S' i = τ.active T S i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact active_succ_congr (hT i (by omega)) (ih (fun k hk => hT k (by omega)) fun k hk => hS k (by omega))
      fun ℓ _ => output_congr (fun k hk => hT k (by omega)) (fun k hk => hS _ (by omega)) ℓ

/-- The forward phase depends only on the entries that it uses. -/
theorem Agree.active_eq (h : τ.Agree (fun i => τ.used T S (τ.active T S i) i) S S') (hi : i ≤ τ.r) :
    τ.active T S' i = τ.active T S i := by
  induction i with
  | zero => rfl
  | succ i ih => exact active_succ_congr rfl (ih (by omega)) fun ℓ => h.output_eq (fun i => active_anti i.le_succ) (by omega)

/-- **Lemma 6.1.** Each round stops all but a fraction `ε` of the queries. -/
theorem Admits.pr_active_le {layers : Law τ.Layers} (h : τ.Admits layers) (S : τ.SBoxes) (ℓ : τ.ι) (hi : i ≤ τ.r) :
    (layers.pr fun T => ℓ ∈ τ.active T S i) ≤ τ.ε ^ i := by
  induction i with
  | zero => simpa using layers.pr_le_one _
  | succ i ih =>
    simp only [mem_active_succ, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) τ.ε_nonneg)
    refine (h.forward i hi).pr_and_le (fun T L =>
      ¬Fresh ((τ.asked (i + 1)).image (τ.Q (i + 1)).symm) (L (τ.t ℓ) (τ.output T S ℓ i)) ∨
        ∃ ℓ' ∈ (τ.active T S i).erase ℓ, Hits (blocks (L (τ.t ℓ') (τ.output T S ℓ' i))) (L (τ.t ℓ) (τ.output T S ℓ i)))
      (fun T T' e hℓ => ?_) fun T _ layer universal => ?_
    · have before (k) (hk : k < i) : T' k = T k := congrFun e ⟨k, hk⟩
      simp only [active_congr (S := S) before fun _ _ => rfl, output_congr (S := S) before fun _ _ => rfl]
      exact ⟨hℓ, id⟩
    · have others : (#((τ.active T S i).erase ℓ) + 1 : ℝ) ≤ τ.q := by
        exact_mod_cast card_lt_univ_of_notMem (notMem_erase ℓ (τ.active T S i))
      refine (layer.pr_or_le _ _).trans ((add_le_add
        (universal.pr_not_fresh_le τ.δ_pos.le (card_image_le.trans (τ.card_asked_le _)) _ _)
        (layer.pr_exists_mem_le_card_mul _ fun ℓ' hℓ' =>
          universal.pr_share_le fun e => ne_of_mem_erase hℓ' (output_distinct T S i e).symm)).trans ?_)
      have := mul_le_mul_of_nonneg_right others (mul_nonneg (sq_nonneg (τ.w : ℝ)) τ.δ_pos.le)
      rw [ε]
      linarith

end TweakableRounds.Setting
