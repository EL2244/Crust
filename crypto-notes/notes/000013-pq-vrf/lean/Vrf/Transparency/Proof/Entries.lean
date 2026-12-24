import Vrf.Transparency.Statement.Ideal
import Vrf.Transparency.Proof.Fresh
import Vrf.Math.Ideal.Proof.CoefficientCount
/-! # Entries of a uniform permutation, and their weights -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal
variable {B Q α σ : Type} {A : Q → Type}

/-- The entry that a call and its answer fix. -/
def entry (z : Bool × B) (v : B) : B × B := if z.1 then (z.2, v) else (v, z.2)
theorem fits_entry (z : Bool × B) (v : B) (L : List (B × B)) (P : Equiv.Perm B) :
    Fits (entry z v :: L) P ↔ Fits L P ∧ both P z = v := by
  rcases z with ⟨_ | _, x⟩ <;> simp [entry, fits_cons, both, Equiv.symm_apply_eq, eq_comm (a := x)]
/-- The oracles with the permutation `P` beside them. -/
def beside (h : Host A σ) (P : Equiv.Perm B) : Host (Two (fun _ : Bool × B => B) A) σ
  | .inl z, s => .pure (both P z, s)
  | .inr c, s => h c s
theorem lawWith_fixing (h : Host A σ) (P : Equiv.Perm B) (D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) α) (s : σ) :
    lawWith h (fixing P D) s = lawWith (beside h P) D s := by
  rw [fixing, lawWith_via]; congr 1; funext c s; cases c <;> simp [beside, lawWith_call]
theorem out_fixing (h : Host A σ) (P : Equiv.Perm B) (D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) α) (s : σ) (φ) :
    out h (fixing P D) s φ = out (beside h P) D s φ := by rw [out, lawWith_fixing]; rfl

variable [Fintype B]
/-- The mean of `F` over the permutations with the listed entries, not divided by their share. -/
def part (L : List (B × B)) (F : Equiv.Perm B → ℝ≥0∞) : ℝ≥0∞ := mean (unif (Equiv.Perm B)) fun P => ind (Fits L P) * F P
abbrev weight (L : List (B × B)) : ℝ≥0∞ := part L fun _ => 1
theorem part_nil (F : Equiv.Perm B → ℝ≥0∞) : part [] F = mean (unif _) F := by simp [part, Fits]
theorem part_const (L : List (B × B)) (c : ℝ≥0∞) : part L (fun _ => c) = c * weight L := by
  simp only [part, weight, mul_one, mean_mul_const, mul_comm c]
theorem part_mean (L : List (B × B)) (l : PMF α) (F : α → Equiv.Perm B → ℝ≥0∞) :
    part L (fun P => mean l fun a => F a P) = mean l fun a => part L (F a) := by
  simp only [part, ← mean_mul]; exact mean_comm ..
theorem part_read (L : List (B × B)) (z : Bool × B) (F : B → Equiv.Perm B → ℝ≥0∞) :
    part L (fun P => F (both P z) P) = ∑ v, part (entry z v :: L) (F v) := by
  simp only [part, ← mean_sum, fits_entry]
  refine mean_congr _ fun P _ => ?_
  rw [Finset.sum_eq_single (both P z) (fun v _ h => by simp [h.symm]) (by simp)]; simp
theorem part_congr {L L' : List (B × B)} (h : ∀ e, e ∈ L ↔ e ∈ L') (F) : part L F = part L' F := by
  simp only [part, Fits, h]
theorem weight_read (L : List (B × B)) (z : Bool × B) : ∑ v, weight (entry z v :: L) = weight L :=
  (part_read L z fun _ _ => 1).symm
theorem weight_eq (L : List (B × B)) : weight L = mean (unif _) fun P => ind (Ideal.Holds {e | e ∈ L} P) := by
  simp only [weight, part, mul_one]; rfl
theorem weight_cons (e : B × B) (L : List (B × B)) :
    weight (e :: L) = mean (unif _) fun P => ind (Ideal.Holds (insert (e.1, e.2) {e | e ∈ L}) P) := by
  rw [weight_eq]; simp only [List.mem_cons]; rfl
/-- An entry that is new on both sides. -/
theorem le_weight {L : List (B × B)} {e : B × B} (h : ∀ a ∈ L, a.1 ≠ e.1 ∧ a.2 ≠ e.2) :
    weight L ≤ card B * weight (e :: L) := by
  have : Nonempty B := ⟨e.1⟩
  rw [weight_cons, weight_eq, ← ENNReal.inv_mul_le_iff (by simp) (by simp)]
  exact Ideal.holds_step_le _ (fun a ha => (h a ha).1) fun a ha => (h a ha).2
/-- An entry that is not listed. -/
theorem weight_le {L : List (B × B)} {e : B × B} (h : e ∉ L) : (card B - L.length : ℕ) * weight (e :: L) ≤ weight L := by
  by_cases c : ∀ a ∈ L, a.1 ≠ e.1 ∧ a.2 ≠ e.2
  · rw [weight_cons, weight_eq, Ideal.holds_step {e | e ∈ L} (fun a ha => (c a ha).1) (fun a ha => (c a ha).2)
      (Finset.univ \ (L.map (·.2)).toFinset) (by simp [eq_comm]; grind)]
    gcongr
    rw [Finset.card_univ_sdiff]
    exact Nat.sub_le_sub_left ((List.toFinset_card_le _).trans (by simp)) _
  · have : weight (e :: L) = 0 := by
      simp only [weight, part, mul_one, mean_ind_eq_zero]
      refine fun P _ f => c fun a ha => ?_
      have h₁ := f a (.tail _ ha); have h₂ := f e (.head _)
      exact ⟨fun g => h (by rwa [show e = a from Prod.ext g.symm (by rw [← h₁, ← h₂, g])]),
        fun g => h (by rwa [show e = a from Prod.ext (P.injective (by rw [h₁, h₂, g])) g.symm])⟩
    simp [this]
theorem ideally_toReal (f : Equiv.Perm B → ℝ≥0∞) (h : ∀ P, f P ≤ 1) :
    ideally (fun P => (f P).toReal) = (mean (unif _) f).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun P _ => ne_top_of_le_ne_top ENNReal.one_ne_top (h P), ideally,
    Finset.sum_div]; simp
theorem out_le_one (h : Host A σ) (p : Prog Q A Prop) (s : σ) : out h p s ind ≤ 1 := mean_le_one _ fun _ => ind_le_one _
theorem choose_step (m l : ℕ) : l + (m * (l + 1) + m.choose 2) = (m + 1) * l + (m + 1).choose 2 := by
  rw [Nat.choose_succ_succ' m 1]; simp; ring
end Vrf.Transparency.Ideal
