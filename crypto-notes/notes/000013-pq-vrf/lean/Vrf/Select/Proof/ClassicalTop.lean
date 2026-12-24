import Vrf.Select.Proof.ClassicalCore
import Vrf.Select.Proof.TieTop
/-! # Digests against a classical player -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {Z G K α σ : Type} {V : Z → Type} {RG : G → Type}
attribute [-instance] Subtype.instDecidableEq

/-- The player on the cells of ks, with all other points fixed and the side calls drawn. -/
def onCells (cell : Z → K) (ks : Finset K) (g : Table V) (H : (x : G) → σ → PMF (RG x × σ)) :
    Prog (Z ⊕ G) (Two V RG) α → σ → Prog ks (fun k => Ans cell V k) α
  | .ret y, _ => .ret y
  | .draw p k, s => .draw p fun b => onCells cell ks g H (k b) s
  | .ask (.inl z) k, s => if e : cell z ∈ ks then .ask ⟨_, e⟩ fun w => onCells cell ks g H (k (w ⟨z, rfl⟩)) s
      else onCells cell ks g H (k (g z)) s
  | .ask (.inr x) k, s => .draw (H x s) fun r => onCells cell ks g H (k r.1) r.2
variable {cell : Z → K} {ks : Finset K} {g : Table V} {H : (x : G) → σ → PMF (RG x × σ)}
theorem fixed_onCells (u) (p : Prog (Z ⊕ G) (Two V RG) α) (s) :
    fixed u (onCells cell ks g H p s) = (lawWith (withTable H (glue cell ks g u)) p s).map Prod.fst := by
  induction p generalizing s with
  | ret y => exact (PMF.pure_map Prod.fst (y, s)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    cases x with
    | inl z =>
      simp only [onCells, lawWith, withTable, PMF.pure_bind, ← ih, glue]
      split_ifs <;> rfl
    | inr x => exact (congrArg (H x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm
theorem calls_onCells {o : K → Bool} (ho : ∀ k ∈ ks, o k) {p : Prog (Z ⊕ G) (Two V RG) α} {h}
    (c : Law.Calls (Sum.elim (o ∘ cell) fun _ => false) p h) (s) : Law.Calls all (onCells cell ks g H p s) h := by
  induction p generalizing s h with
  | ret y => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) s
  | ask x k ih =>
    cases x with
    | inl z =>
      rw [onCells]
      split_ifs with e
      · exact ⟨by simpa [ho _ e] using c.1, fun w => ih _ (by simpa [ho _ e] using c.2 _) s⟩
      · exact Law.calls_mono (ih _ (c.2 _) s) (Nat.sub_le ..)
    | inr x => exact fun r _ => ih _ (c.2 _) _

theorem sum_le {ε M : ℝ} (h0 : 0 ≤ ε) (hM : 0 < M) (h J κ : ℕ) :
    ∑ s ∈ Finset.range (h + (J + 1)), (ENNReal.ofReal ε + κ * ((2 * s : ℕ) * ENNReal.ofReal M⁻¹)) ≤
      .ofReal ((h + J + 1) * ε + κ * (3 * (h + J + 1) ^ 2 / (2 * M))) := by
  have e (s : ℕ) : ENNReal.ofReal ε + κ * ((2 * s : ℕ) * ENNReal.ofReal M⁻¹) = .ofReal (ε + κ * (2 * s * M⁻¹)) := by
    rw [ENNReal.ofReal_add h0 (by positivity), ENNReal.ofReal_mul κ.cast_nonneg, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 * s)]; push_cast; rfl
  have sum (n : ℕ) : ∑ s ∈ Finset.range n, (ε + κ * (2 * s * M⁻¹)) = n * ε + κ * ((n ^ 2 - n) * M⁻¹) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, sum]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [← add_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ κ.cast_nonneg) _
  rw [← div_eq_mul_inv, div_le_div_iff₀ hM (by positivity)]
  have : (0 : ℝ) ≤ h + J + 1 := by positivity
  nlinarith [mul_nonneg this hM.le, mul_nonneg (sq_nonneg (h + J + 1 : ℝ)) hM.le]
theorem digestsClassical : DigestsClassical := by
  intro h apart Z G K α V RG J D C _ _ _ _ ν E a o p test script F bad ε M b h0 hM hb hβ card ok ap tab c imp
  obtain ⟨y₀, -⟩ := ((Core.beside (.random ν) E).law p).support_nonempty
  rw [ENNReal.ofReal_add (by positivity) hb]
  refine reduce_host C.cell ν tab o hβ imp (fun y => (script y).2 :: List.ofFn fun i => C.cell ((script y).1 i))
    fun ks g σ H s ho _ => ?_
  obtain ⟨uses, kind, digest, want, lucky, script', h₁, h₂, h₃, h₄, h₅, h₆⟩ := ok.points script y₀ ks g
  refine le_trans (Common.mean_mono _ fun u _ => ?_) ((classical_core (uses := uses) (κ := if apart then 1 else J) _ script' hM card
    (fun x => ?_) h₂ h₃ h₄ h₅ (calls_onCells (g := g) (H := H) ho c s)).trans ?_)
  · rw [fixed_onCells, Common.mean_map]
    exact mean_ind_mono _ fun r _ => h₆ u r.1
  · split_ifs with u
    · exact Finset.card_le_one.2 fun i a j b => h₁ (ap u) x i j (by simpa using a) (by simpa using b)
    · exact (Finset.card_filter_le ..).trans (by simp)
  · exact sum_le h0 hM ..
end Vrf.Select
