import Join.KitSystem
/-! Wt from one declared weight π a slot: w = 1 + aπ. A live slot weighs at least S'/θ and S' + 1, S' the sum over all slots of its
node children (θ = 32/33 for π = S' + ⌈S'/32⌉, S' > 0). Live slots have π > 0; a void slot is dead and weighs 0. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
namespace Kit
variable {C : Car} (R : Kit C) (π : C.Ty → C.Hd → C.Sl → ℝ) (a θ Pb : ℝ)
/-- The slot holds no node. -/
def Low (id : C.Ty) (hd : C.Hd) (c : C.Sl) : Prop := ∀ j ∈ R.types id hd c, R.leaf j
structure Pi : Prop where
  (a0 : 0 < a) (θ0 : 0 ≤ θ) (θ1 : θ < 1)
  π0 : ∀ id hd c, 0 ≤ π id hd c
  Ψ : ∀ id hd c, R.Ψ id hd c = if R.Low id hd c then 0 else a * max 0 (min (π id hd c - 1) (θ * π id hd c))
  α : ∀ id hd c, R.α id hd c = (a * π id hd c - R.Ψ id hd c) / (1 + R.Ψ id hd c)
  /-- native rules -/
  rule : ∀ id hd c L, R.rule id hd c L → 0 < π id hd c ∧ L.map (·.id) = R.types id hd c ∧
    (L.map fun r => if R.leaf r.id then 0 else ∑ c' ∈ R.slots r.id, π r.id r.hd c').sum ≤ min (π id hd c - 1) (θ * π id hd c)
  cap : ∀ id hd c, ¬ R.leaf id → R.allowed id hd → π id hd c ≤ Pb
  wb : 1 + a * Pb ≤ R.wb
theorem ceil_rule {s p : ℕ} (h : s + (s + 31) / 32 ≤ p) (p0 : 0 < p) : (s : ℝ) ≤ min (p - 1 : ℝ) (32 / 33 * p) := by
  have : (s + 1 : ℝ) ≤ p := by exact_mod_cast (by omega : s + 1 ≤ p)
  have : (33 * s : ℝ) ≤ 32 * p := by exact_mod_cast (by omega : 33 * s ≤ 32 * p)
  exact le_min (by linarith) (by linarith)
variable {R π a θ Pb} (h : R.Pi π a θ Pb)
include h
theorem Pi.Ψ_le (id hd c) : 0 ≤ R.Ψ id hd c ∧ R.Ψ id hd c ≤ a * θ * π id hd c := by
  have := h.a0; have := h.θ0; have := h.π0 id hd c
  rw [h.Ψ]; split_ifs
  exacts [⟨le_rfl, by positivity⟩, ⟨by positivity, (mul_le_mul_of_nonneg_left (max_le (by positivity) (min_le_right _ _)) h.a0.le).trans_eq
    (mul_assoc _ _ _).symm⟩]
theorem Pi.wn (id hd c) : R.sys.wn id hd c = 1 + a * π id hd c := by
  have := (h.Ψ_le id hd c).1
  simp only [h.α]; field_simp; ring
theorem Pi.wt : R.Wt where
  α0 id hd c := by
    have := h.Ψ_le id hd c
    rw [h.α]
    exact ⟨div_nonneg (by nlinarith [mul_nonneg (mul_nonneg h.a0.le (h.π0 id hd c)) (sub_pos.mpr h.θ1).le]) (by linarith), fun L ru =>
      div_pos (by nlinarith [mul_pos (mul_pos h.a0 (h.rule id hd c L ru).1) (sub_pos.mpr h.θ1)]) (by linarith)⟩
  weights := ⟨fun _ _ _ => (h.Ψ_le _ _ _).1, fun _ _ _ => rfl, fun id hd c L ru => by
    obtain ⟨-, ty, le⟩ := h.rule id hd c L ru
    rw [h.Ψ]; split_ifs with lo
    · exact (List.sum_eq_zero (List.forall_mem_map.mpr fun r hr => sum_eq_zero fun _ _ => by
        rw [Sys.w, if_pos (lo _ (ty ▸ List.mem_map_of_mem hr)), sub_self])).le
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le.trans (le_max_right _ _)) h.a0.le)
      rw [← List.sum_map_mul_left]
      refine congrArg _ (List.map_congr_left fun r _ => ?_)
      unfold Sys.w; split_ifs
      · simp
      · rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [h.wn]; ring⟩
  wb id hd c n al := (h.wn id hd c).trans_le (le_trans (by have := h.a0; have := h.cap id hd c n al; gcongr) h.wb)
end Kit
end LoggedLedger
