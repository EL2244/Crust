import KeysThatCompose.Counting.Thresholds

/-!
# Changing the color of one entry

This is the one rule about thresholds that the derivation uses. Suppose that the true entries have at least `k` colors,
and that we change the color of the entry `e₀` to `b`. A color can be lost only if `e₀` and some entry `e` of color `b`
are both true. So there are still `k` colors if we also count each conjunction "`e` and `e₀`", with the old color of
`e₀`.

Here this reasoning is carried out on the weights of a sharing. It combines the paper's (Th-remove), which is the split
into cases, with (Th-increment).
-/

noncomputable section
namespace KeysThatCompose.Counting
open Finset Function

/-- Three linear forms in all the weights, and the weights of two entries. -/
abbrev Summary (F : Type) : Type := (F × F × F) × F × F

/-- A rule that gives a weight to the conjunction of any two entries, by looking at a summary of the old weights. A
single entry is regarded as its conjunction with itself. -/
structure Reweighing (ι F : Type) where
  form : ι → F × F × F
  value : ι × ι → Summary F → F

variable {ι F : Type} [DecidableEq ι] [Field F]

/-- Colors or weights of single entries, extended by zero to conjunctions of different entries. -/
def diagonal (f : ι → F) (p : ι × ι) : F := if p.1 = p.2 then f p.1 else 0

/-- Leave the weights as they are. -/
def Reweighing.same : Reweighing ι F := ⟨fun _ => (0, 0, 0), fun p m => if p.1 = p.2 then m.2.1 else 0⟩

/-- The summary `m` has the weight of `e₀`, the total weight of the color `b`, and the form that `incremented` needs. If
`e₀` is in use and the color `b` is not, then we give up the old color of `e₀` and bring in `b`. Otherwise the weight
of `e₀` is divided among its conjunctions with the entries of color `b`, in proportion to their weights. -/
def Reweighing.recolor [DecidableEq F] (color : ι → F) (e₀ : ι) (b : F) : Reweighing ι F where
  form e :=
    (if e = e₀ then 1 else 0, if color e = b then 1 else 0, (1 - color e / color e₀) / (1 - color e / b) * color e)
  value p m :=
    if m.1.1 ≠ 0 ∧ m.1.2.1 = 0 then
      if p.1 = p.2 then
        if p.1 = e₀ then (1 - m.1.2.2) / b else m.2.1 * (1 - color p.1 / color e₀) / (1 - color p.1 / b)
      else 0
    else
      (if p.1 = p.2 then if p.1 = e₀ then 0 else m.2.1 else 0) +
        if p.2 = e₀ then (if color p.1 = b then m.2.1 else 0) * m.2.2 / m.1.2.1 else 0

variable [Fintype ι] {k : ℕ} {color : ι → F} {color' : ι × ι → F}

theorem moment_diagonal_color (color : ι → F) (u : ι × ι → F) (t : ℕ) :
    moment (diagonal color) u t = moment color (fun e => u (e, e)) t := by
  simp [moment, diagonal, Fintype.sum_prod_type, apply_ite (· ^ (t + 1))]

theorem moment_diagonal_weight (color : ι × ι → F) (u : ι → F) (t : ℕ) :
    moment color (diagonal u) t = moment (fun e => color (e, e)) u t := by
  simp [moment, diagonal, Fintype.sum_prod_type]

namespace Reweighing

/-- The new weights. -/
def weights (ρ : Reweighing ι F) (u : ι → F) (p : ι × ι) : F := ρ.value p (∑ e, u e • ρ.form e, u p.1, u p.2)

/-- The rule takes sharings of 1 to sharings of 1, and gives weight to a conjunction only if both members had some. -/
structure Valid (ρ : Reweighing ι F) (k : ℕ) (color : ι → F) (color' : ι × ι → F) : Prop where
  members : ∀ u p, u p.1 = 0 ∨ u p.2 = 0 → ρ.weights u p = 0
  shares : ∀ u, Shares k color 1 u → Shares k color' 1 (ρ.weights u)

theorem valid_same (h : ∀ e, color' (e, e) = color e) : same.Valid k color color' where
  members u p zero := ite_eq_right_iff.2 fun eq => zero.elim id (eq ▸ ·)
  shares u shares t ht := (moment_diagonal_weight color' u t).trans (by simpa only [h] using shares t ht)

variable [DecidableEq F] {e₀ : ι} {b : F}

theorem weights_recolor (u : ι → F) : (recolor color e₀ b).weights u =
    if u e₀ ≠ 0 ∧ ∑ e, (if color e = b then u e else 0) = 0 then
      diagonal (incremented color 1 (fun e => u e * (1 - color e / color e₀)) e₀ b)
    else fun p => diagonal (update u e₀ 0) p +
      if p.2 = e₀ then (if color p.1 = b then u p.1 else 0) * u p.2 / ∑ e, (if color e = b then u e else 0) else 0 := by
  have summary : ∑ e, u e • (recolor color e₀ b).form e = (u e₀, ∑ e, (if color e = b then u e else 0),
      ∑ e, u e * (1 - color e / color e₀) / (1 - color e / b) * color e) := by
    ext <;> simp [recolor, Prod.fst_sum, Prod.snd_sum, mul_div_assoc, mul_assoc]
  funext p
  rw [weights, summary, ite_apply]
  simp only [recolor, diagonal, incremented, update_apply]

/-- **Recoloring.** The entry `e₀` gets the color `b`, and its conjunctions with entries of color `b` get its old
color. -/
theorem valid_recolor (old : color e₀ ≠ 0) (new : b ≠ 0) (single : ∀ e, color' (e, e) = update color e₀ b e)
    (both : ∀ e, color e = b → color' (e, e₀) = color e₀) : (recolor color e₀ b).Valid (k + 1) color color' where
  members u p zero := by
    obtain ⟨e, e'⟩ := p
    rw [weights_recolor, ite_apply]
    simp only [diagonal, incremented, update_apply]
    rcases zero with zero | zero <;> split_ifs <;> simp_all
  shares u shares := by
    rw [weights_recolor]
    split_ifs with free <;> intro t ht
    · rw [moment_diagonal_weight, funext single]
      have scaled (e : ι) : (if color e = b then u e * (1 - color e / color e₀) else 0) =
          (if color e = b then u e else 0) * (1 - b / color e₀) := by
        by_cases he : color e = b <;> simp [he]
      exact (shares.weaken (color e₀)).increment new (by simp [old])
        (by simp only [scaled, ← sum_mul, free.2, zero_mul]) t ht
    · set y := ∑ e, if color e = b then u e else 0
      have whole : y * u e₀ / y = u e₀ := by
        by_cases unused : u e₀ = 0
        · simp [unused]
        · exact mul_div_cancel_left₀ _ fun zero => free ⟨unused, zero⟩
      have term (e : ι) : update u e₀ 0 e * color' (e, e) ^ (t + 1) +
          (if color e = b then u e else 0) * u e₀ / y * color' (e, e₀) ^ (t + 1) =
            u e * color e ^ (t + 1) +
              ((if color e = b then u e else 0) * u e₀ / y - if e = e₀ then u e₀ else 0) * color e₀ ^ (t + 1) := by
        have moved : (if color e = b then u e else 0) * u e₀ / y * color' (e, e₀) ^ (t + 1) =
            (if color e = b then u e else 0) * u e₀ / y * color e₀ ^ (t + 1) := by
          by_cases he : color e = b <;> simp [he, both]
        rw [moved, single]
        by_cases he : e = e₀
        · simp only [he, update_self, ite_true]
          ring
        · simp only [update_of_ne he, ite_eq_right he, sub_zero]
      calc _ = ∑ e, (update u e₀ 0 e * color' (e, e) ^ (t + 1) +
              (if color e = b then u e else 0) * u e₀ / y * color' (e, e₀) ^ (t + 1)) := by
            simp [moment, diagonal, Fintype.sum_prod_type, add_mul, sum_add_distrib]
        _ = moment color u t + (y * u e₀ / y - u e₀) * color e₀ ^ (t + 1) := by
            simp only [term, sum_add_distrib, ← sum_mul, sum_sub_distrib, ← sum_div, sum_ite_eq', mem_univ, ite_true,
              moment, y]
        _ = _ := by rw [whole, sub_self, zero_mul, add_zero, shares t ht]

end Reweighing
end KeysThatCompose.Counting
