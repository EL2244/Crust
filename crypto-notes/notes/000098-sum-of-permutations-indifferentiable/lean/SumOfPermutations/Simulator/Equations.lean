import SumOfPermutations.Simulator
import SumOfPermutations.Simulator.Systems

/-!
# The simulator's random monomials are the equations for the weights (Section 9.2)

We evaluate the polynomials of `Simulator.lean`, and find that a solution of `s = rule(s)` is the same thing as a
solution of (9.1) and (9.2). We also bound the number of unknowns in their random monomials.
-/

noncomputable section
namespace SumOfPermutations.Sim
open Poly Finset
open scoped BigOperators
variable {Γ : Graph} {T : List (Entry Γ)} {s : Unknown Γ → ℝ} {p p' : Poly (Unknown Γ)}

/-- The list as a table. -/
def table (T : List (Entry Γ)) : Table Γ := T.toFinset

/-- The table is valid, and `θ ≤ 1/128`. -/
structure Sparse (T : List (Entry Γ)) : Prop where
  nodup : T.Nodup
  valid : (table T).Valid
  θ_le : (table T).θ ≤ 1 / 128
  L_ge : 128 ≤ Γ.L

@[simp] theorem mem_table {e : Entry Γ} : e ∈ table T ↔ e ∈ T := List.mem_toFinset

theorem isSome_lookup {a : Ask Γ} : (lookup T a).isSome ↔ ∃ e ∈ table T, e.Answers a := by simp [lookup]

theorem isUsed_iff {v : Γ.V} : isUsed T v ↔ v ∈ (table T).used := isSome_lookup.trans Table.mem_used.symm

theorem isOpen_iff {e : Entry Γ} :
    isOpen T e ↔ e.input ∉ (table T).inputs ∧ ¬isUsed T e.vertex ∧ ¬isUsed T (Γ.mate e.vertex e.color) := by
  simp [isOpen, lookup, Table.mem_inputs, and_assoc]

/-- The substitution (9.3). -/
def αOf (T : List (Entry Γ)) (s : Unknown Γ → ℝ) (v : Γ.V) : ℝ := if isUsed T v then 0 else 1 - 5 * (table T).θ * s (.inl v)

@[inherit_doc αOf] def hOf (T : List (Entry Γ)) (s : Unknown Γ → ℝ) (z : Γ.Z) : ℝ := 1 + 2.5 * (table T).θ * s (.inr z)

/-- A uniform value is a uniform color with probability `d / N`. -/
theorem ex_color (f : Γ.Z → ℝ) (c : ℝ) :
    ((unif Γ.Y).ex fun y => if Γ.value (Γ.color y) = y then f (Γ.color y) else c) = c + Γ.d / Γ.N * ((𝔼 z, f z) - c) := by
  have point (y : Γ.Y) :
      (if Γ.value (Γ.color y) = y then f (Γ.color y) else c) = c + ∑ z, (f z - c) * if y = Γ.value z then 1 else 0 := by
    rw [sum_eq_single (Γ.color y) (fun z _ ne => by rw [ite_eq_right fun h => ne (by simp [h]), mul_zero]) (by simp)]
    simp only [eq_comm (a := y)]
    split_ifs <;> ring
  simp only [point, Law.ex_add, Law.ex_const, Law.ex_sum, Law.ex_const_mul, ← Law.pr_eq, pr_unif_eq]
  rw [← sum_mul, Γ.sum_Z, expect_sub_distrib, Fintype.expect_const, Γ.card_Y, Nat.cast_mul, Graph.N, Graph.L]
  ring

theorem d_div_N_near (h : 128 ≤ Γ.L) : 0.99 ≤ Γ.d / Γ.N := by
  rw [Γ.d_eq, Graph.N]
  obtain t | t := Γ.t_cases <;> rw [t, le_div_iff₀ (by positivity)] <;> push_cast <;> linarith

namespace Sparse
variable (hT : Sparse T)
include hT

theorem θ_eq : (table T).θ = T.length / Γ.L := by rw [Table.θ, table, List.toFinset_card_of_nodup hT.nodup]

theorem sparse_eq : sparse T p = scale (128 * (table T).θ) p := by rw [sparse, hT.θ_eq, mul_div_assoc]

/-! ## Values -/

theorem value_sparse : value s (sparse T p) = 128 * (table T).θ * value s p := by
  rw [hT.sparse_eq, value_scale] <;> linarith [hT.θ_le, (table T).θ_nonneg]

theorem value_αPoly (v : Γ.V) : value s (αPoly T v) = αOf T s v / αmax := by
  rw [αPoly, αOf]
  split_ifs
  · simp
  · rw [value_blend (by norm_num) (by norm_num), value_neg, hT.value_sparse, value_var, value_one]
    push_cast
    ring

theorem value_hPoly (z : Γ.Z) : value s (hPoly T z) = hOf T s z / hmax := by
  rw [hPoly, hOf, value_blend (by norm_num) (by norm_num), hT.value_sparse, value_var, value_one]
  push_cast
  ring

theorem value_colorBracket (z : Γ.Z) (u v : Γ.V) :
    value s (colorBracket T z u v) = 2 / 5 * hOf T s z * (2 -
      ((if isUsed T (Γ.mate u z) then 1 else 0) + 10 * (table T).θ * value s (sPoly T (Γ.mate u z))) -
      25 * (table T).θ * (value s (sPoly T v) * value s (sPoly T (Γ.mate v z)))) := by
  simp (disch := norm_num) only [colorBracket, value_scale, value_blend, value_mul, value_neg, hT.value_sparse, hT.value_hPoly]
  split_ifs <;> simp only [value_one, value_zero] <;> push_cast <;> ring

theorem value_vertexBracket (v : Γ.V) (z z' : Γ.Z) :
    value s (vertexBracket T v z z') =
      1 / 5 * αOf T s v * (2.5 * (s (.inr z) * αOf T s (Γ.mate v z)) - 1 - hOf T s z' * αOf T s (Γ.mate v z')) := by
  simp (disch := norm_num) only [vertexBracket, value_scale, value_blend, value_mul, value_neg, value_one, value_var,
    hT.value_αPoly, hT.value_hPoly]
  push_cast
  ring

/-- The coin of a trial shows `+` with probability `(8/9) α(v) α(v^z) h(z)`. -/
theorem value_verdict {v : Γ.V} {z : Γ.Z} (hv : ¬isUsed T v) (hv' : ¬isUsed T (Γ.mate v z)) :
    (1 + value s (verdict T v z)) / 2 = 8 / 9 * (αOf T s v * αOf T s (Γ.mate v z) * hOf T s z) := by
  simp (disch := norm_num) only [verdict, compound, value_scale, value_blend, value_mul, value_neg, value_one, value_var,
    hT.value_sparse]
  rw [αOf, αOf, hOf, ite_eq_right hv, ite_eq_right hv']
  push_cast
  ring

theorem ex_randomEntry (f : Entry Γ → ℝ) : (table T).θ * (randomEntry T).ex f = (∑ e ∈ table T, f e) / Γ.L := by
  rw [hT.θ_eq, table, List.sum_toFinset _ hT.nodup, div_mul_eq_mul_div, ← Fin.sum_univ_fun_getElem]
  clear hT
  obtain _ | ⟨e, T⟩ := T
  · simp
  · have := sum_eq_card_mul_ex_unif fun i : Fin (T.length + 1) => f ((e :: T).getD i default)
    rw [Fintype.card_fin] at this
    exact congrArg (· / Γ.L) (this.symm.trans (sum_congr rfl fun i _ => congrArg f (List.getD_eq_getElem _ _ i.2)))

theorem expect_used (f : Γ.V → ℝ) : (𝔼 v, (if isUsed T v then 1 else 0) * f v) =
    (table T).θ * ((randomEntry T).ex fun e => f e.vertex + f (Γ.mate e.vertex e.color)) / 2 := by
  have := Γ.sum_V fun v => (if isUsed T v then 1 else 0) * f v
  have L := Γ.L_pos
  rw [hT.ex_randomEntry, ← hT.valid.sum_used, show ∑ v ∈ (table T).used, f v = ∑ v, (if isUsed T v then 1 else 0) * f v by
    simp [isUsed_iff], this]
  field_simp

/-- (9.4) is (9.1). -/
theorem color_equation (z : Γ.Z) : 2.5 * (table T).θ * (s (.inr z) - value s (rule T (.inr z))) =
    hOf T s z * (1 - 2 * (table T).θ + Γ.conv (fun v => 1 - αOf T s v) (fun v => 1 - αOf T s v) z) - 1 := by
  obtain ⟨U, hU⟩ : ∃ U : Γ.V → ℝ, ∀ v, (if isUsed T v then 1 else 0) = U v := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Γ.V → ℝ, ∀ v, value s (sPoly T v) = r v := ⟨_, fun _ => rfl⟩
  have split (v : Γ.V) : 1 - αOf T s v = U v + 5 * (table T).θ * r v := by
    rw [← hU, ← hr, αOf, sPoly]
    split_ifs <;> simp
  have conv : Γ.conv (fun v => 1 - αOf T s v) (fun v => 1 - αOf T s v) z =
      (𝔼 v, U v * (U (Γ.mate v z) + 10 * (table T).θ * r (Γ.mate v z))) +
      25 * (table T).θ ^ 2 * (𝔼 v, r v * r (Γ.mate v z)) +
      5 * (table T).θ * ((𝔼 v, U (Γ.mate v z) * r v) - 𝔼 v, U v * r (Γ.mate v z)) := by
    simp only [Graph.conv, ← expect_sub_distrib, mul_expect, ← expect_add_distrib, split]
    exact expect_congr rfl fun v _ => by ring
  have swap := Γ.expect_mate z fun v => U v * r (Γ.mate v z)
  have used := hT.expect_used fun v => U (Γ.mate v z) + 10 * (table T).θ * r (Γ.mate v z)
  simp only [Graph.mate_mate, hU] at swap used
  rw [conv, swap, used]
  simp only [rule, value_bind, value_blend one_pos one_pos, hT.value_colorBracket, hU, hr, Law.ex_div_const, Law.ex_add,
    Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  rw [hOf, ex_unif_eq_expect]
  push_cast
  ring

/-- (9.5) is (9.2). -/
theorem vertex_equation (v : Γ.V) : 5 * (table T).θ * (value s (rule T (.inl v)) - s (.inl v)) =
    Γ.d / Γ.N * (αOf T s v * ((table T).demand (αOf T s) (hOf T s) v - 1) - 5 * (table T).θ * s (.inl v)) := by
  have excess (z : Γ.Z) : (hOf T s z - 1) * αOf T s (Γ.mate v z) = 2.5 * (table T).θ * (s (.inr z) * αOf T s (Γ.mate v z)) := by
    rw [hOf]; ring
  simp only [rule, value_bind, apply_ite (value s), value_var]
  rw [ex_color fun z => (randomEntry T).ex fun e => value s (vertexBracket T v z e.color), Table.demand, ← hT.ex_randomEntry]
  simp only [hT.value_vertexBracket, excess, Law.ex_sub, Law.ex_const_mul, Law.ex_const, expect_sub_distrib, ← mul_expect,
    Fintype.expect_const]
  ring

/-! ## Loads -/

theorem load_sparse {x : ℝ} (h : Load p x) : Load (sparse T p) x := by
  have le : 128 * (table T).θ ≤ 1 := by linarith [hT.θ_le]
  rw [hT.sparse_eq]
  refine (h.scale (by linarith [(table T).θ_nonneg]) le).mono ?_
  linarith [mul_le_mul_of_nonneg_right le (sub_nonneg.2 h.one_le)]

theorem load_αPoly (v : Γ.V) : Load (αPoly T v) (138 / 133) :=
  .unless_zero ((Load.blend 1 .one (5 / 128) (hT.load_sparse .var).neg).mono (by norm_num))

theorem load_hPoly (z : Γ.Z) : Load (hPoly T z) (266 / 261) :=
  (Load.blend 1 .one (5 / 256) (hT.load_sparse .var)).mono (by norm_num)

theorem load_colorBracket (z : Γ.Z) (u v : Γ.V) : Load (colorBracket T z u v) 1.3 :=
  have unknown (v : Γ.V) : Load (sPoly T v) 2 := .unless_zero .var
  (((hT.load_hPoly z).mul (.blend 2 (.blend 1 .one 1 (.unless_zero .one)) (35 / 128)
    (hT.load_sparse (.blend 10 (unknown _) 25 ((unknown _).mul (unknown _)))).neg)).scale (by norm_num) (by norm_num)).mono
    (by norm_num)

theorem load_vertexBracket (v : Γ.V) (z z' : Γ.Z) : Load (vertexBracket T v z z') 1.66 :=
  (((hT.load_αPoly v).mul (.blend (5 / 2 * αmax) (Load.var.mul (hT.load_αPoly _)) (1 + hmax * αmax)
    (Load.blend 1 .one (hmax * αmax) ((hT.load_hPoly _).mul (hT.load_αPoly _))).neg)).scale (by norm_num) (by norm_num)).mono
    (by norm_num)

/-- A call makes `ℓ` direct calls, with `E 2^ℓ ≤ 5/3`. -/
theorem load_rule : ∀ i, Load (rule T i) (5 / 3)
  | .inr z => .bind fun _ => .bind fun _ =>
    (Load.blend 1 (hT.load_colorBracket z _ _) 1 (hT.load_colorBracket z _ _)).mono (by norm_num)
  | .inl v => by
    constructor
    rw [rule, Law.ex_bind]
    refine le_trans (Law.ex_mono _ fun y => ?_) ((ex_color (Γ := Γ) (fun _ => 1.66) 2).trans_le ?_)
    · split_ifs
      exacts [(Load.bind fun _ => hT.load_vertexBracket _ _ _).le, Load.var.le]
    · rw [Fintype.expect_const]
      linarith [d_div_N_near hT.L_ge]

theorem load_verdict (v : Γ.V) (z : Γ.Z) : Load (verdict T v z) 2 :=
  have unknown {i : Unknown Γ} : Load (sparse T (var i)) 2 := hT.load_sparse .var
  have ends : Load (compound (αmax - 1) (neg (sparse T (var (.inl v)))) (αmax - 1)
      (neg (sparse T (var (.inl (Γ.mate v z)))))) 3 :=
    (Load.blend (αmax - 1) unknown.neg (αmax - 1 + (αmax - 1) * (αmax - 1))
      (.blend (αmax - 1) unknown.neg ((αmax - 1) * (αmax - 1)) (unknown.neg.mul unknown.neg))).mono (by norm_num)
  (Load.blend 7 .one 2 ((Load.blend (hmax - 1) unknown (αmax ^ 2 - 1 + (hmax - 1) * (αmax ^ 2 - 1))
    (.blend (αmax ^ 2 - 1) ends ((hmax - 1) * (αmax ^ 2 - 1)) (unknown.mul ends))).scale (by norm_num) (by norm_num))).mono
    (by norm_num)

end Sparse
end SumOfPermutations.Sim
