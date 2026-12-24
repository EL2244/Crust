import CollisionMemory.Attained.LearningGraph

/-!
# Ambainis's walk, as a learning graph

We look for a pair of positions `a`, `b` whose values prove that the answer is yes. The positions lie in `s` blocks of `m`, and
a table `r` holds one position from each block. The flow fills a uniformly random table, exchanges the entry in the block of
`a` for `a` itself, and then queries `b`.
-/

noncomputable section
namespace CollisionMemory
open Finset Function LearningGraph
variable {X Y Z : Type} {s m : ℕ}

namespace Walk

/-- An edge fills the next slot of the table, or fills the only empty slot, or queries a position beside the full table. -/
abbrev Move (X : Type) (s : ℕ) := Fin s ⊕ Fin s ⊕ X

/-- The slots that are full before a move. -/
def slots : Move X s → Finset (Fin s) := Sum.elim (fun t => univ.filter (· < t)) (Sum.elim univ.erase fun _ => univ)

/-- Moves of the last kind are many, so they get a smaller weight. -/
def cost : Move X s → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => (√s)⁻¹)

/-- The density of a uniformly random table that contains `a`. -/
def density (a : Fin s × Fin m) (r : Fin s → Fin m) : ℝ := if r a.1 = a.2 then m else 0

variable [NeZero m]

theorem ex_density_mul (a : Fin s × Fin m) (h : (Fin s → Fin m) → ℝ) (ignores : ∀ r k, h (update r a.1 k) = h r) :
    (unif (Fin s → Fin m)).ex (fun r => density a r * h r) = (unif (Fin s → Fin m)).ex h := by
  rw [unif_fun]
  refine (Law.ex_pi_update (fun _ : Fin s => unif (Fin m)) a.1 _).trans (Law.ex_congr _ fun r => ?_)
  simp only [density, ignores, update_self, ite_mul, zero_mul]
  rw [ex_unif, sum_ite_eq', ite_eq_left (mem_univ _), Fintype.card_fin, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne m))]

theorem sum_edges {K : Type} [Fintype K] (φ : (Fin s → Fin m) × K → ℝ) :
    ∑ e, φ e / Fintype.card (Fin s → Fin m) = (unif (Fin s → Fin m)).ex fun r => ∑ k, φ (r, k) := by
  rw [ex_unif, ← sum_div, Fintype.sum_prod_type]

variable [DecidableEq X] [NeZero s] (place : Fin s × Fin m → X)

/-- The learning graph. Position number `k` of block `i` is `place (i, k)`. -/
def graph : LearningGraph X ((Fin s → Fin m) × Move X s) where
  table e := (slots e.2).image fun i => place (i, e.1 i)
  next e := e.2.elim (fun t => place (t, e.1 t)) (Sum.elim (fun t => place (t, e.1 t)) id)
  weight e := cost e.2 / Fintype.card (Fin s → Fin m)
  weight_pos e := div_pos (by rcases e.2 with t | t | j <;> simp [cost, NeZero.pos s]) (Nat.cast_pos.2 Fintype.card_pos)

/-- The flow to the pair `a`, `b`. A negative flow empties a slot. -/
def flow (a : Fin s × Fin m) (b : X) (e : (Fin s → Fin m) × Move X s) : ℝ :=
  e.2.elim (fun _ => 1)
    (Sum.elim (fun t => if t = a.1 then density a e.1 - 1 else 0) fun j => if j = b then density a e.1 else 0) /
      Fintype.card (Fin s → Fin m)

variable [Fintype X]

theorem sum_weight : ∑ e, (graph place).weight e = s + (s + Fintype.card X / √s) :=
  (sum_edges _).trans (by simp [cost, Fintype.sum_sum_type, div_eq_mul_inv])

theorem energy_flow (a : Fin s × Fin m) (b : X) : (graph place).energy (flow a b) = s + (m - 1) + m * √s := by
  have scale (x y : ℝ) : (x / Fintype.card (Fin s → Fin m)) ^ 2 / (y / Fintype.card (Fin s → Fin m)) =
      x ^ 2 * y⁻¹ / Fintype.card (Fin s → Fin m) := by
    have : (Fintype.card (Fin s → Fin m) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [div_div_eq_mul_div, div_eq_mul_inv _ y]
    generalize y⁻¹ = z
    field_simp
  simp only [energy, graph, flow, scale]
  rw [sum_edges, Law.ex_congr _ (ψ := fun r => s + 1 + density a r * (m - 2 + m * √s)) fun r => ?_, Law.ex_add,
    ex_density_mul a (fun _ => _) fun _ _ => rfl, Law.ex_const, Law.ex_const]
  · ring
  · simp only [Fintype.sum_sum_type, cost, Sum.elim_inl, Sum.elim_inr, inv_one, inv_inv, mul_one, ite_pow, ite_mul, one_pow,
      zero_pow two_ne_zero, zero_mul, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold density
    split_ifs <;> ring

theorem outflow_flow {a : Fin s × Fin m} {b : X} {agree : X → Prop} (differs : agree (place a) → ¬agree b) :
    (graph place).outflow (flow a b) agree = 1 := by
  -- The exchange does not change how often the other slots agree.
  let others (r : Fin s → Fin m) : Prop := ∀ i ∈ univ.erase a.1, agree (place (i, r i))
  have ignores (r k) : ind (others (update r a.1 k)) = ind (others r) :=
    congrArg ind (propext (forall₂_congr fun i mem => by rw [update_of_ne (ne_of_mem_erase mem)]))
  simp only [outflow, flow, div_mul_eq_mul_div]
  rw [sum_edges, Law.ex_congr _ (ψ := fun r => 1 + (density a r * ind (others r) - ind (others r))) fun r => ?_, Law.ex_add,
    Law.ex_sub, ex_density_mul a (fun r => ind (others r)) ignores, sub_self, add_zero, Law.ex_const]
  have all : (∀ i ∈ univ, agree (place (i, r i))) ↔ agree (place (a.1, r a.1)) ∧ others r := by
    rw [← insert_erase (mem_univ a.1), forall_mem_insert]
  simp only [Fintype.sum_sum_type, graph, slots, Sum.elim_inl, Sum.elim_inr, forall_mem_image, mem_filter, and_imp, one_mul,
    ite_mul, zero_mul, sum_ite_eq', id]
  rw [sum_first univ fun i => agree (place (i, r i)), ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), all]
  change _ + (_ * ind (others r ∧ _) + _) = _
  clear_value others
  by_cases here : r a.1 = a.2
  · by_cases first : agree (place a) <;> by_cases rest : others r <;> simp [density, here, first, rest, differs]
  · by_cases first : agree (place (a.1, r a.1)) <;> by_cases rest : others r <;> simp [density, here, first, rest]

end Walk

/-- **The walk.** If some pair of values always proves that the answer is yes, then for `s ≤ M ^ (2/3)` there is an algorithm
with `O(M / √s)` queries and a table of `s` values. -/
theorem separable_of_pairs [Fintype Z] {M n : ℕ} (summary : Y → Z) {yes no : (Fin M → Y) → Prop} (two_le : 2 ≤ M)
    (positions : M ≤ n) (values : Fintype.card Z ≤ n) (s_pos : 1 ≤ s) (cube : s ^ 3 ≤ M ^ 2)
    (pairs : ∀ f, yes f → ∃ a b, ∀ g, no g → summary (f a) = summary (g a) → summary (f b) ≠ summary (g b)) :
    Separable (10 ^ 8 * M / √s) (9 * s * Real.logb 2 n) yes no := by
  have s_le : s ≤ M := le_of_pow_le_pow_left₀ two_ne_zero M.zero_le ((Nat.pow_le_pow_right s_pos (by decide)).trans cube)
  obtain ⟨m, covers, tight⟩ : ∃ m, M < s * m ∧ s * m ≤ 2 * M :=
    ⟨M / s + 1, Nat.lt_mul_div_succ M s_pos, by have := Nat.mul_div_le M s; rw [Nat.mul_succ]; omega⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero s := ⟨by omega⟩
  have : NeZero m := ⟨by rintro rfl; omega⟩
  obtain ⟨place, onto⟩ : ∃ place : Fin s × Fin m → Fin M, Surjective place :=
    ⟨_, invFun_surjective (finProdFinEquiv.symm.injective.comp (Fin.castLE_injective covers.le))⟩
  have one_le : 1 ≤ √(s : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 s_pos)
  have root := Real.sq_sqrt s.cast_nonneg
  have fill : (s : ℝ) ≤ M / √s := (le_div_iff₀ (by linarith)).2
    (le_of_pow_le_pow_left₀ two_ne_zero M.cast_nonneg (by rw [mul_pow, root, ← pow_succ]; exact_mod_cast cube))
  have last : m * √s ≤ 2 * (M / √s) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith), mul_assoc, ← sq, root, mul_comm]
    exact_mod_cast tight
  have pos : (0 : ℝ) < M / √s := (Nat.cast_pos.2 s_pos).trans_le fill
  rw [show 10 ^ 8 * M / √s = 4 * 10 ^ 6 * (25 * (M / √s)) by ring]
  refine (Walk.graph place).separable summary (by linarith) (two_le.trans positions) s_pos values ?_
    (fun e => card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin s))) ?_ fun f hf => ?_
  · have square : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have more : 2 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.le_mul_of_pos_left m s_pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
    calc _ ≤ (n * n) ^ s * (n * (n * n)) ^ s :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) s) (le_trans (by omega) (Nat.le_self_pow (NeZero.ne s) _))
      _ = _ := by ring
  · rw [Walk.sum_weight, Fintype.card_fin]
    linarith
  · obtain ⟨a, b, proves⟩ := pairs f hf
    obtain ⟨a, rfl⟩ := onto a
    refine ⟨Walk.flow a b, ?_, fun g hg => Walk.outflow_flow place (proves g hg)⟩
    rw [Walk.energy_flow]
    linarith [le_mul_of_one_le_right (m.cast_nonneg : (0 : ℝ) ≤ m) one_le]

end CollisionMemory
