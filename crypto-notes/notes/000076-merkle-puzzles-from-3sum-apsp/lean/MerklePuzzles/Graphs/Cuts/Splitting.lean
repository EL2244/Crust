import MerklePuzzles.Definitions.Problems

/-!
# An assignment is a clique (Lemma 12.11, first part)

This is Williams's reduction. The variables are dealt into `k` parts, and a vertex of a part is an assignment to its
variables. Each term involves at most two parts, so it can be charged to an edge.
-/

noncomputable section
namespace MerklePuzzles.Cuts

/-- The terms of a weighted 2-CSP on `m` variables. -/
abbrev Terms (m : ℕ) (R : Type) : Type := Fin m → Fin m → Fin 2 → Fin 2 → R

variable {m n : ℕ}

/-- The weight of the assignment `x`. -/
def total (f : Terms m ℕ) (x : Fin m → Fin 2) : ℕ := ∑ u, ∑ v, f u v (x u) (x v)

/-- Some assignment has the weight `t`. -/
def Attained (f : Terms m ℕ) (t : ℕ) : Prop := ∃ x, total f x = t

theorem sum_pairs_le {g : Fin m → Fin m → ℕ} {B : ℕ} (le : ∀ u v, g u v ≤ B) : ∑ u, ∑ v, g u v ≤ m * m * B :=
  (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => le u v).trans (by simp [mul_assoc])

variable (k : ℕ)

/-- The variable `u` belongs to the part `u % k`. This is the value that the vertex `y` of that part gives it. -/
def valueAt (y : Fin n) (u : Fin m) : Fin 2 := ⟨y.val / 2 ^ (u.val / k) % 2, Nat.mod_lt _ two_pos⟩

/-- The term of `u` and `v` is charged to the edges between two parts, which contain `u` and `v`. This is the first. -/
def lowPart (u v : ℕ) : ℕ := if u % k = v % k then 0 else min (u % k) (v % k)

/-- The second of the two parts. -/
def highPart (u v : ℕ) : ℕ := max (max (u % k) (v % k)) 1

/-- What is charged to the edge between the vertex `y` of the part `p` and the vertex `y'` of the part `p'`. -/
def charge (f : Terms m ℕ) (p p' : ℕ) (y y' : Fin n) : ℕ := ∑ u : Fin m, ∑ v : Fin m,
  if p = lowPart k u v ∧ p' = highPart k u v then
    f u v (valueAt k (if u % k = p then y else y') u) (valueAt k (if v % k = p then y else y') v) else 0

/-- The graph of an instance with short weights. The target is subtracted between the first two parts. -/
def graph (n : ℕ) {Q T : ℕ} (f : Terms m (Fin Q)) (t : Fin T) : Weights k n (m * m * Q + T) := fun p p' y y' =>
  ⟨(charge k (fun u v a b => f u v a b) p p' y y' : ℕ) - (if p.val = 0 ∧ p'.val = 1 then t.val else 0 : ℕ), by
    have : charge k (fun u v a b => f u v a b) p p' y y' ≤ m * m * Q :=
      sum_pairs_le fun u v => by split; exacts [Fin.is_le', Nat.zero_le _]
    rw [abs_le]
    split_ifs <;> omega⟩

variable {k}

theorem pairSum_single {a b : ℕ} (lt : a < b) (hb : b < k) (g : Fin k → Fin k → ℤ) :
    (pairSum fun p p' : Fin k => if p.val = a ∧ p'.val = b then g p p' else 0) = g ⟨a, lt.trans hb⟩ ⟨b, hb⟩ := by
  rw [pairSum, Fintype.sum_eq_single (⟨a, lt.trans hb⟩ : Fin k), Fintype.sum_eq_single (⟨b, hb⟩ : Fin k)]
  · simp [lt]
  · exact fun p' ne => by simp [Fin.val_ne_of_ne ne]
  · exact fun p ne => by simp [Fin.val_ne_of_ne ne]

theorem pairSum_sum (g : Fin m → Fin k → Fin k → ℤ) : (pairSum fun p p' => ∑ u, g u p p') = ∑ u, pairSum (g u) := by
  simp only [pairSum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  exact Finset.sum_congr rfl fun p' _ => by split_ifs <;> simp

theorem pairSum_sub (g g' : Fin k → Fin k → ℤ) : (pairSum fun p p' => g p p' - g' p p') = pairSum g - pairSum g' := by
  simp only [pairSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by split_ifs <;> simp

/-- The assignment that a clique stands for. -/
def assignment (pos : 0 < k) (clique : Fin k → Fin n) (u : Fin m) : Fin 2 :=
  valueAt k (clique ⟨u % k, Nat.mod_lt _ pos⟩) u

/-- If each part has a vertex for every string of `m / k` bits, then every assignment is a clique. -/
theorem assignment_surjective (pos : 0 < k) {ν : ℕ} (le : m ≤ k * ν) :
    Function.Surjective (assignment (m := m) (n := 2 ^ ν) pos) := fun x => by
  let bits (p : Fin k) (i : Fin ν) : Fin 2 := if h : p + k * i < m then x ⟨_, h⟩ else 0
  refine ⟨fun p => finFunctionFinEquiv (bits p), funext fun u => ?_⟩
  refine (congrFun (finFunctionFinEquiv.symm_apply_apply _) ⟨u / k, Nat.div_lt_of_lt_mul (u.2.trans_le le)⟩).trans ?_
  simp [bits, Nat.mod_add_div]

/-- The weight of a clique is the weight of its assignment, less the target. -/
theorem cliqueWeight_graph (two : 2 ≤ k) {Q T : ℕ} (f : Terms m (Fin Q)) (t : Fin T) (clique : Fin k → Fin n) :
    cliqueWeight (graph k n f t) clique =
      (total (fun u v a b => f u v a b) (assignment (Nat.le_of_succ_le two) clique) : ℕ) - (t : ℕ) := by
  simp only [cliqueWeight, graph, charge, total, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, pairSum_sub, pairSum_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_) (pairSum_single one_pos two _)
  -- The term of `u` and `v` is charged to one edge of the clique, whose ends give both variables their values.
  have hu := Nat.mod_lt u (Nat.le_of_succ_le two)
  have hv := Nat.mod_lt v (Nat.le_of_succ_le two)
  have parts : lowPart k u v < highPart k u v ∧ highPart k u v < k ∧
      (u % k = lowPart k u v ∨ u % k = highPart k u v) ∧ (v % k = lowPart k u v ∨ v % k = highPart k u v) := by
    unfold lowPart highPart
    split_ifs <;> omega
  have vertex (p p' : Fin k) (g : ℕ) (lt : g < k) (mem : g = p ∨ g = p') :
      (if g = p then clique p else clique p') = clique ⟨g, lt⟩ := by
    split_ifs with eq
    exacts [by subst eq; rfl, by obtain rfl := mem.resolve_left eq; rfl]
  obtain ⟨lt, last, inU, inV⟩ := parts
  specialize vertex ⟨lowPart k u v, lt.trans last⟩ ⟨highPart k u v, last⟩
  rw [pairSum_single lt last, vertex _ hu inU, vertex _ hv inV]
  rfl

/-- **The graph has a clique of weight zero exactly if the target is attained.** -/
theorem exists_clique_iff (two : 2 ≤ k) {ν Q T : ℕ} (le : m ≤ k * ν) (f : Terms m (Fin Q)) (t : Fin T) :
    (∃ clique, cliqueWeight (graph k (2 ^ ν) f t) clique = 0) ↔ Attained (fun u v a b => f u v a b) t := by
  simp only [cliqueWeight_graph two, sub_eq_zero, Nat.cast_inj, Attained]
  exact ((assignment_surjective _ le).exists (p := fun x => total _ x = t)).symm

end MerklePuzzles.Cuts
