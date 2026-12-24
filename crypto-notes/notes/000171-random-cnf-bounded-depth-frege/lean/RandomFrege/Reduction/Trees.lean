import RandomFrege.Reduction.Finds
/-!
# Splitting wide gates into trees (Section 8.4, Steps 1 and 2)

Each gate of a circuit is replaced by a complete tree of gates of fan-in `K` and height `h + 1`. With `h + 1` queries a
search can descend from a true root to a true leaf, or ascend from a true leaf to confirm that the root is true.
-/
namespace RandomFrege
variable {V G : Type} {K h : ℕ}

/-- A gate of a tree is given by the wide gate, its height less one, and its position in its row. -/
abbrev TreeGate (G : Type) (K h : ℕ) := G × Fin (h + 1) × Fin (K ^ h + 1)

def TreeGate.at (g : G) (u a : ℕ) : TreeGate G K h := (g, Fin.ofNat _ u, Fin.ofNat _ a)

/-- A wire from a wide gate now comes from the root of its tree. -/
def Wire.fromRoot : Wire V G → Wire V (TreeGate G K h)
  | .const b => .const b
  | .var v sign => .var v sign
  | .gate g sign => .gate (.at g h 0) sign

/-- The labeling of the wide gates by the bits at the roots. -/
def Labeling.roots (ℓ : Labeling V (TreeGate G K h)) : Labeling V G := ⟨ℓ.var, fun g => ℓ.gate (.at g h 0)⟩

namespace OrCircuit
variable (Γ : OrCircuit V G)

/-- The wire at height `u` and position `a` in the tree of `g`. The leaves are the inputs of `g`, followed by zeros. -/
def node (g : G) : ℕ → ℕ → Wire V (TreeGate G K h)
  | 0, a => ((Γ.inputs g)[a]?.getD (.const false)).fromRoot
  | u + 1, a => .gate (.at g u a) true

theorem level_node (g : G) (u a : ℕ) :
    (Γ.node g u a).level (fun p : TreeGate G K h => Γ.rank p.1 * (h + 1) + p.2.1) ≤ Γ.rank g * (h + 1) + u := by
  cases u with
  | succ u => exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.mod_le ..) _)
  | zero =>
    rw [node]
    rcases input : (Γ.inputs g)[a]? with _ | _ | _ | ⟨g', sign⟩
    iterate 3 exact Nat.zero_le _
    have := Nat.mul_le_mul_right (h + 1) (show Γ.rank g' + 1 ≤ _ from Γ.below g _ (List.mem_of_getElem? input))
    show Γ.rank g' * (h + 1) + h % (h + 1) + 1 ≤ _
    linarith [Nat.mod_le h (h + 1)]

/-- The circuit with every gate split into a tree. -/
def split (K h : ℕ) : OrCircuit V (TreeGate G K h) where
  inputs p := (List.range K).map fun j => Γ.node p.1 p.2.1 (p.2.2 * K + j)
  rank p := Γ.rank p.1 * (h + 1) + p.2.1
  below _ := List.forall_mem_map.2 fun _ _ => Γ.level_node ..

/-- Some wire on the path from the leaf `j` to the root of `g` is false. -/
def PassedOver (g : G) (ℓ : Labeling V (TreeGate G K h)) (j : ℕ) : Prop :=
  ∃ u ≤ h + 1, ℓ.value (Γ.node g u (j / K ^ u)) = false

variable {Γ} {g : G}

theorem Bounded.split [Fintype G] {N W L : ℕ} (bounded : Γ.Bounded N W L) :
    (Γ.split K h).Bounded (N * ((h + 1) * (K ^ h + 1))) K (L * (h + 1)) where
  size := by simpa using bounded.size
  fanIn _ := by simp [OrCircuit.split]
  levels p := show Γ.rank p.1 * (h + 1) + p.2.1 < _ by
    linarith [Nat.mul_le_mul_right (h + 1) (show _ + 1 ≤ L from bounded.levels p.1), p.2.1.2]

theorem inputs_at {u a : ℕ} (hu : u ≤ h) (ha : a < K ^ h) :
    (Γ.split K h).inputs (.at g u a) = (List.range K).map fun j => Γ.node g u (a * K + j) := by
  simp only [split, TreeGate.at, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hu),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_lt ha)]

theorem value_leaf (ℓ : Labeling V (TreeGate G K h)) (j : ℕ) :
    ℓ.value (Γ.node g 0 j) = true ↔ ∃ e, (Γ.inputs g)[j]? = some e ∧ ℓ.roots.value e = true := by
  rw [node]
  rcases (Γ.inputs g)[j]? with _ | _ | _ | _ <;> simp [Wire.fromRoot, Labeling.value, Labeling.roots]

theorem value_root (ℓ : Labeling V (TreeGate G K h)) : ℓ.value (Γ.node g (h + 1) 0) = ℓ.roots.gate g := beq_true _

/-! ## Ascending -/

/-- Query the gates above a group of `K` leaves. If one of these leaves is true, then so is its whole path. -/
theorem ascend_path (pos : 0 < K) {a : ℕ} (ha : a < K ^ h) : (Γ.split K h).Checks (h + 1) fun ℓ =>
    ∀ j, j / K = a → ℓ.value (Γ.node g 0 j) = true → ∀ u ≤ h + 1, ℓ.value (Γ.node g u (j / K ^ u)) = true := by
  refine ((checks_all (l := List.range (h + 1)) fun u _ => checks_correct (TreeGate.at g u (a / K ^ u))).mono
    (by simp)).imp ?_
  rintro ℓ - correct j rfl leaf u hu
  induction u with
  | zero => simpa using leaf
  | succ u ih =>
    have parent : j / K / K ^ u = j / K ^ (u + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have correct := correct u (List.mem_range.2 hu)
    rw [Correct, inputs_at (by omega) ((Nat.div_le_self ..).trans_lt ha), parent] at correct
    rw [node, Labeling.value, beq_true, correct, List.any_map, List.any_eq_true]
    refine ⟨j / K ^ u % K, List.mem_range.2 (Nat.mod_lt _ pos), ?_⟩
    rw [Function.comp, pow_succ K u, ← Nat.div_div_eq_div_mul, Nat.div_add_mod']
    exact ih (by omega)

/-- **Ascending.** If an input is true, then so is the root, and a descent has not passed over the input. -/
theorem ascend (pos : 0 < K) (fits : (Γ.inputs g).length ≤ K ^ (h + 1)) {j : ℕ} {e : Wire V G}
    (input : (Γ.inputs g)[j]? = some e) :
    (Γ.split K h).Checks (h + 1) fun ℓ => ℓ.roots.value e = true → ℓ.roots.gate g = true ∧ ¬ Γ.PassedOver g ℓ j := by
  have lt : j < K ^ (h + 1) := (List.getElem?_eq_some_iff.1 input).1.trans_le fits
  refine (ascend_path (g := g) pos ((Nat.div_lt_iff_lt_mul pos).2 lt)).imp fun ℓ _ path holds => ?_
  have path := path j rfl ((value_leaf ℓ j).2 ⟨e, input, holds⟩)
  exact ⟨by simpa only [Nat.div_eq_of_lt lt, value_root] using path _ le_rfl,
    fun ⟨u, hu, fails⟩ => by simp [path u hu] at fails⟩

/-- If there are at most `K` inputs, one ascent serves for all. -/
theorem ascend_all (pos : 0 < K) (narrow : (Γ.inputs g).length ≤ K) :
    (Γ.split K h).Checks (h + 1) fun ℓ => ∀ e ∈ Γ.inputs g, ℓ.roots.value e = true → ℓ.roots.gate g = true := by
  refine (ascend_path (g := g) pos (Nat.pow_pos pos)).imp fun ℓ _ path e he holds => ?_
  obtain ⟨j, input⟩ := List.getElem?_of_mem he
  have lt : j < K := (List.getElem?_eq_some_iff.1 input).1.trans_le narrow
  simpa only [Nat.div_eq_of_lt (lt.trans_le (Nat.le_self_pow h.succ_ne_zero K)), value_root] using
    path j (Nat.div_eq_of_lt lt) ((value_leaf ℓ j).2 ⟨e, input, holds⟩) _ le_rfl

/-! ## Descending -/

theorem descend_from (pos : 0 < K) {u above a : ℕ} (height : u + above = h + 1) (ha : a < K ^ above) :
    (Γ.split K h).Finds u fun ℓ i =>
    ℓ.value (Γ.node g u a) = true → (∀ j, j / K ^ u < a → Γ.PassedOver g ℓ j) →
      ℓ.value (Γ.node g 0 i) = true ∧ ∀ j < i, Γ.PassedOver g ℓ j := by
  induction u generalizing above a with
  | zero => exact .output a fun ℓ holds passed => ⟨holds, by simpa using passed⟩
  | succ u ih =>
    refine (Finds.query (TreeGate.at g u a)).andThen fun n => ?_
    -- Pass to the input `n`. It is less than `K` if the gate is correct and true.
    have child : a * K + n % K < K ^ (above + 1) := by
      rw [pow_succ]
      linarith [Nat.mul_le_mul_right K (show a + 1 ≤ _ from ha), Nat.mod_lt n pos]
    refine (ih (by omega) child).imp fun ℓ i below ⟨correct, first⟩ holds passed => ?_
    rw [node, Labeling.value, beq_true, correct, List.any_eq_true, ← List.findIdx_lt_length, first] at holds
    rw [inputs_at (by omega) (ha.trans_le (Nat.pow_le_pow_right pos (by omega)))] at first holds
    obtain ⟨isTrue, earlier⟩ := (List.findIdx_eq holds).1 first
    simp only [List.getElem_map, List.getElem_range] at isTrue earlier
    rw [Nat.mod_eq_of_lt (by simpa using holds)] at below
    refine below isTrue fun j lt => ?_
    obtain before | sibling := lt_or_ge (j / K ^ u) (a * K)
    · exact passed j (by rwa [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul pos])
    · exact ⟨u, by omega, Nat.add_sub_cancel' sibling ▸ earlier (j / K ^ u - a * K) (by omega)⟩

/-- **Descending.** If the root is true, we find a true input, and pass over all the earlier ones. -/
theorem descend (pos : 0 < K) (g : G) : (Γ.split K h).Finds (h + 1) fun ℓ i => ℓ.roots.gate g = true →
    (∃ e, (Γ.inputs g)[i]? = some e ∧ ℓ.roots.value e = true) ∧ ∀ j < i, Γ.PassedOver g ℓ j :=
  (descend_from (g := g) (above := 0) pos rfl Nat.one_pos).imp fun ℓ i found root =>
    (found ((value_root ℓ).trans root) (by simp)).imp_left (value_leaf ℓ i).1

end OrCircuit
end RandomFrege
