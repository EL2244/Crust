import SpnFromLpn.Tree.Construction
import SpnFromLpn.Tree.Ideal
import SpnFromLpn.Tree.Row
import SpnFromLpn.Tree.Schedule

/-!
# From the circuit to the table (Step 1 of the proof of Lemma 8.9)

Suppose that each run of a subtree begins with a truly random shuffle. Then the cards at its root after the successive runs
are independent random functions of the initial value. So the node shuffles its new deck by the table `grid _ (entry m N)`,
and whatever it does to the subtrees is independent of that table.
-/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography Equiv

variable {A : Type}

/-- The wires of the left subtree. -/
def leftWires : A ⊕ Fin 4 ↪ Node A := .trans .inl .inl

/-- The wires of the right subtree. -/
def rightWires : A ⊕ Fin 4 ↪ Node A := .trans .inr .inl

/-- The wires of the three decks. -/
def rootWires : Roots ↪ Node A := .sumMap (.sumMap .inr .inr) (.refl _)

/-- A table has a row for each left address and a column for each right address. The roots select within the block. -/
def lookUp (T : (A → F2) → (A → F2) → Shuffles) (z : (A ⊕ Fin 4) ⊕ (A ⊕ Fin 4) → F2) : Shuffle :=
  T (fun a => z (.inl (.inl a))) (fun a => z (.inr (.inl a))) (fun j => z (.inl (.inr j)), fun j => z (.inr (.inr j)))

/-- Shuffle the new deck by a table. -/
def byTable : ((A → F2) → (A → F2) → Shuffles) →* Perm (Node A → F2) := controlled.comp (.mk' lookUp fun _ _ => rfl)

/-- A gadget reads only the roots, so all the blocks of its table are the same. -/
def byGadget (A : Type) (gadget : Law Shuffles) : Law (Perm (Node A → F2)) := gadget.map fun γ => byTable fun _ _ => γ

section
variable (T : (A → F2) → (A → F2) → Shuffles) (α : (A → F2) → Shuffle) (f : Perm (A ⊕ Fin 4 → F2)) (x : Node A → F2)

theorem byTable_apply : byTable T x = Sum.elim (fun w => x (.inl w))
    ((T (fun a => x (.inl (.inl (.inl a)))) (fun a => x (.inl (.inr (.inl a))))
      (fun j => x (.inl (.inl (.inr j))), fun j => x (.inl (.inr (.inr j))))).val fun j => x (.inr j)) := rfl

theorem left_apply : onWires leftWires f x =
    Sum.elim (Sum.elim (f fun w => x (.inl (.inl w))) fun w => x (.inl (.inr w))) fun j => x (.inr j) := by
  funext w
  rcases w with (w | w) | j
  · exact onWires_apply leftWires f x w
  all_goals exact onWires_of_ne (by simp [leftWires]) f x

theorem right_apply : onWires rightWires f x =
    Sum.elim (Sum.elim (fun w => x (.inl (.inl w))) (f fun w => x (.inl (.inr w)))) fun j => x (.inr j) := by
  funext w
  rcases w with (w | w) | j
  · exact onWires_of_ne (by simp [rightWires]) f x
  · exact onWires_apply rightWires f x w
  · exact onWires_of_ne (by simp [rightWires]) f x

theorem byTable_mul_left : byTable T * onWires leftWires (controlled α) =
    onWires leftWires (controlled α) * byTable fun x x' => turn (α x) (T x x') :=
  Equiv.ext fun x => by
    simp only [Perm.mul_apply, left_apply, byTable_apply]
    rfl

theorem byTable_mul_right : byTable T * onWires rightWires (controlled α) =
    onWires rightWires (controlled α) * byTable fun x x' p => T x x' (p.1, (α x').val p.2) :=
  Equiv.ext fun x => by
    simp only [Perm.mul_apply, right_apply, byTable_apply]
    rfl

theorem byTable_const (γ : Shuffles) : byTable (A := A) (fun _ _ => γ) =
    onWires rootWires (controlled fun z => γ (fun j => z (.inl j), fun j => z (.inr j))) := by
  refine Equiv.ext fun x => funext_inside_outside rootWires (fun w => ?_) fun w h => ?_
  · rw [onWires_apply]
    cases w <;> rfl
  · rw [onWires_of_ne h]
    cases w with
    | inl w => rfl
    | inr j => exact absurd rfl (h (.inr j))

end

/-! ## The real node -/

theorem run_onRoots {c : KeyedCircuit Roots} {μ : Law _} (h : run c = μ.map controlled) :
    run (onRoots c) = byGadget A (μ.map fun γ p => γ (Sum.elim p.1 p.2)) := by
  refine (run_relabel rootWires c).trans ?_
  have split (z : Fin 4 ⊕ Fin 4 → F2) : (Sum.elim (fun j => z (.inl j)) fun j => z (.inr j)) = z :=
    Sum.elim_comp_inl_inr z
  simp only [h, byGadget, Law.map_map, byTable_const, split]

/-- A node follows its schedule, with the subtrees as the steps of the two streams. -/
theorem run_node (n m N : ℕ) (c : KeyedCircuit (A ⊕ Fin 4)) :
    run (node n m N c) = nodeWord n m N ((run c).map (onWires leftWires)) ((run c).map (onWires rightWires))
      (byGadget A (law keyedProduct)) (byGadget A anyBlock) := by
  have left : run (onLeft c) = _ := run_relabel leftWires c
  have right : run (onRight c) = _ := run_relabel rightWires c
  have shuffle : run (onRoots (anyShuffle _)) = byGadget A anyBlock := run_onRoots (anyShuffle_spec _).run_eq
  have product : run (onRoots [productGate]) = byGadget A (law keyedProduct) := by
    refine run_onRoots (μ := law fun (k : F2 × F2) z => cutIf ((z (.inl 0) + k.1) * (z (.inr 0) + k.2))) ?_
    rw [run_singleton, law_map]
    refine law_congr fun k => Equiv.ext fun x => funext fun w => ?_
    cases w <;> simp [KeyedGate.perm_apply, cutIf_apply, productGate, KeyedGate.Valid]
  simp only [node, phase, nodeWord, phaseWord, run_append, run_repeated, left, right, shuffle, product, mul_assoc]

/-! ## The node with ideal subtrees -/

variable [Finite A]

/-- The table of one phase. The left stream takes one step for each row, and the right stream `n` for each column. -/
def phaseTable (I : Type) [Finite I] (n : ℕ) (gadget : Law Shuffles) : Law (I → I → Shuffles) :=
  (columnStep I gadget ^ n).bind fun β => law fun (α : I → Shuffle) x x' => turn (α x) (β x')

/-- The table of a node. -/
def nodeTable (I : Type) [Finite I] (n m N : ℕ) : Law (I → I → Shuffles) :=
  (phaseTable I n anyBlock * phaseTable I n (law keyedProduct) ^ N) ^ m

theorem commute_left_right (μ ν : Law (Perm (A ⊕ Fin 4 → F2))) :
    Commute (μ.map (onWires leftWires)) (ν.map (onWires rightWires)) :=
  commute_of_support fun a ha b hb => by
    obtain ⟨π, -, rfl⟩ := Law.mem_support_map.1 ha
    obtain ⟨σ, -, rfl⟩ := Law.mem_support_map.1 hb
    exact commute_onWires (by simp [leftWires, rightWires]) π σ

/-- If the subtrees do nothing but shuffle their decks at random, the node applies an independent table. -/
theorem nodeWord_randomShuffle (n m N : ℕ) :
    let L := (randomShuffle A).map (onWires leftWires)
    let R := (randomShuffle A).map (onWires rightWires)
    nodeWord n m N L R (byGadget A (law keyedProduct)) (byGadget A anyBlock) = L * R * (nodeTable _ n m N).map byTable := by
  intro L R
  have hL : L * L = L := by rw [← mul_map, randomShuffle_mul_self]
  have hR : R * R = R := by rw [← mul_map, randomShuffle_mul_self]
  have comm : Commute L R := commute_left_right _ _
  have phase (g : Law Shuffles) : ActsAs (L * R) (phaseWord n L R (byGadget A g)) ((phaseTable _ n g).map byTable) := by
    refine phaseWord_actsAs hL hR comm (w := (columnStep _ g).map fun β => byTable fun _ => β) ?_ ?_
    · refine (twirl ((onWires rightWires).comp controlled) (fun γ α => byTable_mul_right (fun _ _ => γ) α) g).trans ?_
      simp only [columnStep, parallel, Law.map_bind, Law.bind_map, spin, Law.iid, ← law_pi_eq_pi]
      rfl
    · let everyRow : ((A → F2) → Shuffles) →* Perm (Node A → F2) := byTable.comp (.mk' (fun β _ => β) fun _ _ => rfl)
      change L * (columnStep _ g).map everyRow ^ n * L = _
      rw [← pow_map]
      exact twirl ((onWires leftWires).comp controlled) (fun β α => byTable_mul_left (fun _ => β) α) (columnStep _ g ^ n)
  rw [nodeWord_eq hL hR comm (phase _) (phase _), nodeTable, pow_map, mul_map, pow_map]

/-- **The ideal node.** If each run of a subtree begins with a random shuffle, the node applies its table and then some
independent permutation. -/
theorem nodeWord_ideal (n m N : ℕ) {c : KeyedCircuit (A ⊕ Fin 4)} (keeps : KeepsAddress c) :
    ∃ j, nodeWord n m N ((run c * randomShuffle A).map (onWires leftWires))
      ((run c * randomShuffle A).map (onWires rightWires)) (byGadget A (law keyedProduct)) (byGadget A anyBlock) =
        j * (nodeTable _ n m N).map byTable := by
  obtain ⟨P, hP⟩ := exists_addressPerm keeps
  -- no gadget reads an address, so the permutations of the addresses can wait
  have gadget {e : A ⊕ Fin 4 ↪ Node A} (apart : ∀ a w, e (.inl a) ≠ rootWires w) (g) :
      Commute ((P.map (onWires addressWires)).map (onWires e)) (byGadget A g) := by
    rw [Law.map_map]
    refine commute_of_support fun a ha b hb => ?_
    obtain ⟨π, -, rfl⟩ := Law.mem_support_map.1 ha
    obtain ⟨γ, -, rfl⟩ := Law.mem_support_map.1 hb
    rw [byTable_const, onWires_onWires]
    exact commute_onWires apart _ _
  have own (e : A ⊕ Fin 4 ↪ Node A) :
      Commute ((P.map (onWires addressWires)).map (onWires e)) ((randomShuffle A).map (onWires e)) := by
    rw [Commute, SemiconjBy, ← mul_map, ← mul_map, (commute_randomShuffle P).eq]
  have left := gadget (e := leftWires) (by rintro a ((_ | _) | _) h <;> cases h)
  have right := gadget (e := rightWires) (by rintro a ((_ | _) | _) h <;> cases h)
  obtain ⟨j, hj⟩ := nodeWord_postpone n m N (g := byGadget A (law keyedProduct)) (s := byGadget A anyBlock)
    (L := (randomShuffle A).map (onWires leftWires)) (R := (randomShuffle A).map (onWires rightWires))
    (p := (P.map (onWires addressWires)).map (onWires leftWires))
    (p' := (P.map (onWires addressWires)).map (onWires rightWires))
    (by simp only [List.forall_mem_cons]; exact ⟨own _, commute_left_right _ _, left _, left _, nofun⟩)
    (by simp only [List.forall_mem_cons]; exact ⟨(commute_left_right _ _).symm, own _, right _, right _, nofun⟩)
  rw [hP, mul_map, mul_map, hj, nodeWord_randomShuffle, ← mul_assoc]
  exact ⟨_, rfl⟩

/-- Once the columns have mixed, the table has a uniform key for each row and a uniform input for each column. -/
theorem nodeTable_close {n t : ℕ} (mixes : Mixes n t) (I : Type) [Finite I] (m N : ℕ) :
    Close (m * (N + 1) * Nat.card I / 2 ^ t) (nodeTable I n m N) (grid I (entry m N)) := by
  have shuffles : Close (Nat.card I / 2 ^ t) (phaseTable I n anyBlock) (grid I turn) := by
    rw [grid, law_prod']
    exact (mixes.shuffles I).bind_left _
  have terms : Close (Nat.card I / 2 ^ t) (phaseTable I n (law keyedProduct)) (grid I fun α B => turn α (term B)) := by
    rw [grid, law_prod' (Ω := I → Shuffle)]
    exact (mixes.terms I).bind_left fun β => law fun (α : I → Shuffle) x x' => turn (α x) (β x')
  have close := close_pow (close_mul shuffles (close_pow terms N)) m
  rw [grid_pow, grid_mul, grid_pow] at close
  exact close.mono (le_of_eq (by ring))

end SpnFromLpn.Decks
