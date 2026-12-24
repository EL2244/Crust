import SizeDepth.LowerBound.Quantifiers
import SizeDepth.LowerBound.LocalRules
import Shared.Complexity.Timed.Rules

/-!
# Writing a game on a table as a quantified Boolean formula

The table has four columns. The players fill in the first by turns, and then the second, third and fourth are filled in by the
existential, the universal and the existential player. If local rules say who wins, then the game is a quantified Boolean
formula, which a machine prints in time almost linear in the number of rows.
-/

noncomputable section

namespace SizeDepth.Reduction

open Complexity ProofSystems Function

variable {α β I : Type} {e : List Bool → Tree} {N T : List Bool → ℕ} {o o' : List Bool → List Bool}

/-! ## Printing -/

/-- The string `o x` is printed in time `T x`, plus the time to read `x`, plus `N x` times a polynomial in the size of `e x`. -/
def Printable (e : List Bool → Tree) (N T : List Bool → ℕ) (o : List Bool → List Bool) : Prop :=
  ∃ k : ℕ, InTime (fun x => x) o fun x => T x + x.length + (N x + 1) * (e x).size ^ k

theorem Printable.congr (h : Printable e N T o) (eq : ∀ x, o' x = o x) : Printable e N T o' := (funext eq : o' = o) ▸ h

theorem Printable.const (y : List Bool) : Printable e N T fun _ => y := ⟨0, .const y⟩

theorem Printable.append (h : Printable e N T o) (h' : Printable e N T o') : Printable e N T fun x => o x ++ o' x := by
  obtain ⟨k, h⟩ := h
  obtain ⟨k', h'⟩ := h'
  refine ⟨k + k', .append (h.mono (.of_le fun x => ?_)) (h'.mono (.of_le fun x => ?_))⟩ <;>
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (e x).size_pos (by omega))) _

/-- The code of a list, without the bit that ends it. -/
def items [Coded β] (l : List β) : List Bool := l.flatMap fun b => true :: encode b

theorem encode_eq_items [Coded β] (l : List β) : encode l = items l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => exact (congrArg (fun w => true :: (encode b ++ w)) ih).trans (by simp [items])

theorem Printable.pieces [Coded β] (he : InTime (fun x => x) (fun x => (e x).word) T) (hN : BTime e N)
    (piece : List Bool → ℕ → Option Bool → List β)
    (quick : PTime (ext (ext e fun _ => Binary ℕ) fun _ => Option Bool) fun p => piece p.1.1 p.1.2.val p.2) :
    Printable e N T fun x => items ((List.range (N x)).flatMap fun j => piece x j x[j]?) :=
  .congr (he.stream (piece := fun x j s => items (piece x j s)) hN (by unfold items; polytime)) fun _ =>
    List.flatMap_assoc

/-! ## The quantifiers -/

/-- Whether the universal player chooses the entry `j` of the column `c`. -/
def isUniversal (c : Fin 4) (j : ℕ) : Bool := if c = 0 then j % 2 = 1 else c = 2

variable (I) [Finite I] [Coded I]

/-- The quantifiers for one column, if an entry has the bits `I`. -/
def column (N : ℕ) (c : Fin 4) : List (Bool × Binary ℕ) :=
  spellOut (fun j (b : I) => variableOf j (c, b)) (allOf I) ((List.range N).map fun j => (isUniversal c j, j))

def quantifiers (N : ℕ) : List (Bool × Binary ℕ) := [0, 1, 2, 3].flatMap (column I N)

theorem variables_quantifiers (N : ℕ) : (quantifiers I N).map Prod.snd =
    [0, 1, 2, 3].flatMap fun c : Fin 4 => (List.range N).flatMap fun j => (allOf I).map fun b => variableOf j (c, b) := by
  simp only [quantifiers, column, spellOut, List.map_flatMap, List.flatMap_map, List.map_map, comp_def]

theorem isClosed_quantifiers {N : ℕ} {matrix : CNF (Binary ℕ)}
    (h : ∀ C ∈ matrix, ∀ l ∈ C, ∃ j < N, ∃ b : Fin 4 × I, variableOf j b = l.1) :
    QuantifiedFormula.IsClosed (quantifiers I N, matrix) := by
  have nodup {α : Type} {l : List α} {f : α → List (Binary ℕ)} (hl : l.Nodup) (each : ∀ a, (f a).Nodup)
      (apart : ∀ a a', a ≠ a' → ∀ v ∈ f a, ∀ v' ∈ f a', v ≠ v') : (l.flatMap f).Nodup :=
    List.pairwise_flatMap.2 ⟨fun a _ => each a, hl.imp (apart _ _)⟩
  rw [QuantifiedFormula.IsClosed, variables_quantifiers]
  refine ⟨nodup (by decide) (fun c => nodup List.nodup_range (fun j => ?_) fun j j' ne => ?_) fun c c' ne => ?_, ?_⟩
  · exact List.pairwise_map.2 (nodup_allOf.imp fun ne => by simpa using ne)
  · simp [ne]
  · simp only [List.forall_mem_flatMap, List.forall_mem_map]
    simp [ne]
  · intro C hC l hl
    obtain ⟨j, hj, ⟨c, b⟩, eq⟩ := h C hC l hl
    exact List.mem_flatMap.2 ⟨c, (by decide : ∀ c : Fin 4, c ∈ [0, 1, 2, 3]) c,
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨b, mem_allOf b, eq⟩⟩⟩

theorem printable_quantifiers (he : InTime (fun x => x) (fun x => (e x).word) T) (hN : BTime e N) :
    Printable e N T fun x => items (quantifiers I (N x)) := by
  have one (c : Fin 4) : Printable e N T fun x => items (column I (N x) c) := by
    have (index : I → ℕ) := Printable.pieces he hN
      (fun _ j _ => (allOf I).map fun b => (isUniversal c j, Binary.mk (Nat.card (Fin 4 × I) * j + index b))) (by polytime)
    exact (this fun b => (Finite.equivFin _ (c, b)).val).congr fun x => by
      simp only [column, spellOut, variableOf, List.flatMap_map, List.map_map, comp_def]
  exact ((one 0).append ((one 1).append ((one 2).append (one 3)))).congr fun x => by simp [quantifiers, items]

variable {I}

/-- The bits of the column `c`. -/
def columnBits (a : Binary ℕ → Bool) (c : Fin 4) (j : ℕ) (b : I) : Bool := a (variableOf j (c, b))

theorem quantified_column {A : Type} {Φ : (Binary ℕ → Bool) → Prop} (Ψ : (ℕ → A) → Prop) {N : ℕ} {c : Fin 4}
    {letter : (I → Bool) → A} (onto : Surjective letter) {a : Binary ℕ → Bool}
    (h : ∀ a', (∀ c' ≠ c, columnBits (I := I) a' c' = columnBits a c') → (Φ a' ↔ Ψ fun j => letter (columnBits a' c j))) :
    Quantified Φ (column I N c) a ↔
      Quantified Ψ ((List.range N).map fun j => (isUniversal c j, j)) fun j => letter (columnBits a c j) :=
  quantified_spellOut (by simp) mem_allOf onto _ a fun a' same =>
    h a' fun c' ne => funext₂ fun j b => same _ (by simp [ne.symm])

/-- The quantifiers describe the game. -/
theorem quantified_quantifiers {A B C D : Type} {letter : (I → Bool) → A × B × C × D} (onto : Surjective letter) {N : ℕ}
    {P : (ℕ → A × B × C × D) → Prop} (hP : ∀ {t t'}, (∀ j < N, t j = t' j) → (P t ↔ P t')) (a : Binary ℕ → Bool) :
    Quantified (fun a => P fun j => ((letter (columnBits a 0 j)).1, (letter (columnBits a 1 j)).2.1,
        (letter (columnBits a 2 j)).2.2.1, (letter (columnBits a 3 j)).2.2.2)) (quantifiers I N) a ↔
      Quantified (fun a => ∃ b : ℕ → B, ∀ c : ℕ → C, ∃ d : ℕ → D, P fun j => (a j, b j, c j, d j)) (inTurns N)
        fun j => (letter (columnBits a 0 j)).1 := by
  obtain ⟨_, _, _, _⟩ : Nonempty A ∧ Nonempty B ∧ Nonempty C ∧ Nonempty D :=
    let ⟨a, b, c, d⟩ := letter fun _ => false
    ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩
  have onto₁ := Prod.snd_surjective.comp onto
  have onto₂ := Prod.snd_surjective.comp onto₁
  simp only [quantifiers, List.flatMap_cons, List.flatMap_nil, List.append_nil, quantified_append]
  refine quantified_column _ (Prod.fst_surjective.comp onto) fun a₀ _ => ?_
  refine (quantified_column _ (Prod.fst_surjective.comp onto₁) fun a₁ same₁ => ?_).trans (quantified_range (q := false)
    fun _ _ eq => forall_congr' fun _ => exists_congr fun _ => hP fun j hj => by rw [eq j hj])
  refine (quantified_column _ (Prod.fst_surjective.comp onto₂) fun a₂ same₂ => ?_).trans (quantified_range (q := true)
    fun _ _ eq => exists_congr fun _ => hP fun j hj => by rw [eq j hj])
  refine (quantified_column _ (Prod.snd_surjective.comp onto₂) fun a₃ same₃ => ?_).trans (quantified_range (q := false)
    fun _ _ eq => hP fun j hj => by rw [eq j hj])
  simp +decide only [same₃, same₂, same₁, comp_apply]

/-! ## The instance -/

/-- A game on a table with local rules is printed as an instance of QBF. -/
theorem IsLocal.exists_instance {A B C D : Type} [Finite (A × B × C × D)] [Nonempty (A × B × C × D)]
    {P : List Bool → (ℕ → A × B × C × D) → Prop} (hP : IsLocal e N P)
    (he : InTime (fun x => x) (fun x => (e x).word) T) (hN : BTime e N) :
    ∃ Φ : List Bool → QuantifiedFormula, Printable e N T (fun x => encode (Φ x)) ∧ (∀ x, (Φ x).IsClosed) ∧
      ∀ x, ∃ a₀, (encode (Φ x) ∈ QBF ↔
      Quantified (fun a => ∃ b : ℕ → B, ∀ c : ℕ → C, ∃ d : ℕ → D, P x fun j => (a j, b j, c j, d j)) (inTurns (N x)) a₀) := by
  classical
  obtain ⟨I, _, _, letter, onto⟩ : ∃ (I : Type) (_ : Finite I) (_ : Coded I) (letter : (I → Bool) → A × B × C × D),
      Surjective letter :=
    ⟨A × B × C × D, ‹_›, .ofFinite _, _, invFun_surjective (f := fun r r' : A × B × C × D => decide (r = r'))
      fun r r' h => by simpa using congrFun h r'⟩
  obtain ⟨piece, quick, closed, holds⟩ := hP.exists_clauses fun y : Fin 4 × I → Bool =>
    ((letter (y ⟨0, ·⟩)).1, (letter (y ⟨1, ·⟩)).2.1, (letter (y ⟨2, ·⟩)).2.2.1, (letter (y ⟨3, ·⟩)).2.2.2)
  let matrix (x : List Bool) : CNF (Binary ℕ) := (List.range (N x)).flatMap fun k => piece x k x[k]?
  have isClosed (x) : QuantifiedFormula.IsClosed (quantifiers I (N x), matrix x) :=
    isClosed_quantifiers I (List.forall_mem_flatMap.2 fun k _ => closed x k _)
  refine ⟨fun x => (quantifiers I (N x), matrix x), ?_, isClosed, fun x =>
    ⟨_, Iff.trans ?_ (quantified_quantifiers onto hP.congr fun _ => false)⟩⟩
  · exact ((Printable.const [true]).append (((printable_quantifiers I he hN).append (.const [false])).append
      ((Printable.pieces he hN piece quick).append (.const [false])))).congr fun x => by
        rw [← encode_eq_items, ← encode_eq_items]; rfl
  · refine encode_injective.mem_set_image.trans <| (and_iff_right (isClosed x)).trans ?_
    rw [holds_iff_quantified]
    refine iff_of_eq (congrArg (Quantified · _ _) (funext fun a => propext (Iff.trans ?_ (holds x a))))
    simp only [matrix, CNF.Holds, List.forall_mem_flatMap, List.mem_range]

end SizeDepth.Reduction
