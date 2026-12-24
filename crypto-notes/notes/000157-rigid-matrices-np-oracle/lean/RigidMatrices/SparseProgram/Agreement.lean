import RigidMatrices.Decomposition.Sparse
import RigidMatrices.SparseProgram.UnionBound

/-!
# Making rows and columns agree

Rows and columns are labelled by strings of `d` digits. Following Alon, Moitra and Sudakov, we subtract a product of
very thin factors from a sparse matrix, after which the row and the column of each nonzero entry agree in many digits.

Each entry picks a set `I` of places from a set system, and goes to the cell whose name has the digits of its row in `I`
and the digits of its column elsewhere. A cell accounts for its entries by one matrix of rank one. This creates errors
where the row of one of its entries meets the column of another, and there the labels agree throughout `I \ I'`.

The paper permutes the rows at random and then applies Hall's theorem. It is enough to give each row a random label and
a random offset into the set system, and to split each cell into logarithmically many.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset Matrix

/-- Labels of `d` digits for the columns. Adding a fixed string to all labels amounts to permuting the columns. -/
structure Columns (n : Type) (d : ℕ) (Q : Type) [Add Q] where
  label : n → Fin d → Q
  shift : (Fin d → Q) → Equiv.Perm n
  label_shift : ∀ g v, label (shift g v) = label v + g

variable {n Q R S κ : Type} [AddCommGroup Q] [DecidableEq Q] [CommRing R] {d j τ : ℕ}

/-- The row and the column of every nonzero entry agree in at least `j` digits. -/
def HasAgreement (row column : n → Fin d → Q) (j : ℕ) (G : Matrix n n R) : Prop :=
  ∀ u v, G u v ≠ 0 → j ≤ #{i | row u i = column v i}

/-- A small set can be numbered. -/
theorem exists_injOn {α : Type} (β : Type) [Fintype β] [Nonempty β] (s : Finset α) (le : #s ≤ Fintype.card β) :
    ∃ f : α → β, Set.InjOn f s :=
  have ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_coe s).trans_le le)
  Set.exists_injOn_iff_injective.2 ⟨f, f.injective⟩

variable [Fintype n]

/-! ## One matrix of rank one for each cell -/

section
variable {C : Type} (G : Matrix n n R) (cell : n → n → C)

open Classical in
/-- The column of a cell has each of its entries in that entry's row. -/
def cellColumns : Matrix n C R := of fun u c => ∑ v, if cell u v = c then G u v else 0

open Classical in
/-- The row of a cell marks the columns of its entries. -/
def cellRows : Matrix C n R := of fun c v => if ∃ u, G u v ≠ 0 ∧ cell u v = c then 1 else 0

variable {G cell}

theorem exists_of_cellRows {c v} (h : cellRows G cell c v ≠ 0) : ∃ u, G u v ≠ 0 ∧ cell u v = c :=
  of_not_not fun out => h (ite_eq_right out)

theorem rowSparse_cellColumns (sparse : RowSparse τ G) : RowSparse τ (cellColumns G cell) := fun u => by
  classical
  obtain ⟨support, card, zero⟩ := sparse u
  refine ⟨support.image (cell u), card_image_le.trans card, fun c out => sum_eq_zero fun v _ => ?_⟩
  exact ite_eq_right_iff.2 fun same => zero v fun mem => out (mem_image.2 ⟨v, mem, same⟩)

/-- A cell has few columns, if they are told apart by the sets that their entries pick. -/
theorem rowSparse_cellRows [Fintype S] (pick : n → n → S) (determined : ∀ u v u' v',
    G u v ≠ 0 → G u' v' ≠ 0 → pick u v = pick u' v' → cell u v = cell u' v' → v = v') :
    RowSparse (Fintype.card S) (cellRows G cell) := by
  classical
  refine RowSparse.iff_card.2 fun c => ?_
  have owned (v : n) : ∃ u, cellRows G cell c v ≠ 0 → G u v ≠ 0 ∧ cell u v = c :=
    if h : cellRows G cell c v = 0 then ⟨v, absurd h⟩ else (exists_of_cellRows h).imp fun _ h _ => h
  choose owner spec using owned
  refine card_le_card_of_injOn (fun v => pick (owner v) v) (fun _ _ => by simp) fun v hv v' hv' same => ?_
  obtain ⟨entry, inCell⟩ := spec v (mem_filter.1 hv).2
  obtain ⟨entry', inCell'⟩ := spec v' (mem_filter.1 hv').2
  exact determined _ _ _ _ entry entry' same (inCell.trans inCell'.symm)

/-- The product is wrong only where another entry of the row shares a cell with an entry of the column. -/
theorem exists_collision [Fintype C] {u v : n} (wrong : (cellColumns G cell * cellRows G cell) u v ≠ G u v) :
    ∃ u' v', v' ≠ v ∧ G u v' ≠ 0 ∧ G u' v ≠ 0 ∧ cell u v' = cell u' v := by
  classical
  have product : (cellColumns G cell * cellRows G cell) u v = ∑ v', G u v' * cellRows G cell (cell u v') v := by
    simp only [Matrix.mul_apply, cellColumns, of_apply, sum_mul]
    rw [sum_comm]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_contra apart
  refine wrong (product.trans ((sum_eq_single v (fun v' _ ne => of_not_not fun both => ?_) (by simp)).trans ?_))
  · obtain ⟨u', entry, same⟩ := exists_of_cellRows (right_ne_zero_of_mul both)
    exact apart ⟨u', v', ne, left_ne_zero_of_mul both, entry, same.symm⟩
  · by_cases entry : G u v = 0
    · rw [entry, zero_mul]
    · rw [show cellRows G cell (cell u v) v = 1 from ite_eq_left ⟨u, entry, rfl⟩, mul_one]

end

/-! ## Choosing the cells -/

variable [Fintype Q]

omit [DecidableEq Q] in
theorem Columns.nonempty (dvd : Fintype.card Q ^ d ∣ Fintype.card n) : Nonempty (Columns n d Q) := by
  obtain ⟨rest, card⟩ := dvd
  let e : n ≃ (Fin d → Q) × Fin rest := Fintype.equivOfCardEq (by simpa using card)
  exact ⟨fun v => (e v).1, fun g => (e.trans ((Equiv.addRight g).prodCongr (Equiv.refl _))).trans e.symm, by simp⟩

/-- Of all pairs of a row label and a column, a given cell receives at most as many as there are columns. -/
theorem Columns.card_mix_le (L : Columns n d Q) (I : Finset (Fin d)) (c : Fin d → Q) :
    #{p : (Fin d → Q) × n | I.piecewise p.1 (L.label p.2) = c} ≤ Fintype.card n := by
  refine card_le_card_of_injOn (fun p => L.shift (I.piecewise 0 p.1) p.2) (fun _ _ => by simp) ?_
  rintro ⟨g, v⟩ h ⟨g', v'⟩ h' same
  have mix := (mem_filter.1 h).2.trans (mem_filter.1 h').2.symm
  obtain rfl : g = g' := funext fun i => by
    have here := congrFun mix i
    have shifted := congrArg (L.label · i) same
    by_cases mem : i ∈ I
    · simpa [mem] using here
    · have : L.label v i = L.label v' i := by simpa [mem] using here
      simpa [L.label_shift, mem, this] using shifted
  exact Prod.ext rfl ((L.shift _).injective same)

variable [Fintype S] [AddCommGroup S] [Fintype κ] (L : Columns n d Q) (I : S → Finset (Fin d)) (G : κ → Matrix n n R)
  {load : ℕ} [NeZero load]

/-- With suitable labels, an entry is determined by its set, its cell and a number below `load`. -/
theorem exists_balanced_cells (sparse : ∀ k, Sparse τ (G k)) (sets : τ ≤ Fintype.card S)
    (room : 2 * (Fintype.card n * τ) ≤ Fintype.card (Fin d → Q) * Fintype.card S)
    (few : Fintype.card (κ × S × (Fin d → Q)) * 4 < 2 ^ load) :
    ∃ row : n → Fin d → Q, ∀ k, ∃ (pick : n → n → S) (slot : n → n → Fin load), ∀ u v u' v',
      G k u v ≠ 0 → G k u' v' ≠ 0 → pick u v = pick u' v' → slot u v = slot u' v' →
      (I (pick u v)).piecewise (row u) (L.label v) = (I (pick u' v')).piecewise (row u') (L.label v') → v = v' := by
  classical
  -- The entries of one row pick different sets.
  choose place distinct using fun k u =>
    exists_injOn S {v | G k u v ≠ 0} ((RowSparse.iff_card.1 (sparse k).rows u).trans sets)
  -- A choice for the row `u` is bad for a set and a cell if it sends an entry there.
  let bad (t : κ × S × (Fin d → Q)) (u : n) : Finset ((Fin d → Q) × S) :=
    {ω | ∃ v, G t.1 u v ≠ 0 ∧ place t.1 u v + ω.2 = t.2.1 ∧ (I t.2.1).piecewise ω.1 (L.label v) = t.2.2}
  have rare (t) : ∑ u, #(bad t u) ≤ Fintype.card n * τ := by
    let pairs : Finset ((Fin d → Q) × n) := {p | (I t.2.1).piecewise p.1 (L.label p.2) = t.2.2}
    calc _ ≤ ∑ u, #{p ∈ pairs | G t.1 u p.2 ≠ 0} := sum_le_sum fun u _ => by
          refine le_trans (card_le_card fun ω hω => ?_) (card_image_le (f := fun p => (p.1, t.2.1 - place t.1 u p.2)))
          obtain ⟨v, entry, pick, cell⟩ := (mem_filter.1 hω).2
          exact mem_image.2 ⟨(ω.1, v), by simp [pairs, entry, cell], by simp [← pick]⟩
      _ = ∑ p ∈ pairs, #{u | G t.1 u p.2 ≠ 0} := by simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _p ∈ pairs, τ := sum_le_sum fun p _ => RowSparse.iff_card.1 (sparse t.1).columns p.2
      _ ≤ _ := by rw [sum_const]; exact Nat.mul_le_mul_right τ (L.card_mix_le ..)
  obtain ⟨ω, light⟩ := exists_few_bad univ bad 2 1 load (by omega)
    (fun t _ => by have := rare t; rw [Fintype.card_prod]; omega) few
  -- The few entries that are sent to the same set and cell get different slots.
  choose slot separate using fun t =>
    exists_injOn (Fin load) {u | ω u ∈ bad t u} ((light t (mem_univ t)).le.trans_eq (Fintype.card_fin _).symm)
  let key (k u v) : κ × S × (Fin d → Q) :=
    (k, place k u v + (ω u).2, (I (place k u v + (ω u).2)).piecewise (ω u).1 (L.label v))
  have mem (k u v) (entry : G k u v ≠ 0) : u ∈ ({u' | ω u' ∈ bad (key k u v) u'} : Finset n) :=
    mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, v, entry, rfl, rfl⟩⟩
  refine ⟨fun u => (ω u).1, fun k => ⟨fun u v => (key k u v).2.1, fun u v => slot (key k u v) u, ?_⟩⟩
  intro u v u' v' entry entry' samePick sameSlot sameCell
  have sameKey : key k u v = key k u' v' := Prod.ext rfl (Prod.ext samePick sameCell)
  obtain rfl : u = u' := separate _ (mem k u v entry) (by rw [sameKey]; exact mem k u' v' entry')
    (sameSlot.trans (by rw [sameKey]))
  exact distinct k u (by simpa) (by simpa) (add_right_cancel samePick)

/-- **Agreement.** Sparse matrices differ from matrices of large agreement by products of sparse factors, which have one
column or row for each cell. -/
theorem exists_agreement (far : ∀ a b, a ≠ b → j ≤ #(I a \ I b)) (sparse : ∀ k, Sparse τ (G k))
    (sets : τ ≤ Fintype.card S) (room : 2 * (Fintype.card n * τ) ≤ Fintype.card (Fin d → Q) * Fintype.card S)
    (few : Fintype.card (κ × S × (Fin d → Q)) * 4 < 2 ^ load) :
    ∃ row : n → Fin d → Q, ∀ k,
      ∃ (A : Matrix n ((Fin d → Q) × Fin load) R) (B : Matrix ((Fin d → Q) × Fin load) n R),
        RowSparse τ A ∧ RowSparse (Fintype.card S) B ∧ HasAgreement row L.label j (G k - A * B) := by
  obtain ⟨row, balanced⟩ := exists_balanced_cells L I G sparse sets room few
  refine ⟨row, fun k => ?_⟩
  obtain ⟨pick, slot, determined⟩ := balanced k
  let cell (u v : n) := ((I (pick u v)).piecewise (row u) (L.label v), slot u v)
  have determined (u v u' v' entry entry' samePick) (same : cell u v = cell u' v') : v = v' :=
    determined u v u' v' entry entry' samePick (Prod.mk.inj same).2 (Prod.mk.inj same).1
  refine ⟨cellColumns (G k) cell, cellRows (G k) cell, rowSparse_cellColumns (sparse k).rows,
    rowSparse_cellRows pick determined, fun u v wrong => ?_⟩
  -- The two entries of a collision picked different sets, and the labels agree on their difference.
  obtain ⟨u', v', ne, entry, entry', same⟩ := exists_collision (sub_ne_zero.1 wrong).symm
  refine (far (pick u v') (pick u' v) fun h => ne (determined _ _ _ _ entry entry' h same)).trans
    (card_le_card fun i hi => ?_)
  simpa [(mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2] using congrFun (Prod.mk.inj same).1 i

end RigidMatrices.SparseProgram
