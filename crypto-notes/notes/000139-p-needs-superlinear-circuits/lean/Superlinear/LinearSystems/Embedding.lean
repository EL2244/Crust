import Superlinear.LinearSystems.HardMatrix
import Superlinear.LinearSystems.SparseSolutions
import Superlinear.LinearSystems.Switches
import Superlinear.LinearSystems.Characters

/-! # The hard matrix contains the small one (Lemma 21.2 and Section 21.4)

We number the positions so that a step along a digit has a fixed stride, and put the switching network on the grid. A
circuit then writes down a diagonal `u` for which solving a system with the matrix `Aₙ + diag u` means solving one with
the matrix `M = ∑ p, Y p ⊗ Z (π p)`.

Throughout, the lists have names in `T`, an address has `r` digits of `d` bits, and the words of `Y` and `Z` have `m`
bits. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

variable {T : Type} {r d m n rows : ℕ}

/-! ## Numbering the positions -/

/-- In the numbering `row`, digit `s` has the weight `(2 ^ d) ^ s`. -/
def IsPositional (row : Position T r d ≃ Fin rows) : Prop :=
  ∀ (s : Fin r) (p : Position T r d), ∃ start, ∀ i, (row (line s p i) : ℕ) = start + i * (2 ^ d) ^ (s : ℕ)

/-- Put the lists one after the other, each in the order of its addresses. -/
theorem exists_positional (T : Type) [Fintype T] (r d : ℕ) :
    ∃ (rows : ℕ) (row : Position T r d ≃ Fin rows), IsPositional row := by
  obtain ⟨e, he⟩ : ∃ e : (Fin r → Word d) ≃ Fin ((2 ^ d) ^ r), ∀ a, (e a : ℕ) = ∑ s, num (a s) * (2 ^ d) ^ (s : ℕ) :=
    ⟨(Equiv.piCongrRight fun _ => (binEquiv d).symm).trans finFunctionFinEquiv, fun _ => rfl⟩
  refine ⟨_, ((Fintype.equivFin T).prodCongr e).trans finProdFinEquiv, fun s p =>
    ⟨∑ s' ∈ univ.erase s, num (p.2 s') * (2 ^ d) ^ (s' : ℕ) + (2 ^ d) ^ r * Fintype.equivFin T p.1, fun i => ?_⟩⟩
  have digit : num ((line s p i).2 s) = i := congrArg Fin.val (placeOnLine_line s p i)
  have others : ∑ s' ∈ univ.erase s, num ((line s p i).2 s') * (2 ^ d) ^ (s' : ℕ) =
      ∑ s' ∈ univ.erase s, num (p.2 s') * (2 ^ d) ^ (s' : ℕ) :=
    sum_congr rfl fun s' h => by simp [line, (mem_erase.1 h).1]
  show (e (line s p i).2 : ℕ) + (2 ^ d) ^ r * Fintype.equivFin T p.1 = _
  rw [he, ← add_sum_erase _ _ (mem_univ s), others, digit]
  omega

/-- A layer of Pratt's network moves an entry by its distance `h`, or not at all. -/
theorem partner_moves {X : Type} (key : X → ℕ) (h : ℕ) (x : Fin n → X) (i : Fin n) :
    (Pratt.partner key h x i : ℕ) = i ∨ Nat.dist i (Pratt.partner key h x i) = h := by
  have right := Pratt.right_spec h i
  have left := Pratt.left_spec h i
  unfold Pratt.partner Nat.dist
  split_ifs <;> omega

/-- In a positional numbering, layer `l` moves a bit by `stride d l` rows, or not at all. -/
theorem IsPositional.layer_moves {row : Position T r d ≃ Fin rows} (h : IsPositional row) (S : Settings T r d) (l : ℕ)
    (p : Position T r d) : (row (layer S l p) : ℕ) = row p ∨ Nat.dist (row p) (row (layer S l p)) = stride d l := by
  unfold layer
  split_ifs with inside
  swap
  · exact .inl rfl
  have weight : stride d l = Pratt.distance d (l % (d * d)) * (2 ^ d) ^ (layerDigit ⟨l, inside⟩ : ℕ) := by
    rw [stride, Pratt.distance, layerDigit, pow_add, pow_mul]
    ac_rfl
  generalize layerDigit ⟨l, inside⟩ = s at weight
  obtain ⟨start, number⟩ := h s p
  have source := number (placeOnLine s p)
  rw [line_placeOnLine] at source
  rw [exchangeAlong, number, source, weight, Nat.dist_add_add_left, Nat.dist_mul_right]
  generalize (2 ^ d) ^ (s : ℕ) = c
  exact (partner_moves _ _ _ _).imp (congrArg (start + · * c)) (congrArg (· * c))

/-! ## The grid of a predictor's input -/

/-- The matrix `M = ∑ p, Y p ⊗ Z (π p)`, where the switches `σ` give `π`. -/
def smallMatrix [Fintype T] (σ : Switches T r d) (YZ : TwoArrays (Position T r d) m) : Square m :=
  outerSum YZ.1 fun p => YZ.2 (σ.perm p)

/-- The description of the small matrix: the sort keys for each digit, and the arrays `Y` and `Z`. This is the paper's
string `θ` for one block, without the offset and with other lengths of keys and words. -/
abbrev Description (T : Type) (r d m : ℕ) : Type := (Fin r → Position T r d → Word d) × TwoArrays (Position T r d) m

/-- The grid for these parameters is one of those in the graph of `Aₙ`, and there is room for it. -/
structure Fits (n : ℕ) (T : Type) [Fintype T] (r d m : ℕ) : Prop where
  /-- There is one column for each layer of the switching network. -/
  columns : m = r * (d * d)
  digit_mem : d ∈ lengths n
  columns_mem : m ∈ lengths n
  /-- The graph has six vertices for each cell. -/
  room : 6 * (m * Fintype.card (Position T r d)) ≤ vertices n

section
variable (row : Position T r d ≃ Fin rows) (hrows : 0 < rows)

/-- The position in row `i`. -/
def positionAt (i : ℕ) : Position T r d := row.symm ⟨i % rows, Nat.mod_lt i hrows⟩

@[simp] theorem positionAt_row (p : Position T r d) : positionAt row hrows (row p) = p :=
  (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.mod_eq_of_lt (row p).2))

/-- The grid with the words `YZ` and the setting `S`. -/
def gridOf (S : Settings T r d) (YZ : TwoArrays (Position T r d) m) : Grid rows m where
  Y i := pad (YZ.1 (positionAt row hrows i))
  Z i := pad (YZ.2 (positionAt row hrows i))
  step l i := row (layer S l (positionAt row hrows i))
  step_lt _ _ := Fin.is_lt _

/-- The system of this grid lies on the graph of `Aₙ`. -/
theorem entry_gridOf_eq_zero (positional : IsPositional row) (hd : d ∈ lengths n) (hm : m ∈ lengths n)
    (S : Settings T r d) (YZ : TwoArrays (Position T r d) m) (k k' : ℕ) (apart : ¬graph n k k') :
    (gridOf row hrows S YZ).entry k k' = 0 := by
  refine Grid.entry_eq_zero _ (stride := stride d) (fun l i hi => ?_) fun adjacent => apart ⟨d, hd, m, hm, adjacent⟩
  have moves := positional.layer_moves S l (positionAt row hrows i)
  rwa [show (row (positionAt row hrows i) : ℕ) = i by simp [positionAt, Nat.mod_eq_of_lt hi]] at moves

/-- The diagonal `u` that turns `Aₙ` into the sparse form of the grid's system. -/
def diagonalOf (n : ℕ) (S : Settings T r d) (YZ : TwoArrays (Position T r d) m) : Word n := fun k =>
  sparseDiagonal (graph n) (vertices n) (degree n) (gridOf row hrows S YZ).entry k

variable [Fintype T]

/-- With the switches set for `σ`, the grid multiplies by the small matrix. -/
theorem block_gridOf (hm : m = r * (d * d)) (σ : Switches T r d) (YZ : TwoArrays (Position T r d) m) (l l' : Fin m) :
    smallMatrix σ YZ l l' = (gridOf row hrows (settings (origins σ)) YZ).block l l' := by
  have routes (S : Settings T r d) (first count : ℕ) (p : Position T r d) :
      route (gridOf row hrows S YZ).step first count (row p) = row (route (layer S) first count p) := by
    induction count generalizing first p with
    | zero => rfl
    | succ count ih =>
      exact (congrArg (route _ (first + 1) count) (by simp [gridOf])).trans (ih (first + 1) (layer S first p))
  rw [Grid.block, ← Fin.sum_univ_eq_sum_range, ← row.sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [routes, show route (layer (settings (origins σ))) 0 m p = σ.perm p from hm ▸ route_layer σ p]
  simp [gridOf]

/-- Each bit of the diagonal is a constant, a bit of `Y` or `Z`, or the state of one switch. -/
theorem hasCirc_diagonalOf (n : ℕ) :
    HasCirc (fun x : Settings T r d × TwoArrays (Position T r d) m => diagonalOf row hrows n x.1 x.2)
      (n * (12 * d + 6)) := by
  let G (x : Settings T r d × TwoArrays (Position T r d) m) := gridOf row hrows x.1 x.2
  have bit (l : ℕ) : IsProj fun y : Word m => pad y l := by
    unfold pad
    split_ifs
    exacts [.apply _, .const _]
  have Y (i l : ℕ) : IsProj fun x => (G x).Y i l :=
    (bit l).comp ((IsProj.apply (positionAt row hrows i)).comp IsProj.id.snd.fst)
  have Z (i l : ℕ) : IsProj fun x => (G x).Z i l :=
    (bit l).comp ((IsProj.apply (positionAt row hrows i)).comp IsProj.id.snd.snd)
  have switch (l i : ℕ) (f : ℕ → F2) : HasCirc (fun x => f ((G x).step l i)) (12 * d + 6) :=
    (hasCirc_layer l (positionAt row hrows i) fun p => f (row p)).comp_proj IsProj.id.fst
  exact (HasCirc.pi_const fun k : Fin n => hasCirc_sparseDiagonal (Grid.hasCirc_entry (by omega) Y Z switch) k).mono
    (by rw [Fintype.card_fin])

end

/-- The gates that write the diagonal. They sort the keys, for a grid with `cells` cells, and then spend two comparisons
on each of the `n` bits. -/
def diagonalCost (n d cells : ℕ) : ℕ := n * (12 * d + 6) + 18 * d ^ 3 * cells

/-- **Solving `Aₙ + diag u` includes solving `M`.** A circuit turns the description of `M` into a diagonal, and `M x`
determines a right-hand side. If `M` is invertible, the only right answer is then the first coordinate of `x`. -/
theorem Fits.exists_system [Fintype T] [Nonempty T] (fits : Fits n T r d m) (hm : 0 < m) :
    ∃ (diag : Description T r d m → Word n) (rhs : Word m → Word n),
      HasCirc diag (diagonalCost n d (Fintype.card (Position T r d) * m)) ∧
      ∀ σ YZ x, IsUnit (smallMatrix σ YZ) → ∀ answer,
        FirstCoordinate (hardMatrix n) (diag (origins σ, YZ), rhs (smallMatrix σ YZ *ᵥ x)) answer →
          answer = x ⟨0, hm⟩ := by
  obtain ⟨rows, row, positional⟩ := exists_positional T r d
  have card : Fintype.card (Position T r d) = rows := (Fintype.card_congr row).trans (Fintype.card_fin _)
  have hrows : 0 < rows := card ▸ Fintype.card_pos
  have room : 6 * (m * rows) ≤ vertices n := card ▸ fits.room
  have hn : 0 < n := (Nat.mul_pos (by omega) (Nat.mul_pos hm hrows)).trans_le (room.trans (Nat.div_le_self _ _))
  have ports : 3 * (degree n * vertices n) ≤ n := (mul_assoc _ _ _).ge.trans (Nat.mul_div_le _ _)
  refine ⟨fun θ => diagonalOf row hrows n (settings θ.1) θ.2,
    fun y k => sparseRhs (vertices n) (degree n) (gridRhs m (pad y)) k, ?_, fun σ YZ x unit answer right => ?_⟩
  · have sorting : HasCirc (fun θ : Description T r d m => (settings θ.1, θ.2)) _ :=
      (hasCirc_settings.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))
    exact ((hasCirc_diagonalOf row hrows n).comp sorting).mono (by rw [diagonalCost, ← fits.columns, add_zero])
  · -- The answer passes from the small system to that of the grid, and from there to the sparse one.
    have small := hasAnswer_of_isUnit (block_gridOf row hrows fits.columns σ YZ) unit hm x
    have grid := (Grid.contains _ hrows hm room).hasAnswer small
    have onGraph := entry_gridOf_eq_zero row hrows positional fits.digit_mem fits.columns_mem (settings (origins σ)) YZ
    have sparse := ((hasDegree_graph n _).contains ports onGraph).hasAnswer grid
    exact sparse.eq_of_firstCoordinate hn right

end Superlinear.LinearSystems
