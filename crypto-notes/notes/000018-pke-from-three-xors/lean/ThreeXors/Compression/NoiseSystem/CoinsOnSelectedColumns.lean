import ThreeXors.Compression.Encoding.GuessAndCheck
import ThreeXors.Compression.NoiseSystem.CoordinatesOfSeed
import ThreeXors.Compression.NoiseSystem.SystemWithCoins
import Foundations.Prob.Hiding

/-! # Coins as functions of the column

The proof of Theorem 13.8 begins by identifying a point with the pair of its row and its column. The coins of a noise
system and the indicator of its selected columns are the same on all rows, so they become functions of the column by
evaluating them on row 0. The coins are then still pseudorandom (`words_secure`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

section
variable {H : Finset X} {m n : ℕ} (a : {i // i ∈ H} ≃ Fin m) (b : {i // i ∉ H} ≃ Fin n)

/-- A point as the pair of its row and its column, given numberings of the coordinates inside and outside `H`. -/
def rowCol : (X → F2) ≃ V m × V n :=
  (Equiv.piEquivPiSubtypeProd (· ∈ H) fun _ => F2).trans
    ((a.arrowCongr (.refl F2)).prodCongr (b.arrowCongr (.refl F2)))

omit [Fintype X]

/-- Two points have the same row if and only if they agree on `H`. -/
theorem rowCol_fst (x x' : X → F2) : (rowCol a b x).1 = (rowCol a b x').1 ↔ ∀ i ∈ H, x i = x' i :=
  (a.arrowCongr (.refl F2)).apply_eq_iff_eq.trans (funext_iff.trans Subtype.forall)

/-- Two points have the same column if and only if they agree outside `H`. -/
theorem rowCol_snd (x x' : X → F2) : (rowCol a b x).2 = (rowCol a b x').2 ↔ ∀ i ∉ H, x i = x' i :=
  (b.arrowCongr (.refl F2)).apply_eq_iff_eq.trans (funext_iff.trans Subtype.forall)

end

/-- Every set of coordinates splits the points into rows and columns. -/
theorem exists_row_column_split (H : Finset X) : ∃ e : (X → F2) ≃ V #H × V #Hᶜ,
    (∀ x x', (e x).1 = (e x').1 ↔ ∀ i ∈ H, x i = x' i) ∧ ∀ x x', (e x).2 = (e x').2 ↔ ∀ i ∉ H, x i = x' i :=
  ⟨rowCol H.equivFin ((Equiv.subtypeEquivRight fun _ => mem_compl.symm).trans Hᶜ.equivFin), rowCol_fst _ _,
    rowCol_snd _ _⟩

omit [DecidableEq X] in
/-- Restricting a uniform function of the column to a single row gives a uniform string. -/
theorem law_row {W I : Type} [Finite I] {H : Finset X} (e : (X → F2) ≃ W × I)
    (col : ∀ x x', (e x).2 = (e x').2 ↔ ∀ i ∉ H, x i = x' i) (w : W) :
    (law fun (t : Bl H) i => (t : Table X) (e.symm (w, i))) = unif (I → F2) :=
  law_of_surjective (AddMonoidHom.mk' (fun (t : Bl H) i => (t : Table X) (e.symm (w, i))) fun _ _ => rfl) fun f =>
    ⟨⟨fun x => f (e x).2, fun x x' h => congrArg f ((col x x').2 h)⟩, funext fun i => by simp⟩

end Pke.Keys

set_option synthInstance.maxSize 1024

namespace Pke.BiasedNoise.CoinMaps

open Pke.Keys Pke.Obf

variable {X M Ω W I : Type} [Fintype X] [DecidableEq X] {word : Submodule F2 (Table X)} [AddCommGroup M] [Module F2 M]
  [Zero Ω] [Bits Ω] [Zero W] (Γ : CoinMaps word M Ω) {r c σ S S' : ℕ} {ε δ : ℝ} {e : (X → F2) ≃ W × I}
  (row : ∀ x x', (e x).1 = (e x').1 ↔ ∀ i ∈ Γ.rows, x i = x' i)
  (col : ∀ x x', (e x).2 = (e x').2 ↔ ∀ i ∉ Γ.rows, x i = x' i) (circ : ∀ j x, HasCirc (fun o => Γ.part j o x) σ)

/-- The coin maps as functions of the column, for a splitting `e` of the points into rows and columns. -/
abbrev words : Keys.W.CoinWords word W I Ω σ where
  e := e
  Pr := Γ.Pr
  part j o i := Γ.part j o (e.symm (0, i))
  zero j := funext fun i => congrFun (Γ.part_zero j) _
  circ j i := circ j _
  mem j s := by
    convert Γ.mem j fun y => s (e fun c => if h : c ∈ Γ.rows then y ⟨c, h⟩ else 0).1 using 2 with x
    rw [(row _ x).2 fun i hi => dite_eq_left hi]
    exact Γ.part_mem j _ _ _ ((col _ _).1 (by simp))
  row_mem f := Γ.row_le fun x x' h => congrArg f ((row x x').2 fun i hi => h i (by simpa))
  col_mem f := Γ.col_le fun x x' h => congrArg f ((col x x').2 h)

/-- Their coins are the original coins on row 0. -/
theorem words_coin (o : Ω) : (Γ.words row col circ).coin o = fun i => Γ.coin o (e.symm (0, i)) :=
  funext fun i => by
    simp only [Keys.W.CoinWords.coin, coin, Pi.add_apply, Finset.sum_apply]
    rfl

variable [Finite M] [Bits M] (a : Coordinates Γ.seeds r c)

variable (e) in
/-- The indicator of the columns that are selected by the seed with the coordinates `k`. -/
def columns (k : V r) (i : I) : F2 := Γ.sel (a.point k) (e.symm (0, i))

omit [Bits Ω] in
/-- A column is selected as often as its points are. -/
theorem pr_columns (often : ∀ x, δ ≤ (unifOn Γ.seeds).pr fun k => Γ.sel k x = 1) (i : I) :
    δ ≤ (unif (V r)).pr fun k => Γ.columns e a k i = 1 := by
  simpa only [columns, ← a.law_point, pr_law] using often (e.symm (0, i))

/-- (Coins) gives the condition (13.1) of a compression scheme, on the selected columns. -/
theorem words_secure [Finite Ω] [Finite I] (sec : Γ.Secure S ε) (hS : S' + c ≤ S) :
    (law fun p : V r × Ω => (p.1, Γ.columns e a p.1 * (Γ.words row col circ).coin p.2)) ≈[S', ε]
      law fun p : V r × (I → F2) => (p.1, Γ.columns e a p.1 * p.2) := by
  rw [Secure, law_prod, law_prod] at sec
  have := (a.indist (f := fun k => law fun o => Γ.sel k * Γ.coin o)
    (g := fun k => law fun t : Bl Γ.rows => Γ.sel k * (t : Table X)) sec
    hS).map_proj (f := fun p => (p.1, fun i => p.2 (e.symm (0, i)))) (by fun_prop)
  rw [law_prod, law_prod]
  simp only [words_coin, ← fun f : (I → F2) → V r × (I → F2) => law_comp (law_row e col 0) f]
  exact this

end Pke.BiasedNoise.CoinMaps
