import ThreeXors.Compression.Decoding.TablesFromNoiseSystem
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.Compression.RunningTime.ComputedNoiseSystem
import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies

/-! # Computable encodings from a computable noise system

The first half of Theorem 13.8(c). For a computable noise system, coordinates for the seeds and a basis of a space that
contains U are found by Gaussian elimination (`UBlockSystem.exists_chart`). The encodings of cell programs are then
computable, with a circuit of size 4(10p + 13)³(σ + 1) for each entry (`UBlockChart.uTables`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Pke.Keys.W Pke.Obf Unif

variable {α : Type} {e : α → Unif.Tree}

/-- A subspace with computed generators has coordinates from which its members are computed in polynomial time. -/
theorem exists_uCoordinates {M : α → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)] [∀ a, Finite (M a)]
    [∀ a, Bits (M a)] [∀ a, LinearBits (M a)] [∀ a, Coded (M a)] [∀ a, Coded (Idx (M a))]
    {U : ∀ a, Submodule F2 (M a)} (h : USpan e U) (hM : PSpace e M) {Z : α → ℕ} (hZ : ∀ a, len (M a) ≤ Z a) :
    ∃ (r : α → ℕ) (x : ∀ a, Coordinates (U a) (r a) (Z a * (Z a + 1))), PTime e r ∧
      PTime (ext e fun a => V (r a)) fun q => (x q.1).point q.2 := by
  obtain ⟨v, hv, basis⟩ := h.exists_basis hM
  let b (a) := (Module.Basis.span (basis a).1).map (.ofEq _ _ (basis a).2)
  choose x eq using fun a => exists_coordinates_of_equiv (hZ a) (b a).equivFun
  have dim := PTime.of_listed_fin hv.listed
  have add := hM.pAdd
  refine ⟨_, x, dim, PTime.congr (f := fun q => ∑ i, q.2 i • v q.1 i) (by ptime) fun q => ?_⟩
  simp [eq, b]

variable {X : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (X a)] {p d σ Z : α → ℕ}
  {C : ∀ a, BiasedNoise.BlockSystem (X a) (p a) (d a) (σ a) (Z a)} [∀ a, BlockCodes (C a)]

omit [∀ a, Fintype (X a)] in
/-- A point is computed from its row and its column. -/
theorem ptime_rowCol_symm [∀ a, Finite (X a)] {H : ∀ a, Finset (X a)} {m n : α → ℕ}
    {φ : ∀ a, {i // i ∈ H a} ≃ Fin (m a)} {ψ : ∀ a, {i // i ∉ H a} ≃ Fin (n a)} (hX : Listed e X) (hH : PTime e H)
    (hφ : PTime e fun a i => φ a i) (hψ : PTime e fun a i => ψ a i) :
    PTime (ext e fun a => V (m a) × V (n a)) fun q => (rowCol (φ q.1) (ψ q.1)).symm q.2 := by
  have := hφ.unlam
  have := hψ.unlam
  show PTime _ fun (q : Σ a, V (m a) × V (n a)) (i : X q.1) =>
    if h : i ∈ H q.1 then q.2.1 (φ q.1 ⟨i, h⟩) else q.2.2 (ψ q.1 ⟨i, h⟩)
  ptime
  exact PTree.self.snd

/-- The lengths and the spanning tables of `χ a` are computed in polynomial time, and so are the seeds and the points
from the strings that stand for them. -/
structure UBlockChart (e : α → Unif.Tree) {r r' c n₁ n₂ D : α → ℕ}
    (χ : ∀ a, BlockChart (C a) (r a) (r' a) (c a) (n₁ a) (n₂ a) (D a)) : Prop where
  dims : PTime e r ∧ PTime e r' ∧ PTime e n₁ ∧ PTime e n₂
  first : PTime (ext e fun a => V (r a)) fun q => (χ q.1).first.point q.2
  second : PTime (ext e fun a => V (r' a)) fun q => (χ q.1).second.point q.2
  point : PTime (ext e fun a => V (n₁ a) × V (n₂ a)) fun q => (χ q.1).point q.2
  span : PTime e fun a => (χ a).span

/-- The seeds, rows and columns of a computable noise system can be written as strings in a computable way, with at most
`d` spanning tables. -/
theorem UBlockSystem.exists_chart (h : UBlockSystem e C) : ∃ (r r' c n₁ n₂ D : α → ℕ)
    (χ : ∀ a, BlockChart (C a) (r a) (r' a) (c a) (n₁ a) (n₂ a) (D a)),
      UBlockChart e χ ∧ PBound e c ∧ ∀ a, D a ≤ d a := by
  -- Coordinates for the two seeds.
  obtain ⟨r, x, hr, hx⟩ := exists_uCoordinates h.seeds h.first (Z := fun a => len (C a).M + len (C a).M')
    fun _ => Nat.le_add_right ..
  obtain ⟨r', x', hr', hx'⟩ := exists_uCoordinates h.seeds' h.second (Z := fun a => len (C a).M + len (C a).M')
    fun _ => Nat.le_add_left ..
  -- The spanning tables are a basis of the given space that contains U.
  obtain ⟨U, hU, thin⟩ := h.thin
  obtain ⟨v, hv, basis⟩ := hU.exists_basis (.arrow (h.coords.tables h.points) (.const F2))
  -- Number the coordinates inside and outside H.
  have ⟨coords, rows⟩ := And.intro h.coords h.rows
  have inside : Listed e fun a => {i // i ∈ (C a).coins.rows} := .coeFinset rows
  have outside : Listed e fun a => {i // i ∉ (C a).coins.rows} := by ptime
  obtain ⟨φ, hφ, -⟩ := inside.exists_equivFin
  obtain ⟨ψ, hψ, -⟩ := outside.exists_equivFin
  have size := ((PTime.len h.first.idx).pbound.add (PTime.len h.second.idx).pbound)
  exact ⟨r, r', _, _, _, _, fun a => ⟨x a, x' a, φ a, ψ a, v a, (thin a).1.trans (basis a).2.ge⟩,
    ⟨⟨hr, hr', .fintypeCard inside, .fintypeCard outside⟩, hx, hx', ptime_rowCol_symm coords rows hφ hψ, hv⟩,
    size.mul (size.add (.const 1)), fun a => (thin a).2⟩

/-- A simpler bound on the cost of one entry of an encoding, for a straight-line program with at most 10p + 12 wires. -/
private theorem encoding_entry_size_le {r p : ℕ} (σ : ℕ) (h : r ≤ 10 * p + 12) :
    r * (2 * r ^ 2 + r + 4 + (σ + 2) + 2 * σ) + 2 * (σ + σ) + 3 ≤ 4 * (10 * p + 13) ^ 3 * (σ + 1) :=
  calc _ ≤ (10 * p + 12) * (2 * (10 * p + 12) ^ 2 + (10 * p + 12) + 4 + (σ + 2) + 2 * σ) + 2 * (σ + σ) + 3 := by gcongr
    _ ≤ _ := by ring_nf; omega

namespace UBlockChart
variable {r r' c n₁ n₂ D : α → ℕ} {χ : ∀ a, BlockChart (C a) (r a) (r' a) (c a) (n₁ a) (n₂ a) (D a)}
  (hχ : UBlockChart e χ) (h : UBlockSystem e C)
include hχ

/-- The point of row 0 in a given column is computable. -/
private theorem ptime_point_on_row_zero : PTime (ext e fun a => V (n₂ a)) fun q => (χ q.1).point (0, q.2) :=
  hχ.point.substAlong (f := fun a => (χ a).point) _ ptree_ext
    ((PSpace.cube hχ.dims.2.2.1).pAdd.zero.weaken.pair .var)

include h

/-- The coins of a row are computed by evaluating the circuits of the coin maps at each column. -/
private theorem coin (hI : Listed e fun a => V (n₂ a)) :
    PTime (ext e fun a => V (r' a) × (C a).Ω) fun q => (χ q.1).tables.coin q.2.1 q.2.2 := by
  let Q := Σ q : Σ a, V (r' a) × (C a).Ω, V (n₂ q.1)
  let code : Q → Unif.Tree := ext (ext e fun a => V (r' a) × (C a).Ω) fun q => V (n₂ q.1)
  have base : PTree code fun q => e q.1.1 := ptree_ext.pull _ ptree_ext
  have part : PTime (ext code fun q => Option ((C q.1.1).coins.Pr × Fin 2))
      fun j => (C j.1.1.1).coins.part j.2 j.1.1.2.2 ((χ j.1.1.1).point (0, j.1.2)) :=
    (h.part.ptime (h.short.pull _ ptree_ext) (.const F2)).pull
      (fun j : Σ q : Q, Option ((C q.1.1).coins.Pr × Fin 2) => ⟨⟨j.1.1.1, j.2, _⟩, j.1.1.2.2⟩)
      (((base.pull _ ptree_ext).node (PTime.var.pair (hχ.ptime_point_on_row_zero.substAlong
        (f := fun a i => (χ a).point (0, i)) _ base .var).weaken)).node (PTree.self.fst.fst.snd.snd))
  have factor (b : Fin 2) := part.substAlong (e' := ext code fun q => (C q.1.1).coins.Pr)
    (f := fun q j => (C q.1.1).coins.part j q.1.2.2 ((χ q.1.1).point (0, q.2))) _ ptree_ext
    (PTime.var.pair (.const b)).some
  refine .lam (hI.pull _ ptree_ext) ((PTime.add (.const F2)
    (part.subst (f := fun q j => (C q.1.1).coins.part j q.1.2.2 ((χ q.1.1).point (0, q.2))) .none)
    (.sum (f := fun q π => (C q.1.1).coins.part (some (π, 0)) q.1.2.2 ((χ q.1.1).point (0, q.2)) *
      (C q.1.1).coins.part (some (π, 1)) q.1.2.2 ((χ q.1.1).point (0, q.2)))
      (.const F2) (.univ (h.products.pull _ base)) (.mul (.const F2) (factor 0) (factor 1)))).congr fun q => ?_)
  simp only [BlockChart.tables, SeededWords.coin, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]

/-- The circuit for each entry of an encoding is written in polynomial time. -/
private theorem table : UCirc (ext e fun a => V (n₁ a) × V (n₂ a))
    (fun y (q : (Unit × Cellwise (V (n₁ y.1)) (V (n₂ y.1)) (C y.1).Ω) ×
      (C y.1).samplers.Raw (Wire (C y.1).coins.Pr)) => (χ y.1).tables.table q.1 q.2 y.2)
    fun y => 4 * (10 * p y.1 + 13) ^ 3 * (σ y.1 + 1) := by
  let Y := Σ a, V (n₁ a) × V (n₂ a)
  let code : Y → Unif.Tree := ext e fun a => V (n₁ a) × V (n₂ a)
  have move : PTree code fun y => ext e (fun a => X a → F2) ⟨y.1, (χ y.1).point y.2⟩ := ptree_ext.node hχ.point
  have part := h.part.pull (e' := ext code fun y => Option ((C y.1).coins.Pr × Fin 2))
    (fun q => ⟨q.1.1, q.2, (χ q.1.1).point (0, q.1.2.2)⟩) ((ptree_ext.pull _ ptree_ext).node (PTime.var.pair
      (hχ.ptime_point_on_row_zero.substAlong (f := fun a i => (χ a).point (0, i)) _ ptree_ext PTime.var.snd).weaken))
  exact (uCirc_cellProgram_encoding (e := code) (Γ := fun y => (χ y.1).words) (sam := fun y => (C y.1).samplers)
    (x := fun y => (χ y.1).point y.2) (h.products.pull _ ptree_ext) (PTime.var.congr fun _ => Equiv.apply_symm_apply ..)
    ((part.comp_proj UProj.id.snd).congr fun _ _ => by simp only [Equiv.apply_symm_apply])
    (h.sm.pull _ move) (h.sg.pull _ move) fun j => (h.val j).pull _ move).mono
    fun y => encoding_entry_size_le _ (χ y.1).card_wire_le

/-- The encodings of a computable noise system are computable. -/
theorem uTables : UTables e (fun a => (χ a).tables) fun a => 4 * (10 * p a + 13) ^ 3 * (σ a + 1) := by
  obtain ⟨hr, hr', rows, cols⟩ := hχ.dims
  -- The rows and the columns can be listed.
  have points : PBound e fun a => 2 ^ (n₁ a + n₂ a) := h.points.two_pow_of_le fun a => (χ a).add_eq_card.le
  have hW : Listed e fun a => V (n₁ a) := .words rows (points.two_pow_of_le fun _ => Nat.le_add_right ..)
  have hI : Listed e fun a => V (n₂ a) := .words cols (points.two_pow_of_le fun _ => Nat.le_add_left ..)
  -- The random bits for the guesses consist of one string for each wire.
  have guesses := PSpace.arrow (((Listed.const (Fin 5)).prod (h.products.prod (.const (Fin 2))).option).sum
    (.const (Fin 7))) (.cube h.guesses)
  -- The selected columns, the public set and the spanning tables are computed point by point.
  have move : PTree (ext (ext e fun a => V (r a)) fun q => V (n₁ q.1) × V (n₂ q.1)) fun y => e y.1.1 :=
    ptree_ext.pull _ ptree_ext
  have point := hχ.point.substAlong (f := fun a => (χ a).point) _ move .var
  exact ⟨rows, cols, .of_listed_fin hχ.span.listed, points, ⟨h.short, .cube hr, .cube hr', .const _,
      (guesses.prod guesses).prod
        (((PSpace.cube h.marks).prod (h.coins 0)).prod ((PSpace.cube h.marks).prod (h.coins 1)))⟩, hχ.coin h hI,
    .lam (hI.pull _ ptree_ext) (.app _ _ (h.sel.substAlong (f := fun a => (C a).coins.sel) _ ptree_ext hχ.second).weaken
      (hχ.ptime_point_on_row_zero.substAlong (f := fun a i => (χ a).point (0, i)) _ (ptree_ext.pull _ ptree_ext) .var)),
    .lam ((hW.prod hI).pull _ ptree_ext)
      (.app _ _ (h.ind.substAlong (f := fun a => (C a).ind) _ ptree_ext hχ.first).weaken point),
    .lam ((hW.prod hI).pull _ ptree_ext)
      (.lam (hχ.span.listed.pull _ move) (.app _ _ (hχ.span.pull _ move).unlam point.weaken)),
    .const (), hχ.table h⟩

end UBlockChart

end Pke.IndependentFactors
