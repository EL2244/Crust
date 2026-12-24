import ShiftConjugacy.PolynomialGraphs.Moves.UnitEdges
/-!
Recodings are conjugacies, which is the second half of Lemma 5.2. The paper sees this on the paths themselves. Here it
is said with matrices: a marked polynomial graph becomes a marked integer matrix when its edges are cut into unit steps,
and the strong shift equivalence class of this does not depend on the cutting. If the edges that a recoding glues
together keep their old steps, the integer matrix does not change at all.
-/
namespace ShiftConjugacy.Moves
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ν] (I : MatrixClass τ)
  {N x : SeriesMatrix ι} {m m' : Matrix τ ι Series} {D : Matrix ι ι ℕ} {V : Matrix ι κ ℕ} {M : Matrix κ κ ℕ}
    {U : Matrix κ ι ℕ}

/-- The graph belongs to the class, once its edges are cut into unit steps and those of length 0 are contracted. The
matrix `Z` counts the ways from a vertex to a first step, along any number of edges of length 0. -/
def MatrixClass.Holds (N : SeriesMatrix ι) (m : Matrix τ ι Series) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (D : Matrix ι ι ℕ) (V Z : Matrix ι κ ℕ) (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ),
    Realization (1 - N) D V M U ∧ Z = V + D * Z ∧ I.has (M + U * Z) (m * natMatrix Z)

/-- Any realization can be used for the test. -/
theorem MatrixClass.holds_iff (hN : Acyclic N) (h : Realization (1 - N) D V M U) (Z : Matrix ι κ ℕ)
    (hZ : Z = V + D * Z) : I.Holds N m ↔ I.has (M + U * Z) (m * natMatrix Z) := by
  classical
  refine ⟨?_, fun hI => ⟨_, _, _, _, _, _, _, h, hZ, hI⟩⟩
  rintro ⟨μ, _, D', V', Z', M', U', h', hZ', hI⟩
  obtain rfl : D = D' := Matrix.ext fun i j => Int.ofNat_inj.1 ((h.coeff_zero i j).symm.trans (h'.coeff_zero i j))
  obtain ⟨G, hG⟩ := (h.noCycles hN).star
  refine (I.returns h.1 h'.1 m fun k => ?_).2 hI
  have : V * M ^ k * U = V' * M' ^ k * U' :=
    Matrix.ext fun i j => Int.ofNat_inj.1 ((h.coeff_succ k i j).symm.trans (h'.coeff_succ k i j))
  rw [(hG _ _).1 hZ, (hG _ _).1 hZ']
  simp only [Matrix.mul_assoc G, this]

/-- The marking matters only in D(N), because v ↦ vZ is a homomorphism to the module of the graph of steps. -/
theorem MatrixClass.holds_congr (c : m ≡ m' [ROWS N]) : I.Holds N m → I.Holds N m' := by
  classical
  rintro ⟨κ, _, D, V, Z, M, U, h, hZ, hI⟩
  refine ⟨κ, _, D, V, Z, M, U, h, hZ, I.congr ?_ hI⟩
  obtain ⟨hM, Y, hY, hN⟩ := h
  obtain ⟨G, hG, e⟩ := (hM.sameModRows hY (L := M + U * Z) (J := 1) (W := Z) (by simp)).symm
  refine c.map ((natMatrix_polys V).mul hG) ?_
  rw [Matrix.mul_assoc, ← sub_eq_of_eq_add' e, ← sub_sub_cancel 1 N, hN, Matrix.sub_mul, Matrix.one_mul]
  nth_rewrite 1 [hZ]
  simp only [natMatrix_add, natMatrix_mul, natMatrix_one, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

/-- Isolated vertices have no steps. -/
theorem MatrixClass.holds_pad [DecidableEq ν] (e : ι ↪ ν) (hN : Presentation N) :
    I.Holds N m ↔ I.Holds (pad e N) (padCols e m) := by
  obtain ⟨κ, _, D, V, M, U, h⟩ := exists_realization (MatrixIn.one.sub hN.polys) hN.nonneg
  obtain ⟨Z, hZ⟩ := (h.noCycles hN.acyclic).solve V
  obtain ⟨p, place, injective⟩ : ∃ p : Matrix ν ι ℕ, natMatrix p = inclusion e ∧ pᵀ * p = 1 :=
    ⟨of fun k i => if e i = k then 1 else 0,
      Matrix.ext fun k i => by simp only [natMatrix_apply, inclusion, of_apply]; split_ifs <;> simp,
      Matrix.ext fun i j => by simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have back : pᵀ * (p * Z) = Z := by rw [← Matrix.mul_assoc, injective, Matrix.one_mul]
  have edges : natMatrix p * (1 - N) * natMatrix pᵀ = 1 - pad e N := by
    rw [show natMatrix pᵀ = (natMatrix p)ᵀ from rfl, place, pad]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have h' := h.conj p pᵀ
  rw [edges] at h'
  rw [I.holds_iff hN.acyclic h Z hZ, I.holds_iff (hN.acyclic.pad e) h' (p * Z), Matrix.mul_assoc, back, natMatrix_mul,
    place, ← Matrix.mul_assoc, padCols_mul_inclusion]
  rw [Matrix.mul_assoc, back, Matrix.mul_assoc, ← Matrix.mul_add, ← hZ]

/-! ## Recodings -/

/-- `T` leads only to vertices at which no edge of `D` and no step of `V` begins. -/
structure Misses {ν : Type} (T : Matrix ν ι ℕ) (D : Matrix ι ι ℕ) (V : Matrix ι κ ℕ) : Prop where
  edges : ∀ {μ : Type} (Z : Matrix ι μ ℕ), T * (D * Z) = 0
  steps : T * V = 0

/-- No edge of a recoding follows another, and some realization of these edges shows it. -/
theorem Recodable.exists_realization (rec : Recodable N x) :
    ∃ (κ : Type) (_ : Fintype κ) (D : Matrix ι ι ℕ) (V : Matrix ι κ ℕ) (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ),
      Realization x D V M U ∧ Misses D D V ∧ Misses U D V := by
  classical
  obtain ⟨κ, _, D, V, M, U, h⟩ := Moves.exists_realization rec.polys rec.nonneg
  obtain ⟨s, hs⟩ := rec.separated
  -- Let edges begin only in `s`, and end only outside it.
  let p : Matrix ι ι ℕ := diagonal fun i => if s i then 1 else 0
  let q : Matrix ι ι ℕ := diagonal fun i => if s i then 0 else 1
  have same : natMatrix p * x * natMatrix q = x := Matrix.ext fun i j => by
    rw [natMatrix_diagonal, natMatrix_diagonal, mul_diagonal, diagonal_mul]
    by_cases h0 : x i j = 0
    · simp [h0]
    · simp [hs i j h0]
  have apart {μ : Type} (Z : Matrix ι μ ℕ) : q * (p * Z) = 0 := Matrix.ext fun i j => by
    rw [diagonal_mul, diagonal_mul]; split_ifs <;> simp
  have misses {ν : Type} (T : Matrix ν ι ℕ) : Misses (T * q) (p * D * q) (p * V) := by
    constructor <;> simp only [Matrix.mul_assoc, apart, Matrix.mul_zero, implies_true]
  exact ⟨κ, _, _, _, _, _, same ▸ h.conj p q, misses _, misses _⟩

/-- Multiplies out and compares. -/
local macro "expand" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    add_zero, zero_add, $ts,*] <;> abel))

/-- **A recoding by rows does not change the graph of unit steps.** Let C be the other edges. The graph is x + C before
and (I + x) C after, and the same steps realize both, in parallel and in series. -/
theorem MatrixClass.holds_row (rec : Recodable N x) : I.Holds N m ↔ I.Holds ((1 + x) * N) m := by
  have hN := rec.presentation
  obtain ⟨κ, _, D, V, M, U, glued, hD, hU⟩ := rec.exists_realization
  obtain ⟨μ, _, D', V', M', U', others⟩ := exists_realization ((MatrixIn.one.sub hN.polys).sub rec.polys) rec.rest
  have before := glued.add others
  have after := (glued.const_add 1).mul others
  rw [add_sub_cancel] at before
  rw [natMatrix_one, ← rec.edges_row] at after
  obtain ⟨Z, hZ⟩ := (before.noCycles hN.acyclic).solve V
  obtain ⟨Z', hZ'⟩ := (before.noCycles hN.acyclic).solve V'
  -- After an edge of x comes an edge of C.
  have next {ν : Type} {T : Matrix ν ι ℕ} (hT : Misses T D V) :
      T * Z = T * (D' * Z) ∧ T * Z' = T * V' + T * (D' * Z') :=
    ⟨(congrArg (T * ·) hZ).trans (by expand [hT.edges, hT.steps]), (congrArg (T * ·) hZ').trans (by expand [hT.edges])⟩
  rw [I.holds_iff hN.acyclic before (fromCols Z Z'), I.holds_iff rec.row.acyclic after (fromCols Z Z')]
  · expand [fromRows_mul_fromCols, fromBlocks_add, next hU]
  · rw [mul_fromCols, fromCols_add, fromCols_ext_iff]
    exact ⟨hZ.trans (by expand [next hD]), hZ'.trans (by expand [next hD])⟩
  · rw [mul_fromCols, fromCols_add, ← hZ, ← hZ']

/-- **Nor does a recoding by columns**, which takes C + x to C (I + x). But it moves the marked vertices along the
edges `x`. -/
theorem MatrixClass.holds_col (rec : Recodable N x) (hm : MatrixIn polys m) :
    I.Holds N m ↔ I.Holds (N * (1 + x)) (m * (1 + x)) := by
  classical
  have hN := rec.presentation
  obtain ⟨κ, _, D, V, M, U, glued, hD, hU⟩ := rec.exists_realization
  obtain ⟨μ, _, D', V', M', U', others⟩ := exists_realization ((MatrixIn.one.sub hN.polys).sub rec.polys) rec.rest
  have before := others.add glued
  have after := others.mul (glued.const_add 1)
  rw [sub_add_cancel] at before
  rw [natMatrix_one, ← rec.edges_col] at after
  obtain ⟨Z, hZ⟩ := (after.noCycles rec.col.acyclic).solve V'
  obtain ⟨Z', hZ'⟩ := (after.noCycles rec.col.acyclic).solve (D' * V)
  have graphs : fromBlocks M' 0 0 M + fromRows U' U * fromCols ((1 + D) * Z) (V + (1 + D) * Z') =
      fromBlocks M' (U' * V) 0 M + fromRows (U' * (1 + D)) U * fromCols Z Z' := by
    expand [fromRows_mul_fromCols, fromBlocks_add, hU.edges, hU.steps]
  have marks : natMatrix (fromCols ((1 + D) * Z) (V + (1 + D) * Z')) ≡ (1 + x) * natMatrix (fromCols Z Z')
      [ROWS 1 - (X : Series) • natMatrix (fromBlocks M' (U' * V) 0 M + fromRows (U' * (1 + D)) U * fromCols Z Z')] := by
    rw [Matrix.add_mul 1 x, Matrix.one_mul]
    refine .trans (.of_eq ?_) ((glued.sameModRows (fromCols 0 1) (fromCols Z Z') ?_).add_left _)
    · rw [← natMatrix_add, add_comm V]
      expand [mul_fromCols, fromCols_add, add_assoc]
    · rw [Matrix.mul_add, fromCols_mul_fromBlocks, ← Matrix.mul_assoc (fromCols 0 1), fromCols_mul_fromRows,
        mul_fromCols M]
      simp
  rw [I.holds_iff hN.acyclic before (fromCols ((1 + D) * Z) (V + (1 + D) * Z')),
    I.holds_iff rec.col.acyclic after (fromCols Z Z'), graphs, Matrix.mul_assoc m]
  · exact ⟨I.congr (marks.mul_left hm), I.congr (marks.mul_left hm).symm⟩
  · rw [mul_fromCols, fromCols_add, ← hZ, ← hZ']
  · rw [mul_fromCols, fromCols_add, fromCols_ext_iff]
    exact ⟨eq_of_add_cancel hZ (by expand [hD.edges]), eq_of_add_cancel hZ' (by expand [hD.edges, hD.steps])⟩

/-- So a class of integer matrices gives an invariant of polynomial graphs. -/
def MatrixClass.invariant : RecodingInvariant τ where
  holds N m := I.Holds N m
  row := I.holds_row
  col := I.holds_col
  pad := I.holds_pad
  congr := I.holds_congr

end
end ShiftConjugacy.Moves
