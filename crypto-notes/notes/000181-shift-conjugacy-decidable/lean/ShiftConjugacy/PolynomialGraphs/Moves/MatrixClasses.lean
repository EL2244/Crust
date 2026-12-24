import ShiftConjugacy.PolynomialGraphs.IntegerMatrices
/-!
There are many ways to cut the edges of a polynomial graph into unit steps, since different edges may share steps. This
file shows that the choice does not matter up to strong shift equivalence. The new vertices form an acyclic part of the
graph, and steps RS → SR take such a part to pieces, one layer at a time, in a way that depends only on how many paths
of each length cross it (`MatrixClass.returns`).
-/
namespace ShiftConjugacy.Moves
open PowerSeries Matrix Finset
noncomputable section
variable {ι κ μ ν τ : Type}

/-- A matrix of natural numbers, as a matrix of constant series. -/
def natMatrix (A : Matrix ι κ ℕ) : Matrix ι κ Series := A.map fun a => C (a : ℤ)

theorem natMatrix_apply (A : Matrix ι κ ℕ) (i j) : natMatrix A i j = C (A i j : ℤ) := rfl
theorem natMatrix_polys (A : Matrix ι κ ℕ) : MatrixIn polys (natMatrix A) := fun _ _ => C_mem_polys _
@[simp] theorem natMatrix_zero : natMatrix (0 : Matrix ι κ ℕ) = 0 := Matrix.ext fun i j => by simp [natMatrix_apply]
theorem natMatrix_diagonal [DecidableEq ι] (d : ι → ℕ) : natMatrix (diagonal d) = diagonal fun i => C (d i : ℤ) :=
  diagonal_map (by simp)
@[simp] theorem natMatrix_one [DecidableEq ι] : natMatrix (1 : Matrix ι ι ℕ) = 1 := by
  simpa using natMatrix_diagonal fun _ : ι => 1
theorem natMatrix_add (A B : Matrix ι κ ℕ) : natMatrix (A + B) = natMatrix A + natMatrix B :=
  Matrix.map_add _ (by simp) A B
theorem natMatrix_mul [Fintype κ] (A : Matrix ι κ ℕ) (B : Matrix κ μ ℕ) :
    natMatrix (A * B) = natMatrix A * natMatrix B :=
  Matrix.map_mul (f := C.comp (Nat.castRingHom ℤ))
theorem natMatrix_fromRows (A : Matrix ι μ ℕ) (B : Matrix κ μ ℕ) :
    natMatrix (fromRows A B) = fromRows (natMatrix A) (natMatrix B) :=
  fromRows_map ..
theorem natMatrix_fromCols (A : Matrix μ ι ℕ) (B : Matrix μ κ ℕ) :
    natMatrix (fromCols A B) = fromCols (natMatrix A) (natMatrix B) :=
  fromCols_map ..
theorem natMatrix_blocks (A : Matrix ι μ ℕ) (B : Matrix ι ν ℕ) (A' : Matrix κ μ ℕ) (B' : Matrix κ ν ℕ) :
    natMatrix (fromBlocks A B A' B') = fromBlocks (natMatrix A) (natMatrix B) (natMatrix A') (natMatrix B') :=
  fromBlocks_map ..

/-! ## Graphs without cycles -/

/-- The graph has no cycle: its edges go strictly down, for some heights of the vertices. -/
def NoCycles (M : Matrix κ κ ℕ) : Prop := ∃ h : κ → ℕ, ∀ i j, h i ≤ h j → M i j = 0

theorem NoCycles.zero : NoCycles (0 : Matrix κ κ ℕ) := ⟨0, fun _ _ _ => rfl⟩

theorem eq_of_add_cancel {a b c d : Matrix ι κ ℕ} (h : a = b) (h' : c + b = d + a) : c = d :=
  add_right_cancel (h ▸ h')

variable [Fintype ι] [Fintype κ] [Fintype μ] {M : Matrix κ κ ℕ} {M' : Matrix μ μ ℕ}

theorem NoCycles.blocks (h : NoCycles M) (h' : NoCycles M') (B : Matrix κ μ ℕ) : NoCycles (fromBlocks M B 0 M') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨Sum.elim (fun i => f i + univ.sup g + 1) g, ?_⟩
  rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · exact hf i j (by omega)
  · have := le_sup (f := g) (mem_univ j); omega
  · rfl
  · exact hg i j hij

theorem NoCycles.isNilpotent [DecidableEq κ] (hM : NoCycles M) : IsNilpotent M :=
  let ⟨_, down⟩ := hM; nilpotent_of_heights down

/-- The matrix G = I + M + M² + ⋯ of all paths solves Z = V + MZ, and there is no other solution. -/
theorem NoCycles.star (hM : NoCycles M) :
    ∃ G : Matrix κ κ ℕ, ∀ {ν : Type} (V Z : Matrix κ ν ℕ), Z = V + M * Z ↔ Z = G * V := by
  classical
  obtain ⟨n, hn⟩ := hM.isNilpotent
  have h0 : ∑ i ∈ range n, M ^ i = 1 + ∑ i ∈ range n, M ^ (i + 1) := by
    have := sum_range_succ' (M ^ ·) n
    rwa [sum_range_succ, hn, add_zero, pow_zero, add_comm] at this
  obtain ⟨G, h1, h2⟩ : ∃ G, G = 1 + M * G ∧ G = 1 + G * M :=
    ⟨∑ i ∈ range n, M ^ i, by simpa only [pow_succ', Finset.mul_sum] using h0,
      by simpa only [pow_succ, Finset.sum_mul] using h0⟩
  refine ⟨G, fun V Z => ⟨fun h => ?_, ?_⟩⟩
  · have e : (1 + G * M) * Z = G * (V + M * Z) := by rw [← h2, ← h]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc] at e
    exact eq_of_add_cancel rfl e
  · rintro rfl
    conv_lhs => rw [h1, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

theorem NoCycles.solve (hM : NoCycles M) (V : Matrix κ ν ℕ) : ∃ Z : Matrix κ ν ℕ, Z = V + M * Z := by
  obtain ⟨G, hG⟩ := hM.star
  exact ⟨_, (hG V _).2 rfl⟩

/-! ## Taking an acyclic part to pieces -/

/-- A union of strong shift equivalence classes of marked matrices. The step RQ → QR takes the marking m to mR. -/
structure MatrixClass (τ : Type) where
  has : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℕ → Matrix τ ι Series → Prop
  step : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (R : Matrix ι κ ℕ) (Q : Matrix κ ι ℕ) (m : Matrix τ ι Series),
    has (R * Q) m ↔ has (Q * R) (m * natMatrix R)
  congr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℕ} {m m' : Matrix τ ι Series},
    m ≡ m' [ROWS 1 - (X : Series) • natMatrix L] → has L m → has L m'

variable (I : MatrixClass τ)

theorem MatrixClass.swap {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series}
    (R : Matrix ι κ ℕ) (Q : Matrix κ ι ℕ) (hA : R * Q = A) (hB : Q * R = B) (hm : m * natMatrix R = m') :
    I.has A m ↔ I.has B m' := by
  subst hA hB hm; exact I.step R Q m

/-- Vertices that no long path enters can be dropped. -/
theorem MatrixClass.drop (hM : NoCycles M) (U : Matrix κ ι ℕ) (E : Matrix ι ι ℕ) (m : Matrix τ ι Series) :
    I.has (fromBlocks M U 0 E) (fromCols 0 m) ↔ I.has E m := by
  classical
  obtain ⟨h, hh⟩ := hM
  -- P n keeps the vertices of height less than n. One step passes from each height to the next.
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Matrix κ κ ℕ, ∀ n, P n = diagonal fun i => if h i < n then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key : ∀ n, I.has (fromBlocks (P n * M) (P n * U) 0 E) (fromCols 0 m) ↔ I.has E m := fun n => by
    induction n with
    | zero =>
      exact I.swap (fromRows (0 : Matrix κ ι ℕ) 1) (fromCols 0 E) (by rw [fromRows_mul_fromCols]; simp [hP])
        (by simp [fromCols_mul_fromRows]) (by simp [natMatrix_fromRows, fromCols_mul_fromRows])
    | succ n ih =>
      have h1 : P (n + 1) * M * P n = P (n + 1) * M := Matrix.ext fun i j => by
        have := hh i j
        simp only [hP, mul_diagonal, diagonal_mul]; split_ifs <;> omega
      have h2 : P n * P (n + 1) = P n := by
        simp only [hP, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> omega
      exact (I.swap (fromBlocks (P n) 0 0 1) (fromBlocks (P (n + 1) * M) (P (n + 1) * U) 0 E)
        (by simp [fromBlocks_multiply, ← Matrix.mul_assoc, h2]) (by simp [fromBlocks_multiply, h1])
        (by simp [natMatrix_blocks, fromCols_mul_fromBlocks])).symm.trans ih
  have : P (univ.sup h + 1) = 1 := by
    rw [hP, ← diagonal_one]; congr 1; funext i; exact ite_eq_left (Nat.lt_succ_of_le (le_sup (mem_univ i)))
  simpa only [this, Matrix.one_mul] using key (univ.sup h + 1)

/-- One step RS → SR takes the first layer off the part `M`, which is entered by `V` and left by `U`. The shortest
crossings VU become edges of the rest of the graph, and the entrance becomes VM. The other matrices in the result do not
depend on the part. -/
theorem MatrixClass.delay (E : Matrix ι ι ℕ) (m : Matrix τ ι Series) :
    ∃ (p : Matrix (ι ⊕ ι) ι ℕ) (q : Matrix ι (ι ⊕ ι) ℕ) (F : Matrix (ι ⊕ ι) (ι ⊕ ι) ℕ) (m' : Matrix τ (ι ⊕ ι) Series),
    ∀ {κ : Type} [Fintype κ] (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ) (V : Matrix ι κ ℕ),
      I.has (fromBlocks M U V E) (fromCols 0 m) ↔
      I.has (fromBlocks M (U * q) (p * V * M) (p * (V * U) * q + F)) (fromCols 0 m') := by
  classical
  refine ⟨fromRows 1 0, fromCols 0 1, fromRows (0 : Matrix ι ι ℕ) 1 * fromCols 1 E, m * natMatrix (fromCols 1 E),
    fun M U V => I.swap (fromBlocks M (U * fromCols (0 : Matrix ι ι ℕ) 1) 0 (fromCols 1 E))
      (fromBlocks 1 0 (fromRows 1 (0 : Matrix ι ι ℕ) * V) (fromRows 0 1)) ?_ ?_ ?_⟩
  · simp [fromBlocks_multiply, mul_fromCols, ← Matrix.mul_assoc, fromCols_mul_fromRows]
  · simp [fromBlocks_multiply, Matrix.mul_assoc]
  · simp [natMatrix_blocks, fromCols_mul_fromBlocks]

/-- Two acyclic parts with the same numbers of crossings can be exchanged. Take layers off both until nothing enters
them, and then drop them. -/
theorem MatrixClass.paths [DecidableEq κ] [DecidableEq μ] (hM : NoCycles M) (hM' : NoCycles M') (E : Matrix ι ι ℕ)
    (m : Matrix τ ι Series) {U : Matrix κ ι ℕ} {V : Matrix ι κ ℕ} {U' : Matrix μ ι ℕ} {V' : Matrix ι μ ℕ}
    (h : ∀ k : ℕ, V * M ^ k * U = V' * M' ^ k * U') :
    I.has (fromBlocks M U V E) (fromCols 0 m) ↔ I.has (fromBlocks M' U' V' E) (fromCols 0 m) := by
  obtain ⟨n, h1, h2⟩ : ∃ n : ℕ, V * M ^ n = 0 ∧ V' * M' ^ n = 0 := by
    obtain ⟨a, ha⟩ := hM.isNilpotent
    obtain ⟨b, hb⟩ := hM'.isNilpotent
    exact ⟨a + b, by simp [pow_add, ha], by simp [pow_add, hb]⟩
  induction n generalizing ι with
  | zero =>
    rw [pow_zero, Matrix.mul_one] at h1 h2
    rw [h1, h2, I.drop hM, I.drop hM']
  | succ n ih =>
    obtain ⟨p, q, F, m', hF⟩ := I.delay E m
    have h0 : V * U = V' * U' := by simpa using h 0
    rw [hF M, hF M', h0]
    refine ih _ _ (fun k => ?_) ?_ ?_
    · simpa only [pow_succ', Matrix.mul_assoc] using congrArg (fun Y : Matrix ι ι ℕ => p * Y * q) (h (k + 1))
    · rw [Matrix.mul_assoc, ← pow_succ', Matrix.mul_assoc, h1, Matrix.mul_zero]
    · rw [Matrix.mul_assoc, ← pow_succ', Matrix.mul_assoc, h2, Matrix.mul_zero]

/-- **The class of a graph of unit steps depends only on the edges that it spells out.** As in `Linearization`, an edge
begins by `Z`, goes on by `M` and ends by `U`, so Z M^k U counts the edges of length k + 1. -/
theorem MatrixClass.returns [DecidableEq κ] [DecidableEq μ] (hM : NoCycles M) (hM' : NoCycles M')
    (m : Matrix τ ι Series) {U : Matrix κ ι ℕ} {Z : Matrix ι κ ℕ} {U' : Matrix μ ι ℕ} {Z' : Matrix ι μ ℕ}
    (h : ∀ k : ℕ, Z * M ^ k * U = Z' * M' ^ k * U') :
    I.has (M + U * Z) (m * natMatrix Z) ↔ I.has (M' + U' * Z') (m * natMatrix Z') := by
  have e : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ) (Z : Matrix ι κ ℕ),
      I.has (M + U * Z) (m * natMatrix Z) ↔ I.has (fromBlocks M U (Z * M) (Z * U)) (fromCols 0 m) := fun M U Z =>
    (I.swap (fromRows 1 Z) (fromCols M U) (by simp [fromRows_mul_fromCols]) (by simp [fromCols_mul_fromRows])
      (by simp [natMatrix_fromRows, fromCols_mul_fromRows])).symm
  have h0 : Z * U = Z' * U' := by simpa using h 0
  rw [e, e, h0]
  exact I.paths hM hM' _ m fun k => by simpa only [pow_succ', Matrix.mul_assoc] using h (k + 1)

end
end ShiftConjugacy.Moves
