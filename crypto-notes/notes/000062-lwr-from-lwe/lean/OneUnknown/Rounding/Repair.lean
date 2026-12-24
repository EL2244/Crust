import OneUnknown.Rounding.Tiling

/-!
# Choose the labels, then repair the matrix

This is the idea of the paper. Given LWE samples `(A, b)`, choose the rounded labels `w` at random, and add to the
matrix the column that slides each inner product by `k w - b`. Since `b = A s + e`, the inner products become `k w - e`,
which rounds to `w`.

Sliding needs one exact equation `⟨z, s⟩ + t = h` on the longer secret `(s, t)`, with a unit `h`. Theorems 3.4 and 5.1
make one up, with `h = 1`. Theorem 5.2 takes a spare sample.
-/

noncomputable section
namespace OneUnknown
open Matrix

variable {n m q k p : ℕ} {ι κ : Type}

/-- The matrix `[A + c zᵀ | c]` of equation (3.2). -/
def widen (A : Matrix ι (Fin n) (ZMod q)) (z : Fin n → ZMod q) (c : ι → ZMod q) : Matrix ι (Fin (n + 1)) (ZMod q) :=
  of fun i => Fin.snoc (A i + c i • z) (c i)

theorem widen_mulVec (A : Matrix ι (Fin n) (ZMod q)) (z s : Fin n → ZMod q) (c : ι → ZMod q) (t : ZMod q) :
    widen A z c *ᵥ Fin.snoc s t = A *ᵥ s + (z ⬝ᵥ s + t) • c := by
  ext i
  simp [widen, mulVec, dotProduct, Fin.sum_univ_castSucc, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- **Equation (2.1).** The new column moves the labels `b = A s + e` to any chosen `y`, and the inner products follow
them to `y - e`. -/
theorem widen_slides (A : Matrix ι (Fin n) (ZMod q)) {z s : Fin n → ZMod q} {h t : ZMod q} (unit : IsUnit h)
    (equation : z ⬝ᵥ s + t = h) (y e : ι → ZMod q) :
    widen A z (Ring.inverse h • (y - (A *ᵥ s + e))) *ᵥ Fin.snoc s t = y - e := by
  rw [widen_mulVec, equation, smul_smul, Ring.mul_inverse_cancel _ unit, one_smul]
  abel

variable [NeZero q] [Fintype ι] [Fintype κ]

/-- If `A` and `c` are uniform, then so is the wider matrix. -/
theorem ex_widen (z : Fin n → ZMod q) (F : Matrix ι (Fin (n + 1)) (ZMod q) → ℝ) :
    𝔼 A : Matrix ι (Fin n) (ZMod q), 𝔼 c : ι → ZMod q, F (widen A z c) = 𝔼 A' : Matrix ι (Fin (n + 1)) (ZMod q), F A' :=
  ex_join (widen · z ·) (fun A' => (of fun i => Fin.init (A' i) - A' i (Fin.last n) • z, fun i => A' i (Fin.last n)))
    (fun A c => by ext <;> simp [widen, Fin.init])
    (fun A' => by ext i j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [widen, Fin.init]) F

theorem ex_affine {h : ZMod q} (unit : IsUnit h) (y : ι → ZMod q) (F : (ι → ZMod q) → ℝ) :
    𝔼 x : ι → ZMod q, F x = 𝔼 c : ι → ZMod q, F (y + h • c) :=
  (ex_add_left y F).symm.trans (ex_additive (h • ·) (smul_add h)
    (fun x => ⟨Ring.inverse h • x, by simp [smul_smul, Ring.mul_inverse_cancel _ unit]⟩) fun x => F (y + x)).symm

/-- Samples `(A, ⌊A s + e⌉)` with the secret `s` and errors from `χ`. -/
def rounded (p : ℕ) (o : ℤ) (χ : Law (ι → ZMod q)) (s : κ → ZMod q) : Law (Matrix ι κ (ZMod q) × (ι → ZMod p)) :=
  (samples χ s).map (roundLabels p o)

/-- Choose the labels `w`, and repair the matrix by means of the equation `(z, h)`. -/
def repair (k p : ℕ) [NeZero p] (z : Fin n → ZMod q) (h : ZMod q) (x : Samples ι (Fin n) q) :
    Law (Matrix ι (Fin (n + 1)) (ZMod q) × (ι → ZMod p)) := do
  let w ← unif (ι → ZMod p)
  let c := Ring.inverse h • (lift q k ∘ w - x.2)
  pure (widen x.1 z c, w)

variable [NeZero p] {z s : Fin n → ZMod q} {h t : ZMod q}

/-- A random instance stays random. -/
theorem repair_random (unit : IsUnit h) : (unif (Samples ι (Fin n) q)).bind (repair k p z h) = unif _ := by
  refine Law.ext' fun F => ?_
  rw [Law.ex_bind, ex_unif_pair, ex_unif_pair]
  calc 𝔼 A : _, 𝔼 b : _, 𝔼 w : _, F (widen A z (Ring.inverse h • (lift q k ∘ w - b)), w)
    _ = 𝔼 A : _, 𝔼 c : _, 𝔼 w : _, F (widen A z c, w) := by
      fix A w
      rw [ex_affine unit.neg (lift q k ∘ w)]
      simp [smul_smul, Ring.inverse_mul_cancel _ unit]
    _ = 𝔼 A' : _, 𝔼 w : _, F (A', w) := ex_widen z fun A' => 𝔼 w : _, F (A', w)

/-- Samples with errors from `ξ * ψ` become exactly samples with errors from `ψ` and rounded labels, for the secret
`(s, t)`. -/
theorem repair_real [NeZero k] (hq : q = k * p) (o : ℤ) (ψ : Law ℤ) (unit : IsUnit h) (equation : z ⬝ᵥ s + t = h) :
    (samples ((modulo q (convolution (roundingError k p o) ψ)).iid ι) s).bind (repair k p z h) =
      rounded p o ((modulo q ψ).iid ι) (Fin.snoc s t) := by
  refine Law.ext' fun F => ?_
  rw [iid_convolution]
  set ξ := (modulo q (roundingError k p o)).iid ι
  set χ := (modulo q ψ).iid ι
  let correct (A' : Matrix ι (Fin (n + 1)) (ZMod q)) (e') := (A', roundTo p o ∘ (A' *ᵥ Fin.snoc s t + e'))
  calc 𝔼 A : _, 𝔼 e ← ξ, 𝔼 e' ← χ, 𝔼 w : _, F (widen A z (Ring.inverse h • (lift q k ∘ w - (A *ᵥ s + (e + e')))), w)
    -- The vector `x = k w - e` is uniform, and rounds to `w`.
    _ = 𝔼 A : _, 𝔼 e' ← χ, 𝔼 x : _, F (widen A z (Ring.inverse h • (x - (A *ᵥ s + e'))), roundTo p o ∘ x) := by
      fix A e'
      rw [← labels_first hq o fun x w => F (widen A z (Ring.inverse h • (x - (A *ᵥ s + e'))), w)]
      simp only [sub_sub, add_left_comm, ξ]
    -- The inner products of the wider matrix are `x - e'`, so the chosen labels are the correct ones.
    _ = 𝔼 A : _, 𝔼 e' ← χ, 𝔼 x : _, F (correct (widen A z (Ring.inverse h • (x - (A *ᵥ s + e')))) e') := by
      simp only [correct, widen_slides _ unit equation, sub_add_cancel]
    -- Since `x` is uniform, so is the new column, and so is the wider matrix.
    _ = 𝔼 A : _, 𝔼 c : _, 𝔼 e' ← χ, F (correct (widen A z c) e') := by
      fix A e'
      rw [ex_affine unit (A *ᵥ s + e')]
      simp only [add_sub_cancel_left, smul_smul, Ring.inverse_mul_cancel _ unit, one_smul]
    _ = 𝔼 A' : _, 𝔼 e' ← χ, F (correct A' e') := ex_widen z fun A' => 𝔼 e' ← χ, F (correct A' e')

/-! ## The target problems in these terms -/

theorem roundedLWE_eq (o : ℤ) (σ : Law (Fin n → ZMod q)) (ψ : Law ℤ) :
    roundedLWE n m q p o σ ψ = decision σ (rounded p o ((modulo q ψ).iid (Fin m))) :=
  congrArg versusUniform (Law.bind_comm (unif _) σ _)

omit [NeZero p] in
theorem plantedLWR_fst (o : ℤ) : (plantedLWR n m q p o).map Prod.fst = (unif _).bind (rounded p o (.pure 0)) :=
  Law.ext' fun F => by simpa [plantedLWR, rounded, samples, roundLabels] using Law.ex_comm ..

theorem roundLabels_unif [NeZero k] (hq : q = k * p) (o : ℤ) :
    (unif (Samples ι κ q)).map (roundLabels p o) = unif _ := by
  refine Law.ext' fun F => ?_
  rw [Law.ex_map, ex_unif_pair, ex_unif_pair]
  exact Law.ex_congr _ fun A => ex_roundTo hq o fun w => F (A, w)

theorem LWR_eq [NeZero k] (hq : q = k * p) (o : ℤ) : LWR n m q p o = decision (unif _) (rounded p o (.pure 0)) := by
  rw [LWR, plantedLWR_fst, roundLabels_unif hq]
  rfl

omit [NeZero p] in
theorem searchLWR_eq (o : ℤ) : searchLWR n m q p o = search (unif _) (rounded p o (.pure 0)) :=
  funext fun D => by
    simpa [searchLWR, find, search, plantedLWR, rounded, samples, roundLabels, Law.mass_bind] using Law.ex_comm ..

theorem convolution_zero (ψ : Law ℤ) : convolution ψ (.pure 0) = ψ := by simp [convolution]

omit [NeZero q] in
theorem iid_modulo_zero : (modulo q (.pure 0)).iid ι = .pure 0 := by
  rw [modulo, Law.map_pure, Int.cast_zero, iid_zero]

end OneUnknown
