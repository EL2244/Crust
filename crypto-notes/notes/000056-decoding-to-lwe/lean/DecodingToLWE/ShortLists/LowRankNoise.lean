import DecodingToLWE.Preliminaries.Reductions.Indistinguishable
import DecodingToLWE.ShortLists.Packing
import DecodingToLWE.Tools.Enlarging
import DecodingToLWE.Tools.SparseNoise
import DecodingToLWE.Tools.UniformMatrix.Reduction

/-! # Noise of low rank (Lemma 10.2)

Under LPN, a random combination of few public matrices plus a matrix of low rank is pseudorandom.

Every entry of the matrix is a sample of LPN modulo Q, with one secret for each length of a tile. The file `Packing` replaces the
errors by one product L R, at the price of cross terms. These depend only on the errors of longer tiles, so LPN hides them one
length after another. -/

noncomputable section
namespace DecodingToLWE.MoreRows
open Classical Matrix
local prefix:max "#" => Fintype.card

/-- The linear combinations of the vectors `L v`, as a homomorphism of groups. -/
def combine (R : Type) {G κ : Type} [CommRing R] [AddCommGroup G] [Module R G] [Fintype κ] (L : κ → G) : (κ → R) →+ G :=
  (Fintype.linearCombination R L).toAddMonoidHom

theorem combine_apply {R G κ : Type} [CommRing R] [AddCommGroup G] [Module R G] [Fintype κ] (L : κ → G) (g : κ → R) :
    combine R L g = ∑ v, g v • L v := rfl

section
variable {R P Class β κ ρ u V : Type} [CommRing R] [Fintype P] [Fintype Class] [Fintype β] [Fintype κ] [Fintype ρ] [Fintype u]
  [Fintype V] {T K a : ℕ}

/-- Given public matrices from `𝒢`, tell a uniform matrix from a uniform combination of them plus a product L R from `𝓛`. A matrix
is given by its columns, which are indexed by `V`. -/
def lowRankProblem [Finite R] (𝒢 : Law (κ → V → u → R)) (𝓛 : Law (Factors R u ρ V)) :=
  noisyCodeword 𝒢 (combine R) fun _ => Factors.column <$> 𝓛

variable (classOf : P × P → Class) (length : P × P → Fin T) (row : u ↪ P × β) (col : V ↪ P × β)

/-- The tile of the entry in column `z` and row `i`, and its place in that tile. -/
def position (z : V) (i : u) : (P × P) × β × β := (((row i).1, (col z).1), (row i).2, (col z).2)

/-- Every entry is read from the instance of LPN for the length of its tile. -/
def readOff (y : Fin T → (P × P) × β × β → R) (z : V) (i : u) : R := y (length (position row col z i).1) (position row col z i)

/-- **The paper's map G.** It has a matrix for each entry `v` of each secret, which holds the coefficients of `v` in the
samples. -/
def publicMatrices (A : Fin T → Matrix ((P × P) × β × β) κ R) (v : Fin T × κ) : V → u → R :=
  readOff length row col fun t ξ => if v.1 = t then A t ξ v.2 else 0

/-- **The paper's pair (L, R).** The instance `t` has the errors `tiled (F t)`, of which the tiles of length `t` are packed. -/
def packedNoise (F : Fin T → P × P → Factors R β ρ β) : Factors R u (Class × ρ) V :=
  ⟨(pack classOf fun p => F (length p) p).left.submatrix row id, (pack classOf fun p => F (length p) p).right.submatrix id col⟩

omit [Fintype β] [Fintype u] [Fintype V] in
/-- **G(g) + L R consists of the samples of LPN plus the cross terms.** -/
theorem samples_add_crossTerms (A : Fin T → Matrix ((P × P) × β × β) κ R) (g : Fin T × κ → R)
    (F : Fin T → P × P → Factors R β ρ β) :
    (readOff length row col fun t => A t *ᵥ (g ⟨t, ·⟩) + tiled (F t) + crossTerms classOf fun p => F (length p) p) =
      (packedNoise classOf length row col F).column + combine R (publicMatrices length row col A) g := by
  funext z i
  refine ((add_rotate _ _ _).trans (congrArg₂ _ (pack_product classOf (fun p => F (length p) p) (row i) (col z)).symm ?_))
  simp only [combine_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, publicMatrices, readOff]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]

variable [Finite R] [Subroutines] [Arith (gates (K ^ 4)) R] {classOf length}

/-- **Step 3.** If equations are hard whose errors are a tiling by thin products, then G(g) + L R is pseudorandom. -/
theorem packedNoise_hard (ordered : Ordered classOf length) {φ : Law (P × P → Factors R β ρ β)}
    (equations : ProgramHard (uniformEquations R _ κ (tiled <$> φ)).adv (K ^ (a + 300))) (two : 2 ≤ K) (hP : #P ≤ K)
    (hβ : #β ≤ K) (hκ : #κ ≤ K) (hu : #u ≤ K) (hV : #V ≤ K) (hT : T ≤ K) :
    ProgramHard (lowRankProblem (publicMatrices (κ := κ) length row col <$> unif _)
      (packedNoise classOf length row col <$> iid φ (Fin T))).adv (K ^ a) := by
  let secret : Law (Matrix ((P × P) × β × β) κ R × (κ → R) × (P × P → Factors R β ρ β)) := do pure (← unif _, ← unif _, ← φ)
  have one : ((fun ω => (ω.1, ω.1 *ᵥ ω.2.1 + tiled ω.2.2)) <$> secret) ≈[K ^ (a + 300)] unif _ :=
    (Alike.of_hard (a + 300) equations).hard
      (fun F => by simp only [uniformEquations, noisyEquations, secret, ex_map, ex_bind, ex_pure])
      fun F => by simp only [uniformEquations, noisyEquations, ex_bind, ex_pure, ex_unif_pair]
  have adds : Adds (Samples R ((P × P) × β × β) κ) (gates (K ^ 4)) (K ^ 50) :=
    (((Adds.vec _ R κ).array ((P × P) × β × β)).prod (Adds.vec _ R ((P × P) × β × β))).le (by poly)
  -- One instance for each length, each with the cross terms in the tiles of that length.
  have all := one.triangular (a := a + 100) (T := T)
    (fun ω t => (0, fun ξ => if length ξ.1 = t then crossTerms classOf (fun p => (ω (length p)).2.2 p) ξ else 0))
    (fun ω ω' t agree => congrArg _ <| funext fun ξ => ite_congr rfl
      (fun here => ordered.crossTerms_congr fun p longer => by rw [agree _ (here ▸ longer)]) fun _ => rfl) adds hT
  refine (all.bind (a := a)
    (fun x => pure (publicMatrices length row col fun t => (x t).1, readOff length row col fun t => (x t).2))
    (by unfold publicMatrices readOff; wire; sized)).hard (fun f => ?real) fun f => ?uniform
  case real =>
    simp only [lowRankProblem, noisyCodeword, secret, iid, pi_bind, pi_pure, pi_unif, ex_bind, ex_map, ex_pure, Prod.mk_add_mk,
      add_zero]
    refine ex_congr fun A => (ex_comm _ _ _).trans (ex_congr fun F => ?_)
    rw [← ex_unif_equiv (Equiv.curry (Fin T) κ R)]
    refine ex_congr fun g => congrArg f (congrArg (Prod.mk _) (funext₂ fun z i => ?_))
    rw [← samples_add_crossTerms]
    simp only [readOff, Pi.add_apply, ite_true]
    rfl
  case uniform =>
    have distinct : Function.Injective (position row col).uncurry := fun _ _ same => Prod.ext
      (col.injective (congrArg (fun ξ => (ξ.1.2, ξ.2.2)) same)) (row.injective (congrArg (fun ξ => (ξ.1.1, ξ.2.1)) same))
    simp only [lowRankProblem, noisyCodeword, ← joint_unif, joint, iid, pi_bind, pi_pure, pi_unif, ex_bind, ex_map, ex_pure]
    refine ex_congr fun A => ex_unif_onto (readOff (R := R) length row col) (fun _ _ => rfl) (fun Y => ?_)
      fun Y => f (publicMatrices length row col A, Y)
    exact ⟨fun _ => Function.extend (position row col).uncurry Y.uncurry 0,
      funext₂ fun z i => distinct.extend_apply Y.uncurry 0 (z, i)⟩

end

/-- LPN with `m` samples, `b ^ 3` unknowns, and on average one error in a tile of side `b`. -/
abbrev tileLPN (b m : ℕ) := LPN (Fin m) (Fin (b ^ 3)) (ZMod 2) (b / (b ^ 3 : ℕ))

/-- **Lemma 10.2.** For matrices of side `z ^ (E + p)`, there are `z ^ (3 p + 4)` public matrices and noise of rank `z ^ (E + 7)`.

The tiles have side `z ^ p`, and the points form a grid of side `z` in the constant dimension `E`. The number `K` bounds all
sizes. -/
theorem low_rank_noise [Subroutines] (u V : Type) [Fintype u] [Fintype V] {z K E p J a : ℕ} (rows : #u ≤ z ^ (E + p))
    (columns : #V ≤ z ^ (E + p)) (large : 2 ^ E + 6 ≤ z) (zK : z ^ (2 * E + 3 * p + 4) ≤ K) (Kz : K ^ (a + 402) ≤ 2 ^ z)
    (pos : J ≠ 0) (hQ : 2 ^ J ≤ K) (lpn : ProgramHard (tileLPN (z ^ p) K).adv (K ^ ((a + 401) * 60))) :
    ∃ (κ ρ : Type) (_ : Fintype κ) (_ : Fintype ρ) (𝒢 : Law (κ → V → u → ZMod (2 ^ J))) (𝓛 : Law (Factors _ u ρ V)),
      #κ ≤ z ^ (3 * p + 4) ∧ #ρ ≤ z ^ (E + 7) ∧ ProgramHard (lowRankProblem 𝒢 𝓛).adv (K ^ a) := by
  have z6 : 6 ≤ z := le_trans (Nat.le_add_left ..) large
  have up {x : ℕ} (h : x ≤ z ^ (2 * E + 3 * p + 4)) : x ≤ K := h.trans zK
  have two : 2 ≤ K := up (by poly)
  have := Gates.arith (L := K ^ 4) (2 ^ J) (by poly) (by poly)
  have digits : J ≤ z := (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans (by poly) Kz)
  have cube : 2 ^ E ≤ z := le_trans (Nat.le_add_right ..) large
  have dimension : E ≤ z := Nat.lt_two_pow_self.le.trans cube
  have points : #(Fin E → Fin z) ≤ z ^ E := by simp
  have centres : #(Fin E → Fin (2 * z)) ≤ z ^ (E + 1) := by simp only [Fintype.card_fun, Fintype.card_fin, mul_pow]; poly
  have side : z ^ (E + p) = #((Fin E → Fin z) × Fin (z ^ p)) := by simp [pow_add]
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le (rows.trans side.le)
  obtain ⟨col⟩ := Function.Embedding.nonempty_of_card_le (columns.trans side.le)
  -- LPN gives equations modulo `2 ^ J` with about `J` errors in each tile.
  have unknowns : (0 : ℝ) < ((z ^ p) ^ 3 : ℕ) := Nat.cast_pos.2 (Nat.pow_pos (Nat.pow_pos (by omega)))
  have hk : (z ^ p) ^ 3 ≤ K := up (by poly)
  have entries : #(((Fin E → Fin z) × (Fin E → Fin z)) × Fin (z ^ p) × Fin (z ^ p)) ≤ K := up (by poly)
  have level : K ≤ K ^ (a + 400) := by poly
  have sparse := sparseNoise_hard (K := K ^ (a + 400)) _
    (ProgramHard.equations_mono lpn (entries.trans (Fintype.card_fin K).ge) le_rfl (by positivity) (by poly)) rfl pos
    (two.trans level) (hQ.trans level) (entries.trans level) (by poly)
  have rate := sparseNoise_rate (Q := 2 ^ J) (J := J) (sparseEntry (ZMod 2) ((z ^ p : ℕ) / ((z ^ p) ^ 3 : ℕ)))
  rw [pr_sparseEntry (by positivity) ((div_le_one unknowns).2 (Nat.cast_le.2 (Nat.le_self_pow (by omega) _)))] at rate
  generalize sparseNoise _ (2 ^ J) J = ψ at sparse rate
  have expected : ((z ^ p : ℕ) : ℝ) ^ 2 * ψ.pr (· ≠ 0) ≤ J := by
    refine (mul_le_mul_of_nonneg_left rate (by positivity)).trans_eq ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff unknowns.ne']
    push_cast; ring
  -- So the errors may as well be a tiling by products with the inner dimension `z ^ 2`.
  obtain ⟨φ, close⟩ := exists_tiling (ι := (Fin E → Fin z) × (Fin E → Fin z)) (β := Fin (z ^ p)) (l := z * z) ψ (by
    have : 6 * (J : ℝ) ≤ (z * z : ℕ) := by exact_mod_cast Nat.mul_le_mul z6 digits
    rw [Fintype.card_fin]; linarith)
  have negligible := mul_half_pow_le (F := #((Fin E → Fin z) × (Fin E → Fin z))) (L := K ^ (a + 400)) (z := z * z) (by positivity)
    (((Nat.mul_le_mul_right _ (up (by poly))).trans (by poly)).trans (Kz.trans (Nat.pow_le_pow_right two_pos z.le_mul_self)))
  have equations : ProgramHard (uniformEquations _ _ (Fin ((z ^ p) ^ 3)) (tiled <$> φ)).adv (K ^ (a + 300)) :=
    Alike.trans (a := a + 300) (.mixture _ fun _ => .mixture _ fun _ => .of_close (close.bind_left _) negligible) sparse
  have packed := packedNoise_hard row col (spheres_ordered E z) equations two (up (by poly)) (up (by poly)) (up (by poly))
    (up (by poly)) (up (by poly)) (up (by poly))
  refine ⟨_, _, _, _, _, _, ?_, ?_, packed⟩ <;> poly

end DecodingToLWE.MoreRows
