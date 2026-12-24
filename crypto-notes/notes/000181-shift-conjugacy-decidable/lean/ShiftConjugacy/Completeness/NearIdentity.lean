import ShiftConjugacy.NegativeCoefficients.Class.SafeLetters
import ShiftConjugacy.ClosedWords.Preserving
import ShiftConjugacy.Words.Rotations
/-!
# A closed word acts on the doubled graph

The class χ is defined through a graph of twice the size. For a late term V of a closed word, one doubling serves both
before and after V acts. The two doubled graphs then differ by V itself, acting on the second copy of the satellites,
and by letters that are divisible by a high power of t. So the residues of V are those of a passage between two graphs.
-/
namespace ShiftConjugacy.Signed
open PowerSeries Matrix Finset Filter WordGroups
variable [Radius] {f : Series} {τ ι : Type} [Fintype ι] [DecidableEq ι] (P : Room f) {D : Hub ι} {U : Matrix ι ι 𝒮}

/-- The same moves at the hub put it in place before and after a late term of a closed word acts. -/
theorem eventually_placed (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hW : Frame D.W) (hU : Closed U) :
    ∀ᶠ n in atTop, ∃ x y w m, VectorIn polys x ∧ VectorIn polys y ∧ Placed P (P.δ / 4) w m m (D.hubMove x y) ∧
      Placed P (P.δ / 4) w m m ((D.hubMove x y).act (U.map (𝒮.term n)) 1) := by
  -- Choose the lengths of the edges at the hub, with a margin η.
  obtain ⟨B, ω, hB, hω, hc, -, near, -⟩ := hW.safe hW (zero_mem _) P.c_pos
  obtain ⟨η, hη, hc⟩ := safe_room hc
  have hB' : 1 ≤ B + η := by linarith
  obtain ⟨m, fits, small⟩ := exists_hub_lengths hB' (fun i => add_nonneg (hω i) hη.le) hc
  have small : (B + η) * ∑ l, (r ^ m l + r ^ m l) ≤ P.δ / 4 := by
    have : (B + η) * ∑ l, r ^ m l ≤ (B + η) ^ 2 * ∑ l, r ^ m l :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sum_nonneg fun l _ => (r_pow_pos _).le)
    rw [sum_add_distrib]; linarith [P.δ_pos]
  -- Moves bring the row and the column of the hub near these edges. The word tends to I, so it keeps them near.
  have target : VectorIn 𝒪 fun l => (X ^ m l : Series) := fun l => pow_mem X_mem_𝒪 _
  have side {u : ℕ → ι → Series} (h : VectorConverges u fun l => X ^ m l) :=
    h.side P (fun l => ⟨le_rfl, normLE_X_pow (m l)⟩) fun l => lt_add_of_pos_left _ (r_pow_pos (m l))
  obtain ⟨x, y, hx, hy, ca, cb⟩ := hubMoves_approach hD hW.acyclic hW.inv target target
  have cb' : VectorConverges (fun n => U.map (𝒮.term n) *ᵥ (D.hubMove (x n) (y n)).b)
      (U.map 𝒮.lim *ᵥ fun l => X ^ m l) :=
    fun i => converges_sum fun j _ => (U i j).conv.mul (cb j)
  rw [hU.lim, one_mulVec] at cb'
  filter_upwards [side ca, side cb, side cb',
    (convergesWithInverse_frame (l := (atTop : Filter ℕ)) hW).nearlyNonneg near hω hη,
    ((convergesWithInverse_word hU.word).mul (convergesWithInverse_frame hW)).nearlyNonneg (B := B)
      (by rwa [hU.lim, one_mul]) hω hη]
    with n sa sb sb' before after
  have w := word_term hU.word n
  have placed : Placed P (P.δ / 4) _ m m (D.hubMove (x n) (y n)) := ⟨hD.hubMove (hx n) (hy n), hW.acyclic,
    (Hub.firstReturns_hubMove hW.acyclic.unit _ _).trans hf, ⟨_, hB', small, before.inv⟩, sa, sb,
    fun i j => (before.positivePart i j).mono (fits i j)⟩
  rw [← mul_one (_ * D.W)] at after
  rw [← vecMul_one (Hub.a _)] at sa
  exact ⟨_, _, _, m, hx n, hy n, placed, placed.mem.act w .one, after.acyclic,
    (Hub.firstReturns_act w .one).trans placed.firstReturns,
    ⟨_, hB', small, after.inv⟩, sa, sb', fun i j => (after.positivePart i j).mono (fits i j)⟩

/-- A hub that is in place has no edges of length 0. -/
theorem Placed.const {P : Room f} {w : ι → ℝ} {m : ι → ℕ} (h : Placed P (P.δ / 4) w m m D)
    (hW : ∀ i j, constantCoeff ((1 - D.W) i j) = 0) :
    ∀ i j, constantCoeff ((1 - D.mat) i j) = 0
  | none, j => (h.full.const_at_hub j).1
  | some i, none => (h.full.const_at_hub _).2
  | some i, some j => by rw [D.one_sub_mat]; exact hW i j

/-- The place of the satellites in the second half of the doubled graph. -/
def secondCopy (ι : Type) : ι ↪ Option ι ⊕ Option ι := Function.Embedding.some.trans .inr

/-- **Doubling turns the action of a late term of `U` into the action of the same matrix on a graph**, followed by
letters that are divisible by t^q. -/
theorem class_near_identity (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hW : Frame D.W) (plain : Plain D.W)
    (hU : Closed U) (mark : Matrix τ (Option ι) Series) (q : ℕ) : ∀ᶠ n in atTop,
    ∃ (N L : SeriesMatrix (Option ι ⊕ Option ι)) (m : Matrix τ (Option ι ⊕ Option ι) Series),
      WordWith (fun a => a ∈ polys ∧ X ^ q ∣ a) L ∧ Plain N ∧ Plain (L * pad (secondCopy ι) (U.map (𝒮.term n)) * N) ∧
      signedClass P D mark = chainClass N m ∧
      signedClass P (D.act (U.map (𝒮.term n)) 1) mark =
        chainClass (L * pad (secondCopy ι) (U.map (𝒮.term n)) * N) m := by
  have convU := convergesWithInverse_word hU.word
  have convW := convU.mul (convergesWithInverse_frame hW)
  rw [hU.lim] at convU convW
  filter_upwards [eventually_placed P hD hf hW hU,
    eventually_all.2 fun i => eventually_all.2 fun j => ((convU.val i j).dvd q).and ((convW.val i j).dvd 1)]
    with n ⟨x, y, w, m, hx, hy, before, after⟩ near
  have wV := word_term hU.word n
  generalize U.map (𝒮.term n) = V at after near wV
  obtain ⟨k, hk⟩ := eventually_atTop.1 (before.full.suitable.and after.full.suitable)
  -- The standard pair at one late time serves for both classes.
  have late {E : Hub ι} (h : Placed P (P.δ / 4) w m m E) (s : Suitable E.mat (P.Y m k) (P.Z m))
      (mark : Matrix τ (Option ι) Series) :
      signedClass P E mark = chainClass (doubling E.mat (P.Y m k) (P.Z m)) (fromCols mark 0) :=
    h.class_eq.trans (Set.ext fun _ => (eventually_congr (h.full.suitable.mono fun _ s' => by
      rw [(s'.change_y s mark).class_eq])).trans eventually_const)
  obtain ⟨s, s'⟩ := hk k le_rfl
  obtain ⟨plainN, chain⟩ := s.plain (before.const plain.const) (mark * hubCol y)
  obtain ⟨plainN', chain'⟩ := s'.plain (after.const fun i j => by
    have same := const_of_dvd (near i j).2 le_rfl
    have zero := plain.const i j
    simp only [Hub.act, Hub.hubMove, mul_one, one_mul, Matrix.sub_apply, map_sub] at same zero ⊢
    omega) (mark * hubCol y)
  -- Doubling commutes with V up to a lower triangular factor, whose corner is a multiple of V - I.
  have classes := (late after s' _).trans chain'.class_eq
  rw [Hub.mat_act, onSatellites_one, mul_one, doubling_mul, onSatellites, ← pad_some, pad_pad, ← secondCopy,
    mul_assoc (_ * pad _ _)] at plainN' classes
  refine ⟨_, _, _, (separated_lower _).word ?_, plainN, plainN',
    by rw [← class_hubMove P D mark hx hy, late before s, chain.class_eq], ?_⟩
  · rintro (i | i) (j | j) <;> try exact ⟨zero_mem _, dvd_zero _⟩
    refine ⟨((wV.matrixIn.pad _).sub .one).mul (MatrixIn.one.sub s.y_polys) i j, dvd_dot (fun l => ?_) _⟩
    rw [← neg_sub]
    exact (one_sub_pad_all (p := (X ^ q ∣ ·)) (dvd_zero _) (fun i j => dvd_sub_comm.1 (near i j).1) _ i l).neg_right
  · have same := class_hubMove_act (P := P) (D := D) (mark := mark) hx hy wV .one
    simp only [onSatellites_one, Matrix.mul_one] at same
    exact same.symm.trans classes

end ShiftConjugacy.Signed
