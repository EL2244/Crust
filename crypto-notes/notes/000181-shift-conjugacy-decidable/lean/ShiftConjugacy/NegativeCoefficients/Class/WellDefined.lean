import ShiftConjugacy.NegativeCoefficients.Room
/-!
The class χ of a hub with coefficients of either sign. To double the matrix, we need entrances to the hub and exits from
it, short enough for the negative edges among the satellites. Since the satellite matrix is invertible over 𝒪, moves at
the hub can bring its edges as near as we like to any that we ask for. So χ is defined by moving them into such a place
and doubling.

The work is to show that the result does not depend on the place (`doublingClass_eq`). Then moves at the hub keep χ by
its definition.
-/
namespace ShiftConjugacy.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {f : Series} {τ ι : Type} [Fintype ι] [DecidableEq ι] (P : Room f)

/-! ## The definition -/

/-- The total weight of the first returns that need not be loops at the hub. -/
def Room.δ : ℝ := P.γ * r ^ (P.p + P.p)

/-- The safety constant. It does not depend on the number of satellites. -/
def Room.c : ℝ := P.δ / 16 * (P.γ * r)

theorem Room.bound_pos (n : ℕ) : 0 < P.γ * r ^ n := mul_pos P.pos (r_pow_pos n)

theorem Room.δ_pos : 0 < P.δ := P.bound_pos _

theorem Room.δ_lt : P.δ < 1 := (mul_le_of_le_one_right P.pos.le (r_pow_le_one _)).trans_lt P.lt_one

theorem Room.c_pos : 0 < P.c := mul_pos (by linarith [P.δ_pos]) (mul_pos P.pos Radius.pos)

/-- The edges `a` on one side of the hub have norms at most `w`, and contain an edge of length `m j` for each satellite
j, up to a deficit that the room absorbs. -/
structure Side (w : ι → ℝ) (m : ι → ℕ) (a : ι → Series) : Prop where
  normLE : ∀ j, NormLE (a j) (w j)
  le : ∀ j, r ^ m j ≤ w j
  positivePart : ∀ j, PositivePartLE (X ^ m j - a j) (P.γ * r ^ (P.p + m j))

/-- The hub is ready to be doubled, with entrances of lengths `m'` and exits of lengths `m`. This takes the place of
membership in the paper's set Ω. -/
structure Placed (d : ℝ) (w : ι → ℝ) (m' m : ι → ℕ) (D : Hub ι) : Prop where
  mem : D.IsPolynomial
  acyclic : Acyclic D.W
  firstReturns : D.firstReturns = f
  /-- The edges at the hub are so light that the excursions through the satellites have weight at most `d`. -/
  small : ∃ B, 1 ≤ B ∧ B * ∑ j, w j ≤ d ∧ ∀ i j, NormLE (D.W⁻¹ i j) B
  a : Side P w m D.a
  b : Side P w m' D.b
  /-- The negative edges from i to j fit into the paths from i to j through the hub. -/
  fits : ∀ i j, PositivePartLE ((D.W - 1) i j) (P.γ * r ^ (m' i + m j))

/-- The class of N_{Y,Z} for the pair (Y, Z) of the room, with sufficiently many loops in Y. -/
def doublingClass (m' m : ι → ℕ) (D : Hub ι) (mark : Matrix τ (Option ι) Series) : Set (Marked τ) :=
  {T | ∀ᶠ n in atTop, T ∈ chainClass (doubling D.mat (P.Y m' n) (P.Z m)) (fromCols mark 0)}

/-- The class χ of a marked hub with coefficients of either sign: move the row and column of the hub into place, and
double. It is empty if they cannot be moved into place. A place uses only a quarter of the weight δ, so that two places
can be compared. -/
def signedClass (D : Hub ι) (mark : Matrix τ (Option ι) Series) : Set (Marked τ) :=
  {T | ∃ x y w m, VectorIn polys x ∧ VectorIn polys y ∧ Placed P (P.δ / 4) w m m (D.hubMove x y) ∧
    T ∈ doublingClass P m m (D.hubMove x y) (mark * hubCol y)}

variable {P} {D E : Hub ι} {w w' : ι → ℝ} {m m' n : ι → ℕ} {a x y : ι → Series}
    {mark mark' : Matrix τ (Option ι) Series}

theorem doublingClass_congr {n' : ι → ℕ} (h : ∀ᶠ k in atTop,
    Chain (doubling D.mat (P.Y m' k) (P.Z m)) (fromCols mark 0)
      (doubling E.mat (P.Y n' k) (P.Z n)) (fromCols mark' 0)) :
    doublingClass P m' m D mark = doublingClass P n' n E mark' :=
  Set.ext fun _ => eventually_congr (h.mono fun _ c => by rw [c.class_eq])

/-! ## A hub that is in place can be doubled -/

theorem Side.pos (h : Side P w m a) (j : ι) : 0 < w j := (r_pow_pos _).trans_le (h.le j)

theorem Side.mono (h : Side P w m a) (hw : ∀ j, w j ≤ w' j) : Side P w' m a :=
  ⟨fun j => (h.normLE j).mono (hw j), fun j => (h.le j).trans (hw j), h.positivePart⟩

theorem Placed.full (h : Placed P (P.δ / 4) w m' m D) : Placed P P.δ w m' m D :=
  { h with small := h.small.imp fun _ h => ⟨h.1, by linarith [h.2.1, P.δ_pos], h.2.2⟩ }

theorem Placed.sum_lt_one (h : Placed P P.δ w m' m D) : ∑ j, w j < 1 :=
  let ⟨_, one_le, light, _⟩ := h.small
  ((le_mul_of_one_le_left (sum_nonneg fun j _ => (h.a.pos j).le) one_le).trans light).trans_lt P.δ_lt

theorem Placed.weight_lt_one (h : Placed P P.δ w m' m D) (j : ι) : w j < 1 :=
  (single_le_sum (fun j _ => (h.a.pos j).le) (mem_univ j)).trans_lt h.sum_lt_one

theorem Side.length_pos (h : Side P w m a) (light : ∀ j, w j < 1) (j : ι) : 1 ≤ m j :=
  Nat.pos_of_ne_zero fun zero => (light j).not_ge (by simpa only [zero, pow_zero] using h.le j)

/-- Nearly all first returns are loops at the hub. -/
theorem Placed.excursions_small (h : Placed P P.δ w m' m D) : NormLE (f - D.h) P.δ := by
  obtain ⟨B, one_le, light, paths⟩ := h.small
  have nonneg : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => (h.a.pos j).le
  have excursions : NormLE (D.a ⬝ᵥ (D.W⁻¹ *ᵥ D.b)) (∑ i, w i * ∑ j, B * w j) :=
    normLE_sum fun i _ => (h.a.normLE i).mul (normLE_sum fun j _ => (paths i j).mul (h.b.normLE j))
  refine excursions.cast (by linear_combination D.firstReturns_eq - h.firstReturns) ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact (mul_le_of_le_one_left (mul_nonneg (by linarith) nonneg) h.sum_lt_one.le).trans light

/-- No edge at the hub has length 0. -/
theorem Placed.const_at_hub (h : Placed P P.δ w m' m D) :
    ∀ i, constantCoeff ((1 - D.mat) none i) = 0 ∧ constantCoeff ((1 - D.mat) i none) = 0 := by
  rw [D.one_sub_mat]
  rintro (_ | i)
  · simpa [P.const] using h.excursions_small.const P.δ_lt
  · exact ⟨(h.a.normLE i).const (h.weight_lt_one i), (h.b.normLE i).const (h.weight_lt_one i)⟩

theorem Placed.acyclic_mat (h : Placed P P.δ w m' m D) : Acyclic D.mat := by
  obtain ⟨ht, hd⟩ := h.acyclic
  refine ⟨fun i => i.elim 0 ht, ?_⟩
  rintro (_ | i) j hij
  · exact (h.const_at_hub j).1
  · cases j; exacts [(h.const_at_hub _).2, by rw [D.one_sub_mat]; exact hd i _ hij]

/-- The room absorbs the deficits in the loops, the exits, the entrances and the satellites. -/
theorem Placed.suitable (h : Placed P P.δ w m' m D) : ∀ᶠ n in atTop, Suitable D.mat (P.Y m' n) (P.Z m) := by
  obtain ⟨_, _, _, hW⟩ := h.mem
  have := P.edges.mem
  filter_upwards [
    P.absorbs_geomSum (by rw [two_mul]; mem) (h.excursions_small.positivePart.of_le (sub_le_sub_right P.le _)),
    eventually_all.2 fun j => P.absorbs_geomSum (by mem) (h.a.positivePart j),
    eventually_all.2 fun j => P.absorbs_geomSum (by mem) (h.b.positivePart j),
    eventually_all.2 fun i => eventually_all.2 fun j => P.absorbs_geomSum (hW.sub .one i j) (h.fits i j)]
    with n loops exits entrances satellites
  exact P.suitable h.mem h.acyclic_mat (h.a.length_pos h.weight_lt_one) (h.b.length_pos h.weight_lt_one)
    loops exits entrances satellites

/-- **Proposition 6.1(a).** A move between two hubs that are in the same place keeps the class. -/
theorem doublingClass_move {Q : SeriesMatrix (Option ι)} (h : Placed P P.δ w m' m D) (h' : Placed P P.δ w m' m E)
    (hl : DifferByMove D.mat E.mat Q) : doublingClass P m' m D mark = doublingClass P m' m E (mark * Q) :=
  doublingClass_congr ((h.suitable.and h'.suitable).mono fun _ h => h.1.move h.2 hl mark)

/-- The class is kept by a pair of moves at the hub that keep the entrances and exits, followed by a change to shorter
entrances and exits. -/
theorem doublingClass_hubMove (h : Placed P P.δ w m m D) (hn : ∀ j, n j ≤ m j) (hx : VectorIn polys x)
    (hy : VectorIn polys y) (hE : E = D.hubMove x y)
    (old : Side P w m E.a ∧ Side P w m E.b) (new : Side P w n E.a ∧ Side P w n E.b) :
    doublingClass P m m D mark = doublingClass P n n E (mark * hubCol y) := by
  subst hE
  have returns (y) := (Hub.firstReturns_hubMove h.acyclic.unit x y).trans h.firstReturns
  have fits (i j k) (hk : k ≤ m i + m j) := (h.fits i j).mono (mul_le_mul_of_nonneg_left (r_pow_anti hk) P.pos.le)
  have row : Placed P P.δ w m m (D.hubMove x 0) :=
    ⟨h.mem.hubMove hx .zero, h.acyclic, returns _, h.small, old.1, by simpa [Hub.hubMove] using h.b, h.fits⟩
  have col : Placed P P.δ w m m (D.hubMove x y) :=
    ⟨h.mem.hubMove hx hy, h.acyclic, returns _, h.small, old.1, old.2, h.fits⟩
  have entrances : Placed P P.δ w n m (D.hubMove x y) :=
    { col with b := new.2, fits := fun i j => fits i j _ (Nat.add_le_add_right (hn i) _) }
  have exits : Placed P P.δ w n n (D.hubMove x y) :=
    { entrances with a := new.1, fits := fun i j => fits i j _ (Nat.add_le_add (hn i) (hn j)) }
  rw [doublingClass_move h row (D.move_row hx), doublingClass_move row col (D.move_col x hy), Matrix.mul_one]
  refine doublingClass_congr ?_
  filter_upwards [col.suitable, entrances.suitable, exits.suitable] with k first second third
  exact (first.change_y second _).trans (second.change_z third _)

/-! ## Moving the edges at the hub into place -/

/-- Convergence of each entry. -/
def VectorConverges (u : ℕ → ι → Series) (a : ι → Series) : Prop := ∀ j, Converges atTop (u · j) (a j)

theorem VectorConverges.vecMul {u : ℕ → ι → Series} {M : SeriesMatrix ι} (h : VectorConverges u a) (hM : MatrixIn 𝒪 M) :
    VectorConverges (u · ᵥ* M) (a ᵥ* M) :=
  fun j => converges_sum fun i _ => (h i).mul (converges_const (hM i j))

theorem VectorConverges.mulVec {u : ℕ → ι → Series} {M : SeriesMatrix ι} (h : VectorConverges u a) (hM : MatrixIn 𝒪 M) :
    VectorConverges (M *ᵥ u ·) (M *ᵥ a) := by
  simpa only [vecMul_transpose] using h.vecMul hM.transpose

theorem converges_truncateVec (h : VectorIn 𝒪 a) : VectorConverges (truncateVec · a) a :=
  fun j => converges_truncate (h j)

theorem VectorConverges.const_sub {u : ℕ → ι → Series} (h : VectorConverges u a) (hx : VectorIn 𝒪 x) :
    VectorConverges (x - u ·) (x - a) :=
  fun j => (converges_const (hx j)).sub (h j)

/-- Moves at the hub bring its edges near any targets `s` and `t`. The move (a - s) W⁻¹ would reach `s` exactly, and its
truncations are polynomial. -/
theorem hubMoves_approach {s t : ι → Series} (hD : D.IsPolynomial) (hA : Acyclic D.W) (hV : MatrixIn 𝒪 D.W⁻¹)
    (hs : VectorIn 𝒪 s) (ht : VectorIn 𝒪 t) :
    ∃ x y : ℕ → ι → Series, (∀ k, VectorIn polys (x k)) ∧ (∀ k, VectorIn polys (y k)) ∧
      VectorConverges (fun k => (D.hubMove (x k) (y k)).a) s ∧
      VectorConverges (fun k => (D.hubMove (x k) (y k)).b) t := by
  have h1 := ((converges_truncateVec ((hD.a.to𝒪.sub hs).vecMul hV)).vecMul hD.W.to𝒪).const_sub hD.a.to𝒪
  have h2 := ((converges_truncateVec (hV.mulVec (hD.b.to𝒪.sub ht))).mulVec hD.W.to𝒪).const_sub hD.b.to𝒪
  rw [vecMul_vecMul, hA.inv_mul, vecMul_one, sub_sub_cancel] at h1
  rw [mulVec_mulVec, hA.mul_inv, one_mulVec, sub_sub_cancel] at h2
  exact ⟨_, _, fun _ => truncateVec_polys _ _, fun _ => truncateVec_polys _ _, h1, h2⟩

theorem r_pow_le {z : Series} {k : ℕ} {v : ℝ} (h : X ^ k ≤ z) (hb : NormLE z v) : r ^ k ≤ v := by
  simpa using (hb.positivePart.of_le h) k

/-- Edges that approach light targets with an edge of each length `m j` are eventually in place. -/
theorem VectorConverges.side (P : Room f) {u : ℕ → ι → Series} {v : ι → ℝ} (hu : VectorConverges u a)
    (h : ∀ j, X ^ m j ≤ a j ∧ NormLE (a j) (v j))
    (hv : ∀ j, v j < w j) : ∀ᶠ k in atTop, Side P w m (u k) := by
  filter_upwards [eventually_all.2 fun j => (hu j).normLE (h j).2 (hv j),
    eventually_all.2 fun j => (hu j).near _ (P.bound_pos (P.p + m j))] with k h1 h2
  exact ⟨h1, fun j => (r_pow_le (h j).1 (h j).2).trans (hv j).le,
    fun j => (h2 j).neg.positivePart.of_le (by rw [neg_sub]; exact sub_le_sub_right (h j).1 _)⟩

/-! ## The place does not matter -/

/-- Two places together, with as much again to spare, are still light enough. -/
theorem Placed.small_together (h : Placed P (P.δ / 4) w m m D) (h' : Placed P (P.δ / 4) w' m' m' (D.hubMove x y)) :
    ∃ B, 1 ≤ B ∧ B * ∑ j, 2 * (w j + w' j) ≤ P.δ ∧ ∀ i j, NormLE (D.W⁻¹ i j) B := by
  obtain ⟨B, one_le, light, paths⟩ := h.small
  obtain ⟨B', one_le', light', paths'⟩ := h'.small
  have nonneg : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => (h.a.pos j).le
  have nonneg' : 0 ≤ ∑ j, w' j := sum_nonneg fun j _ => (h'.a.pos j).le
  rw [← Finset.mul_sum, sum_add_distrib]
  rcases le_total B B' with le | le
  · exact ⟨B, one_le, by linarith [mul_le_mul_of_nonneg_right le nonneg'], paths⟩
  · exact ⟨B', one_le', by linarith [mul_le_mul_of_nonneg_right le nonneg], paths'⟩

/-- **Two ways of placing a hub give the same class.** From both, move to a hub that has the entrances and exits of
both, and there change to the shorter of each pair. -/
theorem doublingClass_eq (h : Placed P (P.δ / 4) w m m D) (h' : Placed P (P.δ / 4) w' m' m' (D.hubMove x y))
    (hx : VectorIn polys x) (hy : VectorIn polys y) :
    doublingClass P m m D mark = doublingClass P m' m' (D.hubMove x y) (mark * hubCol y) := by
  have small := h.small_together h'
  have le (j) : w j ≤ 2 * (w j + w' j) := by linarith [h.a.pos j, h'.a.pos j]
  have le' (j) : w' j ≤ 2 * (w j + w' j) := by linarith [h.a.pos j, h'.a.pos j]
  have slack (j) : r ^ m j + r ^ m' j < 2 * (w j + w' j) := by linarith [h.a.pos j, h'.a.pos j, h.a.le j, h'.a.le j]
  -- The moves `u k` and `v k` bring the edges at the hub near t^m + t^m'.
  have both (j) := (normLE_X_pow (R := ℤ) (m j)).add (normLE_X_pow (m' j))
  obtain ⟨u, v, hu, hv, exits, entrances⟩ := hubMoves_approach h.mem h.acyclic
    (let ⟨_, _, _, paths⟩ := small; fun i j => (paths i j).mem) (fun j => (both j).mem) fun j => (both j).mem
  have placed (n : ι → ℕ) (hn : ∀ j, n j = m j ∨ n j = m' j) :=
    have contains (j) : (X ^ n j : Series) ≤ X ^ m j + X ^ m' j := by rcases hn j with h | h <;> simp [h]
    (exits.side P (fun j => ⟨contains j, both j⟩) slack).and (entrances.side P (fun j => ⟨contains j, both j⟩) slack)
  obtain ⟨k, first, second, shorter⟩ := ((placed m fun _ => .inl rfl).and <| (placed m' fun _ => .inr rfl).and <|
    placed (fun j => min (m j) (m' j)) fun _ => min_choice _ _).exists
  rw [doublingClass_hubMove { h with small, a := h.a.mono le, b := h.b.mono le }
      (fun j => min_le_left (m j) (m' j)) (hu k) (hv k) rfl first shorter,
    doublingClass_hubMove (D := D.hubMove x y) { h' with small, a := h'.a.mono le', b := h'.b.mono le' }
      (fun j => min_le_right (m j) (m' j)) ((hu k).sub hx) ((hv k).sub hy) (by simp [Hub.hubMove_hubMove])
      second shorter,
    Matrix.mul_assoc, hubCol_mul, add_sub_cancel]

/-- So χ can be computed in any place. -/
theorem Placed.class_eq (h : Placed P (P.δ / 4) w m m D) : signedClass P D mark = doublingClass P m m D mark :=
  Set.ext fun _ => ⟨fun ⟨_, _, _, _, hx, hy, h', hc⟩ => by rwa [doublingClass_eq h h' hx hy],
    fun hc => ⟨0, 0, w, m, .zero, .zero, by rw [Hub.hubMove_zero, hubCol_zero, Matrix.mul_one]; exact ⟨h, hc⟩⟩⟩

/-- Moves at the hub keep the class. -/
theorem class_hubMove (P : Room f) (D : Hub ι) (mark : Matrix τ (Option ι) Series) (hx : VectorIn polys x)
    (hy : VectorIn polys y) :
    signedClass P (D.hubMove x y) (mark * hubCol y) = signedClass P D mark := Set.ext fun _ =>
  ⟨fun ⟨_, _, w, m, hx', hy', h⟩ =>
    ⟨_, _, w, m, hx.add hx', hy.add hy', by rwa [← Hub.hubMove_hubMove, ← hubCol_mul, ← Matrix.mul_assoc]⟩,
    fun ⟨_, _, w, m, hx', hy', h⟩ => ⟨_, _, w, m, hx'.sub hx, hy'.sub hy,
      by simpa [Hub.hubMove_hubMove, Matrix.mul_assoc, hubCol_mul] using h⟩⟩

/-- They may also be made before words act on the satellites. -/
theorem class_hubMove_act {A B : SeriesMatrix ι} (hx : VectorIn polys x) (hy : VectorIn polys y) (hA : Word polys A)
    (hB : Word polys B) :
    signedClass P ((D.hubMove x y).act A B) (mark * hubCol y * onSatellites B) =
    signedClass P (D.act A B) (mark * onSatellites B) := by
  rw [Hub.act_hubMove _ _ _ hA hB, mul_hubCol_mul_onSatellites hB,
    class_hubMove P _ _ (hx.vecMul hA.inv.matrixIn) (hB.inv.matrixIn.mulVec hy)]

/-- The class depends on the marks only as elements of the module. -/
theorem class_congr (P : Room f) (c : mark ≡ mark' [ROWS D.mat]) : signedClass P D mark = signedClass P D mark' := by
  have same {x y w m} (hx : VectorIn polys x) (h : Placed P (P.δ / 4) w m m (D.hubMove x y)) :=
    doublingClass_congr (h.full.suitable.mono fun _ s => s.change_mark (c.hubMove hx y))
  exact Set.ext fun _ => ⟨fun ⟨x, y, w, m, hx, hy, h, hc⟩ => ⟨x, y, w, m, hx, hy, h, same hx h ▸ hc⟩,
    fun ⟨x, y, w, m, hx, hy, h, hc⟩ => ⟨x, y, w, m, hx, hy, h, same hx h ▸ hc⟩⟩

end
end ShiftConjugacy.Signed
