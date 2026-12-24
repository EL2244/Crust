import RigidMatrices.Claims.Membership

/-!
# Computing over the large field

A program works on a matrix over the large field through the matrix of functions that represents it. Sums and products
with the fixed matrices of the rank-metric code are exact. A general product leaves an error of low rank in each
coefficient matrix, and the result need not even be a matrix of functions. But if it is claimed to be one, with value
zero, then the true matrix of values has low rank.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries RankCode

variable {K α : Type} [Field K] [Fintype K] {κ : Constants K} {P P' : Run κ α → Prop} {e : Run κ α → ℕ} {j j' : ℕ}
  {y y' : ∀ r : Run κ α, Square r.N r.L}

/-- Under the promise `P`, the program computes a representation of `y` of level `j`, up to errors of rank `O(e)`. -/
def Approximated (P : Run κ α → Prop) (e : Run κ α → ℕ) (j : ℕ) (y : ∀ r : Run κ α, Square r.N r.L) : Prop :=
  ∃ F C, Computed F ∧ ∀ r, P r → ∃ H, Represents r.jets j κ.precision H (y r) ∧ LowRank κ.precision (C * e r) (F r - H)

/-- An exact representation is an approximation. -/
theorem Computed.approximated {F : Quantity κ α} (h : Computed F)
    (jets : ∀ r, P r → Represents r.jets j κ.precision (F r) (y r)) : Approximated P e j y :=
  ⟨F, 0, h, fun r p => ⟨F r, jets r p, (sub_self (F r)).symm ▸ .zero⟩⟩

/-- **A short claim is promise enough.** The Frobenius map raises its precision, and shortening restores its level. The
values are raised to a power, which does not change whether they are zero. -/
theorem Computed.exists_value {F : Quantity κ α} (h : Computed F) (promise : ∀ r, P r → ∃ y, r.HasValue (F r) y) :
    ∃ y, (∀ e, Approximated P e κ.σ.level y) ∧ ∀ r, P r → (r.HasValue (F r) 0 ↔ y r = 0) := by
  have sizes := κ.sizes
  have room := κ.frobenius_le
  have large : κ.precision < Fintype.card K ^ κ.precision := Nat.lt_pow_self Fintype.one_lt_card
  generalize hq : Fintype.card K ^ κ.precision = q at room large
  have : q ≤ q * κ.σ.slack := Nat.le_mul_of_pos_right q sizes.1
  have split := mul_add q κ.σ.level κ.σ.slack
  choose! z hz using promise
  obtain ⟨G, hG, same⟩ := (h.rearrange (· ^ q) (q ∣ ·) (· / q) (coeff_pow_card hq.symm)).shorten
    (Nat.le_mul_of_pos_left (n := q) _ (by omega)) (split ▸ room)
  refine ⟨fun r => (z r).map (· ^ q), fun e => hG.approximated fun r p => ((same r _).1 fun u v => ?_).mono (by omega),
    fun r p => ?_⟩
  · exact split ▸ (hz r p u v).frobenius hq.symm (by omega) room
  · trans z r = 0
    · exact ⟨fun zero => (hz r p).unique zero (by omega), fun zero => zero ▸ hz r p⟩
    · simp only [← Matrix.ext_iff, Matrix.map_apply, Matrix.zero_apply, pow_eq_zero_iff (show q ≠ 0 by omega)]

namespace Approximated

theorem congr (h : Approximated P e j y) (same : ∀ r, y' r = y r) : Approximated P e j y' := funext same ▸ h

theorem zero (room : j ≤ κ.length) : Approximated P e j fun _ => 0 :=
  Computed.zero.approximated fun _ _ _ _ => .zero room κ.precision_le

theorem add (h : Approximated P e j y) (h' : Approximated P e j y') : Approximated P e j fun r => y r + y' r := by
  obtain ⟨F, C, hF, h⟩ := h
  obtain ⟨F', C', hF', h'⟩ := h'
  refine ⟨_, C + C', hF.add hF', fun r p => ?_⟩
  obtain ⟨H, jets, low⟩ := h r p
  obtain ⟨H', jets', low'⟩ := h' r p
  exact ⟨H + H', fun u v => (jets u v).add (jets' u v), by simpa only [add_mul, add_sub_add_comm] using low.add low'⟩

theorem neg (h : Approximated P e j y) : Approximated P e j fun r => -y r := by
  obtain ⟨F, C, hF, h⟩ := h
  refine ⟨_, κ.precision * C, Computed.zero.sub hF, fun r p => ?_⟩
  obtain ⟨H, jets, low⟩ := h r p
  exact ⟨-H, fun u v => by simpa using (IsJet.zero (jets u v).level_le κ.precision_le).sub (jets u v),
    by simpa only [mul_assoc, neg_one_mul, zero_sub, neg_sub_neg, neg_sub] using low.mul_left (-1)⟩

theorem sum {ι : Type} {y : ι → ∀ r : Run κ α, Square r.N r.L} (I : Finset ι) (h : ∀ i ∈ I, Approximated P e j (y i))
    (room : j ≤ κ.length) : Approximated P e j fun r => ∑ i ∈ I, y i r :=
  (sum_induction y (Approximated P e j) (fun _ _ => add) (zero room) h).congr fun r => (Finset.sum_apply r I y).symm

/-- The level may be raised. -/
theorem raise (h : Approximated P e j y) (le : j ≤ j') (room : j' ≤ κ.length) : Approximated P e j' y := by
  obtain ⟨F, C, hF, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨_, κ.precision * C, hF.pad d, fun r p => ?_⟩
  obtain ⟨H, jets, low⟩ := h r p
  obtain ⟨D, pad⟩ : ∃ D : Square r.N (Series K r.n),
      ∀ A : Square r.N (Series K r.n), (A.map fun f : Series K r.n => X ^ d * f) = D * A :=
    ⟨.diagonal fun _ => X ^ d, fun A => Matrix.ext fun u v => by rw [Matrix.diagonal_mul, Matrix.map_apply]⟩
  refine ⟨D * H, fun u v => ?_, by simpa only [pad, mul_assoc, Matrix.mul_sub] using low.mul_left D⟩
  rw [← pad, Matrix.map_apply]
  exact (jets u v).raise d room

variable {name : κ.Name} {c : ∀ r : Run κ α, Square r.N r.L}

/-- Multiplication on the left by a matrix from the tables, whose matrix of values is `c`. -/
theorem stored_mul (h : Approximated P e j y)
    (value : ∀ r : Run κ α, Represents r.jets κ.σ.full κ.length (stored r.tables name) (c r))
    (room : j + κ.σ.full ≤ κ.length) : Approximated P e (j + κ.σ.full) fun r => c r * y r := by
  obtain ⟨F, C, hF, h⟩ := h
  refine ⟨_, κ.precision * C, hF.stored_mul name, fun r p => ?_⟩
  obtain ⟨H, jets, low⟩ := h r p
  exact ⟨_, add_comm κ.σ.full j ▸ ((value r).mono κ.precision_le).mul jets (by omega),
    by simpa only [mul_assoc, Matrix.mul_sub] using low.mul_left (stored r.tables name)⟩

/-- The same on the right. -/
theorem mul_stored (h : Approximated P e j y)
    (value : ∀ r : Run κ α, Represents r.jets κ.σ.full κ.length (stored r.tables name) (c r))
    (room : j + κ.σ.full ≤ κ.length) : Approximated P e (j + κ.σ.full) fun r => y r * c r := by
  obtain ⟨F, C, hF, h⟩ := h
  refine ⟨_, κ.precision * C, hF.mul_stored name, fun r p => ?_⟩
  obtain ⟨H, jets, low⟩ := h r p
  exact ⟨_, jets.mul ((value r).mono κ.precision_le) room,
    by simpa only [mul_assoc, Matrix.sub_mul] using low.mul_right (stored r.tables name)⟩

/-- A product of sparse factors is applied one factor at a time, on either side. -/
theorem factors_mul (h : Approximated P e j y) {d : ℕ} (f : Fin d → κ.Factor) (room : j + d * κ.σ.full ≤ κ.length) :
    (Approximated P e (j + d * κ.σ.full) fun r => (List.ofFn fun i => r.setting.factor (f i)).prod * y r) ∧
      Approximated P e (j + d * κ.σ.full) fun r => y r * (List.ofFn fun i => r.setting.factor (f i)).prod := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.succ_mul, ← add_assoc] at room ⊢
    constructor
    · refine ((ih (f ·.succ) (by omega)).1.stored_mul (·.setting.explains.factors (f 0)) room).congr fun r => ?_
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc]
    · refine ((ih (f ·.castSucc) (by omega)).2.mul_stored (·.setting.explains.factors (f (.last d))) room).congr
        fun r => ?_
      rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton, Matrix.mul_assoc]

/-- A block of a fixed matrix is a sum of such products. This is the counterpart of the paper's conjugation of jets. -/
theorem fixed_mul (h : Approximated P e j y) (which : Fin 4) {a b : ℕ} (ha : a < κ.grid.size) (hb : b < κ.grid.size)
    (room : j + κ.stages * κ.σ.full ≤ κ.length) :
    (Approximated P e (j + κ.stages * κ.σ.full) fun r => block r.N (r.code.fixed which) a b * y r) ∧
      Approximated P e (j + κ.stages * κ.σ.full) fun r => y r * block r.N (r.code.fixed which) a b := by
  obtain ⟨c, blocks⟩ : ∃ c : κ.Block, ∀ r : Run κ α,
      block r.N (r.code.fixed which) a b = ∑ ε, (List.ofFn fun i => r.setting.factor (c, ε, i)).prod :=
    ⟨(which, ⟨a, ha⟩, ⟨b, hb⟩), fun r => r.setting.explains.blocks (which, ⟨a, ha⟩, ⟨b, hb⟩)⟩
  simp only [blocks, sum_mul, mul_sum]
  exact ⟨.sum _ (fun ε _ => (h.factors_mul (c, ε, ·) room).1) room,
    .sum _ (fun ε _ => (h.factors_mul (c, ε, ·) room).2) room⟩

/-- The errors of the two factors add to the error of the multiplication. -/
theorem mul (h : Approximated P Run.error j y) (h' : Approximated P Run.error j' y') (room : j + j' ≤ κ.length) :
    Approximated P Run.error (j + j') fun r => y r * y' r := by
  obtain ⟨F, C, hF, h⟩ := h
  obtain ⟨F', C', hF', h'⟩ := h'
  obtain ⟨G, hG, close⟩ := hF.exists_product hF'
  refine ⟨G, κ.precision * (1 + C + C'), hG, fun r p => ?_⟩
  obtain ⟨H, jets, low⟩ := h r p
  obtain ⟨H', jets', low'⟩ := h' r p
  refine ⟨H * H', jets.mul jets' room, ?_⟩
  have := ((close r κ.precision).add (low.mul_right (F' r))).add (low'.mul_left H)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, sub_add_sub_cancel] at this
  exact this.mono le_rfl (le_of_eq (by ring))

/-- If there is no error, one claim shows that the matrix is zero. -/
theorem test_zero (h : Approximated P 0 j y) (room : j + κ.σ.slack ≤ κ.precision) :
    CostsUnder P (fun r => y r = 0) 1 := by
  obtain ⟨F, C, hF, h⟩ := h
  have value (r) (p : P r) : Represents r.jets j (j + κ.σ.slack) (F r) (y r) := fun u v =>
    let ⟨_, jets, low⟩ := h r p
    ((IsJet.congr_iff (LowRank.agree low u v)).2 (jets u v)).mono room
  exact (hF.costs_vanishing (room.trans κ.precision_le)).imp (fun r h => h.2 ▸ value r h.1)
    fun r zero p => (value r p).unique zero (Nat.lt_add_of_pos_right κ.σ.slack_pos)

/-- In general two claims show that its rank is low. Their number does not depend on the level. -/
theorem test_rank (h : Approximated P Run.error j y) (room : j + κ.σ.full + κ.σ.slack ≤ κ.precision) {D : ℕ}
    (pos : 0 < D) : ReducesUnder P (fun r => y r = 0) (fun r => (y r).rank ≤ r.N / D) 2 := by
  obtain ⟨F, C, hF, h⟩ := h
  have sizes := κ.sizes
  generalize hμ : j + κ.σ.full + κ.σ.slack = μ at room
  obtain ⟨Q, costs, same⟩ := hF.exists_steps (j := j) (μ := μ) 1 (by omega) (by omega) (by omega)
  refine (((hF.costs_vanishing (j := j) (by omega)).and costs).of_iff fun r => same r 0).imp_of_small (μ * μ * C * D)
    (fun r exact ⟨p, zero⟩ u v => ?_) fun r small claimed p => ?_
  all_goals obtain ⟨H, jets, low⟩ := h r p
  · rw [exact] at low
    exact zero ▸ ((IsJet.congr_iff (LowRank.agree low u v)).2 (jets u v)).mono room
  · have difference : Represents r.jets j μ (F r - H) (0 - y r) := fun u v => (claimed u v).sub ((jets u v).mono room)
    have := difference.rank_le (low.mono room le_rfl) (by omega) (by omega)
    rw [zero_sub, Matrix.rank_neg] at this
    exact this.trans ((Nat.le_div_iff_mul_le pos).2 (le_trans (le_of_eq (by ring)) small.le))

end Approximated

end RigidMatrices.Claims
