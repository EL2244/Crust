import Vrf.Lattice.Proof.Unpred.Steps
import Vrf.Lattice.Proof.Unpred.Draws
/-! # The chain of layers -/
noncomputable section
namespace Vrf.Lattice.Unpred
open Classical Common Vrf.Lattice.Streams Vrf.Math Vrf.Math.Negacyclic Vrf.Leftover Finset
open scoped ENNReal

theorem Below.le {a b n N : ℕ} (h : Below a b n N) (hb : b ≠ 0) : ((a : ℝ≥0∞) / b) ^ n ≤ 2⁻¹ ^ N := by
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simpa using fun h => absurd h hb) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast h
theorem taken_top (r : ℕ) : taken 64 r 64 = 64 := by
  rw [taken, filter_true_of_mem fun u hu => by rw [Nat.div_eq_of_lt (mem_range.1 hu), Nat.zero_mod], card_range]
theorem nonzero_of_not_agree {n : ℕ} {z z' : Vec n} (h : ¬ Agree4 z z') : Cosets.Nonzero (2 ^ 2) (z - z') := by
  simp only [Agree4, not_forall] at h
  obtain ⟨i, k, h⟩ := h
  exact ⟨i, k, fun d => h (Int.modEq_of_dvd d).symm⟩
variable {P : Params} {e : ℕ}
theorem stretch_eq (y : State P) (K : Head P) : y.stretch K = cut P.L2 y.2.2.2 (K.K2.phase (low y.1) (y.first K)) := by
  simp only [State.stretch, State.first, stretch, cut, Moves.digits_masked, pure_bind]; rfl
section
variable {K K' : Head P} (y : State P) (c : R) (z : Vec P.n2)
theorem first_congr (h : K.K1 = K'.K1) : y.first K = y.first K' := by simp only [State.first, h]
theorem stretch_congr (h : K.K1 = K'.K1) (h' : K.K2 = K'.K2) : y.stretch K = y.stretch K' := by
  rw [stretch_eq, stretch_eq, first_congr y h, h']
theorem fan3_congr (h : K.K3 = K'.K3) : fan3 K c z = fan3 K' c z := by rw [fan3, fan3, h]
theorem fan4_congr (h : K.K3 = K'.K3) (h' : K.K4 = K'.K4) : fan4 K c z = fan4 K' c z := by rw [fan4, fan4, fan3_congr c z h, h']
theorem fan5_congr (h : K.K3 = K'.K3) (h' : K.K4 = K'.K4) (h'' : K.K5 = K'.K5) : fan5 K c z = fan5 K' c z := by
  rw [fan5, fan5, fan4_congr c z h h', h'']
end
theorem pairs_link {β : Type} {μ : PMF β} {put} (a : Anew (sharedLaw P) μ put) {S c} {E B : Head P → State P → State P → Prop}
    {ε δ : ℝ≥0∞} (hB : pairs P S c B ≤ ε) (h : ∀ A y y', y.1 = c → y'.1 = c → ¬ B (.make A S) y y' →
      mean μ (fun M => ind (E (.make (put A M) S) y y')) ≤ δ) : pairs P S c E ≤ ε + δ :=
  (link a (E := fun A => E (.make A S)) (B := fun A => B (.make A S)) fun A y hy y' hy' =>
    h A y y' (withC_fst hy) (withC_fst hy')).trans (add_le_add hB le_rfl)
/-- Over the matrix that a stream gives, a chance grows by that of running out. -/
theorem drawn_le (hP : Long P) (he : e + 4 ≤ 3000) {q r n n' : ℕ} [NeZero q] (hu : (0, q, 256 * n' * n * r) ∈ uses P)
    {E : Mat r n n' → Prop} (h : mean (anyMat q r n n') (fun A => ind (E A)) ≤ 2⁻¹ ^ (e + 4)) :
    mean (matLaw P.stream q r n n') (fun A => ind (E A)) ≤ 2 * 2⁻¹ ^ (e + 4) :=
  (drawn _ _ _ _ _ _ fun _ => ind_le_one _).trans <| two_mul (_ : ℝ≥0∞) ▸ add_le_add h
    ((Main.sets.2 P hP _ hu).trans (pow_le_pow_right_of_le_one' (by simp) he))

namespace Margin
variable (h : Margin P e) (S : Secrets P) (c : Fin P.T → ℤ)
local notation "η" => (2⁻¹ : ℝ≥0∞) ^ (e + 4)
include h
theorem eq_of_stuck {n : ℕ} {z z' : Vec n} (hs : ∀ i k, |z i k - z' i k| ≤ P.p) (st : Stuck P z z') : z = z' :=
  by_contra fun ne => st (small _ _ 192 64 _ _ h.prime h.norm.1 le_rfl (sub_ne_zero.2 ne) hs)
theorem eq_of_range {n : ℕ} {z z' : Vec n} (hz : ∀ i k, 0 ≤ z i k ∧ z i k ≤ P.p) (hz' : ∀ i k, 0 ≤ z' i k ∧ z' i k ≤ P.p)
    (st : Stuck P z z') : z = z' :=
  h.eq_of_stuck (fun i k => by have := hz i k; have := hz' i k; rw [abs_le]; omega) st
theorem one : clash (withC P c) 1 (fun y y' => Agree4 y.2.1 y'.2.1) ≤ η :=
  (clash_z h.masks.1).trans (by simpa using h.shares.2.1.le (by omega))
theorem two : pairs P S c (fun K y y' => Agree4 (y.first K) (y'.first K)) ≤ 3 * η := by
  have : NeZero P.L1.q := ⟨(Nat.two_pow_pos _).ne'⟩
  have a : pairs P S c (fun _ y y' => Agree4 y.2.1 y'.2.1) ≤ η := mean_le _ fun _ _ => h.one c
  refine (pairs_link (redraw P).1 a (δ := 2 * η) fun A y y' hy hy' b => ?_).trans_eq (by ring)
  refine drawn_le h.long h.shares.1 (by simp [uses]) (le_trans ?_ (h.shares.2.2.1.le (Nat.two_pow_pos _).ne'))
  have := maskedStep P.L1 _ _ 2 _ _ _ _ y.2.2.1 y'.2.2.1 h.sized.even.2.2.1 h.sized.digits.2.2.1 h.digits.2.1
    (nonzero_of_not_agree b) (phases _ _ _ _ (P.L1.message S.s1) S.e1 S.s0 y.2.1 y'.2.1 (low c) 0).1
  rw [show (P.L1.B : ℤ) = 4 by simp [Masked.B, h.digits.1]] at this
  simp only [State.first, hy, hy', Head.make, Nat.cast_ofNat]
  exact this
theorem three : pairs P S c (fun K y y' => Stuck P (y.stretch K) (y'.stretch K)) ≤ 6 * η := by
  have : NeZero P.L2.q := ⟨(Nat.two_pow_pos _).ne'⟩
  have a : pairs P S c (fun K y y' => Agree P.L2.B (y.stretch K) (y'.stretch K)) ≤ 3 * η + 2 * η := by
    refine pairs_link (redraw P).2.1 (h.two S c) fun A y y' hy hy' b => ?_
    refine drawn_le h.long h.shares.1 (by simp [uses]) (le_trans ?_ (h.shares.2.2.2.1.le (Nat.two_pow_pos _).ne'))
    have := maskedStep P.L2 _ _ 2 _ _ _ _ y.2.2.2 y'.2.2.2 h.sized.even.2.2.2 h.sized.digits.2.2.2 h.digits.2.2
      (nonzero_of_not_agree b) (phases _ _ _ _ (P.L2.message S.s2) S.e2 S.s1 _ _ (low c) 0).1
    have e (y : State P) (M) : y.first (.make { A with A2 := M } S) = y.first (.make A S) := first_congr y rfl
    simp only [stretch_eq, hy, hy', e, Nat.cast_ofNat]
    exact this
  have b : 2 * mean (withC P c) (fun y => ind (Wide y)) ≤ η := by
    refine (mul_le_mul_right (wide_le (by have := h.masks.1; omega) h.masks.2.2.1) _).trans ?_
    rw [← mul_assoc, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), mul_comm (_ : ℝ≥0∞)⁻¹,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
    have := h.masks.2.2.2
    exact_mod_cast (by omega : 2 * (512 * P.n2) = 1024 * P.n2) ▸ this
  refine (mean_mono _ fun A _ => clash_le_bad (B := Wide) (E' := fun y y' => Agree P.L2.B (y.stretch (.make A S)) (y'.stretch (.make A S)))
    fun y y' w w' st => ?_).trans ((mean_add_const ..).trans_le ((add_le_add a b).trans_eq (by ring)))
  rw [h.eq_of_stuck (fun i k => ?_) st]
  · exact fun _ _ => rfl
  simp only [Wide, not_exists, not_le, abs_lt] at w w'
  have := w i k; have := w' i k
  have := cutRange P.L2 _ y.2.2.2 ((Head.make A S).K2.phase (low y.1) (y.first (.make A S))) i k
  have := cutRange P.L2 _ y'.2.2.2 ((Head.make A S).K2.phase (low y'.1) (y'.first (.make A S))) i k
  have : (2 ^ 22 + P.L2.B ^ P.L2.ℓ : ℤ) ≤ P.p := by exact_mod_cast h.masks.2.1
  rw [stretch_eq, stretch_eq, abs_le]; omega
/-- One of the layers 3 to 5. -/
theorem fan_le {τ j : ℕ} (ht : taken τ 4 64 = 16) (hτ : 4 * τ ∣ 256) (hj : j < 4 * τ) (M n s c) {z z' : ℕ → Vec P.n2}
    (b : ¬ Stuck P (z (j % τ)) (z' (j % τ))) : mean (matLaw P.stream P.q 4 P.n2 P.n2) (fun A =>
      ind (Stuck P (fanLayer P.q P.Δ τ (.make P.q A M n s) c z j) (fanLayer P.q P.Δ τ (.make P.q A M n s) c z' j))) ≤ 2 * η := by
  have : NeZero P.q := ⟨h.prime.ne_zero⟩
  refine drawn_le h.long h.shares.1 (by simp [uses]) (le_trans ?_ (h.shares.2.2.2.2.1.le h.sized.prime.2.1.ne'))
  have := (fanStep P.q P.Δ τ 4 _ _ 64 j _ _ c c z z' _ _ P.Δ_pos hτ hj (by omega) (not_not.1 b) (phases _ _ _ _ M n s _ _ _ 0).1).1
  rw [ht] at this
  exact (mean_ind_mono _ fun A _ => h.eq_of_range (fanLayer_range _ _ _ h.sized.prime.1 hτ _)
    (fanLayer_range _ _ _ h.sized.prime.1 hτ _)).trans (by exact_mod_cast this)
theorem four {j : ℕ} (hj : j < 4) :
    pairs P S c (fun K y y' => Stuck P (fan3 K (low c) (y.stretch K) j) (fan3 K (low c) (y'.stretch K) j)) ≤ 8 * η := by
  refine (pairs_link (redraw P).2.2.1 (h.three S c) (δ := 2 * η) fun A y y' _ _ b => ?_).trans_eq (by ring)
  have e (y : State P) (M) : y.stretch (.make { A with A3 := M } S) = y.stretch (.make A S) := stretch_congr y rfl rfl
  simp only [e, fan3]
  exact h.fan_le (τ := 1) (z := fun _ => _) (z' := fun _ => _) (by decide) (by decide) hj _ _ _ _ b
theorem five {j : ℕ} (hj : j < 16) :
    pairs P S c (fun K y y' => Stuck P (fan4 K (low c) (y.stretch K) j) (fan4 K (low c) (y'.stretch K) j)) ≤ 10 * η := by
  refine (pairs_link (redraw P).2.2.2.1 (h.four S c (Nat.mod_lt j (by omega))) (δ := 2 * η) fun A y y' _ _ b => ?_).trans_eq (by ring)
  have e (y : State P) (M) : y.stretch (.make { A with A4 := M } S) = y.stretch (.make A S) := stretch_congr y rfl rfl
  have e' (c z M) : fan3 (.make { A with A4 := M } S) c z = fan3 (.make A S) c z := fan3_congr c z rfl
  simp only [e, e', fan4]
  exact h.fan_le (τ := 4) (by decide) (by decide) hj _ _ _ _ b
theorem six {j : ℕ} (hj : j < 64) :
    pairs P S c (fun K y y' => Stuck P (fan5 K (low c) (y.stretch K) j) (fan5 K (low c) (y'.stretch K) j)) ≤ 12 * η := by
  refine (pairs_link (redraw P).2.2.2.2.1 (h.five S c (Nat.mod_lt j (by omega))) (δ := 2 * η) fun A y y' _ _ b => ?_).trans_eq (by ring)
  have e (y : State P) (M) : y.stretch (.make { A with A5 := M } S) = y.stretch (.make A S) := stretch_congr y rfl rfl
  have e' (c z M) : fan4 (.make { A with A5 := M } S) c z = fan4 (.make A S) c z := fan4_congr c z rfl rfl
  simp only [e, e', fan5]
  exact h.fan_le (τ := 16) (by decide) (by decide) hj _ _ _ _ b
theorem dot {j : ℕ} (hj : j < P.T) : pairs P S c (fun K y y' => Agree4 (y.expand K j) (y'.expand K j)) ≤ 14 * η := by
  have : NeZero P.q := ⟨h.prime.ne_zero⟩
  refine (pairs_link (redraw P).2.2.2.2.2 (h.six S c (Nat.mod_lt j (by omega))) (δ := 2 * η) fun A y y' hy hy' b => ?_).trans_eq (by ring)
  refine drawn_le h.long h.shares.1 (by simp [uses]) (le_trans ?_ (h.shares.2.2.2.2.2.1.le (by omega)))
  have := (fanStep P.q P.Δ 64 P.r6 _ _ 64 j _ _ (low c) (low c) _ _ _ _ P.Δ_pos h.sized.r6_dvd
    (by have := h.sized.tests.2.1; omega) (by omega) (not_not.1 b)
    (phases _ _ _ _ (fanMessage P.Δ 64 P.r6 S.k) S.e6 S.s5 _ _ _ 0).1).2 h.norm.2.1 h.norm.2.2.1
  rw [taken_top] at this
  have e (y : State P) (M) : y.stretch (.make { A with A6 := M } S) = y.stretch (.make A S) := stretch_congr y rfl rfl
  have e' (c z M) : fan5 (.make { A with A6 := M } S) c z = fan5 (.make A S) c z := fan5_congr c z rfl rfl rfl
  simp only [State.expand, hy, hy', e, e', fan, Nat.cast_ofNat]
  exact this
theorem bind {j : ℕ} (hj : j < P.T) : pairs P S c (fun K y y' => Stuck P (y.expand K j) (y'.expand K j)) ≤ 14 * η :=
  (mean_mono _ fun _ _ => clash_mono fun _ _ _ _ st i k =>
    congrArg (· i k % 4) (h.eq_of_range (fan_range h.sized _ _ _ _) (fan_range h.sized _ _ _ _) st)).trans (h.dot S c hj)
theorem cells : mean (sharedLaw P) (fun A => mean (bindingLaw P) fun A7 => clash (withC P c) 1 fun y y' =>
    bindCells (.make A7 S) c (y.expand (.make A S)) = bindCells (.make A7 S) c (y'.expand (.make A S))) ≤ 16 * η := by
  have : NeZero P.q := ⟨h.prime.ne_zero⟩
  refine (mean_mono _ fun A _ => link_fresh _ (δ := 2 * η) fun y _ y' _ b => ?_).trans ((mean_add_const ..).trans_le
    ((add_le_add (h.bind S c h.norm.2.2.2) le_rfl).trans_eq (by ring)))
  refine drawn_le h.long h.shares.1 (by simp [uses]) (le_trans ?_ (h.shares.2.2.2.2.2.2.le h.sized.prime.2.1.ne'))
  exact_mod_cast bindStep P 64 (Binding.make · S) (Binding.make · S) c c _ _ ⟨0, h.norm.2.2.2⟩ _ _ h.sized (by omega) (not_not.1 b)
    (phases _ _ _ _ 0 S.e7 S.k _ _ _ 0).1
end Margin

theorem chain : Chain := fun P e h => by
  have k {n : ℝ≥0∞} (hn : n ≤ 16) : n * 2⁻¹ ^ (e + 4) ≤ 2⁻¹ ^ e := by
    refine (mul_le_mul_left hn _).trans_eq ?_
    rw [pow_add, mul_left_comm, show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp)]; simp
  exact ⟨fun c => (h.one c).trans ((one_mul _).ge.trans (k (by norm_num))), fun S c => (h.two S c).trans (k (by norm_num)),
    fun S c => (h.three S c).trans (k (by norm_num)), fun S c _ hj => (h.four S c hj).trans (k (by norm_num)),
    fun S c _ hj => (h.five S c hj).trans (k (by norm_num)), fun S c _ hj => (h.six S c hj).trans (k (by norm_num)),
    fun S c _ hj => (h.bind S c hj).trans (k (by norm_num)), fun S c _ hj => (h.dot S c hj).trans (k (by norm_num)),
    fun S c => (h.cells S c).trans (k le_rfl)⟩
end Vrf.Lattice.Unpred
