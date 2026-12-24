import Vrf.Lattice.Statement.Claims
/-! # Packing, and the cell of a claim -/
namespace Vrf.Lattice.Claims
open Common

theorem length_toLE (n a : ℕ) : (toLE n a).length = n := by simp [toLE]
theorem le_toLE : ∀ n a : ℕ, le (toLE n a) = a % 256 ^ n
  | 0, a => by simp [le, toLE, Nat.mod_one]
  | n + 1, a => by
    have h := le_toLE n (a / 256)
    simp only [le, toLE, List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, Fin.val_succ, Nat.div_div_eq_div_mul,
      pow_succ'] at h ⊢
    rw [h, Nat.mod_mul]; simp
theorem digit {b : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < b) → ∀ i, Nat.ofDigits b l / b ^ i % b = l.getD i 0
  | [], _, i => by simp
  | x :: l, h, 0 => by simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt (h x (by simp))]
  | x :: l, h, i + 1 => by
    have hx := h x (by simp)
    rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx,
      zero_add, digit l fun y hy => h y (by simp [hy])]; simp
theorem ofDigits_lt {b : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < b) → Nat.ofDigits b l < b ^ l.length
  | [], _ => by simp
  | x :: l, h => by
    have := ofDigits_lt l fun y hy => h y (by simp [hy]); have hx := h x (by simp)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']; nlinarith
theorem unpack_pack {L : ℕ} {l : List ℕ} (h8 : 8 ∣ l.length * L) (h : ∀ x ∈ l, x < 2 ^ L) (i : ℕ) :
    unpack L (pack L l) i = l.getD i 0 := by
  have e : 256 ^ (l.length * L / 8) = (2 ^ L) ^ l.length := by
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' h8, mul_comm]
  rw [unpack, pack, le_toLE, e, Nat.mod_eq_of_lt (ofDigits_lt l h), pow_mul, digit l h]

variable {P : Params} {n n' : ℕ} {w w' : Fin P.m → ℤ}
theorem Fits.mul_places (h : Fits P) (n : ℕ) : P.m * P.places n = 8 * n := Nat.mul_div_cancel' (h.1.mul_right n)
theorem places_mono (h : n ≤ n') : P.places n ≤ P.places n' := Nat.div_le_div_right (by omega)
theorem Fits.unit (h : Fits P) (hn : n ≤ P.longest) : P.unit n = 2 ^ (P.logQ - P.places n) :=
  Nat.pow_div ((places_mono hn).trans h.2.2) two_pos
theorem Fits.unit_pos (h : Fits P) (hn : n ≤ P.longest) : 0 < P.unit n := by rw [h.unit hn]; positivity
theorem Fits.Q (h : Fits P) (hn : n ≤ P.longest) : P.Q = 2 ^ P.places n * P.unit n := by
  rw [h.unit hn, ← pow_add, Nat.add_sub_cancel' ((places_mono hn).trans h.2.2), Params.Q]
theorem Fits.dvd (h : Fits P) (hn : n ≤ n') (hn' : n' ≤ P.longest) : P.unit n' ∣ P.unit n := by
  rw [h.unit hn', h.unit (hn.trans hn')]; exact pow_dvd_pow _ (by have := places_mono (P := P) hn; omega)
theorem Fits.length (h : Fits P) (w : Fin P.m → ℤ) (n : ℕ) : (prefixClaim P w n).length = n := by
  simp [prefixClaim, pack, length_toLE, h.mul_places]
theorem Fits.centres (h : Fits P) (hn : n ≤ P.longest) (hw : ∀ i, 0 ≤ w i ∧ w i < P.Q) (i : Fin P.m) :
    centres P (prefixClaim P w n) i = w i / P.unit n * P.unit n + P.unit n / 2 := by
  have u : (0 : ℤ) < P.unit n := by exact_mod_cast h.unit_pos hn
  have p (j) : 0 ≤ w j / P.unit n := Int.ediv_nonneg (hw j).1 u.le
  rw [Lattice.centres, h.length, prefixClaim, unpack_pack (by simp [h.mul_places])]
  · simp [p]
  · simp only [List.mem_ofFn]
    rintro _ ⟨j, rfl⟩
    have := (hw j).2; rw [h.Q hn] at this; push_cast at this
    have := (Int.ediv_lt_iff_lt_mul u).2 this
    zify; rwa [Int.toNat_of_nonneg (p j)]
/-- One centre is clear. -/
def ClearAt (P : Params) (n : ℕ) (a : ℤ) : Prop := let U : ℤ := P.unit n
  2 ^ P.β * J * (a * U + U / 2 - P.G * U) / P.Q = 2 ^ P.β * J * (a * U + U / 2 + P.G * U) / P.Q
theorem Fits.clear (h : Fits P) (hn : n ≤ P.longest) (hw : ∀ i, 0 ≤ w i ∧ w i < P.Q) :
    Clear P (prefixClaim P w n) ↔ ∀ i, ClearAt P n (w i / P.unit n) := by
  simp only [Clear, h.centres hn hw, h.length, ClearAt]
theorem find_range {α : Type} (f : ℕ → α) (p : α → Bool) (c : α) : ∀ k s, ((List.range' s k).map f).find? p = some c →
    ∃ n, s ≤ n ∧ n < s + k ∧ c = f n ∧ p (f n) ∧ ∀ n', s ≤ n' → n' < n → ¬ p (f n')
  | 0, _, h => by simp at h
  | k + 1, s, h => by
    rw [List.range'_succ, List.map_cons, List.find?_cons] at h
    by_cases hp : p (f s)
    · simp only [hp, Option.some.injEq] at h
      exact ⟨s, le_rfl, by omega, h.symm, hp, fun _ _ _ => by omega⟩
    · simp only [hp] at h
      obtain ⟨n, a, b, c, d, e⟩ := find_range f p c k (s + 1) h
      exact ⟨n, by omega, by omega, c, d, fun n' h1 h2 => by
        rcases h1.eq_or_lt with rfl | h1
        exacts [hp, e n' h1 h2]⟩
theorem range_find {α : Type} (f : ℕ → α) (p : α → Bool) {n : ℕ} (d : p (f n)) : ∀ k s, s ≤ n → n < s + k →
    (∀ n', s ≤ n' → n' < n → ¬ p (f n')) → ((List.range' s k).map f).find? p = some (f n)
  | 0, _, _, _, _ => by omega
  | k + 1, s, a, b, e => by
    rw [List.range'_succ, List.map_cons, List.find?_cons]
    rcases a.eq_or_lt with rfl | a
    · simp [d]
    · simpa [e s le_rfl a] using range_find f p d k (s + 1) a (by omega) fun n' h1 h2 => e n' (by omega) h2
theorem claimOf_iff {c : Bytes} : c ∈ claimOf P w ↔ ∃ n, 1 ≤ n ∧ n ≤ P.longest ∧ c = prefixClaim P w n ∧
    Clear P (prefixClaim P w n) ∧ ∀ n', 1 ≤ n' → n' < n → ¬ Clear P (prefixClaim P w n') := by
  constructor
  · intro h
    obtain ⟨n, a, b, c, d, e⟩ := find_range _ _ _ _ _ h
    exact ⟨n, a, by omega, c, by simpa using d, by simpa using e⟩
  · rintro ⟨n, a, b, rfl, d, e⟩
    exact range_find _ _ (by simpa using d) _ _ a (by omega) (by simpa using e)
theorem claimOf_none (h : Fits P) (e : claimOf P w = none) : ¬ Clear P (prefixClaim P w P.longest) := by
  simp only [claimOf, List.find?_eq_none, List.mem_map, List.mem_range'_1] at e
  simpa using e _ ⟨P.longest, ⟨h.2.1, by omega⟩, rfl⟩

theorem top_eq (β : ℕ) {Q : ℤ} (hQ : 0 < Q) (x : ℤ) : 2 ^ β * (x % Q) / Q = 2 ^ β * x / Q % 2 ^ β := by
  have h1 := Int.emod_nonneg x hQ.ne'; have h2 := Int.emod_lt_of_pos x hQ
  have p : (0 : ℤ) < 2 ^ β := by positivity
  have e : 2 ^ β * x = 2 ^ β * (x % Q) + 2 ^ β * (x / Q) * Q := by
    conv_lhs => rw [← Int.emod_add_mul_ediv x Q]
    ring
  rw [e, Int.add_mul_ediv_right _ _ hQ.ne', Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.ediv_nonneg (by positivity) hQ.le)]
  exact (Int.ediv_lt_iff_lt_mul hQ).2 (by nlinarith)
theorem digits_eq (h : ∀ i, 2 ^ P.β * J * w i / P.Q = 2 ^ P.β * J * w' i / P.Q) : digits P w = digits P w' := by
  have hQ : (0 : ℤ) < P.Q := by unfold Params.Q; positivity
  simp only [digits, top, top_eq P.β hQ, ← mul_assoc, h]
theorem digits_centres : Digits := by
  intro P h w hw c hc
  obtain ⟨n, a, b, rfl, d, -⟩ := claimOf_iff.1 hc
  have u : (0 : ℤ) < P.unit n := by exact_mod_cast h.unit_pos b
  have hQ : (0 : ℤ) < P.Q := by unfold Params.Q; positivity
  have cell (i) : w i / P.unit n * P.unit n ≤ w i ∧ w i < w i / P.unit n * P.unit n + P.unit n :=
    ⟨Int.ediv_mul_le _ u.ne', by have := Int.lt_ediv_add_one_mul_self (w i) u; linarith⟩
  refine ⟨⟨by rwa [h.length], by rwa [h.length], d⟩, digits_eq fun i => ?_, fun i => ?_⟩
  · have e := (h.clear b hw).1 d i
    have G : (1 : ℤ) ≤ P.G := by exact_mod_cast Nat.one_le_two_pow
    have N : (0 : ℤ) ≤ 2 ^ P.β * J := by positivity
    have key (x : ℤ) (h1 : w i / P.unit n * P.unit n ≤ x) (h2 : x ≤ w i / P.unit n * P.unit n + P.unit n) :
        2 ^ P.β * J * x / P.Q = 2 ^ P.β * J * (w i / P.unit n * P.unit n + P.unit n / 2 + P.G * P.unit n) / P.Q := by
      have : (P.unit n : ℤ) ≤ P.G * P.unit n := by nlinarith
      refine le_antisymm ?_ (e.ge.trans ?_) <;>
        exact Int.ediv_le_ediv hQ (mul_le_mul_of_nonneg_left (by omega) N)
    rw [h.centres b hw, key _ (by omega) (by omega), key _ (cell i).1 (cell i).2.le]
  · simp only [h.centres b hw, h.length]; have := cell i; omega
theorem lift_range (w : Value P) (i) : 0 ≤ lift P w i ∧ lift P w i < P.Q :=
  ⟨Int.natCast_nonneg _, by unfold lift; exact_mod_cast ZMod.val_lt _⟩
theorem steady : Steady := by
  rintro P h B w w' ⟨δ, hδ, e⟩ hf
  simp only [Fragile, not_forall, not_exists, not_le] at hf
  obtain ⟨c, hc, far⟩ := hf
  have hc' := hc
  obtain ⟨n, a, b, rfl, d, first⟩ := claimOf_iff.1 hc
  rw [h.length] at far
  have u : (0 : ℤ) < P.unit n := by exact_mod_cast h.unit_pos b
  have same (i) : lift P w i / P.unit n = lift P w' i / P.unit n := by
    obtain ⟨l, r⟩ := lift_range w' i
    set x := lift P w' i; set U : ℤ := (P.unit n : ℤ)
    have near (t : ℤ) : |δ i| < |x - t * U| := by
      have := (hδ i).trans_lt (far i t); exact_mod_cast this
    have c1 := Int.ediv_mul_le x u.ne'; have c2 := Int.lt_ediv_add_one_mul_self x u
    have n1 := near (x / U); have n2 := near (x / U + 1)
    rw [abs_of_nonneg (a := x - _) (by linarith), abs_lt] at n1
    rw [abs_of_neg (a := x - _) (by linarith), abs_lt] at n2
    have q : (P.Q : ℤ) = 2 ^ P.places n * U := by rw [h.Q b]; push_cast; rfl
    have c0 : 0 ≤ x / U * U := mul_nonneg (Int.ediv_nonneg l u.le) u.le
    have c3 : (x / U + 1) * U ≤ P.Q := by
      rw [q] at r ⊢; exact mul_le_mul_of_nonneg_right ((Int.ediv_lt_iff_lt_mul u).2 r) u.le
    have v : lift P w i = x - δ i := by
      have : w i = ((x - δ i : ℤ) : ZMod P.Q) := by simp [x, lift, e]
      rw [lift, this, ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
    rw [v]
    exact (Int.ediv_eq_iff_of_pos u).2 ⟨by linarith, by linarith⟩
  have pre (k) (hk : k ≤ n) : prefixClaim P (lift P w) k = prefixClaim P (lift P w') k := by
    obtain ⟨t, ht⟩ := h.dvd hk b
    simp only [prefixClaim, ht, Nat.cast_mul, ← Int.ediv_ediv_of_nonneg u.le, same]
  have hw : prefixClaim P (lift P w') n ∈ claimOf P (lift P w) :=
    claimOf_iff.2 ⟨n, a, b, (pre n le_rfl).symm, by rwa [pre n le_rfl], fun k k1 k2 => by rw [pre k k2.le]; exact first k k1 k2⟩
  exact ⟨hw.trans hc'.symm, (digits_centres P h _ (lift_range w) _ hw).2.1.symm.trans
    (digits_centres P h _ (lift_range w') _ hc').2.1⟩
end Vrf.Lattice.Claims
