import Proof.Weil.Defs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Multiset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic

/-! # Sums over stable multisets and sums over periodic points -/
namespace HashToGroup.Proof.Weil
variable {X : Type*} {f : X → X}

theorem orb_succ (k : ℕ) (x : X) : orb f (k + 1) x = f^[k] x ::ₘ orb f k x := by
  simp [orb, Multiset.range_succ]

theorem card_orb (k : ℕ) (x : X) : (orb f k x).card = k := by simp [orb]

theorem orb_shift (k : ℕ) (x : X) : x ::ₘ (orb f k x).map f = f^[k] x ::ₘ orb f k x := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [orb_succ, Multiset.map_cons, Multiset.cons_swap, ih, Function.iterate_succ_apply']

theorem orb_stable {k : ℕ} {x : X} (h : x ∈ fix f k) : orb f k x ∈ stab f k := by
  refine ⟨?_, card_orb k x⟩
  have e := orb_shift (f := f) k x
  have h' : f^[k] x = x := h
  rw [h'] at e
  exact (Multiset.cons_inj_right x).1 e

theorem orb_add (a b : ℕ) (x : X) : orb f (a + b) x = orb f a x + orb f b (f^[a] x) := by
  induction b with
  | zero => simp [orb]
  | succ b ih =>
    rw [← add_assoc, orb_succ, orb_succ, ih, Multiset.add_cons, add_comm a b, Function.iterate_add_apply]

theorem orb_mul {d : ℕ} {x : X} (h : f^[d] x = x) (j : ℕ) : orb f (j * d) x = j • orb f d x := by
  induction j with
  | zero => simp [orb]
  | succ j ih => rw [Nat.succ_mul, add_comm, orb_add, h, ih, succ_nsmul']

theorem self_mem_orb (k : ℕ) (x : X) : x ∈ orb f (k + 1) x := by
  simp only [orb, Multiset.mem_map, Multiset.mem_range]
  exact ⟨0, Nat.succ_pos k, rfl⟩

theorem iterate_mem {D : Multiset X} (hD : D.map f = D) {x : X} (hx : x ∈ D) (i : ℕ) : f^[i] x ∈ D := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← hD]
    exact Multiset.mem_map_of_mem f ih

theorem count_iterate [DecidableEq X] (hf : Function.Injective f) {D : Multiset X} (hD : D.map f = D)
    (x : X) (i : ℕ) : D.count (f^[i] x) = D.count x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    conv_lhs => rw [← hD]
    exact Multiset.count_map_eq_count' f D hf _

theorem exists_period (hf : Function.Injective f) {D : Multiset X} (hD : D.map f = D) {x : X} (hx : x ∈ D) :
    ∃ k, 0 < k ∧ k ≤ D.card ∧ f^[k] x = x := by
  classical
  have hc : D.toFinset.card < (Finset.range (D.card + 1)).card := by
    rw [Finset.card_range]; exact Nat.lt_succ_of_le (Multiset.toFinset_card_le D)
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun i => f^[i] x) (fun i _ => by simpa using iterate_mem hD hx i)
  rw [Finset.mem_range] at hi hj
  have key : ∀ i j : ℕ, i < j → j < D.card + 1 → f^[i] x = f^[j] x →
      ∃ k, 0 < k ∧ k ≤ D.card ∧ f^[k] x = x := by
    intro i j hlt hj e
    refine ⟨j - i, by omega, by omega, ?_⟩
    have : j = i + (j - i) := by omega
    rw [this, Function.iterate_add_apply] at e
    exact ((hf.iterate i) e).symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj e
  · exact key j i h hi e.symm

theorem stab_finite (hf : Function.Injective f) (hfin : ∀ k, 0 < k → (fix f k).Finite) (n : ℕ) :
    (stab f n).Finite := by
  classical
  have hs := hfin n.factorial n.factorial_pos
  refine (Set.finite_Iic (n • hs.toFinset.val)).subset ?_
  rintro D ⟨hD, hn⟩
  rw [Set.mem_Iic, Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ D
  · obtain ⟨k, hk, hkn, e⟩ := exists_period hf hD hx
    have hm : x ∈ hs.toFinset := by
      rw [Set.Finite.mem_toFinset]
      have : Function.IsPeriodicPt f k x := e
      exact this.trans_dvd (Nat.dvd_factorial hk (hn ▸ hkn))
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hs.toFinset.nodup hm, mul_one, ← hn]
    exact Multiset.count_le_card x D
  · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _

open Classical in
/-- The number of closed walks from `x` that fit into `D` is the multiplicity of `x`. -/
theorem card_walks (hf : Function.Injective f) {D : Multiset X} (hD : D.map f = D) {x : X} (hx : x ∈ D) :
    ((Finset.range D.card).filter (fun k => x ∈ fix f (k + 1) ∧ orb f (k + 1) x ≤ D)).card = D.count x := by
  obtain ⟨k0, hk0, -, e0⟩ := exists_period hf hD hx
  have hper : Function.IsPeriodicPt f k0 x := e0
  set d := Function.minimalPeriod f x with hd
  have hdpos : 0 < d := hper.minimalPeriod_pos hk0
  have hdx : f^[d] x = x := Function.iterate_minimalPeriod
  have hnd : (orb f d x).Nodup := by
    refine Multiset.Nodup.map_on ?_ (Multiset.nodup_range d)
    intro i hi j hj e
    exact Function.iterate_injOn_Iio_minimalPeriod (Multiset.mem_range.1 hi) (Multiset.mem_range.1 hj) e
  have hxo : x ∈ orb f d x := by
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [hd']; exact self_mem_orb d' x
  have hle : ∀ j, j • orb f d x ≤ D ↔ j ≤ D.count x := by
    intro j
    rw [Multiset.le_iff_count]
    constructor
    · intro h
      have := h x
      rwa [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hnd hxo, mul_one] at this
    · intro h y
      rw [Multiset.count_nsmul]
      by_cases hy : y ∈ orb f d x
      · rw [Multiset.count_eq_one_of_mem hnd hy, mul_one]
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
        rwa [count_iterate hf hD]
      · rw [Multiset.count_eq_zero_of_notMem hy]; simp
  have hm : D.count x * d ≤ D.card := by
    have := Multiset.card_le_card ((hle _).2 le_rfl)
    rwa [Multiset.card_nsmul, card_orb] at this
  symm
  rw [← Finset.card_range (D.count x)]
  refine Finset.card_bij (fun j _ => (j + 1) * d - 1) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    have h1 : 0 < (j + 1) * d := Nat.mul_pos (Nat.succ_pos j) hdpos
    have h2 : (j + 1) * d ≤ D.count x * d := Nat.mul_le_mul_right d hj
    have h3 : (j + 1) * d - 1 + 1 = (j + 1) * d := by omega
    rw [Finset.mem_filter, Finset.mem_range, h3, orb_mul hdx, hle]
    refine ⟨by omega, ?_, hj⟩
    have : Function.IsPeriodicPt f d x := hdx
    exact this.const_mul (j + 1)
  · intro i _ j _ e
    have h1 : 0 < (i + 1) * d := Nat.mul_pos (Nat.succ_pos i) hdpos
    have h2 : 0 < (j + 1) * d := Nat.mul_pos (Nat.succ_pos j) hdpos
    have : (i + 1) * d = (j + 1) * d := by omega
    have := Nat.eq_of_mul_eq_mul_right hdpos this
    omega
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, h1, h2⟩ := hk
    have hp : Function.IsPeriodicPt f (k + 1) x := h1
    obtain ⟨j, hj⟩ := hp.minimalPeriod_dvd
    rw [← hd, mul_comm] at hj
    rw [hj, orb_mul hdx, hle] at h2
    have hj0 : j ≠ 0 := by rintro rfl; simp at hj
    refine ⟨j - 1, Finset.mem_range.2 (by omega), ?_⟩
    have : j - 1 + 1 = j := by omega
    simp only [this]; omega

/-- The logarithmic derivative of an Euler product, coefficient by coefficient. -/
theorem newton (hf : Function.Injective f) (hfin : ∀ k, 0 < k → (fix f k).Finite) (w : Multiset X → ℂ)
    (hw : ∀ D E, D.map f = D → E.map f = E → w (D + E) = w D * w E) (n : ℕ) :
    (n : ℂ) * ∑ᶠ D ∈ stab f n, w D =
      ∑ k ∈ Finset.range n, (∑ᶠ x ∈ fix f (k + 1), w (orb f (k + 1) x)) * ∑ᶠ D ∈ stab f (n - 1 - k), w D := by
  classical
  have hS := stab_finite hf hfin
  have hF : ∀ k, (fix f (k + 1)).Finite := fun k => hfin _ (Nat.succ_pos k)
  simp only [finsum_mem_eq_finite_toFinset_sum _ (hS _), finsum_mem_eq_finite_toFinset_sum _ (hF _)]
  have inner : ∀ k ∈ Finset.range n, ∀ x ∈ (hF k).toFinset,
      w (orb f (k + 1) x) * ∑ E ∈ (hS (n - 1 - k)).toFinset, w E =
        ∑ D ∈ (hS n).toFinset, if orb f (k + 1) x ≤ D then w D else 0 := by
    intro k hk x hx
    rw [Finset.mem_range] at hk
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨ho, hc⟩ := orb_stable hx
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun E _ => orb f (k + 1) x + E) ?_ ?_ ?_ ?_
    · intro E hE
      rw [Set.Finite.mem_toFinset] at hE
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨by rw [Multiset.map_add, ho, hE.1], ?_⟩, Multiset.le_add_right _ _⟩
      rw [Multiset.card_add, hc, hE.2]; omega
    · intro E _ E' _ e
      exact add_left_cancel e
    · intro D hD
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hD
      obtain ⟨⟨h1, h2⟩, h3⟩ := hD
      obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.1 h3
      refine ⟨E, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      rw [Multiset.map_add, ho] at h1
      rw [Multiset.card_add, hc] at h2
      exact ⟨add_left_cancel h1, by omega⟩
    · intro E hE
      rw [Set.Finite.mem_toFinset] at hE
      exact (hw _ _ ho hE.1).symm
  have outer : ∀ k ∈ Finset.range n,
      (∑ x ∈ (hF k).toFinset, w (orb f (k + 1) x)) * ∑ E ∈ (hS (n - 1 - k)).toFinset, w E =
        ∑ D ∈ (hS n).toFinset, ∑ x ∈ (hF k).toFinset, if orb f (k + 1) x ≤ D then w D else 0 := by
    intro k hk
    rw [Finset.sum_mul, Finset.sum_congr rfl (inner k hk), Finset.sum_comm]
  rw [Finset.sum_congr rfl outer, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro D hD
  rw [Set.Finite.mem_toFinset] at hD
  obtain ⟨h1, h2⟩ := hD
  have step : ∀ k, (∑ x ∈ (hF k).toFinset, if orb f (k + 1) x ≤ D then w D else 0) =
      ∑ x ∈ D.toFinset, if x ∈ fix f (k + 1) ∧ orb f (k + 1) x ≤ D then w D else 0 := by
    intro k
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Multiset.mem_toFinset]
    constructor
    · rintro ⟨a, b⟩; exact ⟨Multiset.mem_of_le b (self_mem_orb k x), a, b⟩
    · rintro ⟨-, a, b⟩; exact ⟨a, b⟩
  simp only [step]
  rw [Finset.sum_comm]
  have last : ∀ x ∈ D.toFinset,
      (∑ k ∈ Finset.range n, if x ∈ fix f (k + 1) ∧ orb f (k + 1) x ≤ D then w D else 0) =
        (D.count x : ℂ) * w D := by
    intro x hx
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← h2]
    congr 2
    convert card_walks hf h1 (Multiset.mem_toFinset.1 hx)
  rw [Finset.sum_congr rfl last, ← Finset.sum_mul, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, h2]

end HashToGroup.Proof.Weil
