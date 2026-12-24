import VrfRefine.AsconRing.Proof.Bits
/-! # Sums of tapes by a binary counter -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.vole

/-- A leaf's string and residues. -/
abbrev Str := Vrf.Vole.Bits W.S.Wit × (W.S.Mask → Idx 10)
def strOf (n : ℕ) : Str := (Sum.elim 0 fun w => bit n (wire w), fun m t => bit n (1195 + 11 * mask m + t))
theorem strOf_xor (a b : ℕ) : strOf (a ^^^ b) = strOf a + strOf b := by
  ext x
  · cases x <;> simp [strOf, bit_xor]
  · simp [strOf, bit_xor]
theorem strOf_zero : strOf 0 = 0 := by
  ext x
  · cases x <;> simp [strOf, bit]
  · simp [strOf, bit]
abbrev str (a : Array U64 22#usize) : Str := strOf (words a.val)

theorem carry {n t : ℕ} (ht : t ≤ 11) (hn : n < 2048) (a : (n + 1) % 2 ^ t = 0) (b : n / 2 ^ t % 2 = 1) : t < 11 ∧ (n + 1) % 2 ^ (t + 1) = 0 ∧
    n - n % 2 ^ (t + 1) = n + 1 - 2 ^ (t + 1) ∧ n - n % 2 ^ t = n + 1 - 2 ^ t ∧ 2 ^ (t + 1) ≤ n + 1 ∧
    ∀ j, n + 1 - 2 ^ (t + 1) ≤ j → j < n + 1 → (j / 2 ^ t % 2 = 1 ↔ n + 1 - 2 ^ t ≤ j) := by
  interval_cases t <;> simp only [Nat.reduceAdd, Nat.reducePow] at a b ⊢ <;> refine ⟨?_, ?_, ?_, ?_, ?_, fun j _ _ => ?_⟩ <;> omega
theorem stop {n t : ℕ} (s : ℕ) (a : (n + 1) % 2 ^ t = 0) (b : n / 2 ^ t % 2 ≠ 1) :
    (t ≤ s → n + 1 - (n + 1) % 2 ^ (s + 1) = n - n % 2 ^ (s + 1)) ∧
    (t < s → n + 1 - (n + 1) % 2 ^ s = n - n % 2 ^ s ∧ (n + 1) / 2 ^ s % 2 = n / 2 ^ s % 2) ∧
    (s < t → (n + 1) / 2 ^ s % 2 = 0 ∧ (n + 1) % 2 ^ (s + 1) = 0) ∧ (s = t → (n + 1) % 2 ^ (s + 1) = 2 ^ s) := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero a
  have pos := Nat.two_pow_pos t
  have odd : m % 2 = 1 := by
    obtain _ | m := m
    · omega
    · rw [show n = 2 ^ t - 1 + 2 ^ t * m by rw [mul_add] at hm; omega, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (by omega)] at b
      omega
  have md : (n + 1) % 2 ^ (t + 1) = 2 ^ t := by rw [hm, pow_succ, Nat.mul_mod_mul_left, odd, mul_one]
  have same : ∀ k, t < k → (n + 1) / 2 ^ k = n / 2 ^ k := fun k h => Nat.succ_div_of_not_dvd fun d => by
    have : (n + 1) % 2 ^ (t + 1) = 0 := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 h).trans d); omega
  have sub : ∀ x q, x - x % q = q * (x / q) := fun x q => (Nat.eq_sub_of_add_eq (Nat.div_add_mod x q)).symm
  refine ⟨fun h => by rw [sub, sub, same _ (by omega)], fun h => by rw [sub, sub, same _ h]; exact ⟨rfl, rfl⟩, fun h => ?_, fun h => h ▸ md⟩
  obtain ⟨k, hk⟩ := (pow_dvd_pow 2 h).trans (Nat.dvd_of_mod_eq_zero a)
  exact ⟨by rw [hk, Nat.succ_eq_add_one, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]; omega, by rw [hk]; simp⟩

variable (f : ℕ → Str)
/-- The sum over the indices below n whose bit t is set. -/
def upper (t n : ℕ) : Str := ∑ j ∈ range n with j / 2 ^ t % 2 = 1, f j
/-- The state after n leaves. Rows begin at a, and the other rows are those of r₀. -/
structure Counted (r₀ r p : List (Array U64 22#usize)) (a n : ℕ) : Prop where
  (size : r.length = 121) (room : p.length = 12) (others : ∀ q, q < a ∨ a + 11 ≤ q → r[q]! = r₀[q]!)
  rows : ∀ t < 11, str r[a + t]! = upper f t (n - n % 2 ^ (t + 1))
  runs : ∀ t ≤ 11, n / 2 ^ t % 2 = 1 → str p[t]! = ∑ j ∈ Ico (n - n % 2 ^ (t + 1)) (n - n % 2 ^ t), f j
variable {f}
theorem upper_step {t n : ℕ} (h : 2 ^ (t + 1) ≤ n) (b : ∀ j, n - 2 ^ (t + 1) ≤ j → j < n → (j / 2 ^ t % 2 = 1 ↔ n - 2 ^ t ≤ j)) :
    upper f t (n - 2 ^ (t + 1)) + ∑ j ∈ Ico (n - 2 ^ t) n, f j = upper f t n := by
  have : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' ..
  rw [upper, upper, ← sum_union (by simp only [disjoint_left, mem_filter, mem_range, mem_Ico]; omega)]
  congr 1; ext j
  simp only [mem_union, mem_filter, mem_range, mem_Ico]
  by_cases c : j < n - 2 ^ (t + 1)
  · omega
  · have := b j (by omega); omega
theorem accumulate_spec {r₀} (r p : Slice (Array U64 22#usize)) (a n : Usize) (x) (ha : a.val + 11 ≤ 121) (hn : n.val < 2048)
    (h : Counted f r₀ r.val p.val a.val n.val) (hx : str x = f n.val) :
    accumulate r a p n x ⦃ r' p' => Counted f r₀ r'.val p'.val a.val (n.val + 1) ⦄ := by
  have := @usize_big
  have hp := h.room
  unfold accumulate
  have : accumulate_loop r a p n x 0#usize ⦃ r' y t => t.val ≤ 11 ∧ (n.val + 1) % 2 ^ t.val = 0 ∧ n.val / 2 ^ t.val % 2 ≠ 1 ∧
      r'.val.length = 121 ∧ str y = ∑ j ∈ Ico (n.val + 1 - 2 ^ t.val) (n.val + 1), f j ∧
      (∀ s < t.val, str r'.val[a.val + s]! = upper f s (n.val + 1)) ∧ ∀ q, q < a.val ∨ a.val + t.val ≤ q → r'.val[q]! = r.val[q]! ⦄ := by
    unfold accumulate_loop
    refine loop.spec_decr_nat (fun z => 11 - z.2.2.val) (fun z => z.2.2.val ≤ 11 ∧ (n.val + 1) % 2 ^ z.2.2.val = 0 ∧
      z.1.val.length = 121 ∧ str z.2.1 = ∑ j ∈ Ico (n.val + 1 - 2 ^ z.2.2.val) (n.val + 1), f j ∧
      (∀ s < z.2.2.val, str z.1.val[a.val + s]! = upper f s (n.val + 1)) ∧
      ∀ q, q < a.val ∨ a.val + z.2.2.val ≤ q → z.1.val[q]! = r.val[q]!) _ _ _ ?_
      ⟨by simp, by simp [Nat.mod_one], h.size, by simp [hx], by simp, fun _ _ => rfl⟩
    rintro ⟨s, y, t⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    simp only [accumulate_loop.body, lift, bind_tc_ok]
    have : t.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
    step as ⟨i, hi, _⟩
    have e : i &&& 1#usize = 1#usize ↔ n.val / 2 ^ t.val % 2 = 1 := by
      rw [← Nat.shiftRight_eq_div_pow, ← hi, ← Nat.and_one_is_mod, UScalar.eq_equiv]; simp
    split
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := carry h1 hn h2 (e.1 ‹_›)
      step as ⟨k, hk⟩
      step as ⟨b, back, hb, hback⟩
      step as ⟨b1, hb1⟩
      step as ⟨b2, hb2⟩
      step as ⟨y1, hy1⟩
      step as ⟨t1, ht1⟩
      have hb : b = r.val[a.val + t.val]! := by rw [hb, ← h6 _ (.inr le_rfl), ← hk, getElem!_pos]
      have hb2 : b2 = p.val[t.val]! := by rw [hb2, getElem!_pos]
      have pw : 2 ^ (t.val + 1) = 2 * 2 ^ t.val := pow_succ' ..
      subst hback
      rw [ht1]
      refine ⟨by omega, c2, by simp [h3], ?_, fun u hu => ?_, fun q hq => ?_, by omega⟩
      · rw [str, hy1, strOf_xor, hb2, ← str, ← str, h4, h.runs _ h1 (e.1 ‹_›), c3, c4, add_comm, sum_Ico_consecutive _ (by omega) (by omega)]
      · by_cases c : u = t.val
        · subst c
          rw [show (s.set k b1).val[a.val + t.val]! = b1 by simp_lists, str, hb1, strOf_xor, hb, ← str, ← str, h4, h.rows _ c1, c3]
          exact upper_step c5 c6
        · rw [← h5 u (by omega)]; simp_lists
      · rw [← h6 q (by omega)]; simp_lists
    · exact (spec_ok _).2 ⟨h1, h2, fun x => ‹¬ _› (e.2 x), h3, h4, h5, h6⟩
  step with this as ⟨r', y, t, h1, h2, h3, h4, h5, h6, h7⟩
  step as ⟨p', hp'⟩
  refine ⟨h4, by simp [hp', hp], fun q hq => ?_, fun s hs => ?_, fun s hs hb => ?_⟩
  · rw [← h.others q hq]
    by_cases c : t.val = 11 <;> exact h7 q (by omega)
  · have := stop s h2 h3
    by_cases c : s < t.val
    · rw [h6 s c, (this.2.2.1 c).2]; rfl
    · rw [h7 _ (by omega), h.rows s hs, this.1 (by omega)]
  · have := stop s h2 h3
    rcases Nat.lt_trichotomy s t.val with c | c | c
    · have := (this.2.2.1 c).1; omega
    · subst c; rw [show p'.val[t.val]! = y by simp_lists [hp'], h5, this.2.2.2 rfl, h2]; rfl
    · rw [show p'.val[s]! = p.val[s]! by simp_lists [hp'], h.runs s hs ((this.2.1 c).2 ▸ hb), this.1 c.le, (this.2.1 c).1]
theorem Counted.start {r p : List (Array U64 22#usize)} {a : ℕ} (hr : r.length = 121) (hp : p.length = 12)
    (z : ∀ t < 11, str r[a + t]! = 0) : Counted f r r p a 0 :=
  ⟨hr, hp, fun _ _ => rfl, fun t ht => by rw [z t ht]; simp [upper], fun t _ h => by simp at h⟩
theorem sum_idx {M : Type} [AddCommMonoid M] (g : Idx 10 → M) : ∑ j ∈ range 2048, g (idx j) = ∑ j, g j :=
  sum_nbij' idx num (fun _ _ => mem_univ _) (fun j _ => mem_range.2 (num_lt j))
    (fun j h => by rw [num_idx]; exact Nat.mod_eq_of_lt (mem_range.1 h)) (fun j _ => idx_num j) fun _ _ => rfl
theorem Counted.done {g : Idx 10 → Str} {r₀ r p a} (h : Counted (fun j => g (idx j)) r₀ r p a 2048) :
    (∀ t : Fin 11, str r[a + t]! = ∑ j with j t = 1, g j) ∧ str p[11]! = ∑ j, g j := by
  refine ⟨fun t => ?_, (h.runs 11 le_rfl (by norm_num)).trans (by rw [← sum_idx, range_eq_Ico]; norm_num)⟩
  have : 2048 % 2 ^ (t.val + 1) = 0 := by revert t; decide
  rw [h.rows t t.2, this, upper, sum_filter, sum_filter, ← sum_idx]
  refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  simp [idx, bit, Nat.testBit_eq_decide_div_mod_eq]
end VrfRefine.AsconRing
