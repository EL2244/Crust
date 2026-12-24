import TableRows
/-! Packed bits and one-hot selectors in ZMod p -/
namespace LedgerRules.TenWordLedger
def pk (f : ℕ → Z) : ℕ → Z | 0 => 0 | n + 1 => pk f n + 2 ^ n * f n
def sm (f : ℕ → Z) : ℕ → Z | 0 => 0 | n + 1 => sm f n + f n
def pkN (f : ℕ → Z) : ℕ → ℕ | 0 => 0 | n + 1 => pkN f n + 2 ^ n * (if f n = 1 then 1 else 0)
def Bl (f : ℕ → Z) (n : ℕ) : Prop := ∀ i < n, f i = 0 ∨ f i = 1
theorem Bl.pre {f n} (h : Bl f (n + 1)) : Bl f n := fun i l => h i (by omega)
theorem pkN_lt (f) : ∀ n, pkN f n < 2 ^ n | 0 => Nat.one_pos | n + 1 => by have := pkN_lt f n; rw [pkN, Nat.pow_succ]; split <;> omega
theorem pk_cast {f} : ∀ {n}, Bl f n → pk f n = (pkN f n : ℕ)
  | 0, _ => by simp [pk, pkN]
  | n + 1, h => by rw [pk, pkN, pk_cast h.pre]; obtain e | e := h n (by omega) <;> simp [e]
theorem pkN_bit (f) : ∀ n i, (pkN f n).testBit i = decide (i < n ∧ f i = 1)
  | 0, i => by simp [pkN]
  | n + 1, i => by
    rw [pkN, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (pkN_lt f n), pkN_bit f n]
    split
    · simp [*]; omega
    · by_cases e : i = n
      · subst e; by_cases u : f i = 1 <;> simp [u]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (m := 1) (by split <;> omega) (Nat.one_lt_two_pow (by omega)))]; simp; omega
theorem cast_inj {a b : ℕ} (u : a < p) (v : b < p) (e : (a : Z) = b) : a = b := by
  have := congrArg ZMod.val e; rwa [ZMod.val_cast_of_lt u, ZMod.val_cast_of_lt v] at this
theorem pk_inj {f g n} (l : n ≤ 30) (u : Bl f n) (v : Bl g n) (e : pk f n = pk g n) {i} (m : i < n) (h : f i = 1) : g i = 1 := by
  have b : ∀ f, pkN f n < p := fun f => Nat.lt_of_lt_of_le (pkN_lt f n) (Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (by decide))
  rw [pk_cast u, pk_cast v] at e
  have := congrArg (·.testBit i) (cast_inj (b f) (b g) e); simpa [pkN_bit, m, h] using this
theorem pk_zero : ∀ n, pk (fun _ => 0) n = 0 | 0 => rfl | n + 1 => by simp [pk, pk_zero n]
theorem pk_congr {f g} : ∀ {n}, (∀ i < n, f i = g i) → pk f n = pk g n | 0, _ => rfl | n + 1, h => by rw [pk, pk, h n (by omega), pk_congr fun i l => h i (by omega)]
theorem cnt {f} : ∀ {n}, Bl f n → ∃ k ≤ n, sm f n = (k : ℕ) ∧ (k = 0 → ∀ j < n, f j = 0) ∧ (k = 1 → ∃ i < n, f i = 1 ∧ ∀ j < n, j ≠ i → f j = 0)
  | 0, _ => ⟨0, Nat.le_refl _, by simp [sm], nofun, nofun⟩
  | n + 1, h => by
    obtain ⟨k, l, e, a, b⟩ := cnt h.pre
    obtain z | z := h n (by omega)
    · refine ⟨k, by omega, by simp [sm, e, z], fun u j m => ?_, fun u => ?_⟩
      · by_cases c : j = n; exact c ▸ z; exact a u j (by omega)
      · obtain ⟨i, m, x, y⟩ := b u; exact ⟨i, by omega, x, fun j t s => by by_cases c : j = n; exact c ▸ z; exact y j (by omega) s⟩
    · exact ⟨k + 1, by omega, by simp [sm, e, z], nofun, fun u => ⟨n, by omega, z, fun j t s => a (by omega) j (by omega)⟩⟩
theorem onehot {f n} (l : n < p) (h : Bl f n) (e : sm f n = 1) : ∃ i < n, f i = 1 ∧ ∀ j < n, j ≠ i → f j = 0 := by
  obtain ⟨k, m, x, -, y⟩ := cnt h; exact y (cast_inj (by omega) (by decide) (by rw [← x, e, Nat.cast_one]))
theorem sm_one {f : ℕ → Z} {i} : ∀ {n}, (∀ j < n, j ≠ i → f j = 0) → sm f n = if i < n then f i else 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [sm, sm_one fun j l => h j (by omega)]; by_cases c : n = i
    · subst c; simp
    · rw [h n (by omega) c, add_zero]; congr 1; simp; omega
theorem toF_cast (n : ℕ) : toF n = fp n := Fin.ext (ZMod.val_natCast p n)
/-- the one-sided comparison of the history table: d = hi - lo, one of the two a byte word -/
theorem cmp_ok {lo hi s b d : ℕ → Z} (hd : ∀ i < 9, d i = hi i - lo i) (hs : Bl s 9) (hb : Bl b 29) (k1 : ∀ i < 8, sm s (i + 1) * d (i + 1) = 0) (k2 : sm s 9 = 1)
    (k3 : sm (fun i => s i * d i) 9 - 1 - pk b 29 = 0) (g : (∀ i < 9, (toF (hi i)).1 < 2 ^ 29) ∨ ∀ i < 9, (toF (lo i)).1 < 2 ^ 29) : key (2 ^ 29) (w lo) < key (2 ^ 29) (w hi) := by
  obtain ⟨i, l, e, z⟩ := onehot (by decide) hs k2
  have u : ∀ f j, j < 9 → w f (.ofNat 10 j) = toF (f j) := fun f j l => by simp [w, Fin.ofNat, Nat.mod_eq_of_lt (show j < 10 by omega), l]
  refine key_at i l (fun j a c => ?_) ?_
  · have := k1 (j - 1) (by omega); rw [show j - 1 + 1 = j by omega, sm_one (i := i) fun t m => z t (by omega), if_pos a, e, one_mul, hd j c] at this
    rw [u _ _ c, u _ _ c, sub_eq_zero.1 this]
  · rw [sm_one (i := i) fun t m n => by rw [z t m n, zero_mul], if_pos l, e, one_mul, hd i l, pk_cast hb] at k3
    have y : lo i + 1 + (pkN b 29 : ℕ) = hi i := by linear_combination -k3
    have v : (toF (pkN b 29 : ℕ)).1 < 2 ^ 29 := by rw [toF_cast]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (pkN_lt ..)
    rw [u _ _ l, u _ _ l]; obtain g | g := g
    · exact (limbM _ _ _ (g i l) v).1 y
    · exact (limbM _ _ _ (g i l) v).2 y
end LedgerRules.TenWordLedger
