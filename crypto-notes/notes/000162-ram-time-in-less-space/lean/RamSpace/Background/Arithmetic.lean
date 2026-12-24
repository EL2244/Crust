import RamSpace.Background.Tactic

/-! # Arithmetic, logic and search in small space

Everything is done by counting, since time is free. -/

namespace RamSpace.Context

open Finset

variable {α : Type} {β : α → Type} [∀ a, Numbered (β a)] {Γ : Context α} {k m n s : α → ℕ} {f g : ∀ a, β a} {p q : α → Prop}

@[space_rule] theorem Computes.finVal {i : ∀ a, Fin (n a)} (h : Γ.Computes i) : Γ.Computes fun a => (i a).val := h

@[space_rule] theorem Computes.finMk {lt : ∀ a, m a < n a} (h : Γ.Computes m) : Γ.Computes fun a => Fin.mk (m a) (lt a) := h

@[space_rule] theorem Computes.fits_natSize (h : Γ.Computes n) : Γ.Fits fun a => Nat.size (n a) := h.fits

/-! ## Sums, differences and products -/

@[space_rule] theorem Computes.add (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => m a + n a :=
  .recurrence (fun a i => m a + i) (fun _ _ x => x + 1) (fun _ _ => rfl) (hm.fits.add hn.fits)
    (fun _ _ le => (Nat.size_le_size (Nat.add_le_add_left le _)).trans (natSize_add_le ..)) hn hm (.succ .var)

@[space_rule] theorem Computes.sub (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => m a - n a :=
  have pred {α : Type} {Γ : Context α} {n : α → ℕ} (h : Γ.Computes n) : Γ.Computes fun a => n a - 1 :=
    .recurrence (fun _ i => i - 1) (fun _ i _ => i.val) (fun _ _ => rfl) h.fits
      (fun _ _ le => Nat.size_le_size ((Nat.sub_le ..).trans le)) h (.const 0) (by space)
  .recurrence (fun a i => m a - i) (fun _ _ x => x - 1) (fun _ _ => rfl) hm.fits
    (fun _ _ _ => Nat.size_le_size (Nat.sub_le ..)) hn hm (pred .var)

@[space_rule] theorem Computes.mul (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => m a * n a :=
  .recurrence (fun a i => m a * i) (fun a _ x => x + m a) (fun _ _ => rfl) (hm.fits.add hn.fits)
    (fun _ _ le => (Nat.size_le_size (Nat.mul_le_mul_left _ le)).trans (natSize_mul_le ..)) hn (.const 0) (by space)

/-! ## Tests -/

@[space_rule] theorem Decides.not (h : Γ.Decides p) : Γ.Decides fun a => ¬ p a := by
  classical exact (Computes.ite h (.const 0) (.const 1)).ne_zero.congr fun a => by simp

@[space_rule] theorem Decides.and (hp : Γ.Decides p) (hq : Γ.Decides q) : Γ.Decides fun a => p a ∧ q a := by
  classical exact (Computes.ite hp (.ite hq (.const 1) (.const 0)) (.const 0)).ne_zero.congr fun a => by simp

/-- The second test is run only where the first succeeds. -/
theorem Decides.and_then (hp : Γ.Decides p) (hq : (Γ.comap (Subtype.val (p := p))).Decides fun a => q a.1) :
    Γ.Decides fun a => p a ∧ q a :=
  hp.cases (hq.congr fun a => and_iff_right a.2) ((Computes.const false).congr fun a => by simp [a.2])

@[space_rule] theorem Decides.or (hp : Γ.Decides p) (hq : Γ.Decides q) : Γ.Decides fun a => p a ∨ q a :=
  (hp.not.and hq.not).not.congr fun a => by tauto

theorem Decides.const (p : Prop) : Γ.Decides fun _ => p := Computes.const _

@[space_rule] theorem Computes.le (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Decides fun a => m a ≤ n a :=
  (hm.sub hn).ne_zero.not.congr fun a => by omega

@[space_rule] theorem Computes.lt (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Decides fun a => m a < n a := hm.succ.le hn

@[space_rule] theorem Computes.eq (hf : Γ.Computes f) (hg : Γ.Computes g) : Γ.Decides fun a => f a = g a :=
  ((hf.num.le hg.num).and (hg.num.le hf.num)).congr fun _ => num_injective.eq_iff.symm.trans le_antisymm_iff

@[space_rule] theorem Decides.exists_lt {r : α → ℕ → Prop} (hn : Γ.Computes n)
    (h : (Γ.ext fun a => Fin (n a)).Decides fun p => r p.1 p.2) : Γ.Decides fun a => ∃ i < n a, r a i := by
  classical
  have := Computes.recurrence (fun a k => decide (∃ i < k, r a i)) (fun a i found => decide (found = true ∨ r a i))
    (fun a i => decide_eq_decide.2 (by rw [decide_eq_true_iff]; exact Nat.exists_lt_succ_right)) (.const 1)
    (fun _ _ _ => size_le_of_count_le _ le_rfl) hn ((Computes.const false).congr fun a => by simp) (by space)
  exact this.congr fun _ => decide_eq_decide.2 .rfl

@[space_rule] theorem Decides.forall_lt {r : α → ℕ → Prop} (hn : Γ.Computes n)
    (h : (Γ.ext fun a => Fin (n a)).Decides fun p => r p.1 p.2) : Γ.Decides fun a => ∀ i < n a, r a i :=
  (exists_lt (r := fun a i => ¬ r a i) hn h.not).not.congr fun a => by simp

/-! ## Search -/

/-- A number is computed if it is recognized while counting up to it. -/
theorem Computes.least (r : α → ℕ → Prop) (first : ∀ a, ∀ i ≤ n a, r a i ↔ i = n a) (fits : Γ.Fits fun a => Nat.size (n a))
    (h : (Γ.ext fun a => Fin (n a + 1)).Decides fun p => r p.1 p.2) : Γ.Computes n :=
  .loop (fun _ i => i) n fits (fun _ _ => Nat.size_le_size) (.const 0)
    (h.not.congr fun p => by rw [first _ _ (Nat.le_of_lt_succ p.2.2)]; omega) (.succ .known)

/-- A map is applied until a test succeeds. -/
theorem Computes.until (σ : ∀ a, ℕ → β a) (step : ∀ a, β a → β a) (stop : ∀ a, β a → Prop)
    (eq : ∀ a, ∀ i < n a, σ a (i + 1) = step a (σ a i)) (first : ∀ a, ∀ i ≤ n a, stop a (σ a i) ↔ i = n a)
    (hs : Γ.Fits s) (small : ∀ a, ∀ i ≤ n a, size (σ a i) ≤ s a) (start : Γ.Computes fun a => σ a 0)
    (hstop : (Γ.ext β).Decides fun p => stop p.1 p.2) (hstep : (Γ.ext β).Computes fun p => step p.1 p.2) :
    Γ.Computes fun a => σ a (n a) :=
  .loop σ n hs small start
    ((hstop.pull ((Extends.refl.comap _).know.ext .known)).not.congr fun p => by
      rw [first _ _ (Nat.le_of_lt_succ p.2.2)]; omega)
    ((hstep.pull ((Extends.refl.comap _).know.ext .known)).congr fun p => eq _ _ p.2.2)

/-! ## Division, powers and logarithms -/

@[space_rule] theorem Computes.div (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => m a / n a := by
  refine .least (fun a i => n a = 0 ∨ m a < (i + 1) * n a) (fun a i le => ?_)
    (hm.fits.of_le fun _ => Nat.size_le_size (Nat.div_le_self ..)) (by space)
  rcases Nat.eq_zero_or_pos (n a) with zero | pos
  · simp_all
  · rw [← Nat.div_lt_iff_lt_mul pos]
    omega

@[space_rule] theorem Computes.mod (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => m a % n a :=
  (hm.sub (hn.mul (hm.div hn))).congr fun _ => Nat.mod_def ..

@[space_rule] theorem Computes.dvd (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Decides fun a => m a ∣ n a :=
  ((hn.mod hm).eq (.const 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero

@[space_rule] protected theorem Computes.min (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => min (m a) (n a) :=
  (Computes.ite (hm.le hn) hm hn).congr fun _ => Nat.min_def

@[space_rule] protected theorem Computes.max (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => max (m a) (n a) :=
  (Computes.ite (hm.le hn) hn hm).congr fun _ => Nat.max_def

/-- The power need not fit, since we divide by its factors in turn. -/
theorem Computes.div_pow (hm : Γ.Computes m) (hk : Γ.Computes k) (hn : Γ.Computes n) : Γ.Computes fun a => m a / k a ^ n a :=
  .recurrence (fun a i => m a / k a ^ i) (fun a _ x => x / k a) (fun _ _ => (Nat.div_div_eq_div_mul ..).symm) hm.fits
    (fun _ _ _ => Nat.size_le_size (Nat.div_le_self ..)) hn (hm.congr fun _ => Nat.div_one _) (by space)

theorem Computes.pow (hm : Γ.Computes m) (hn : Γ.Computes n) (fits : Γ.Fits fun a => Nat.size (m a ^ n a)) :
    Γ.Computes fun a => m a ^ n a := by
  refine .recurrence (fun a i => m a ^ i) (fun a _ x => x * m a) (fun _ _ => rfl) (fits.add (.const (Nat.size 1)))
    (fun a i le => (Nat.size_le_size ?_).trans (natSize_add_le ..)) hn (.const 1) (by space)
  show m a ^ i ≤ _
  rcases Nat.eq_zero_or_pos (m a) with zero | pos
  · cases i <;> simp [zero]
  · exact (Nat.pow_le_pow_right pos le).trans (Nat.le_succ _)

@[space_rule] theorem Computes.two_pow (hn : Γ.Computes n) (fits : Γ.Fits n) : Γ.Computes fun a => 2 ^ n a :=
  (Computes.const 2).pow hn ((fits.add (.const 1)).of_le fun _ => Nat.size_pow.le)

@[space_rule] theorem Computes.pow_const (hm : Γ.Computes m) (c : ℕ) : Γ.Computes fun a => m a ^ c := by
  induction c with
  | zero => exact .const 1
  | succ c ih => exact ih.mul hm

@[space_rule] protected theorem Computes.natSize (hn : Γ.Computes n) : Γ.Computes fun a => Nat.size (n a) := by
  refine .least (fun a i => n a / 2 ^ i = 0) (fun a i le => ?_) (hn.fits.of_le fun _ => natSize_le_self _)
    ((hn.weaken.div_pow (.const 2) (.finVal .var)).eq (.const 0))
  rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos i), ← Nat.size_le]
  omega

@[space_rule] theorem Computes.log2 (hn : Γ.Computes n) : Γ.Computes fun a => (n a).log2 :=
  (hn.natSize.sub (.const 1)).congr fun _ => log2_eq_natSize_sub_one _

@[space_rule] theorem Computes.testBit (hm : Γ.Computes m) (hn : Γ.Computes n) : Γ.Computes fun a => (m a).testBit (n a) :=
  (((hm.div_pow (.const 2) hn).mod (.const 2)).eq (.const 1)).decide.congr fun _ => Nat.testBit_eq_decide_div_mod_eq

/-! ## Sums and products of many terms -/

private theorem filter_lt_succ {n : ℕ} (i : Fin n) :
    univ.filter (fun j : Fin n => j.val < i + 1) = insert i (univ.filter fun j : Fin n => j.val < i) :=
  Finset.ext fun j => by simp [Fin.ext_iff, -Fin.val_fin_lt]; omega

/-- A product in any monoid, if the partial products fit. -/
@[to_additive /-- A sum in any monoid, if the partial sums fit. -/]
theorem Computes.prod_fin [∀ a, CommMonoid (β a)] {f : ∀ a, Fin (n a) → β a} (hs : Γ.Fits s)
    (small : ∀ a (I : Finset _), size (∏ i ∈ I, f a i) ≤ s a) (hn : Γ.Computes n) (one : Γ.Computes fun a => (1 : β a))
    (h : ((Γ.ext fun a => Fin (n a)).ext fun p => β p.1).Computes fun q => f q.1.1 q.1.2 * q.2) :
    Γ.Computes fun a => ∏ i, f a i :=
  (Computes.recurrence (fun a k => ∏ i ∈ univ.filter fun i : Fin (n a) => i.val < k, f a i) (fun a i x => f a i * x)
    (fun a i => by rw [filter_lt_succ, prod_insert (by simp)]) hs (fun a _ _ => small a _) hn
    (one.congr fun a => by simp) h).congr fun a => by simp

/-- A number is put together from its digits. -/
protected theorem Computes.ofDigits {d : ∀ a, Fin (n a) → ℕ} (lt : ∀ a i, d a i < k a) (hk : Γ.Computes k) (hn : Γ.Computes n)
    (fits : Γ.Fits fun a => Nat.size (k a ^ n a)) (h : (Γ.ext fun a => Fin (n a)).Computes fun p => d p.1 p.2) :
    Γ.Computes fun a => ofDigits (k a) (d a) :=
  have power : (Γ.ext fun a => Fin (n a)).Computes fun p => k p.1 ^ p.2.val := hk.weaken.pow (.finVal .var)
    (fits.weaken.of_le fun p => Nat.size_le_size (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (lt p.1 p.2)) p.2.2.le))
  .sum_fin fits (fun a I => Nat.size_le_size ((sum_le_sum_of_subset (subset_univ I)).trans (ofDigits_lt (lt a)).le)) hn
    (.const 0) (by space)

@[space_rule] theorem Computes.ofBits {b : ∀ a, Fin (n a) → Bool} (hn : Γ.Computes n) (fits : Γ.Fits n)
    (h : (Γ.ext fun a => Fin (n a)).Computes fun p => b p.1 p.2) : Γ.Computes fun a => Nat.ofBits (b a) :=
  (Computes.ofDigits (d := fun a i => (b a i).toNat) (fun _ _ => Bool.toNat_lt _) (.const 2) hn (hn.two_pow fits).fits h).congr
    fun _ => ofBits_eq_ofDigits _

end RamSpace.Context
