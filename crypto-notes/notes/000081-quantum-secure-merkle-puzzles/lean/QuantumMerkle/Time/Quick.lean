import Shared.Complexity.WordRAM.Fast.Lists
import Shared.Complexity.Bits.Binary

/-!
# Polylogarithmic time on the word RAM

In the shared library, `Fast T f` says that one program for the word RAM computes `f a` in time `T a` up to logarithmic
factors, and `Within T n` that `n a` is at most `T a` up to such factors. The argument `a : Γ` is all that is in memory.
The tactic `fast` proves such claims by following the shape of `f`.

Most loops of the parties run over the bits of a label or the leaves of the tree. They have polylogarithmically many rounds,
and so cost nothing when time is counted up to logarithmic factors.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity Complexity.WordRAM

/-- The function is computed in polylogarithmic time. -/
scoped notation:max "Quick " f:arg => Fast (fun _ => 0) f

/-- The predicate is decided in polylogarithmic time. -/
scoped notation:max "QuickDec " p:arg => FastDec (fun _ => 0) p

variable {Γ Γ' : Type} [Stored Γ] [Stored Γ'] {β : Γ → Type} [∀ a, Stored (β a)] {T m n : Γ → ℕ} {φ : Γ' → Γ}

theorem fast_of_quick {f : ∀ a, β a} (h : Quick f) : Fast T f := h.mono fun _ => Nat.zero_le _

theorem quick_comp {f : ∀ a, β a} (h : Quick f) (hφ : Quick φ) : Quick fun a => f (φ a) := h.comp hφ fun _ => le_rfl

/-- The value that was last put in memory, such as the index of a loop. -/
theorem quick_var : Quick fun z : Σ a, β a => z.2 := .var

@[fast_rule] theorem fast_binDigit (hm : Fast T m) (hn : Fast T n) : Fast T fun a => binDigit (m a) (n a) :=
  .ite (.eq (hm.testBit hn) (.const true)) (.const 1) (.const 0)

theorem quick_two_pow (hm : Quick m) (hn : Quick fun a => 2 ^ n a) (le : ∀ a, m a ≤ n a) : Quick fun a => 2 ^ m a :=
  hm.two_pow hn fun a => Nat.pow_le_pow_right Nat.two_pos (le a)

theorem within_comp (h : Within T n) (hφ : Quick φ) : Within (fun a => T (φ a)) fun a => n (φ a) := fun k => by
  obtain ⟨c, fits⟩ := hφ.fits k
  obtain ⟨d, h⟩ := h (k + c)
  exact ⟨d, fun a B ad => h (φ a) B ⟨ad.two, fits_mono (fits a B ⟨ad.two, ad.fits, Nat.zero_le _⟩) (ad.pow_le (by omega)),
    ad.time.trans (ad.pow_le (by omega))⟩⟩

/-- Filling an array takes time about its length, if each entry is quick. -/
theorem fast_array {f : ∀ a, Fin (n a) → β a} (hn : Quick n) (le : Within T n)
    (h : Quick fun z : Σ a, Fin (n a) => f z.1 z.2) : Fast T f :=
  .lam_sum (fun _ _ => 0) (fast_of_quick hn) h (le.mono (by simp))

/-- So does writing a list. -/
theorem fast_ofFn {f : ∀ a, Fin (n a) → β a} (hn : Quick n) (h : Quick fun z : Σ a, Fin (n a) => f z.1 z.2) :
    Fast n fun a => List.ofFn (f a) := (fast_of_quick hn).ofFn (fast_array hn .self h) fun _ => le_rfl

theorem fast_finRange (hn : Quick n) : Fast n fun a => List.finRange (n a) := fast_ofFn hn .var

/-- The number is polylogarithmic, and quick to compute. -/
structure Few (n : Γ → ℕ) : Prop where
  quick : Quick n
  polylog : Within (fun _ => 0) n

namespace Few

/-- A polylogarithmic factor is free. -/
theorem within_mul (hn : Few n) (h : Within T m) : Within T fun a => m a * n a := fun k => by
  obtain ⟨c, h⟩ := h k
  obtain ⟨d, h'⟩ := hn.polylog k
  exact ⟨c + d, fun a B ad => (Nat.mul_le_mul (h a B ad) (h' a B ⟨ad.two, ad.fits, Nat.zero_le _⟩)).trans_eq
    (by unfold budget; ring)⟩

theorem comp (h : Few n) (hφ : Quick φ) : Few fun a => n (φ a) := ⟨quick_comp h.quick hφ, within_comp h.polylog hφ⟩

theorem weaken (h : Few n) : Few fun z : Σ a, β a => n z.1 := h.comp Fast.self.sigmaFst

theorem of_le (h : Few n) (hm : Quick m) (le : ∀ a, m a ≤ n a) : Few m := ⟨hm, h.polylog.mono le⟩

theorem const (c : ℕ) : Few fun _ : Γ => c := ⟨.const c, .of_le_mul c (by simp)⟩

theorem add (hm : Few m) (hn : Few n) : Few fun a => m a + n a := ⟨hm.quick.addNat hn.quick, hm.polylog.add hn.polylog⟩

theorem mul (hm : Few m) (hn : Few n) : Few fun a => m a * n a := ⟨hm.quick.mulNat hn.quick, hn.within_mul hm.polylog⟩

theorem pow (h : Few n) : ∀ c : ℕ, Few fun a => n a ^ c
  | 0 => const 1
  | c + 1 => (h.pow c).mul h

theorem log2 (h : Quick n) : Few fun a => (n a).log2 := ⟨h.log2, within_log2 h fun _ => Nat.le_succ _⟩

theorem of_two_pow (h : Quick fun a => 2 ^ n a) : Few n := by simpa only [Nat.log2_two_pow] using log2 h

/-! ## Short loops -/

private theorem within_rounds (hn : Few n) : Within T fun a => ∑ _i ∈ Finset.range (n a), (T a + 1) :=
  (hn.within_mul (.of_le fun _ => le_rfl)).mono (by simp [mul_comm])

theorem array {f : ∀ a, Fin (n a) → β a} (hn : Few n) (h : Fast (fun z : Σ a, Fin (n a) => T z.1) fun z => f z.1 z.2) :
    Fast T f := .lam_sum (fun a _ => T a) (fast_of_quick hn.quick) h hn.within_rounds

theorem sum {f : ∀ a, Fin (n a) → ℕ} (hn : Few n) (h : Quick fun z : Σ a, Fin (n a) => f z.1 z.2) :
    Quick fun a => ∑ i, f a i :=
  ((fast_of_quick hn.quick).sumNat (fast_of_quick h) fun _ => le_rfl).within hn.polylog

theorem parity {f : ∀ a, Fin (n a) → F2} (hn : Few n) (h : Quick fun z : Σ a, Fin (n a) => f z.1 z.2) :
    Quick fun a => ∑ i, f a i :=
  ((Fast.const 2).natCast (hn.sum (f := fun a i => (f a i).val) h.zmodVal)).congr fun _ => by simp

theorem any {p : ∀ a, Fin (n a) → Prop} (hn : Few n) (h : QuickDec fun z : Σ a, Fin (n a) => p z.1 z.2) :
    QuickDec fun a => ∃ i, p a i := by
  classical
  exact (FastDec.ne (hn.sum (f := fun a i => if p a i then 1 else 0) (.ite h (.const 1) (.const 0))) (.const 0)).congr
    fun _ => by simp

/-- Repeating a step, when the numbers in the state stay below a known bound. -/
theorem iterate {start : ∀ a, β a} (step : ∀ a, β a → β a) (hn : Few n) (hstart : Fast T start)
    (hstep : Fast (fun z : Σ a, β a => T z.1) fun z => step z.1 z.2) (hm : Quick m)
    (fits : ∀ a, ∀ i ≤ n a, Fits (m a) ((step a)^[i] (start a))) : Fast T fun a => (step a)^[n a] (start a) := by
  refine Fast.forRange (fun a i => (step a)^[i] (start a)) (fun a _ => step a) (fun a _ => T a) (fast_of_quick hn.quick)
    hstart ((fast_of_quick hm).small_one fun a B _ _ le b ⟨i, hi, eq⟩ => eq ▸ fits_mono (fits a i hi) le) ?_
    (fun _ _ _ => Function.iterate_succ_apply' ..) hn.within_rounds
  exact (hstep.comp (φ := fun z : Σ a, ℕ × β a => ⟨z.1, z.2.2⟩) (by fast) fun _ => le_rfl).restrict

theorem findGreatest {p : Γ → ℕ → Prop} [∀ a, DecidablePred (p a)] (hn : Few n)
    (h : QuickDec fun z : Σ a, Fin (n a) => p z.1 (z.2 + 1)) : Quick fun a => Nat.findGreatest (p a) (n a) := by
  refine Fast.forRange (fun a i => Nat.findGreatest (p a) i) (fun a i s => if p a (i + 1) then i + 1 else s)
    (fun _ _ => 0) hn.quick (.const 0)
    (hn.quick.small_one fun a B _ _ le b ⟨i, hi, eq⟩ => eq ▸ ((Nat.findGreatest_le i).trans hi).trans le)
    (.ite ?_ (by fast) (by fast)) (fun _ _ _ => Nat.findGreatest_succ _) (hn.polylog.mono (by simp))
  exact h.comp (φ := fun z : {z : Σ _ : Γ, ℕ × ℕ // z.2.1 < n z.1 ∧ z.2.2 = Nat.findGreatest (p z.1) z.2.1} =>
    ⟨z.1.1, z.1.2.1, z.2.1⟩) (by fast) fun _ => le_rfl

end Few

/-- The number with the given binary digits. -/
theorem quick_num {s : ∀ a, Fin (n a) → F2} (hn : Quick fun a => 2 ^ n a) (h : Quick fun z : Σ a, Fin (n a) => s z.1 z.2) :
    Quick fun a => num (s a) :=
  (Few.of_two_pow hn).sum (h.zmodVal.mulNat (quick_two_pow Fast.var.finVal hn.weaken fun z => z.2.2.le))

end QuantumMerkle.Time
