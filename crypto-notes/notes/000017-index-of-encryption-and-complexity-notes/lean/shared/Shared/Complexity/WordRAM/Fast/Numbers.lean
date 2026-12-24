import Shared.Complexity.WordRAM.Fast.Loops

/-! # Sums, quantifiers, residues, logarithms and random numbers -/

noncomputable section

namespace Complexity.WordRAM

open Finset

variable {α : Type} [Stored α] {β γ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)] {T m n : α → ℕ}

theorem fast_sum : Fast (fun a : Σ n, Fin n → ℕ => a.1) fun a => ∑ i, a.2 i := by
  let entry (a : Σ n, Fin n → ℕ) (i : ℕ) := if h : i < a.1 then a.2 ⟨i, h⟩ else 0
  refine (Fast.forRange (n := fun a : Σ n, Fin n → ℕ => a.1) (fun a k => ∑ i ∈ range k, entry a i) (fun a i s => s + entry a i)
    (fun _ _ => 0) (by fast) (.const 0) (Fast.self.small 2 ?_) (by dsimp only [entry]; fast) (fun _ _ _ => sum_range_succ ..)
    (.of_le (by simp))).congr fun a => by simp [← Fin.sum_univ_eq_sum_range, entry]
  rintro a B - time fits _ ⟨k, le, rfl⟩
  have each (i) : entry a i ≤ B := by dsimp only [entry]; split_ifs; exacts [fits.2 _, Nat.zero_le _]
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [sum_const, card_range, smul_eq_mul, pow_two]
  exact Nat.mul_le_mul_right _ (le.trans time)

@[fast_rule] theorem Fast.sumNat {f : ∀ a, Fin (n a) → ℕ} (hn : Fast T n)
    (h : Fast (fun p : Σ a, Fin (n a) => T p.1 / n p.1) fun p => f p.1 p.2) (le : ∀ a, n a ≤ T a) : Fast T fun a => ∑ i, f a i :=
  have table : Fast T f := Fast.lam (f := f) hn h le
  have both : Fast T fun a => (⟨n a, f a⟩ : Σ n, Fin n → ℕ) := by fast
  (fast_sum.comp both le :)

section
variable {p : ∀ a, Fin (n a) → Prop} (hn : Fast T n) (h : FastDec (fun x : Σ a, Fin (n a) => T x.1 / n x.1) fun x => p x.1 x.2)
  (le : ∀ a, n a ≤ T a)
include hn h le

@[fast_rule] theorem Fast.card [∀ a, DecidablePred (p a)] : Fast T fun a => (univ.filter (p a)).card :=
  (hn.sumNat (f := fun a i => if p a i then 1 else 0) (.ite h (.const 1) (.const 0)) le).congr fun _ => card_filter ..
@[fast_rule] theorem FastDec.exists : FastDec T fun a => ∃ i, p a i := by
  classical exact (FastDec.ne (hn.card h le) (.const 0)).congr fun _ => by simp
@[fast_rule] theorem FastDec.forall : FastDec T fun a => ∀ i, p a i :=
  (FastDec.exists (p := fun a i => ¬p a i) hn h.not le).not.congr fun _ => by simp
end

/-! ## Residues -/

section
variable [∀ a, NeZero (m a)] {x y : ∀ a, ZMod (m a)}

@[fast_rule] theorem Fast.zmodVal (h : Fast T x) : Fast T fun a => (x a).val := h.toNat
@[fast_rule] theorem Fast.natCast (hm : Fast T m) (hn : Fast T n) : Fast T fun a => (n a : ZMod (m a)) :=
  (hn.modNat hm).ofToNat fun _ => ZMod.val_natCast ..
@[fast_rule] theorem Fast.zeroZMod : Fast T fun a => (0 : ZMod (m a)) := (Fast.const 0).ofToNat fun _ => ZMod.val_zero
@[fast_rule] theorem Fast.oneZMod (hm : Fast T m) : Fast T fun a => (1 : ZMod (m a)) :=
  (hm.natCast (.const 1)).congr fun _ => by simp
@[fast_rule] theorem Fast.addZMod (hm : Fast T m) (hx : Fast T x) (hy : Fast T y) : Fast T fun a => x a + y a :=
  (hm.natCast (hx.zmodVal.addNat hy.zmodVal)).congr fun _ => by simp
@[fast_rule] theorem Fast.mulZMod (hm : Fast T m) (hx : Fast T x) (hy : Fast T y) : Fast T fun a => x a * y a :=
  (hm.natCast (hx.zmodVal.mulNat hy.zmodVal)).congr fun _ => by simp
@[fast_rule] theorem Fast.negZMod (hm : Fast T m) (hx : Fast T x) : Fast T fun a => -x a :=
  (hm.natCast (hm.subNat hx.zmodVal)).congr fun a => by simp [Nat.cast_sub (x a).val_lt.le]
@[fast_rule] theorem Fast.subZMod (hm : Fast T m) (hx : Fast T x) (hy : Fast T y) : Fast T fun a => x a - y a :=
  (hm.addZMod hx (hm.negZMod hy)).congr fun _ => sub_eq_add_neg ..
@[fast_rule] theorem Fast.sumZMod {f : ∀ a, Fin (n a) → ZMod (m a)} (hm : Fast T m) (hn : Fast T n)
    (h : Fast (fun p : Σ a, Fin (n a) => T p.1 / n p.1) fun p => f p.1 p.2) (le : ∀ a, n a ≤ T a) : Fast T fun a => ∑ i, f a i :=
  (hm.natCast (hn.sumNat (f := fun a i => (f a i).val) h.zmodVal le)).congr fun _ => by simp
end

/-! ## Logarithms and powers of two -/

theorem within_log2 (hn : Fast T n) (le : ∀ a, m a ≤ (n a).log2 + 1) : Within T m :=
  ((Within.of_le (n := fun _ => 1) fun _ => by omega).log_mul hn).mono (by simpa using le)

theorem fast_log2 : Fast (fun _ : ℕ => 0) fun n => n.log2 := by
  have small : Small (fun _ : ℕ => 0) fun n (s : ℕ × ℕ) => s.1 + s.2.log2 = n.log2 ∧ s.1 + s.2 ≤ n := by
    refine Fast.small_one (Fast.self (T := fun _ : ℕ => 0)) ?_
    rintro n B - - (le : n ≤ B) s h
    exact ⟨show s.1 ≤ B by omega, show s.2 ≤ B by omega⟩
  obtain ⟨f, hf, last⟩ := Fast.while (T := fun _ : ℕ => 0) (β := fun _ => ℕ × ℕ) (start := fun n => ((0 : ℕ), n))
    (fun n s => s.1 + s.2.log2 = n.log2 ∧ s.1 + s.2 ≤ n) (fun _ s => 2 ≤ s.2) (fun _ s _ _ => (s.1 + 1, s.2 / 2))
    (fun _ _ => 0) (fun _ s => s.2.log2) (by fast)
    small (by fast) (by fast)
    (by simp) (within_log2 Fast.self fun _ => Nat.le_succ _) fun n s inv two => by
      have : s.2.log2 = (s.2 / 2).log2 + 1 := by rw [Nat.log2_def, ite_eq_left two]
      dsimp only
      omega
  refine hf.fst.congr fun n => ?_
  have : (f n).2.log2 = 0 := by rw [Nat.log2_def, ite_eq_right (last n).2]
  have := (last n).1.1
  omega

@[fast_rule] theorem Fast.log2 (hn : Fast T n) : Fast T fun a => (n a).log2 := fast_log2.comp hn fun _ => Nat.zero_le _

/-- A power of two that is at most a computed number. -/
theorem Fast.two_pow (hm : Fast T m) (hn : Fast T n) (le : ∀ a, 2 ^ m a ≤ n a) : Fast T fun a => 2 ^ m a := by
  refine Fast.forRange (fun _ i => 2 ^ i) (fun _ _ s => s * 2) (fun _ _ => 0) hm (.const 1) (hn.small_one ?_) (by fast)
    (fun _ _ _ => rfl) (within_log2 hn fun a => ?_)
  · rintro a B - - fits _ ⟨i, hi, rfl⟩
    exact (Nat.pow_le_pow_right Nat.two_pos hi).trans ((le a).trans fits)
  · simpa using ((Nat.le_log2 ((Nat.two_pow_pos _).trans_le (le a)).ne').2 (le a)).trans (Nat.le_succ _)

/-! ## Random numbers -/

@[fast_rule] theorem Samples.bit : Samples T fun _ => unif (ZMod 2) :=
  (Samples.coin.map (φ := fun _ b => cond b (1 : ZMod 2) 0) (by fast)).congr fun _ =>
    (law_bijective (e := fun b => cond b (1 : ZMod 2) 0) ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide⟩).symm

@[fast_rule] theorem Samples.unifArray [∀ a, Finite (β a)] [∀ a, Nonempty (β a)] (hn : Fast T n)
    (h : Samples (fun p : Σ a, Fin (n a) => T p.1 / n p.1) fun p => unif (β p.1)) (le : ∀ a, n a ≤ T a) :
    Samples T fun a => unif (Fin (n a) → β a) :=
  (Samples.pi (μ := fun a _ => unif (β a)) hn h le).congr fun _ =>
    (Law.eq_unif_of_mass_eq fun _ _ => by simp only [Law.mass_pi, mass_unif']).symm

@[fast_rule] theorem Samples.unifProd [∀ a, Finite (β a)] [∀ a, Nonempty (β a)] [∀ a, Finite (γ a)] [∀ a, Nonempty (γ a)]
    (h : Samples T fun a => unif (β a)) (h' : Samples T fun a => unif (γ a)) : Samples T fun a => unif (β a × γ a) :=
  (h.prod h').congr fun _ => unif_prod_unif.symm

/-- A uniform number below a power of two. -/
theorem Samples.word (h : Fast T fun a => 2 ^ m a) : Samples T fun a => law (Fin.val : Fin (2 ^ m a) → ℕ) := by
  refine Samples.forRange (start := fun _ => 0) (fun _ i => law (Fin.val : Fin (2 ^ i) → ℕ))
    (fun _ _ s => (unif Bool).map fun b => 2 * s + b.toNat) (fun _ _ => 0) (h.log2.congr fun _ => Nat.log2_two_pow.symm)
    (.const 0) (h.small_one ?_) (by fast) (fun _ => ?_) (fun _ i _ => ?_) (within_log2 h (by simp))
  · rintro a B - - fits s ⟨i, le, mem⟩
    obtain ⟨s, rfl⟩ := mem_support_law.1 mem
    exact s.2.le.trans ((Nat.pow_le_pow_right Nat.two_pos le).trans fits)
  · exact (congrArg law (funext fun i => Nat.lt_one_iff.1 i.2)).trans (law_const 0)
  · let e (p : Fin (2 ^ i) × Bool) : Fin (2 ^ (i + 1)) := ⟨2 * p.1 + p.2.toNat, by have := p.2.toNat_le; omega⟩
    have bij : Function.Bijective e := by
      refine ⟨?_, fun k => ⟨(⟨k / 2, by omega⟩, k.val % 2 = 1), Fin.ext ?_⟩⟩
      · rintro ⟨j, _ | _⟩ ⟨k, _ | _⟩ eq <;> simp [e, Fin.ext_iff] at eq ⊢ <;> omega
      · rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [e, h] <;> omega
    rw [← law_comp (law_bijective bij), law_prod]
    rfl

@[fast_rule] theorem Samples.unifFin (h : Fast T fun a => 2 ^ m a) : Samples T fun a => unif (Fin (2 ^ m a)) :=
  ((Samples.word h).map (φ := fun a k => (⟨k % 2 ^ m a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _)) (by fast)).congr fun a => by
    simp [Nat.mod_eq_of_lt]

end Complexity.WordRAM
