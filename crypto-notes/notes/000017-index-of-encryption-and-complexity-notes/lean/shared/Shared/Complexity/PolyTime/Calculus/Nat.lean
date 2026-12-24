import Shared.Complexity.Math.Roots
import Shared.Complexity.PolyTime.Calculus.Loop
import Shared.Complexity.PolyTime.Calculus.Pull

/-! Polynomial-time rules for unary natural numbers and for integers. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ ι κ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
variable {m n : α → ℕ}

/-! ## Arithmetic and comparison -/

theorem PTime.pred (hn : PTime e n) : PTime e fun a => n a - 1 :=
  (PTree.snd hn).congr fun a => by dsimp only; cases n a <;> rfl
@[ptime] theorem PTime.addNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a + n a :=
  .natRecurrence (σ := fun a i => m a + i) (f := fun _ _ x => x.succ) (fun _ _ _ => rfl) hn hm (by ptime)
    (hm.pbound.add hn.pbound) fun _ _ hi => Nat.add_le_add_left hi _
@[ptime] theorem PTime.subNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a - n a :=
  .natRecurrence (σ := fun a i => m a - i) (f := fun _ _ x => x - 1) (fun _ _ _ => rfl) hn hm PTime.var.pred
    hm.pbound fun _ _ _ => Nat.sub_le ..
@[ptime] theorem PTime.mulNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a * n a :=
  .natRecurrence (σ := fun a i => m a * i) (f := fun a _ x => x + m a) (fun _ _ _ => rfl) hn (.const 0) (by ptime)
    (hm.pbound.mul hn.pbound) fun _ _ hi => Nat.mul_le_mul_left _ hi
@[ptime] theorem PTime.powConst (hm : PTime e m) (k : ℕ) : PTime e fun a => m a ^ k := by
  induction k with
  | zero => exact .const 1
  | succ k ih => exact ih.mulNat hm
@[ptime] theorem PDec.leNat (hm : PTime e m) (hn : PTime e n) : PDec e fun a => m a ≤ n a :=
  (PDec.eq (hm.subNat hn) (.const 0)).congr fun _ => Nat.sub_eq_zero_iff_le.symm
@[ptime] theorem PDec.ltNat (hm : PTime e m) (hn : PTime e n) : PDec e fun a => m a < n a := PDec.leNat hm.succ hn
@[ptime] theorem PTime.maxNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => max (m a) (n a) :=
  (PTime.ite (.leNat hm hn) hn hm).congr fun _ => max_def ..
@[ptime] theorem PTime.minNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => min (m a) (n a) :=
  (PTime.ite (.leNat hm hn) hm hn).congr fun _ => min_def ..
/-- Case analysis on whether a number is zero or a successor. -/
theorem PTime.natCases {δ : α → ℕ → Type} [∀ a i, Coded (δ a i)] {f : ∀ a i, δ a i} (hn : PTime e n)
    (zero : PTime e fun a => f a 0) (succ : PTime (sub e fun a => n a ≠ 0) fun a => f a.1 (n a.1 - 1 + 1)) :
    PTime e fun a => f a (n a) := by
  have same (a : α) {i j} (h : i = j) : enc (f a i) = enc (f a j) := by rw [h]
  exact (PDec.eq hn (.const 0)).branch (PTree.congr zero.restrict fun a => same _ a.2)
    (PTree.congr succ fun a => same _ (by have := a.2; omega))

/-! ## Searching -/

/-- A polynomially bounded number lies below a number computable in polynomial time. -/
theorem PBound.exists_ptime (h : PBound e n) : ∃ b : α → ℕ, PTime e b ∧ ∀ a, n a ≤ b a :=
  let ⟨c, hc⟩ := h
  ⟨_, ptime_size.succ.powConst c, hc⟩
/-- A polynomially bounded number is computable if its comparison with a given number is decidable. -/
theorem PTime.of_pdec_le (h : PDec (ext e fun _ => ℕ) fun x => n x.1 ≤ x.2) (bd : PBound e n) : PTime e n := by
  obtain ⟨b, hb, le⟩ := bd.exists_ptime
  have h' := PDec.substAlong (e' := ext (ext e fun _ => ℕ) fun _ => ℕ) (p := fun a i => n a ≤ i) h
  refine (PTime.natRecurrence (σ := fun a i => min (n a) i) (f := fun a _ x => if n a ≤ x then x else x + 1)
    (fun a i _ => ?_) hb ((PTime.const 0).congr fun _ => Nat.min_zero _)
    (by ptime [PTree.self]) bd fun _ _ _ => min_le_left ..).congr
    fun a => (min_eq_left (le a)).symm
  split <;> omega
@[ptime] theorem PDec.ballLT {p : α → ℕ → Prop} (hn : PTime e n) (hp : PDec (ext e fun _ => ℕ) fun x => p x.1 x.2) :
    PDec e fun a => ∀ i < n a, p a i := by
  classical
  exact PTime.recurrence (σ := fun a k => decide (∀ i < k, p a i)) (f := fun a k x => decide (x = true ∧ p a k))
    (.const _) (fun a k _ => by simp only [Nat.forall_lt_succ_right, decide_eq_true_eq]) hn
    ((PTime.const true).congr fun _ => by simp) (by ptime) |>.congr fun _ => decide_eq_decide.2 .rfl
@[ptime] theorem PDec.bexLT {p : α → ℕ → Prop} (hn : PTime e n) (hp : PDec (ext e fun _ => ℕ) fun x => p x.1 x.2) :
    PDec e fun a => ∃ i < n a, p a i :=
  (PDec.ballLT (p := fun a i => ¬p a i) hn hp.not).not.congr fun _ => by simp
/-- The smallest number satisfying a decidable predicate is computable when it is polynomially bounded. -/
theorem PTime.find {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)] (h : ∀ a, ∃ i, p a i)
    (hp : PDec (ext e fun _ => ℕ) fun x => p x.1 x.2) (bd : PBound e fun a => Nat.find (h a)) :
    PTime e fun a => Nat.find (h a) := by
  have below : PDec (ext e fun _ => ℕ) fun x => ∃ i < x.2 + 1, p x.1 i := by ptime [hp.substAlong, PTree.self]
  exact .of_pdec_le (below.congr fun _ => by simp) bd
/-- If a decidable predicate has a witness below a polynomial bound, such a witness can be computed. -/
theorem PDec.exists_ptime_nat {p : α → ℕ → Prop} {b : α → ℕ} (hb : PBound e b)
    (hp : PDec (ext e fun _ => ℕ) fun x => p x.1 x.2) (ex : ∀ a, ∃ n ≤ b a, p a n) :
    ∃ n : α → ℕ, PTime e n ∧ ∀ a, n a ≤ b a ∧ p a (n a) := by
  classical
  have ex' (a) : ∃ n, p a n := (ex a).imp fun _ h => h.2
  have le (a) : Nat.find (ex' a) ≤ b a := let ⟨_, hn, h⟩ := ex a; (Nat.find_min' _ h).trans hn
  exact ⟨_, PTime.find ex' hp (hb.of_le le), fun a => ⟨le a, Nat.find_spec (ex' a)⟩⟩

/-! ## Quotients, powers and logarithms -/

@[ptime] theorem PTime.divNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a / n a := by
  have h : PDec (ext e fun _ => ℕ) fun x => n x.1 = 0 ∨ m x.1 < (x.2 + 1) * n x.1 := by ptime
  refine .of_pdec_le (h.congr fun x => ?_) (hm.pbound.of_le fun _ => Nat.div_le_self ..)
  rcases Nat.eq_zero_or_pos (n x.1) with zero | pos
  · simp [zero]
  · simp [← Nat.div_lt_iff_lt_mul pos, pos.ne']
@[ptime] theorem PTime.modNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => m a % n a :=
  (hm.subNat (hn.mulNat (hm.divNat hn))).congr fun _ => Nat.mod_def ..
@[ptime] theorem PDec.dvdNat (hm : PTime e m) (hn : PTime e n) : PDec e fun a => m a ∣ n a :=
  (PDec.eq (hn.modNat hm) (.const 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero
@[ptime] theorem PDec.even (hn : PTime e n) : PDec e fun a => Even (n a) :=
  (PDec.eq (hn.modNat (.const 2)) (.const 0)).congr fun _ => Nat.even_iff
@[ptime] theorem PDec.odd (hn : PTime e n) : PDec e fun a => Odd (n a) :=
  (PDec.eq (hn.modNat (.const 2)) (.const 1)).congr fun _ => Nat.odd_iff
@[ptime] theorem PDec.prime (hn : PTime e n) : PDec e fun a => (n a).Prime := by
  have h : PDec e fun a => 2 ≤ n a ∧ ∀ i < n a, i ∣ n a → i = 1 := by ptime
  exact h.congr fun _ => Nat.prime_def_lt

/-- The minimum of a power `m a ^ n a` and a computed number `k a` is computed in polynomial time. -/
theorem PTime.min_pow {k : α → ℕ} (hm : PTime e m) (hn : PTime e n) (hk : PTime e k) :
    PTime e fun a => min (m a ^ n a) (k a) := by
  refine .natRecurrence (σ := fun a i => min (m a ^ i) (k a)) (f := fun a _ x => min (x * m a) (k a))
    (fun a i _ => ?_) hn ((PTime.const 1).minNat hk) (by ptime) hk.pbound fun _ _ _ => min_le_right ..
  rcases Nat.eq_zero_or_pos (m a) with zero | pos
  · simp [zero]
  · rw [Nat.pow_succ, ← Nat.mul_min_mul_right, min_assoc, min_eq_right (Nat.le_mul_of_pos_right _ pos)]
theorem PDec.le_pow {k : α → ℕ} (hk : PTime e k) (hm : PTime e m) (hn : PTime e n) :
    PDec e fun a => k a ≤ m a ^ n a := (PDec.leNat hk (hm.min_pow hn hk)).congr fun _ => by simp
theorem PDec.lt_pow {k : α → ℕ} (hk : PTime e k) (hm : PTime e m) (hn : PTime e n) :
    PDec e fun a => k a < m a ^ n a := PDec.le_pow hk.succ hm hn
/-- A power whose exponent varies is computed in polynomial time, given a bound on its value. -/
@[ptime] theorem PTime.powNat (hm : PTime e m) (hn : PTime e n) (bd : PBound e fun a => m a ^ n a) :
    PTime e fun a => m a ^ n a :=
  let ⟨_, hb, le⟩ := bd.exists_ptime
  (hm.min_pow hn hb).congr fun a => (min_eq_left (le a)).symm

theorem PTime.two_pow_mul (h : PTime e fun a => 2 ^ n a) (c : ℕ) : PTime e fun a => 2 ^ (c * n a) :=
  (h.powConst c).congr fun _ => pow_mul' ..
@[ptime] theorem PTime.log (hm : PTime e m) (hn : PTime e n) : PTime e fun a => Nat.log (m a) (n a) := by
  have h : PDec (ext e fun _ => ℕ) fun x => m x.1 ≤ 1 ∨ n x.1 = 0 ∨ n x.1 < m x.1 ^ (x.2 + 1) := by
    ptime [PDec.lt_pow]
  refine .of_pdec_le (h.congr fun x => ?_) (hn.pbound.of_le fun _ => Nat.log_le_self ..)
  by_cases one : m x.1 ≤ 1
  · simp [one, Nat.log_of_left_le_one one]
  by_cases zero : n x.1 = 0
  · simp [zero]
  simp only [one, zero, false_or, ← Nat.log_lt_iff_lt_pow (not_le.1 one) zero, Nat.lt_succ_iff]
@[ptime] theorem PTime.clog (hm : PTime e m) (hn : PTime e n) : PTime e fun a => Nat.clog (m a) (n a) := by
  have h : PDec (ext e fun _ => ℕ) fun x => m x.1 ≤ 1 ∨ n x.1 ≤ m x.1 ^ x.2 := by ptime [PDec.le_pow]
  have iff (a i) : Nat.clog (m a) (n a) ≤ i ↔ m a ≤ 1 ∨ n a ≤ m a ^ i := by
    by_cases one : m a ≤ 1
    · simp [one, Nat.clog_of_left_le_one one]
    · simp only [one, false_or, Nat.clog_le_iff_le_pow (not_le.1 one)]
  exact .of_pdec_le (h.congr fun x => iff ..) (hn.pbound.of_le fun a =>
    (iff ..).2 ((le_or_gt ..).imp_right fun one => (Nat.lt_pow_self one).le))
@[ptime] theorem PTime.log2 (hn : PTime e n) : PTime e fun a => (n a).log2 :=
  ((PTime.const 2).log hn).congr fun _ => Nat.log2_eq_log_two
/-- The quotient by a power is computed in polynomial time, with no assumption that the power is small. -/
theorem PTime.div_pow {k : α → ℕ} (hk : PTime e k) (hm : PTime e m) (hn : PTime e n) :
    PTime e fun a => k a / m a ^ n a := by
  refine (hk.divNat (hm.min_pow hn hk.succ)).congr fun a => ?_
  rcases le_total (m a ^ n a) (k a).succ with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.div_eq_of_lt h, Nat.div_eq_of_lt (Nat.lt_succ_self _)]
@[ptime] theorem PTime.testBit (hm : PTime e m) (hn : PTime e n) : PTime e fun a => (m a).testBit (n a) := by
  have h : PTime e fun a => Decidable.decide (m a / 2 ^ n a % 2 = 1) := by ptime [PTime.div_pow]
  exact h.congr fun _ => Nat.testBit_eq_decide_div_mod_eq
@[ptime] theorem PTime.choose (hm : PTime e m) (hn : PTime e n) (bd : PBound e fun a => 2 ^ m a) :
    PTime e fun a => (m a).choose (n a) :=
  .natRecurrence (σ := fun a i => (m a).choose i) (f := fun a i x => x * (m a - i) / (i + 1))
    (fun _ _ _ => by rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]) hn
    ((PTime.const 1).congr fun _ => Nat.choose_zero_right _) (by ptime) bd fun _ _ _ => Nat.choose_le_two_pow ..

@[ptime] theorem PTime.nthRoot (hn : PTime e n) (k : ℕ) : PTime e fun a => Nat.nthRoot k (n a) := by
  obtain rfl | hk := eq_or_ne k 0
  · exact .const 1
  have h : PDec (ext e fun _ => ℕ) fun x => n x.1 < (x.2 + 1) ^ k := by ptime
  exact .of_pdec_le (h.congr fun _ => Nat.lt_succ_iff.symm.trans (Nat.nthRoot_lt_iff hk)) (hn.pbound.of_le fun _ =>
    (Nat.le_self_pow hk _).trans (Nat.pow_nthRoot_le (.inl hk)))
/-- For a computed number `n ≥ B ≥ 2` there is a computed exponent `l` with `B ^ l ≤ n ≤ B ^ (2 * l)`. -/
theorem PTime.exists_pow_le_le_pow {B : ℕ} (hB : 1 < B) (hn : PTime e n) (le : ∀ a, B ≤ n a) :
    ∃ l : α → ℕ, PTime e l ∧ ∀ a, B ^ l a ≤ n a ∧ n a ≤ B ^ (2 * l a) :=
  ⟨_, (PTime.const B).log hn, fun a =>
    ⟨Nat.pow_log_le_self B (by have := le a; omega), le_pow_two_mul_log hB (le a)⟩⟩
/-- For large `t` there is a large `u` such that `u ^ k ≤ t ≤ u ^ (2 * k)`. -/
theorem PTime.exists_root {k : ℕ} (hk : 0 < k) (u₀ : ℕ) : ∃ t₀, ∀ ⦃α : Type u⦄ ⦃e : α → Tree⦄ ⦃t : α → ℕ⦄,
    PTime e t → (∀ a, t₀ ≤ t a) →
      ∃ u : α → ℕ, PTime e u ∧ ∀ a, u₀ ≤ u a ∧ u a ^ k ≤ t a ∧ t a ≤ u a ^ (2 * k) :=
  ⟨_, fun _ _ _ ht le => ⟨_, ht.nthRoot k, fun a => nthRoot_bounds hk (le a)⟩⟩
@[ptime] theorem PTime.sqrt (hn : PTime e n) : PTime e fun a => (n a).sqrt := by
  have h : PDec (ext e fun _ => ℕ) fun x => n x.1 < (x.2 + 1) ^ 2 := by ptime
  exact .of_pdec_le (h.congr fun _ => Nat.lt_succ_iff.symm.trans Nat.sqrt_lt') (hn.pbound.of_le fun _ =>
    Nat.sqrt_le_self _)
@[ptime] theorem PTime.dist (hm : PTime e m) (hn : PTime e n) : PTime e fun a => (m a).dist (n a) :=
  (hm.subNat hn).addNat (hn.subNat hm)

/-! ## Summing, multiplying and searching over the numbers less than a constant -/
section Range
open Finset
variable {f : α → ℕ → ℕ} {k : ℕ}

theorem PTime.sum_range_const (h : ∀ i < k, PTime e fun a => f a i) : PTime e fun a => ∑ i ∈ range k, f a i := by
  induction k with
  | zero => exact .const 0
  | succ k ih =>
    exact ((ih fun i hi => h i (hi.trans k.lt_succ_self)).addNat (h k k.lt_succ_self)).congr fun _ => sum_range_succ ..

theorem PTime.prod_range_const (h : ∀ i < k, PTime e fun a => f a i) : PTime e fun a => ∏ i ∈ range k, f a i := by
  induction k with
  | zero => exact .const 1
  | succ k ih =>
    exact ((ih fun i hi => h i (hi.trans k.lt_succ_self)).mulNat (h k k.lt_succ_self)).congr fun _ => prod_range_succ ..

theorem PTime.findGreatest_const {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)] (h : ∀ i ≤ k, PDec e fun a => p a i) :
    PTime e fun a => Nat.findGreatest (p a) k := by
  induction k with
  | zero => exact .const 0
  | succ k ih =>
    exact (PTime.ite (h _ le_rfl) (.const _) (ih fun i hi => h i (hi.trans k.le_succ))).congr fun _ =>
      Nat.findGreatest_succ k
end Range

/-! ## The types `Fin n` -/
section Fin
variable {i j : ∀ a, Fin (n a)}
@[ptime] theorem PDec.leFin (hi : PTime e i) (hj : PTime e j) : PDec e fun a => i a ≤ j a := PDec.leNat hi hj
@[ptime] theorem PDec.ltFin (hi : PTime e i) (hj : PTime e j) : PDec e fun a => i a < j a := PDec.ltNat hi hj
@[ptime] theorem PTime.finLast (hn : PTime e n) : PTime e fun a => Fin.last (n a) := hn
@[ptime] theorem PTime.finZero [∀ a, NeZero (n a)] : PTime e fun a => (0 : Fin (n a)) := PTime.const (0 : ℕ)
@[ptime] theorem PTime.finSucc (hi : PTime e i) : PTime e fun a => (i a).succ := PTime.succ hi
@[ptime] theorem PTime.finCastSucc (hi : PTime e i) : PTime e fun a => (i a).castSucc := hi
@[ptime] theorem PTime.finCastLE {h : ∀ a, n a ≤ m a} (hi : PTime e i) : PTime e fun a => Fin.castLE (h a) (i a) := hi
@[ptime] theorem PTime.finCast {h : ∀ a, n a = m a} (hi : PTime e i) : PTime e fun a => Fin.cast (h a) (i a) := hi
@[ptime] theorem PTime.finCastAdd (hi : PTime e i) : PTime e fun a => Fin.castAdd (m a) (i a) := hi
@[ptime] theorem PTime.finNatAdd (hm : PTime e m) (hi : PTime e i) : PTime e fun a => Fin.natAdd (m a) (i a) :=
  PTime.addNat hm hi

/-- Case distinction on an element of `Fin (n + 1)`: either it is zero, or it is a successor. -/
theorem PTime.finCases {δ : ∀ a, Fin (n a + 1) → Type} [∀ a i, Coded (δ a i)] {f : ∀ a i, δ a i}
    {i : ∀ a, Fin (n a + 1)} (hi : PTime e i) (hz : PTime e fun a => f a 0)
    (hs : PTime (ext e fun a => Fin (n a)) fun p => f p.1 p.2.succ) : PTime e fun a => f a (i a) := by
  have same (a : α) {x y} (h : x = y) : enc (f a x) = enc (f a y) := by rw [h]
  refine (PDec.eq hi .finZero).branch (PTree.congr hz.restrict fun a => same _ a.2)
    (PTree.congr (hs.pull (fun a : {a // ¬i a = 0} => ⟨a.1, (i a.1).pred a.2⟩)
      (PTree.self.node (PTime.pred hi.finVal.restrict))) fun a => same _ (Fin.succ_pred _ a.2).symm)

/-- Case distinction (zero or successor) on a variable in `Fin (n + 1)` that has one more variable after it. -/
theorem PTime.finCases_var {δ : ∀ a, Fin (n a + 1) → Type} [∀ a i, Coded (δ a i)]
    {f : ∀ a i, β a → δ a i} (hz : PTime (ext e β) fun p => f p.1 0 p.2)
    (hs : PTime (ext (ext e fun a => Fin (n a)) fun p => β p.1) fun p => f p.1.1 p.1.2.succ p.2) :
    PTime (ext (ext e fun a => Fin (n a + 1)) fun p => β p.1) fun p => f p.1.1 p.1.2 p.2 :=
  PTime.finCases (f := fun (p : Σ p : Σ a, Fin (n a + 1), β p.1) j => f p.1.1 j p.2) PTime.var.weaken
    (hz⟪fun p => ⟨p.1.1, p.2⟩⟫) (hs⟪fun p => ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩⟫)
end Fin

/-! ## The integers -/
section Int
variable {x y : α → ℤ}
@[ptime] theorem PTime.toNat (hx : PTime e x) : PTime e fun a => (x a).toNat :=
  PTime.fst (f := fun a => ((x a).toNat, (-x a).toNat)) hx
@[ptime] theorem PTime.negInt (hx : PTime e x) : PTime e fun a => -x a :=
  PTree.congr (PTree.node (PTree.snd hx) (PTree.fst hx)) fun a =>
    congrArg (fun z : ℤ => enc ((-x a).toNat, z.toNat)) (neg_neg _)
/-- An integer given as the difference of two computed natural numbers is computed in polynomial time. -/
theorem PTime.of_sub (hm : PTime e m) (hn : PTime e n) (h : ∀ a, x a = m a - n a) : PTime e x :=
  PTree.congr ((hm.subNat hn).pair (hn.subNat hm)) fun a =>
    congrArg (enc : ℕ × ℕ → Tree) (Prod.ext (by simp [h]) (by simp [h]))
@[ptime] theorem PTime.natCastInt (hn : PTime e n) : PTime e fun a => (n a : ℤ) :=
  .of_sub hn (.const 0) fun _ => by simp
@[ptime] theorem PTime.natAbs (hx : PTime e x) : PTime e fun a => (x a).natAbs :=
  (hx.toNat.addNat hx.negInt.toNat).congr fun _ => by omega
@[ptime] theorem PTime.addInt (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a + y a :=
  .of_sub (hx.toNat.addNat hy.toNat) (hx.negInt.toNat.addNat hy.negInt.toNat) fun _ => by omega
@[ptime] theorem PTime.subInt (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a - y a :=
  (hx.addInt hy.negInt).congr fun _ => sub_eq_add_neg ..
@[ptime] theorem PTime.mulInt (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a * y a := by
  refine .of_sub (m := fun a => (x a).toNat * (y a).toNat + (-x a).toNat * (-y a).toNat)
    (n := fun a => (x a).toNat * (-y a).toNat + (-x a).toNat * (y a).toNat) (by ptime) (by ptime) fun a => ?_
  conv_lhs => rw [← Int.toNat_sub_toNat_neg (x a), ← Int.toNat_sub_toNat_neg (y a)]
  push_cast
  ring
@[ptime] theorem PDec.leInt (hx : PTime e x) (hy : PTime e y) : PDec e fun a => x a ≤ y a :=
  (PDec.eq (hx.subInt hy).toNat (.const 0)).congr fun _ => by omega
@[ptime] theorem PDec.ltInt (hx : PTime e x) (hy : PTime e y) : PDec e fun a => x a < y a :=
  (PDec.leInt hy hx).not.congr fun _ => not_le.symm
@[ptime] theorem PTime.emodInt (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a % y a := by
  have h : PTime e fun a => if y a = 0 then x a else
      (((x a + (x a).natAbs * (y a).natAbs).toNat % (y a).natAbs : ℕ) : ℤ) := by ptime
  refine h.congr fun a => ?_
  split
  · simp [*]
  · have : ((x a).natAbs : ℤ) ≤ (x a).natAbs * (y a).natAbs := le_mul_of_one_le_right (by omega) (by omega)
    rw [Int.natCast_mod, Int.toNat_of_nonneg (by omega), Int.add_mul_emod_self_right, Int.natCast_natAbs,
      Int.emod_abs]
end Int

end Complexity
