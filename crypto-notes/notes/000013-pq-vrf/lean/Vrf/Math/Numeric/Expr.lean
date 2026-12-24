import Vrf.Math.Numeric.Gauss
/-! # Expressions in one real variable, their values and their enclosures -/
noncomputable section
namespace Vrf.Numeric
open Real Finset

inductive Ex
  | var | pi | int (z : ℤ) | frac (z : ℤ) (d : ℕ)
  | add (a b : Ex) | sub (a b : Ex) | mul (a b : Ex) | div (a b : Ex) | max (a b : Ex) | min (a b : Ex) | rpow (a b : Ex)
  | neg (a : Ex) | abs (a : Ex) | exp (a : Ex) | log (a : Ex) | sqrt (a : Ex) | pow (a : Ex) (n : ℕ) | zpow (a : Ex) (n : ℤ)
  | sum (n : ℕ) (f : ℕ → Ex) | prod (n : ℕ) (f : ℕ → Ex) | ite (c : Bool) (a b : Ex) | tail (c u : Ex)

namespace Ex
/-- The value at the point `x`. -/
def val (x : ℝ) : Ex → ℝ
  | var => x | pi => π | int z => z | frac z d => z / d
  | add a b => val x a + val x b | sub a b => val x a - val x b | mul a b => val x a * val x b | div a b => val x a / val x b
  | max a b => Max.max (val x a) (val x b) | min a b => Min.min (val x a) (val x b) | rpow a b => val x a ^ val x b
  | neg a => -val x a | abs a => |val x a| | exp a => rexp (val x a) | log a => Real.log (val x a) | sqrt a => √(val x a)
  | pow a n => val x a ^ n | zpow a n => val x a ^ n
  | sum n f => ∑ i ∈ range n, val x (f i) | prod n f => ∏ i ∈ range n, val x (f i)
  | ite c a b => cond c (val x a) (val x b) | tail c u => Numeric.tail (val x c) (val x u)

def one {α : Type} (a : Option I) (k : I → Option α) : Option α := Option.rec none (fun a => I.now a k) a
def both {α : Type} (a b : Option I) (k : I → I → Option α) : Option α := one a fun a => one b fun b => k a b
def quot (p : ℕ) (a b : I) : Option I := cond (ltZ 0 b.lo) (some (I.div p a b)) (cond (ltZ b.hi 0) (some (I.div p a.neg b.neg)) none)
def fold (op : I → I → I) (f : ℕ → Option I) (n : ℕ) : ℕ → I → Option I := n.rec (fun _ s => some s) fun _ ih i s =>
  one (f i) fun a => I.now (op s a) fun s => force i.succ fun i => ih i s
/-- The number of terms after which `exp (-c (u + k)²)` is below `3^-p`. -/
def terms (p : ℕ) (c u : I) : ℕ := I.rootHi (divUp (lift (p + p / 8 + 1 : ℕ) p) c.lo).toNat + (down (negZ u.lo) p).toNat + 2
/-- An enclosure on the scale `3^p` of the values at all points of `X`. -/
def eval (p : ℕ) (X : I) (e : Ex) : Option I := e.rec (some X) (some (I.pi p)) (fun z => some (I.int p z))
  (fun z d => force d fun d => cond (Nat.ble 1 d) (some (I.frac p z d)) none)
  (fun _ _ a b => both a b fun a b => some (a.add b)) (fun _ _ a b => both a b fun a b => some (a.sub b))
  (fun _ _ a b => both a b fun a b => some (I.mul p a b)) (fun _ _ a b => both a b (quot p))
  (fun _ _ a b => both a b fun a b => some (a.max b)) (fun _ _ a b => both a b fun a b => some (a.min b))
  (fun _ _ a b => both a b fun a b => cond (ltZ 0 a.lo) (some (I.exp p (I.mul p (I.log p a) b))) none)
  (fun _ a => one a fun a => some a.neg) (fun _ a => one a fun a => some a.abs) (fun _ a => one a fun a => some (I.exp p a))
  (fun _ a => one a fun a => cond (ltZ 0 a.lo) (some (I.log p a)) none) (fun _ a => one a fun a => some (I.sqrt p a))
  (fun _ n a => one a fun a => some (I.pow p a n))
  (fun _ n a => one a fun a => Int.rec (fun n => some (I.pow p a n)) (fun n => I.now (I.pow p a n.succ) (quot p (I.int p 1))) n)
  (fun n _ f => fold I.add f n 0 ⟨0, 0⟩) (fun n _ f => fold (I.mul p) f n 0 (I.int p 1)) (fun c _ _ a b => cond c a b)
  (fun _ _ c u => both c u fun c u => cond (ltZ 0 c.lo) (I.tail p c u (terms p c u)) none)

theorem one_some {α : Type} {a : Option I} {k : I → Option α} {t : α} (h : one a k = some t) : ∃ u, a = some u ∧ k u = some t := by
  cases a with
  | none => cases h
  | some u => exact ⟨u, rfl, by simpa [one] using h⟩
theorem both_some {α : Type} {a b : Option I} {k : I → I → Option α} {t : α} (h : both a b k = some t) :
    ∃ u v, a = some u ∧ b = some v ∧ k u v = some t := by
  obtain ⟨u, a, h⟩ := one_some h; obtain ⟨v, b, h⟩ := one_some h; exact ⟨u, v, a, b, h⟩
theorem cond_some {α : Type} {c : Bool} {a : Option α} {t : α} (h : cond c a none = some t) : c = true ∧ a = some t := by
  cases c <;> simp_all
theorem mem_quot {p : ℕ} {a b t : I} {x y : ℝ} (ha : a.Mem p x) (hb : b.Mem p y) (h : quot p a b = some t) : t.Mem p (x / y) := by
  simp only [quot, ltZ_eq, Bool.cond_eq_ite, decide_eq_true_eq] at h
  split_ifs at h with c d <;> cases h
  · exact ha.div hb c
  · rw [← neg_div_neg_eq]; exact ha.neg.div hb.neg (by simpa [I.neg, negZ_eq] using d)
theorem mem_fold {p : ℕ} {op : I → I → I} {f : ℕ → Option I} {g acc : ℕ → ℝ} (hf : ∀ i t, f i = some t → t.Mem p (g i))
    (step : ∀ i s a, s.Mem p (acc i) → a.Mem p (g i) → (op s a).Mem p (acc (i + 1))) {t : I} :
    ∀ (n i : ℕ) (s : I), s.Mem p (acc i) → fold op f n i s = some t → t.Mem p (acc (i + n))
  | 0, _, _, hs, h => by cases h; exact hs
  | n + 1, i, s, hs, h => by
    obtain ⟨a, e, h⟩ := one_some h
    rw [I.now_eq, force_eq] at h
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact mem_fold hf step n _ _ (step i s a hs (hf i a e)) h
theorem mem_eval {p : ℕ} {X : I} {x : ℝ} (hx : X.Mem p x) (e : Ex) : ∀ {t : I}, eval p X e = some t → t.Mem p (e.val x) := by
  induction e with
  | var => intro t h; cases h; exact hx
  | pi => intro t h; rw [← Option.some.inj h]; exact I.mem_pi p
  | int z => intro t h; cases h; exact I.mem_int p z
  | frac z d =>
    intro t h
    obtain ⟨c, h⟩ := cond_some ((force_eq d fun d => cond (Nat.ble 1 d) (some (I.frac p z d)) none).symm.trans h)
    cases h; exact I.mem_frac p z (Nat.le_of_ble_eq_true c)
  | add a b ha hb => intro t h; obtain ⟨u, v, a, b, h⟩ := both_some h; rw [← Option.some.inj h]; exact (ha a).add (hb b)
  | sub a b ha hb => intro t h; obtain ⟨u, v, a, b, h⟩ := both_some h; rw [← Option.some.inj h]; exact (ha a).sub (hb b)
  | mul a b ha hb => intro t h; obtain ⟨u, v, a, b, h⟩ := both_some h; rw [← Option.some.inj h]; exact (ha a).mul (hb b)
  | div a b ha hb => intro t h; obtain ⟨u, v, a, b, h⟩ := both_some h; exact mem_quot (ha a) (hb b) h
  | max a b ha hb => intro t h; obtain ⟨u, v, a, b, h⟩ := both_some h; rw [← Option.some.inj h]; exact (ha a).max (hb b)
  | min a b ha hb => intro t h; obtain ⟨u, v, a, b, h⟩ := both_some h; rw [← Option.some.inj h]; exact (ha a).min (hb b)
  | rpow a b ha hb =>
    intro t h
    obtain ⟨u, v, a, b, h⟩ := both_some h
    obtain ⟨c, h⟩ := cond_some h; rw [← Option.some.inj h]
    have c : 0 < u.lo := by simpa using c
    rw [val, rpow_def_of_pos ((ha a).pos c)]; exact (((ha a).log c).mul (hb b)).exp
  | neg a ha => intro t h; obtain ⟨u, a, h⟩ := one_some h; rw [← Option.some.inj h]; exact (ha a).neg
  | abs a ha => intro t h; obtain ⟨u, a, h⟩ := one_some h; rw [← Option.some.inj h]; exact (ha a).abs
  | exp a ha => intro t h; obtain ⟨u, a, h⟩ := one_some h; rw [← Option.some.inj h]; exact (ha a).exp
  | log a ha =>
    intro t h
    obtain ⟨u, a, h⟩ := one_some h
    obtain ⟨c, h⟩ := cond_some h; rw [← Option.some.inj h]
    exact (ha a).log (by simpa using c)
  | sqrt a ha => intro t h; obtain ⟨u, a, h⟩ := one_some h; rw [← Option.some.inj h]; exact (ha a).sqrt
  | pow a n ha => intro t h; obtain ⟨u, a, h⟩ := one_some h; rw [← Option.some.inj h]; exact (ha a).pow n
  | zpow a n ha =>
    intro t h
    obtain ⟨u, a, h⟩ := one_some h
    cases n with
    | ofNat n => rw [← Option.some.inj h]; simpa [val] using (ha a).pow n
    | negSucc n => simpa [val] using mem_quot (I.mem_int p 1) ((ha a).pow (n + 1)) ((I.now_eq _ _).symm.trans h)
  | sum n f hf =>
    intro t h
    simpa [val] using mem_fold (acc := fun n => ∑ i ∈ range n, val x (f i)) (fun i _ => hf i)
      (fun i s a hs ha => by rw [sum_range_succ]; exact hs.add ha) n 0 _ (by simpa using I.mem_zero p) h
  | prod n f hf =>
    intro t h
    simpa [val] using mem_fold (acc := fun n => ∏ i ∈ range n, val x (f i)) (fun i _ => hf i)
      (fun i s a hs ha => by rw [prod_range_succ]; exact hs.mul ha) n 0 _ (by simpa using I.mem_int p 1) h
  | ite c a b ha hb => intro t h; cases c; exacts [hb h, ha h]
  | tail c u hc hu => intro t h; obtain ⟨a, b, c, u, h⟩ := both_some h; exact I.mem_tail (hc c) (hu u) (cond_some h).2

/-- `a ≤ b` on `X`, or `a < b` if `strict`. -/
def test (p : ℕ) (strict : Bool) (a b : Ex) (X : I) : Bool :=
  Option.rec false id (both (eval p X a) (eval p X b) fun u v => some (cond strict (ltZ u.hi v.lo) (leZ u.hi v.lo)))
def all (t : ℕ → Bool) (n : ℕ) : Bool := n.rec true fun i ih => force i fun i => cond (t i) ih false

theorem rec_true {o : Option Bool} (h : (Option.rec false id o : Bool) = true) : o = some true := by cases o <;> simp_all
theorem of_test {p : ℕ} {s : Bool} {a b : Ex} {X : I} {x : ℝ} (hx : X.Mem p x) (h : test p s a b X = true) :
    cond s (a.val x < b.val x) (a.val x ≤ b.val x) := by
  obtain ⟨u, v, ha, hb, h⟩ := both_some (rec_true h)
  cases s
  · exact (mem_eval hx a ha).le (mem_eval hx b hb) (by simpa using h)
  · exact (mem_eval hx a ha).lt (mem_eval hx b hb) (by simpa using h)
theorem of_all {t : ℕ → Bool} : ∀ {n : ℕ}, all t n = true → ∀ i < n, t i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h : cond (t n) (all t n) false = true := by simpa only [all, force_eq] using h
    simp only [Bool.cond_false_right, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    exacts [of_all h.2 i c, h.1]
/-- A closed inequality. -/
theorem closed (p : ℕ) (s : Bool) (a b : Ex) {x y : ℝ} (ha : a.val 0 = x) (hb : b.val 0 = y) (h : test p s a b ⟨0, 0⟩ = true) :
    cond s (x < y) (x ≤ y) := ha ▸ hb ▸ of_test (I.mem_zero p) h
/-- An inequality at each `i < n`. -/
theorem onRange (p n : ℕ) (s : Bool) (a b : ℕ → Ex) {u v : ℕ → ℝ} (ha : ∀ i, (a i).val 0 = u i) (hb : ∀ i, (b i).val 0 = v i)
    (c : all (fun i => test p s (a i) (b i) ⟨0, 0⟩) n = true) (i : ℕ) (hi : i < n) : cond s (u i < v i) (u i ≤ v i) :=
  closed p s _ _ (ha i) (hb i) (of_all c i hi)
end Ex
end Vrf.Numeric
