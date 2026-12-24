import Mathlib
/-! # Fixed-point intervals

An interval is a pair of integers on the scale `3^p`. (The kernel hashes a literal by its low bits, so on a scale `2^p`
many terms would collide.) Each operation rounds outwards. The definitions use recursors and
force their arguments, so that the kernel runs them on literals. -/
noncomputable section
namespace Vrf.Numeric
open Real

/-- Evaluates `x` before it is used. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun n _ => k n.succ) x
def forceZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  Int.rec (fun n => force n fun n => k (.ofNat n)) (fun n => force n fun n => k (.negSucc n)) x
@[simp] theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl
@[simp] theorem forceZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceZ x k = k x := by cases x <;> simp [forceZ]

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl
theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl
/-! Integer operations that reach the kernel's operations on natural numbers in few steps. -/
def negN (a : ℕ) : ℤ := Nat.rec (.ofNat 0) (fun n _ => .negSucc n) a
def subN (a b : ℕ) : ℤ := Bool.rec (.negSucc (Nat.sub b a.succ)) (.ofNat (Nat.sub a b)) (Nat.ble b a)
def negZ (x : ℤ) : ℤ := Int.rec negN (fun a => .ofNat a.succ) x
def addZ (x y : ℤ) : ℤ := Int.rec (fun a => Int.rec (fun b => .ofNat (Nat.add a b)) (fun b => subN a b.succ) y)
  (fun a => Int.rec (fun b => subN b a.succ) (fun b => .negSucc (Nat.add a b).succ) y) x
def subZ (x y : ℤ) : ℤ := Int.rec (fun a => Int.rec (fun b => subN a b) (fun b => .ofNat (Nat.add a b).succ) y)
  (fun a => Int.rec (fun b => .negSucc (Nat.add a b)) (fun b => subN b a) y) x
def mulZ (x y : ℤ) : ℤ := Int.rec (fun a => Int.rec (fun b => .ofNat (Nat.mul a b)) (fun b => negN (Nat.mul a b.succ)) y)
  (fun a => Int.rec (fun b => negN (Nat.mul a.succ b)) (fun b => .ofNat (Nat.mul a.succ b.succ)) y) x
def nonneg (x : ℤ) : Bool := Int.rec (fun _ => true) (fun _ => false) x
def leZ (x y : ℤ) : Bool := Int.rec (fun a => Int.rec (fun b => Nat.ble a b) (fun _ => false) y)
  (fun a => Int.rec (fun _ => true) (fun b => Nat.ble b a) y) x
def ltZ (x y : ℤ) : Bool := not (leZ y x)
@[simp] theorem negN_eq (a : ℕ) : negN a = -a := by cases a <;> rfl
@[simp] theorem subN_eq (a b : ℕ) : subN a b = a - b := by
  unfold subN
  cases h : Nat.ble b a
  · have : ¬b ≤ a := by rw [← Nat.ble_eq, h]; simp
    simp only [Nat.sub_eq, Nat.succ_eq_add_one, Int.negSucc_eq]; omega
  · have : b ≤ a := Nat.le_of_ble_eq_true h
    simp only [Nat.sub_eq, Int.ofNat_eq_natCast]; omega
@[simp] theorem negZ_eq (x : ℤ) : negZ x = -x := by cases x <;> simp [negZ, Int.negSucc_eq]
@[simp] theorem addZ_eq (x y : ℤ) : addZ x y = x + y := by cases x <;> cases y <;> simp [addZ, Int.negSucc_eq] <;> omega
@[simp] theorem subZ_eq (x y : ℤ) : subZ x y = x - y := by cases x <;> cases y <;> simp [subZ, Int.negSucc_eq] <;> omega
@[simp] theorem mulZ_eq (x y : ℤ) : mulZ x y = x * y := by cases x <;> cases y <;> simp [mulZ, Int.negSucc_eq] <;> ring
@[simp] theorem nonneg_eq (x : ℤ) : nonneg x = decide (0 ≤ x) := by
  cases x <;> simp [nonneg]
@[simp] theorem leZ_eq (x y : ℤ) : leZ x y = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff]; cases x <;> cases y <;> simp [leZ, Int.negSucc_eq] <;> omega
@[simp] theorem ltZ_eq (x y : ℤ) : ltZ x y = decide (x < y) := by simp only [ltZ, leZ_eq, ← not_lt, decide_not, Bool.not_not]
/-- `Nat.log2`, in few steps on long numbers. -/
def lgAux (j : ℕ) : ℕ → ℕ → ℕ := j.rec (fun x s => Nat.add s x.log2) fun j ih x s => force (Nat.shiftLeft 1 j) fun t =>
  force (Nat.shiftRight x t) fun y => cond (Nat.beq y 0) (ih x s) (force (Nat.add s t) (ih y))
def lg (x : ℕ) : ℕ := force x fun x => lgAux 13 x 0
theorem lgAux_eq : ∀ j x s, lgAux j x s = s + x.log2
  | 0, _, _ => rfl
  | j + 1, x, s => by
    have e : lgAux (j + 1) x s = cond (Nat.beq (x >>> (1 <<< j)) 0) (lgAux j x s) (lgAux j (x >>> (1 <<< j)) (s + 1 <<< j)) := by
      simp only [lgAux, force_eq]; rfl
    rw [e, lgAux_eq j, lgAux_eq j, Nat.shiftRight_eq_div_pow]
    generalize 1 <<< j = t
    cases h : Nat.beq (x / 2 ^ t) 0
    · have : 2 ^ t ≤ x := by by_contra c; rw [Nat.div_eq_of_lt (not_le.1 c)] at h; cases h
      have := Nat.le_log_of_pow_le one_lt_two this
      simp only [cond_false, Nat.log2_eq_log_two, Nat.log_div_base_pow]; omega
    · rfl
@[simp] theorem lg_eq (x : ℕ) : lg x = x.log2 := by simp [lg, lgAux_eq]
def minZ (x y : ℤ) : ℤ := forceZ x fun x => forceZ y fun y => cond (leZ x y) x y
def maxZ (x y : ℤ) : ℤ := forceZ x fun x => forceZ y fun y => cond (leZ x y) y x
@[simp] theorem minZ_eq (x y : ℤ) : minZ x y = min x y := by simp [minZ, min_def]
@[simp] theorem maxZ_eq (x y : ℤ) : maxZ x y = max x y := by simp [maxZ, max_def]
/-- `⌊x/d⌋`, `⌈x/d⌉`, `⌊x/3^s⌋`, `⌈x/3^s⌉` and `x 3^s`. -/
def divDown (x d : ℤ) : ℤ := Int.rec (fun d => Int.rec (fun a => .ofNat (Nat.div a d)) (fun a => .negSucc (Nat.div a d)) x) (fun _ => 0) d
def divUp (x d : ℤ) : ℤ := Int.rec (fun d => Int.rec (fun a => Nat.rec (.ofNat 0) (fun a _ => .ofNat (Nat.div a d).succ) a)
  (fun a => negN (Nat.div a.succ d)) x) (fun _ => 0) d
def two (s : ℕ) : ℕ := Nat.shiftLeft 1 s
def unit (s : ℕ) : ℕ := Nat.pow 3 s
def down (x : ℤ) (s : ℕ) : ℤ := divDown x (.ofNat (unit s))
def up (x : ℤ) (s : ℕ) : ℤ := divUp x (.ofNat (unit s))
def lift (x : ℤ) (s : ℕ) : ℤ := mulZ x (.ofNat (unit s))
@[simp] theorem unit_eq (s : ℕ) : unit s = 3 ^ s := rfl
@[simp] theorem two_eq (s : ℕ) : two s = 2 ^ s := Nat.one_shiftLeft s
@[simp] theorem lift_eq (x : ℤ) (s : ℕ) : lift x s = x * 3 ^ s := by simp [lift]
theorem divDown_eq (x : ℤ) {d : ℤ} (h : 0 < d) : divDown x d = x / d := by
  obtain ⟨d, rfl⟩ := Int.eq_succ_of_zero_lt h
  cases x <;> rfl
theorem divUp_eq (x : ℤ) {d : ℤ} (h : 0 < d) : divUp x d = -divDown (-x) d := by
  obtain ⟨d, rfl⟩ := Int.eq_succ_of_zero_lt h
  rcases x with (_ | a) | a
  · change (0 : ℤ) = -((0 / (d + 1) : ℕ) : ℤ); simp
  · rfl
  · exact negN_eq _
theorem divDown_le (x : ℤ) {d : ℤ} (h : 0 < d) : (divDown x d : ℝ) ≤ x / d := by
  rw [le_div_iff₀ (by exact_mod_cast h), divDown_eq x h]; exact_mod_cast Int.ediv_mul_le x h.ne'
theorem le_divUp (x : ℤ) {d : ℤ} (h : 0 < d) : (x / d : ℝ) ≤ divUp x d := by
  have := divDown_le (-x) h
  rw [Int.cast_neg, neg_div] at this
  rw [divUp_eq x h, Int.cast_neg]; linarith
theorem down_le (x : ℤ) (s : ℕ) : (down x s : ℝ) ≤ x / 3 ^ s := by
  simpa [down] using divDown_le x (d := 3 ^ s) (by positivity)
theorem le_up (x : ℤ) (s : ℕ) : (x / 3 ^ s : ℝ) ≤ up x s := by
  simpa [up] using le_divUp x (d := 3 ^ s) (by positivity)

/-- An interval with the ends `lo/3^p` and `hi/3^p`. -/
structure I where (lo hi : ℤ)
namespace I
/-- `x` lies in the interval, read on the scale `3^p`. -/
def Mem (p : ℕ) (a : I) (x : ℝ) : Prop := a.lo ≤ x * 3 ^ p ∧ x * 3 ^ p ≤ a.hi
/-- The interval with both ends evaluated. -/
def of (lo hi : ℤ) : I := forceZ lo fun lo => forceZ hi fun hi => ⟨lo, hi⟩
@[simp] theorem of_eq (lo hi : ℤ) : of lo hi = ⟨lo, hi⟩ := by simp [of]
/-- Evaluates an interval before it is used. The operations return intervals with evaluated ends. -/
def use {α : Type} (a : I) (k : ℤ → ℤ → α) : α := I.rec k a
@[simp] theorem use_eq {α : Type} (a : I) (k : ℤ → ℤ → α) : use a k = k a.lo a.hi := rfl
def now {α : Type} (a : I) (k : I → α) : α := I.rec (fun l h => k ⟨l, h⟩) a
@[simp] theorem now_eq {α : Type} (a : I) (k : I → α) : now a k = k a := rfl

def int (p : ℕ) (z : ℤ) : I := forceZ (lift z p) fun x => ⟨x, x⟩
def frac (p : ℕ) (z : ℤ) (d : ℕ) : I := forceZ (lift z p) fun x => of (divDown x (.ofNat d)) (divUp x (.ofNat d))
def add (a b : I) : I := use a fun l h => use b fun l' h' => of (addZ l l') (addZ h h')
def neg (a : I) : I := use a fun l h => of (negZ h) (negZ l)
def sub (a b : I) : I := use a fun l h => use b fun l' h' => of (subZ l h') (subZ h l')
def mul (p : ℕ) (a b : I) : I := use a fun l h => use b fun l' h' =>
  cond (nonneg l && nonneg l') (of (down (mulZ l l') p) (up (mulZ h h') p))
    (forceZ (mulZ l l') fun w => forceZ (mulZ l h') fun x => forceZ (mulZ h l') fun y => forceZ (mulZ h h') fun z =>
      of (down (minZ (minZ w x) (minZ y z)) p) (up (maxZ (maxZ w x) (maxZ y z)) p))
/-- The quotient by a positive interval. -/
def div (p : ℕ) (a b : I) : I := use a fun l h => use b fun l' h' =>
  of (divDown (lift l p) (cond (nonneg l) h' l')) (divUp (lift h p) (cond (nonneg h) l' h'))
def abs (a : I) : I := use a fun l h => of (maxZ (maxZ l (negZ h)) 0) (maxZ h (negZ l))
def max (a b : I) : I := use a fun l h => use b fun l' h' => of (maxZ l l') (maxZ h h')
def min (a b : I) : I := use a fun l h => use b fun l' h' => of (minZ l l') (minZ h h')
/-- From the scale `p + s` to the scale `p`. -/
def coarse (s : ℕ) (a : I) : I := use a fun l h => of (down l s) (up h s)
/-- `acc x^n` by squaring, in `f` steps. -/
def powAux (p f : ℕ) : ℕ → I → I → I := f.rec (fun _ _ acc => acc) fun _ ih n x acc =>
  cond (Nat.beq n 0) acc (now (cond (Nat.beq (Nat.mod n 2) 0) acc (mul p acc x)) fun acc =>
    cond (Nat.beq n 1) acc (force (Nat.div n 2) fun m => now (mul p x x) fun y => ih m y acc))
def pow (p : ℕ) (a : I) (n : ℕ) : I := force n fun n => now a fun a =>
  powAux p n.log2.succ (Nat.div n 2) (now a.abs fun b => mul p b b) (cond (Nat.beq (Nat.mod n 2) 0) (int p 1) a)
def newton (n k : ℕ) : ℕ → ℕ := k.rec (fun x => x) fun _ ih x => force (Nat.div (Nat.add x (Nat.div n x)) 2) ih
def root (n : ℕ) : ℕ := force (lg n) fun l => newton n (l.log2 + 3) (two (l / 2 + 1))
def rootLo (n : ℕ) : ℕ := force n fun n => force (root n) fun x =>
  cond (Nat.ble (Nat.mul x x) n) x (cond (Nat.ble (Nat.mul x.pred x.pred) n) x.pred 0)
def rootHi (n : ℕ) : ℕ := force n fun n => force (root n) fun x =>
  cond (Nat.ble n (Nat.mul x x)) x (cond (Nat.ble n (Nat.mul x.succ x.succ)) x.succ n.succ)
def sqrt (p : ℕ) (a : I) : I := use a fun l h => of (.ofNat (rootLo (lift l p).toNat)) (.ofNat (rootHi (lift h p).toNat))
/-- From the lower end of `a` to the upper end of `b`. -/
def hull (a b : I) : I := use a fun l _ => use b fun _ h => ⟨l, h⟩

variable {p : ℕ} {a b : I} {x y : ℝ}
theorem P (p : ℕ) : (0 : ℝ) < 3 ^ p := by positivity
theorem mem_int (p : ℕ) (z : ℤ) : (int p z).Mem p z := by simp [int, Mem]
theorem mem_frac (p : ℕ) (z : ℤ) {d : ℕ} (h : 0 < d) : (frac p z d).Mem p (z / d) := by
  have e : (z / d * 3 ^ p : ℝ) = (z * 3 ^ p : ℤ) / (d : ℤ) := by push_cast; ring
  simp only [frac, forceZ_eq, of_eq, lift_eq, Mem, e]
  exact ⟨divDown_le _ (Int.natCast_pos.2 h), le_divUp _ (Int.natCast_pos.2 h)⟩
theorem Mem.add (ha : a.Mem p x) (hb : b.Mem p y) : (a.add b).Mem p (x + y) := by
  simp only [I.add, use_eq, of_eq, Mem, addZ_eq]; push_cast
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
theorem Mem.neg (ha : a.Mem p x) : a.neg.Mem p (-x) := by
  simp only [I.neg, use_eq, of_eq, Mem, negZ_eq]; push_cast
  constructor <;> linarith [ha.1, ha.2]
theorem Mem.sub (ha : a.Mem p x) (hb : b.Mem p y) : (a.sub b).Mem p (x - y) := by
  simp only [I.sub, use_eq, of_eq, Mem, subZ_eq]; push_cast
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
theorem corners {l h l' h' u v : ℝ} (a : l ≤ u) (b : u ≤ h) (c : l' ≤ v) (d : v ≤ h') :
    Min.min (Min.min (l * l') (l * h')) (Min.min (h * l') (h * h')) ≤ u * v ∧
      u * v ≤ Max.max (Max.max (l * l') (l * h')) (Max.max (h * l') (h * h')) := by
  simp only [min_le_iff, le_max_iff]
  constructor <;> by_contra! H <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := H <;>
    rcases le_total 0 v with s | s <;> rcases le_total 0 l with t | t <;> rcases le_total 0 h with r | r <;> nlinarith
theorem Mem.mul (ha : a.Mem p x) (hb : b.Mem p y) : (mul p a b).Mem p (x * y) := by
  have e : x * y * 3 ^ p = (x * 3 ^ p) * (y * 3 ^ p) / 3 ^ p := by have := P p; field_simp
  simp only [I.mul, use_eq, of_eq, forceZ_eq, Mem, e, mulZ_eq, nonneg_eq, minZ_eq, maxZ_eq, Bool.cond_eq_ite,
    Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  generalize x * 3 ^ p = u at *; generalize y * 3 ^ p = v at *
  have := P p
  split_ifs with h
  · have h1 : (0 : ℝ) ≤ a.lo := by exact_mod_cast h.1
    have h2 : (0 : ℝ) ≤ b.lo := by exact_mod_cast h.2
    refine ⟨(down_le _ _).trans ?_, le_trans ?_ (le_up _ _)⟩ <;> push_cast <;> gcongr <;> linarith
  · have c := corners a1 a2 b1 b2
    refine ⟨(down_le _ _).trans ?_, le_trans ?_ (le_up _ _)⟩ <;> push_cast <;> gcongr
    exacts [c.1, c.2]
theorem Mem.div (ha : a.Mem p x) (hb : b.Mem p y) (h : 0 < b.lo) : (div p a b).Mem p (x / y) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  have l0 : (0 : ℝ) < b.lo := by exact_mod_cast h
  have := P p
  have y0 : 0 < y := (pos_iff_pos_of_mul_pos (l0.trans_le b1)).2 this
  have h0 : 0 < b.hi := by have := l0.trans_le (b1.trans b2); exact_mod_cast this
  have e : x / y * 3 ^ p = (x * 3 ^ p) * 3 ^ p / (y * 3 ^ p) := by field_simp
  simp only [I.div, use_eq, of_eq, Mem, e, nonneg_eq, lift_eq, Bool.cond_eq_ite, decide_eq_true_eq]
  have v0 := l0.trans_le b1
  generalize x * 3 ^ p = u at *; generalize y * 3 ^ p = v at *
  have h0' : (0 : ℝ) < b.hi := by exact_mod_cast h0
  constructor <;> split_ifs with c
  · have c : (0 : ℝ) ≤ a.lo := by exact_mod_cast c
    refine (divDown_le _ h0).trans ?_; push_cast; gcongr; nlinarith
  · have c : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 c).le
    refine (divDown_le _ h).trans ?_; push_cast
    rw [div_le_div_iff₀ l0 v0]; nlinarith [mul_nonneg (sub_nonneg.2 a1) l0.le, mul_nonneg (neg_nonneg.2 c) (sub_nonneg.2 b1)]
  · have c : (0 : ℝ) ≤ a.hi := by exact_mod_cast c
    refine le_trans ?_ (le_divUp _ h); push_cast; gcongr
  · have c : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 c).le
    refine le_trans ?_ (le_divUp _ h0); push_cast
    rw [div_le_div_iff₀ v0 h0']; nlinarith [mul_nonneg (sub_nonneg.2 a2) h0'.le, mul_nonneg (neg_nonneg.2 c) (sub_nonneg.2 b2)]
theorem Mem.abs (ha : a.Mem p x) : a.abs.Mem p |x| := by
  have e : |x| * 3 ^ p = |x * 3 ^ p| := by rw [abs_mul, abs_of_pos (P p)]
  simp only [I.abs, use_eq, of_eq, Mem, e, maxZ_eq, negZ_eq]; push_cast
  obtain ⟨a1, a2⟩ := ha
  generalize x * 3 ^ p = u at *
  exact ⟨max_le (max_le (a1.trans (le_abs_self u)) (by linarith [neg_abs_le u])) (abs_nonneg u),
    abs_le.2 ⟨by linarith [le_max_right (a.hi : ℝ) (-a.lo)], a2.trans (le_max_left _ _)⟩⟩
theorem Mem.max (ha : a.Mem p x) (hb : b.Mem p y) : (a.max b).Mem p (Max.max x y) := by
  simp only [I.max, use_eq, of_eq, Mem, maxZ_eq, max_mul_of_nonneg _ _ (P p).le]; push_cast
  exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩
theorem Mem.min (ha : a.Mem p x) (hb : b.Mem p y) : (a.min b).Mem p (Min.min x y) := by
  simp only [I.min, use_eq, of_eq, Mem, minZ_eq, min_mul_of_nonneg _ _ (P p).le]; push_cast
  exact ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩
theorem Mem.coarse {s : ℕ} (ha : a.Mem (p + s) x) : (coarse s a).Mem p x := by
  have e : x * 3 ^ p = x * 3 ^ (p + s) / 3 ^ s := by rw [pow_add]; have := P s; field_simp
  simp only [I.coarse, use_eq, of_eq, Mem, e]
  have := P s
  refine ⟨(down_le _ _).trans ?_, le_trans ?_ (le_up _ _)⟩ <;> gcongr
  exacts [ha.1, ha.2]
theorem Mem.hull {z : ℝ} (ha : a.Mem p x) (hb : b.Mem p y) (h1 : x ≤ z) (h2 : z ≤ y) : (a.hull b).Mem p z := by
  have := P p
  simp only [I.hull, use_eq, Mem]
  exact ⟨ha.1.trans (by gcongr), le_trans (by gcongr) hb.2⟩
theorem mem_powAux : ∀ (f n : ℕ) {a b : I} {x y : ℝ}, n < 2 ^ f → a.Mem p x → b.Mem p y → (powAux p f n a b).Mem p (y * x ^ n)
  | 0, n, _, _, _, _, h, _, hb => by
    obtain rfl : n = 0 := by omega
    simpa [powAux] using hb
  | f + 1, n, a, b, x, y, h, ha, hb => by
    have ih := @mem_powAux f
    simp only [powAux, now_eq, force_eq, Bool.cond_eq_ite, Nat.beq_eq, nmod, ndiv] at ih ⊢
    have e (r) (hr : n % 2 = r) : y * x ^ n = y * x ^ r * (x * x) ^ (n / 2) := by
      rw [← sq, ← pow_mul, mul_assoc, ← pow_add, ← hr, Nat.mod_add_div]
    split_ifs with h0 h1 h2 h2
    · simpa [h0] using hb
    · omega
    · simpa [h1] using hb.mul ha
    · rw [e 0 h2, pow_zero, mul_one]; exact ih _ (by omega) (ha.mul ha) hb
    · rw [e 1 (by omega), pow_one]; exact ih _ (by omega) (ha.mul ha) (hb.mul ha)
theorem Mem.pow (ha : a.Mem p x) (n : ℕ) : (pow p a n).Mem p (x ^ n) := by
  simp only [I.pow, now_eq, force_eq, Bool.cond_eq_ite, Nat.beq_eq, nmod, ndiv]
  have e (r) (hr : n % 2 = r) : x ^ n = x ^ r * (|x| * |x|) ^ (n / 2) := by
    rw [abs_mul_abs_self, ← sq, ← pow_mul, ← pow_add, ← hr, Nat.mod_add_div]
  have l : n / 2 < 2 ^ n.log2.succ := (Nat.div_le_self _ _).trans_lt Nat.lt_log2_self
  split_ifs with h
  · rw [e 0 h]; exact mem_powAux _ _ l (ha.abs.mul ha.abs) (by simpa using mem_int p 1)
  · rw [e 1 (by omega), pow_one]; exact mem_powAux _ _ l (ha.abs.mul ha.abs) ha
theorem rootLo_sq (n : ℕ) : rootLo n * rootLo n ≤ n := by
  simp only [rootLo, force_eq, Bool.cond_eq_ite, Nat.ble_eq, Nat.mul_eq]
  split_ifs <;> first | assumption | simp
theorem sq_rootHi (n : ℕ) : n ≤ rootHi n * rootHi n := by
  simp only [rootHi, force_eq, Bool.cond_eq_ite, Nat.ble_eq, Nat.mul_eq]
  split_ifs <;> first | assumption | (simp only [Nat.succ_eq_add_one]; nlinarith)
theorem Mem.sqrt (ha : a.Mem p x) : (sqrt p a).Mem p √x := by
  have := P p
  have e : √x * 3 ^ p = √(x * 3 ^ p * 3 ^ p) := by
    rw [mul_assoc, mul_comm x, Real.sqrt_mul (by positivity), Real.sqrt_mul_self this.le, mul_comm]
  simp only [I.sqrt, use_eq, of_eq, Mem, e, lift_eq, Int.ofNat_eq_natCast, Int.cast_natCast]
  constructor
  · have r := rootLo_sq (a.lo * 3 ^ p).toNat
    generalize rootLo _ = t at r ⊢
    rcases le_total (a.lo * 3 ^ p) 0 with c | c
    · obtain rfl : t = 0 := by rw [Int.toNat_of_nonpos c] at r; simpa using r
      simp
    · have r : (t * t : ℤ) ≤ a.lo * 3 ^ p := by rw [← Int.toNat_of_nonneg c]; exact_mod_cast r
      have r : (t * t : ℝ) ≤ a.lo * 3 ^ p := by exact_mod_cast r
      exact le_sqrt_of_sq_le (by rw [sq]; exact r.trans (by gcongr; exact ha.1))
  · have r := sq_rootHi (a.hi * 3 ^ p).toNat
    generalize rootHi _ = t at r ⊢
    have r : a.hi * 3 ^ p ≤ (t * t : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast r)
    have r : (a.hi * 3 ^ p : ℝ) ≤ t * t := by exact_mod_cast r
    exact sqrt_le_iff.2 ⟨by positivity, by rw [sq]; exact le_trans (by gcongr; exact ha.2) r⟩
theorem Mem.le (ha : a.Mem p x) (hb : b.Mem p y) (h : a.hi ≤ b.lo) : x ≤ y := by
  have : (a.hi : ℝ) ≤ b.lo := by exact_mod_cast h
  exact le_of_mul_le_mul_right (ha.2.trans (this.trans hb.1)) (P p)
theorem Mem.lt (ha : a.Mem p x) (hb : b.Mem p y) (h : a.hi < b.lo) : x < y := by
  have : (a.hi : ℝ) < b.lo := by exact_mod_cast h
  exact lt_of_mul_lt_mul_right (ha.2.trans_lt (this.trans_le hb.1)) (P p).le
theorem Mem.pos (ha : a.Mem p x) (h : 0 < a.lo) : 0 < x := (mem_int p 0).lt ha (by simpa [int] using h) |>.trans_eq' (by simp)
end I
end Vrf.Numeric
