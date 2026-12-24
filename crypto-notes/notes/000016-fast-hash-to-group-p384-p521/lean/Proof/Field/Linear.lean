/-!
# Certificates for polynomial consequences over the natural numbers

A combination of equations and inequalities between polynomials of degree at most two is added up by
evaluation; what is left over has to be divisible by a modulus, or to be negative.
-/
namespace HashToGroup.Field.Lin

inductive E where
  | num (n : Nat)
  | var (i : Nat)
  | add (a b : E)
  | mul (a b : E)
  | smul (n : Nat) (a : E)
  | muls (a : E) (n : Nat)
  deriving Inhabited

def E.den (ρ : Lean.RArray Nat) : E → Nat
  | .num n => n
  | .var i => ρ.get i
  | .add a b => a.den ρ + b.den ρ
  | .mul a b => a.den ρ * b.den ρ
  | .smul n a => n * a.den ρ
  | .muls a n => a.den ρ * n

/-- A monomial is `4096 i + j`; index 0 stands for the factor one. -/
abbrev Poly := List (Nat × Int)

def atom (ρ : Lean.RArray Nat) (i : Nat) : Int := if i = 0 then 1 else (ρ.get i : Nat)
def mono (ρ : Lean.RArray Nat) (k : Nat) : Int := atom ρ (k / 4096) * atom ρ (k % 4096)

def Poly.den (ρ : Lean.RArray Nat) : Poly → Int
  | [] => 0
  | (k, c) :: r => c * mono ρ k + Poly.den ρ r

def ins (k : Nat) (c : Int) : Poly → Poly
  | [] => [(k, c)]
  | (k', c') :: r =>
    bif Nat.blt k' k then (k, c) :: (k', c') :: r
    else bif Nat.beq k k' then (bif Int.natAbs (c + c') == 0 then r else (k, c + c') :: r)
    else (k', c') :: ins k c r

theorem den_ins (ρ) (k c) (p : Poly) : (ins k c p).den ρ = c * mono ρ k + p.den ρ := by
  induction p with
  | nil => rfl
  | cons h r ih =>
    obtain ⟨k', c'⟩ := h
    simp only [ins]
    cases Nat.blt k' k
    · cases e : Nat.beq k k'
      · simp only [Bool.cond_false, Poly.den, ih]; omega
      · have := Nat.eq_of_beq_eq_true e
        subst this
        cases e' : Int.natAbs (c + c') == 0
        · simp only [Bool.cond_false, Bool.cond_true, Poly.den, Int.add_mul]; omega
        · have h0 : c + c' = 0 := by simpa using e'
          have : c * mono ρ k + c' * mono ρ k = 0 := by rw [← Int.add_mul, h0, Int.zero_mul]
          simp only [Bool.cond_false, Bool.cond_true, Poly.den]; omega
    · rfl

def key (a b : Nat) : Nat := bif Nat.blt a b then 4096 * b + a else 4096 * a + b

/-- The product of two monomials, if its degree is at most two. -/
def mulKey (a b : Nat) : Option Nat :=
  bif a == 0 then some b else bif b == 0 then some a
  else bif Nat.blt a 4096 && Nat.blt b 4096 then some (key a b) else none

theorem mono_zero (ρ) : mono ρ 0 = 1 := rfl

theorem mono_small (ρ) {a : Nat} (h : a < 4096) : mono ρ a = atom ρ a := by
  simp [mono, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, atom]

theorem mono_mulKey (ρ) {a b k : Nat} (h : mulKey a b = some k) : mono ρ k = mono ρ a * mono ρ b := by
  unfold mulKey at h
  cases ha : a == 0
  · cases hb : b == 0
    · cases hc : Nat.blt a 4096 && Nat.blt b 4096
      · simp [ha, hb, hc] at h
      · simp only [ha, hb, hc, Bool.cond_false, Bool.cond_true, Option.some.injEq] at h
        simp only [Bool.and_eq_true, Nat.blt_eq] at hc
        rw [mono_small ρ hc.1, mono_small ρ hc.2, ← h, key]
        cases Nat.blt a b
        · simp only [Bool.cond_false, mono]
          rw [show (4096 * a + b) / 4096 = a by omega, show (4096 * a + b) % 4096 = b by omega]
        · simp only [Bool.cond_true, mono]
          rw [show (4096 * b + a) / 4096 = b by omega, show (4096 * b + a) % 4096 = a by omega, Int.mul_comm]
    · simp only [ha, hb, Bool.cond_false, Bool.cond_true, Option.some.injEq] at h
      have : b = 0 := by simpa using hb
      subst this h; simp [mono_zero]
  · simp only [ha, Bool.cond_true, Option.some.injEq] at h
    have : a = 0 := by simpa using ha
    subst this h; simp [mono_zero]

/-- `acc + c m q`. -/
def addScaled (c : Int) (m : Nat) : Poly → Poly → Option Poly
  | [], acc => some acc
  | (k, d) :: r, acc =>
    match mulKey m k with
    | some k' => addScaled c m r (ins k' (c * d) acc)
    | none => none

theorem den_addScaled (ρ) (c m) (q acc res : Poly) (h : addScaled c m q acc = some res) :
    res.den ρ = acc.den ρ + c * mono ρ m * q.den ρ := by
  induction q generalizing acc with
  | nil => cases h; simp [Poly.den]
  | cons t r ih =>
    obtain ⟨k, d⟩ := t
    simp only [addScaled] at h
    split at h
    · rename_i k' hk
      rw [ih _ h, den_ins, mono_mulKey ρ hk]
      simp only [Poly.den, Int.mul_add]
      have : c * d * (mono ρ m * mono ρ k) = c * mono ρ m * (d * mono ρ k) := by ac_rfl
      omega
    · cases h

def mulInto (c : Int) (m : Nat) (q : Poly) : Poly → Poly → Option Poly
  | [], acc => some acc
  | (k, d) :: r, acc =>
    match mulKey m k with
    | some k' =>
      match addScaled (c * d) k' q acc with
      | some acc' => mulInto c m q r acc'
      | none => none
    | none => none

theorem den_mulInto (ρ) (c m) (q p acc res : Poly) (h : mulInto c m q p acc = some res) :
    res.den ρ = acc.den ρ + c * mono ρ m * (p.den ρ * q.den ρ) := by
  induction p generalizing acc with
  | nil => cases h; simp [Poly.den]
  | cons t r ih =>
    obtain ⟨k, d⟩ := t
    simp only [mulInto] at h
    split at h
    · rename_i k' hk
      split at h
      · rename_i acc' ha
        rw [ih _ h, den_addScaled ρ _ _ _ _ _ ha, mono_mulKey ρ hk]
        simp only [Poly.den, Int.mul_add, Int.add_mul]
        have : c * d * (mono ρ m * mono ρ k) * q.den ρ = c * mono ρ m * (d * mono ρ k * q.den ρ) := by ac_rfl
        omega
      · cases h
    · cases h

/-- `acc + c m e`. -/
def E.into : E → Int → Nat → Poly → Option Poly
  | .num n, c, m, acc => some (ins m (c * n) acc)
  | .var i, c, m, acc =>
    bif i == 0 || Nat.ble 4096 i then none else
    match mulKey m i with
    | some k => some (ins k c acc)
    | none => none
  | .add a b, c, m, acc =>
    match a.into c m acc with
    | some acc' => b.into c m acc'
    | none => none
  | .smul n b, c, m, acc => b.into (c * n) m acc
  | .muls b n, c, m, acc => b.into (c * n) m acc
  | .mul a b, c, m, acc =>
    match a.into 1 0 [], b.into 1 0 [] with
    | some p, some q => mulInto c m q p acc
    | _, _ => none

theorem den_into (ρ) (e : E) : ∀ c m acc res, e.into c m acc = some res →
    res.den ρ = acc.den ρ + c * mono ρ m * (e.den ρ : Nat) := by
  induction e with
  | num n =>
    intro c m acc res h; cases h
    rw [den_ins]; simp only [E.den]
    have : c * n * mono ρ m = c * mono ρ m * n := by ac_rfl
    omega
  | var i =>
    intro c m acc res h
    simp only [E.into] at h
    cases hi : (i == 0 || Nat.ble 4096 i)
    · simp only [hi, Bool.cond_false] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hi
      have h2 : i < 4096 := by
        have := hi.2
        rcases Nat.lt_or_ge i 4096 with w | w
        · exact w
        · rw [Nat.ble_eq_true_of_le w] at this; cases this
      split at h
      · rename_i k hk
        cases h
        rw [den_ins, mono_mulKey ρ hk, mono_small ρ h2]
        simp only [atom, hi.1, ite_false, E.den, Int.mul_assoc]; omega
      · cases h
    · simp [hi] at h
  | add a b iha ihb =>
    intro c m acc res h
    simp only [E.into] at h
    split at h
    · rename_i acc' ha
      rw [ihb _ _ _ _ h, iha _ _ _ _ ha]
      simp only [E.den, Int.natCast_add, Int.mul_add]; omega
    · cases h
  | mul a b iha ihb =>
    intro c m acc res h
    simp only [E.into] at h
    split at h
    · rename_i p q hp hq
      rw [den_mulInto ρ _ _ _ _ _ _ h, iha _ _ _ _ hp, ihb _ _ _ _ hq]
      simp [E.den, Poly.den, mono_zero]
    · cases h
  | smul n b ih =>
    intro c m acc res h
    rw [ih _ _ _ _ h]
    simp only [E.den, Int.natCast_mul]
    have : c * n * mono ρ m * (b.den ρ : Nat) = c * mono ρ m * (n * (b.den ρ : Nat)) := by ac_rfl
    omega
  | muls b n ih =>
    intro c m acc res h
    rw [ih _ _ _ _ h]
    simp only [E.den, Int.natCast_mul]
    have : c * n * mono ρ m * (b.den ρ : Nat) = c * mono ρ m * ((b.den ρ : Nat) * n) := by ac_rfl
    omega

inductive Fact where
  | eq (c : Int) (m : Nat) (l r : E)
  | le (c : Nat) (l r : E)

def Fact.Holds (ρ : Lean.RArray Nat) : Fact → Prop
  | .eq _ _ l r => l.den ρ = r.den ρ
  | .le _ l r => l.den ρ ≤ r.den ρ

def Holds (ρ : Lean.RArray Nat) : List Fact → Prop
  | [] => True
  | f :: r => f.Holds ρ ∧ Holds ρ r

def diff (c : Int) (m : Nat) (l r : E) (acc : Poly) : Option Poly :=
  match l.into c m acc with
  | some a => r.into (-c) m a
  | none => none

theorem den_diff (ρ) {c m l r acc res} (h : diff c m l r acc = some res) :
    res.den ρ = acc.den ρ + c * mono ρ m * ((l.den ρ : Nat) - (r.den ρ : Nat) : Int) := by
  unfold diff at h
  split at h
  · rename_i a ha
    rw [den_into ρ _ _ _ _ _ h, den_into ρ _ _ _ _ _ ha]
    simp only [Int.mul_sub, Int.neg_mul]; omega
  · cases h

/-- Subtracts the facts; `strict` refuses inequalities. -/
def run (strict : Bool) : List Fact → Poly → Option Poly
  | [], acc => some acc
  | .eq c m l r :: t, acc =>
    match diff (-c) m l r acc with
    | some a => run strict t a
    | none => none
  | .le c l r :: t, acc =>
    bif strict then none else
    match diff (-(c : Int)) 0 l r acc with
    | some a => run strict t a
    | none => none

theorem run_le (ρ) (s) (fs : List Fact) (acc res : Poly) (hs : Holds ρ fs) (h : run s fs acc = some res) :
    acc.den ρ ≤ res.den ρ ∧ (s = true → acc.den ρ = res.den ρ) := by
  induction fs generalizing acc with
  | nil => cases h; exact ⟨Int.le_refl _, fun _ => rfl⟩
  | cons f t ih =>
    cases f with
    | eq c m l r =>
      simp only [run] at h
      split at h
      · rename_i a ha
        have e : l.den ρ = r.den ρ := hs.1
        have := den_diff ρ ha
        rw [e, Int.sub_self, Int.mul_zero, Int.add_zero] at this
        rw [← this]; exact ih _ hs.2 h
      · cases h
    | le c l r =>
      simp only [run] at h
      cases s
      · simp only [Bool.cond_false] at h
        split at h
        · rename_i a ha
          have e : l.den ρ ≤ r.den ρ := hs.1
          have h1 := den_diff ρ ha
          have h2 := (ih _ hs.2 h).1
          refine ⟨Int.le_trans ?_ h2, nofun⟩
          have : 0 ≤ (c : Int) * ((r.den ρ : Nat) - (l.den ρ : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
          rw [h1, mono_zero]
          simp only [Int.mul_one, Int.neg_mul, Int.mul_sub] at *
          omega
        · cases h
      · cases h

def allDvd (m : Nat) : Poly → Bool
  | [] => true
  | (_, c) :: r => Int.natAbs c % m == 0 && allDvd m r

theorem dvd_den (ρ) {m : Nat} {p : Poly} (h : allDvd m p = true) : (m : Int) ∣ p.den ρ := by
  induction p with
  | nil => exact Int.dvd_zero _
  | cons t r ih =>
    obtain ⟨k, c⟩ := t
    simp only [allDvd, Bool.and_eq_true, beq_iff_eq] at h
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd_left.2 (Nat.dvd_of_mod_eq_zero h.1))) (ih h.2)

/-- The constant term, if all other coefficients are negative. -/
def top : Poly → Option Int
  | [] => some 0
  | (k, c) :: r =>
    match top r with
    | some t => bif k == 0 then some (c + t) else bif decide (c ≤ 0) then some t else none
    | none => none

theorem atom_nonneg (ρ i) : 0 ≤ atom ρ i := by unfold atom; split <;> omega

theorem den_le_top (ρ) {p : Poly} {t : Int} (h : top p = some t) : p.den ρ ≤ t := by
  induction p generalizing t with
  | nil => cases h; exact Int.le_refl _
  | cons x r ih =>
    obtain ⟨k, c⟩ := x
    simp only [top] at h
    split at h
    · rename_i u hu
      have := ih hu
      cases hk : k == 0
      · cases hc : decide (c ≤ 0)
        · simp [hk, hc] at h
        · simp only [hk, hc, Bool.cond_false, Bool.cond_true, Option.some.injEq] at h
          have hm : 0 ≤ mono ρ k := Int.mul_nonneg (atom_nonneg _ _) (atom_nonneg _ _)
          have : c * mono ρ k ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by simpa using hc) hm
          simp only [Poly.den]; omega
      · simp only [hk, Bool.cond_true, Option.some.injEq] at h
        have : k = 0 := by simpa using hk
        subst this
        simp only [Poly.den, mono_zero]; omega
    · cases h

def checkDvd (m : Nat) (a b : E) (fs : List Fact) : Bool :=
  match diff 1 0 a b [] with
  | some p => match run true fs p with
    | some q => allDvd m q
    | none => false
  | none => false

theorem dvd_of_check (ρ) (m : Nat) (a b : E) (fs : List Fact) (hs : Holds ρ fs) (h : checkDvd m a b fs = true) :
    (m : Int) ∣ ((a.den ρ : Nat) : Int) - ((b.den ρ : Nat) : Int) := by
  unfold checkDvd at h
  split at h
  · rename_i p hp
    split at h
    · rename_i q hq
      have h1 := den_diff ρ hp
      have h2 := (run_le ρ _ _ _ _ hs hq).2 rfl
      simp only [Poly.den, mono_zero, Int.mul_one, Int.one_mul, Int.zero_add] at h1
      rw [← h1, h2]; exact dvd_den ρ h
    · cases h
  · cases h

def checkLe (k : Nat) (a b : E) (fs : List Fact) : Bool :=
  match diff k 0 a b [] with
  | some p => match run false fs p with
    | some q => match top q with
      | some t => decide (t < k)
      | none => false
    | none => false
  | none => false

theorem le_of_check (ρ) (k : Nat) (a b : E) (fs : List Fact) (hs : Holds ρ fs) (h : checkLe k a b fs = true) :
    a.den ρ ≤ b.den ρ := by
  unfold checkLe at h
  split at h
  · rename_i p hp
    split at h
    · rename_i q hq
      split at h
      · rename_i t ht
        have h1 := den_diff ρ hp
        have h2 := (run_le ρ _ _ _ _ hs hq).1
        have h3 := den_le_top ρ ht
        have h4 : t < k := by simpa using h
        simp only [Poly.den, mono_zero, Int.mul_one, Int.zero_add] at h1
        apply Nat.le_of_not_lt
        intro hlt
        have : (k : Int) * 1 ≤ k * (((a.den ρ : Nat) : Int) - (b.den ρ : Nat)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · cases h
    · cases h
  · cases h

theorem eq_of_dvd_zero {a b : Nat} (h : ((0 : Nat) : Int) ∣ (a : Int) - (b : Int)) : a = b := by
  obtain ⟨q, h⟩ := h; omega

end HashToGroup.Field.Lin
