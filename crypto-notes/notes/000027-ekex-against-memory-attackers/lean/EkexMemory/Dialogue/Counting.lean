import EkexMemory.Dialogue.Verdict

/-!
# The odds in whole numbers

For a field of 53 elements, all odds at one depth of the tree have a common denominator. Here the sums over the tree are
computed from the numerators, in a way that the kernel can do quickly.
-/

namespace EkexMemory

/-- The numerators of the odds. -/
abbrev Counts : Type := Bool → Evidence → ℕ

namespace Counts
variable {β : Type} {n : ℕ}

/-! ## Making the kernel compute a table once -/

def evaluate (n : ℕ) (k : ℕ → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k m.succ

def tabulate (f : Evidence → ℕ) (k : (Evidence → ℕ) → β) : β :=
  evaluate (f .nothing) fun a => evaluate (f (.once false)) fun b => evaluate (f (.once true)) fun c =>
  evaluate (f (.often false)) fun d => evaluate (f (.often true)) fun e => k fun
    | .nothing => a | .once x => bif x then c else b | .often x => bif x then e else d | .both => f .both

def remember (W : Counts) (k : Counts → β) : β :=
  tabulate (W false) fun f => tabulate (W true) fun t => k fun a => bif a then t else f

theorem evaluate_eq (n : ℕ) (k : ℕ → β) : evaluate n k = k n := by cases n <;> rfl

theorem tabulate_eq (f : Evidence → ℕ) (k : (Evidence → ℕ) → β) : tabulate f k = k f := by
  simp only [tabulate, evaluate_eq]
  exact congrArg k (funext (by rintro (_ | ⟨_ | _⟩ | ⟨_ | _⟩ | _) <;> rfl))

theorem remember_eq (W : Counts) (k : Counts → β) : remember W k = k W := by
  simp only [remember, tabulate_eq]
  exact congrArg k (funext (by rintro (_ | _) <;> rfl))

/-! ## One dialogue multiplies the denominator by `unit` -/

def unit : ℕ := 53 * 4096 * 4096

/-- The odds with the numerators `W` and the denominator `s`. -/
def odds (W : Counts) (s : ℚ) : Odds := fun a e => W a e / s

def force (Q : Topic) (a : Bool) : ℕ := bif a == Q.v then Q.γ.1 else Q.φ.1

def closes (Q : Topic) (a asks : Bool) : ℕ := (bif a == Q.v && asks then 1 else 53) * (4096 - force Q a)

def opens (Q : Topic) (a asks : Bool) : ℕ := bif a == Q.v && asks then 52 * 4096 + force Q a else 53 * force Q a

def afterOpen (W : Counts) (Q : Topic) (ask : Evidence → Chance) (asked : Bool) : Counts := fun a e =>
  W a e * (bif asked then (ask e).1 else 4096 - (ask e).1) * opens Q a asked

/-- The sum of `f` over the states that one more piece of evidence for `x` turns into the given one. -/
def inflow (f : Evidence → ℕ) (x : Bool) : Evidence → ℕ
  | .nothing => 0
  | .once y => bif x == y then f .nothing else 0
  | .often y => bif x == y then f (.once y) + f (.often y) else 0
  | .both => f (.once (!x)) + f (.often (!x)) + f .both

def afterClosed (W : Counts) (Q : Topic) (ask : Evidence → Chance) : Counts := fun a e =>
  W a e * (4096 - (ask e).1) * closes Q a false + inflow (fun e => W a e * (ask e).1) (!Q.v) e * closes Q a true

theorem cast_rest (c : Chance) : ((4096 - c.1 : ℕ) : ℚ) = 4096 - c.1 := by
  rw [Nat.cast_sub (Nat.le_of_lt_succ c.2)]; norm_num

theorem cast_opens (Q : Topic) (a asks : Bool) : (opens Q a asks : ℚ) = 53 * 4096 * Q.opens (1 / 53) a asks := by
  by_cases h : a = Q.v <;> cases asks <;> simp [opens, force, Topic.opens, Topic.force, Chance.value, Bool.cond_eq_ite, h] <;> ring

theorem cast_closes (Q : Topic) (a asks : Bool) : (closes Q a asks : ℚ) = 53 * 4096 * (1 - Q.opens (1 / 53) a asks) := by
  by_cases h : a = Q.v <;> cases asks <;>
    simp [closes, force, Topic.opens, Topic.force, Chance.value, Bool.cond_eq_ite, h, cast_rest] <;> ring

theorem odds_afterOpen (W : Counts) (s : ℚ) (Q ask asked) :
    (W.odds s).afterOpen (1 / 53) Q ask asked = (W.afterOpen Q ask asked).odds (s * unit) := by
  funext a e
  simp only [odds, Odds.afterOpen, afterOpen, Nat.cast_mul, cast_opens, ← div_div]
  cases asked <;> simp [Chance.value, cast_rest, unit] <;> ring

theorem odds_afterClosed (W : Counts) (s : ℚ) (Q ask) :
    (W.odds s).afterClosed (1 / 53) Q ask = (W.afterClosed Q ask).odds (s * unit) := by
  funext a e
  simp only [odds, Odds.afterClosed, afterClosed, Nat.cast_mul, Nat.cast_add, cast_closes, cast_rest, ← div_div]
  rcases e with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;> cases Q.v <;>
    simp [Finset.sum_filter, Evidence.sum_eq, Evidence.add, inflow, Chance.value, unit] <;> ring

/-! ## A leaf -/

def target (W : Counts) (r : Bool → Bool) : ℕ :=
  let available (x : Bool) := (bif r x then W x (.once x) else 0) + W x (.often x)
  min (available false) (available true)

/-- `m` times the probability that Bob keeps the run, rounded up. -/
def kept (W : Counts) (r : Bool → Bool) (m : ℕ) : Evidence → ℕ
  | .once x => m * (W.target r - W x (.often x)) / W x (.once x) + 1
  | .often x => min m (m * W.target r / W x (.often x) + 1)
  | _ => 0

theorem odds_target (W : Counts) {s : ℚ} (pos : 0 < s) (r) : (W.odds s).target r = W.target r / s := by
  rw [target, Nat.cast_min, ← min_div_div_right pos.le, Odds.target]
  cases r₀ : r false <;> cases r₁ : r true <;> simp [odds, add_div, r₀, r₁]

theorem le_kept (W : Counts) {s : ℚ} (pos : 0 < s) (r) (m : ℕ) (e : Evidence) : m * (W.odds s).keep r e ≤ W.kept r m e := by
  have up (x y : ℕ) : (x : ℚ) / y ≤ (x / y + 1 : ℕ) := by
    obtain rfl | h := y.eq_zero_or_pos
    · simp
    · rw [div_le_iff₀' (Nat.cast_pos.2 h)]
      exact_mod_cast (Nat.lt_mul_div_succ x h).le
  cases e with
  | nothing | both => simp [Odds.keep, kept]
  | once x =>
    have : max 0 (W.target r / s - W x (.often x) / s) = (W.target r - W x (.often x) : ℕ) / s := by
      obtain h | h := le_total (W.target r) (W x (.often x))
      · rw [Nat.sub_eq_zero_of_le h, max_eq_left (sub_nonpos.2 (by gcongr))]; simp
      · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.2 (by gcongr)), sub_div]
    refine le_of_eq_of_le ?_ (up _ _)
    simp only [Odds.keep, odds_target W pos, odds, this, div_div_div_cancel_right₀ pos.ne', Nat.cast_mul, mul_div_assoc]
  | often x =>
    simp only [Odds.keep, odds_target W pos, odds, div_div_div_cancel_right₀ pos.ne', kept, Nat.cast_min]
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg m), mul_one, ← mul_div_assoc, ← Nat.cast_mul]
    exact min_le_min le_rfl (up _ _)

/-! ## Sums over the leaves -/

def total (value : Counts → (Bool → Bool) → ℕ) : {n : ℕ} → Strategy n → Counts → ℕ
  | _, .discard, _ => 0
  | _, .leaf r, W => W.remember (value · r)
  | _, .node Q ask c o₁ o₀, W => W.remember fun W =>
    total value c (W.afterClosed Q ask) + total value o₁ (W.afterOpen Q ask true) + total value o₀ (W.afterOpen Q ask false)

/-- A relation that holds at the leaves, and respects sums, holds at the root. -/
theorem keeps_total {R : ℚ → ℚ → Prop} (zero : R 0 0) (add : ∀ {x x' y y'}, R x x' → R y y' → R (x + y) (x' + y')) {a x : Bool}
    {value} (leaf : ∀ (W : Counts) r, ∀ s > 0, R ((Strategy.leaf r).keeps (1 / 53) a x (W.odds s)) ((value W r : ℕ) / s))
    (S : Strategy n) (W : Counts) {s : ℚ} (pos : 0 < s) :
    R (S.keeps (1 / 53) a x (W.odds s)) (total value S W / (s * unit ^ n)) := by
  induction S generalizing W s with
  | discard => simpa [Strategy.keeps, total] using zero
  | leaf r => simpa only [total, remember_eq, pow_zero, mul_one] using leaf W r s pos
  | node Q ask c o₁ o₀ hc h₁ h₀ =>
    have pos' : 0 < s * unit := mul_pos pos (by norm_num [unit])
    simp only [Strategy.keeps, total, remember_eq, odds_afterOpen, odds_afterClosed, Nat.cast_add, add_div, pow_succ', ← mul_assoc]
    exact add (add (hc _ pos') (h₁ _ pos')) (h₀ _ pos')

def initial : Counts := fun _ e => if e = .nothing then 1 else 0

theorem odds_initial : initial.odds 1 = Odds.initial := by
  funext a e
  simp [odds, initial, Odds.initial]

theorem keeps_right (S : Strategy n) (a : Bool) : S.keeps (1 / 53) a a .initial = total target S initial / (1 * unit ^ n) := by
  rw [← odds_initial]
  refine keeps_total (R := Eq) rfl (congrArg₂ _) (fun W r s pos => ?_) S _ one_pos
  exact (Odds.Nonneg.balanced (fun a e => div_nonneg (Nat.cast_nonneg _) pos.le) r a).trans (W.odds_target pos r)

def wrong (a : Bool) (W : Counts) (r : Bool → Bool) : ℕ :=
  W.kept r (W a (.once (!a))) (.once (!a)) + W.kept r (W a (.often (!a))) (.often (!a))

theorem keeps_wrong (S : Strategy n) (a : Bool) :
    S.keeps (1 / 53) a (!a) .initial ≤ total (wrong a) S initial / (1 * unit ^ n) := by
  rw [← odds_initial]
  refine keeps_total (R := (· ≤ ·)) le_rfl add_le_add (fun W r s pos => ?_) S _ one_pos
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right
    ((add_le_add (W.le_kept pos r _ _) (W.le_kept pos r _ _)).trans (Nat.cast_add _ _).ge) pos.le)
  simp only [Strategy.keeps, odds]
  ring

/-! ## The recursion for wrong decoding -/

structure Table where
  get : Evidence → ℕ

def riskStep (a : Bool) (Q : Topic) (ask : Chance) (quiet learned o₁ o₀ : ℕ) : ℕ :=
  ask.1 * (53 * force Q a * o₁ + (4096 - force Q a) * bif a == Q.v then learned + 52 * o₁ else 53 * max learned o₁) +
    (4096 - ask.1) * 53 * (force Q a * o₀ + (4096 - force Q a) * quiet)

def risk (a : Bool) : {n : ℕ} → Strategy n → Counts → Table
  | _, .discard, _ => ⟨fun _ => 0⟩
  | _, .leaf r, W => W.remember fun W => tabulate (fun e => if e.guess = some (!a) then W.kept r (2 ^ 40) e else 0) .mk
  | _, .node Q ask c o₁ o₀, W => W.remember fun W =>
    match risk a c (W.afterClosed Q ask), risk a o₁ (W.afterOpen Q ask true), risk a o₀ (W.afterOpen Q ask false) with
    | ⟨c⟩, ⟨o₁⟩, ⟨o₀⟩ => tabulate (fun e => riskStep a Q (ask e) (c e) (c (e.add (!Q.v))) (o₁ e) (o₀ e)) .mk

theorem riskStep_le (a : Bool) (Q : Topic) (ask : Chance) {s x y z t : ℚ} {X Y Z T : ℕ} (pos : 0 < s) (hx : x ≤ X / s)
    (hy : y ≤ Y / s) (hz : z ≤ Z / s) (ht : t ≤ T / s) :
    Strategy.riskStep (1 / 53) a Q ask.value x y z t ≤ riskStep a Q ask X Y Z T / (s * unit) := by
  refine le_of_le_of_eq (b := Strategy.riskStep (1 / 53) a Q ask.value (X / s) (Y / s) (Z / s) (T / s)) ?_ ?_
  · have := ask.nonneg
    have := sub_nonneg.2 ask.le_one
    have := Q.force_nonneg a
    have := sub_nonneg.2 (Q.force_le_one a)
    unfold Strategy.riskStep
    split <;> gcongr
  · simp only [Strategy.riskStep, max_div_div_right pos.le, ← div_div]
    by_cases h : a = Q.v <;> simp [riskStep, force, Topic.force, Chance.value, Bool.cond_eq_ite, h, cast_rest, unit] <;> ring

theorem risk_le (a : Bool) (S : Strategy n) (W : Counts) {s : ℚ} (pos : 0 < s) (e : Evidence) :
    S.risk (1 / 53) a (W.odds s) e ≤ (risk a S W).get e / (2 ^ 40 * unit ^ n) := by
  have unit_pos : (0 : ℚ) < unit := by norm_num [unit]
  induction S generalizing W s e with
  | discard => simp [Strategy.risk, risk]
  | leaf r =>
    simp only [Strategy.risk, risk, remember_eq, tabulate_eq, pow_zero, mul_one]
    split
    · rw [le_div_iff₀' (by positivity)]
      exact_mod_cast W.le_kept pos r (2 ^ 40) e
    · simp
  | @node n Q ask c o₁ o₀ hc h₁ h₀ =>
    have pos' := mul_pos pos unit_pos
    simp only [Strategy.risk, risk, remember_eq, tabulate_eq, odds_afterOpen, odds_afterClosed, pow_succ _ n, ← mul_assoc]
    exact riskStep_le a Q _ (by positivity) (hc _ pos' _) (hc _ pos' _) (h₁ _ pos' _) (h₀ _ pos' _)

end Counts
end EkexMemory
