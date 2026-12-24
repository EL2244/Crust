import Shared.Complexity.Boolean.Formula

/-!
# Depth over the full binary basis

Rules for bounding the depth of a function when its size does not matter, and the theorem that every symmetric function
has logarithmic depth. To count ones, a number is kept as a sum of two numbers, so that no carry propagates.
-/

noncomputable section

namespace Complexity

variable {ι κ : Type} {f g : (ι → Bool) → Bool} {d e k : ℕ}

namespace InDepth

theorem mono (h : InDepth f d) (le : d ≤ e) : InDepth f e := h.imp fun _ h => h.mono le_rfl le
theorem congr (h : InDepth f d) (eq : ∀ x, g x = f x) : InDepth g d := (funext eq : g = f) ▸ h
theorem input (i : ι) : InDepth (fun x => x i) d := ⟨0, .input i⟩
theorem const (b : Bool) : InDepth (fun _ : ι → Bool => b) d := ⟨0, .const b⟩
theorem op (op : Bool → Bool → Bool) : InDepth f d → InDepth g d → InDepth (fun x => op (f x) (g x)) (d + 1)
  | ⟨_, hf⟩, ⟨_, hg⟩ => ⟨_, .op op hf hg⟩

theorem comp {G : (κ → Bool) → ι → Bool} (h : InDepth f d) (hG : ∀ i, InDepth (fun x => G x i) e) :
    InDepth (fun x => f (G x)) (e + d) :=
  h.elim fun _ h => h.binary_induction (P := fun d f => InDepth (fun x => f (G x)) (e + d))
    (fun _ i => (hG i).mono (by omega)) (fun _ => const) fun _ o _ _ => op o

/-- The size may be taken to be below `2 ^ d`. -/
theorem inSizeDepth (h : InDepth f d) : InSizeDepth .binary f (2 ^ d - 1) d :=
  h.elim fun _ h => h.binary_induction (P := fun d f => InSizeDepth .binary f (2 ^ d - 1) d) (fun _ => .input) (fun _ => .const)
    fun d o _ _ a b => (InSizeDepth.op o a b).mono (by have := Nat.two_pow_pos d; omega) le_rfl

theorem inFormula (h : InDepth f d) : InFormula f (4 ^ d) (2 * d) := h.elim fun _ h => h.inFormula

/-- An associative operation, such as AND, OR or XOR, on `2 ^ k` functions. -/
theorem foldr (o : Bool → Bool → Bool) (unit : Bool) {f : κ → (ι → Bool) → Bool} (h : ∀ j, InDepth (f j) d) {l : List κ}
    (short : l.length ≤ 2 ^ k) (laws : ∀ a b c, o (o a b) c = o a (o b c) ∧ o unit a = a ∧ o a unit = a := by decide) :
    InDepth (fun x => l.foldr (fun j v => o (f j x) v) unit) (d + k) :=
  balanced_induction (P := fun k l => InDepth (fun x => l.foldr (fun j v => o (f j x) v) unit) (d + k)) (const unit)
    (fun j => (h j).congr fun _ => (laws _ unit unit).2.2) (fun _ l _ a b => (op o a b).congr fun x => by
      clear a
      induction l with
      | nil => exact (laws _ unit unit).2.1.symm
      | cons j l ih => simp only [List.cons_append, List.foldr_cons, ih, (laws _ _ _).1]) short

/-- Any function of `n` bits has depth at most `2 n`. -/
theorem of_fin : ∀ {n : ℕ} (φ : (Fin n → Bool) → Bool), InDepth φ (2 * n)
  | 0, φ => (const (φ nofun)).congr fun _ => congrArg φ (funext nofun)
  | n + 1, φ => by
    have branch (b : Bool) := op (fun u v => u == b && v) (input (0 : Fin (n + 1)))
      ((of_fin fun y => φ (Fin.cons b y)).comp (G := fun x => Fin.tail x) (e := 0) fun i => input i.succ)
    refine ((op (· || ·) (branch false) (branch true)).mono (by omega)).congr fun x => ?_
    refine (congrArg φ (Fin.cons_self_tail x).symm).trans ?_
    cases x 0 <;> simp

end InDepth

/-- Every binary digit of the number `N x` has depth at most `d`. -/
def DigitsInDepth (N : (ι → Bool) → ℕ) (d : ℕ) : Prop := ∀ j, InDepth (fun x => (N x).testBit j) d

/-- The sum of three numbers is the sum of their XOR and of the carries. -/
theorem add_three_eq_carry_save (a b c : ℕ) : (a ^^^ b ^^^ c) + 2 * (a &&& b ||| c &&& (a ||| b)) = a + b + c := by
  induction h : a + b + c using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    rcases n.eq_zero_or_pos with rfl | pos
    · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      rfl
    have high := ih _ (by omega) (a / 2) (b / 2) (c / 2) rfl
    simp only [← Nat.xor_div_two, ← Nat.and_div_two, ← Nat.or_div_two] at high
    have low : (a ^^^ b ^^^ c) % 2 ^ 1 + 2 * ((a &&& b ||| c &&& (a ||| b)) % 2 ^ 1) = a % 2 + b % 2 + c % 2 := by
      rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow, Nat.and_mod_two_pow,
        Nat.or_mod_two_pow, Nat.pow_one]
      rcases a.mod_two_eq_zero_or_one with x | x <;> rcases b.mod_two_eq_zero_or_one with y | y <;>
        rcases c.mod_two_eq_zero_or_one with z | z <;> rw [x, y, z] <;> rfl
    omega

/-- Three numbers are turned into two with the same sum, in three levels. -/
theorem DigitsInDepth.three_to_two {a b c : (ι → Bool) → ℕ} (ha : DigitsInDepth a d) (hb : DigitsInDepth b d)
    (hc : DigitsInDepth c d) :
    ∃ u v : (ι → Bool) → ℕ, DigitsInDepth u (d + 3) ∧ DigitsInDepth v (d + 3) ∧ ∀ x, u x + v x = a x + b x + c x := by
  refine ⟨_, _, fun j => ?_, fun j => ?_, fun x => add_three_eq_carry_save (a x) (b x) (c x)⟩
  · exact ((InDepth.op (· ^^ ·) (.op (· ^^ ·) (ha j) (hb j)) ((hc j).mono d.le_succ)).mono (by omega)).congr fun x => by
      simp only [Nat.testBit_xor]
  rcases j with _ | j
  · exact (InDepth.const false).congr fun x => by simp
  · exact (InDepth.op (· || ·) ((InDepth.op (· && ·) (ha j) (hb j)).mono (Nat.le_succ _))
      (.op (· && ·) ((hc j).mono d.le_succ) (.op (· || ·) (ha j) (hb j)))).congr fun x => by
        simp only [Nat.testBit_succ, Nat.mul_div_cancel_left _ Nat.two_pos, Nat.testBit_or, Nat.testBit_and]

/-- `2 ^ k` numbers are turned into two with the same sum, in `6 k` levels. -/
theorem DigitsInDepth.many_to_two {N : κ → (ι → Bool) → ℕ} (h : ∀ j, DigitsInDepth (N j) d) {l : List κ} (short : l.length ≤ 2 ^ k) :
    ∃ u v : (ι → Bool) → ℕ, DigitsInDepth u (d + 6 * k) ∧ DigitsInDepth v (d + 6 * k) ∧ ∀ x, u x + v x = (l.map (N · x)).sum := by
  have zero {d} : DigitsInDepth (fun _ : ι → Bool => 0) d := fun _ => .const _
  refine balanced_induction (P := fun k l => ∃ u v : (ι → Bool) → ℕ, DigitsInDepth u (d + 6 * k) ∧ DigitsInDepth v (d + 6 * k) ∧
    ∀ x, u x + v x = (l.map (N · x)).sum) ⟨_, _, zero, zero, fun _ => rfl⟩ (fun j => ⟨_, _, h j, zero, fun _ => rfl⟩) ?_ short
  rintro k l l' ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩
  obtain ⟨u, v, hu, hv, first⟩ := ha.three_to_two hb ha'
  obtain ⟨u', v', hu', hv', second⟩ := hu.three_to_two hv fun j => (hb' j).mono (Nat.le_add_right _ 3)
  exact ⟨u', v', hu', hv', fun x => by rw [second, first, List.map_append, List.sum_append, ← e, ← e']; omega⟩

/-- Any function of the sum of `2 ^ k` numbers, if the sum has `n` digits. -/
theorem InDepth.of_sum {N : κ → (ι → Bool) → ℕ} (h : ∀ j, DigitsInDepth (N j) d) {S : Finset κ} (short : S.card ≤ 2 ^ k) {n : ℕ}
    (small : ∀ x, ∑ j ∈ S, N j x < 2 ^ n) (φ : ℕ → Bool) : InDepth (fun x => φ (∑ j ∈ S, N j x)) (d + 6 * k + 4 * n) := by
  classical
  obtain ⟨u, v, hu, hv, sum⟩ := DigitsInDepth.many_to_two h (l := S.toList) (k := k) (by simpa using short)
  replace sum (x) : u x + v x = ∑ j ∈ S, N j x := by rw [sum, Finset.sum_map_toList]
  have inj {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : ∀ j : Fin n, a.testBit j = b.testBit j) : a = b := by
    rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb]
    exact Nat.eq_of_testBit_eq fun j => by
      by_cases lt : j < n
      exacts [by simpa [lt] using h ⟨j, lt⟩, by simp [lt]]
  let G (x : ι → Bool) : Fin (n + n) → Bool := Fin.append (fun j : Fin n => (u x).testBit j) fun j : Fin n => (v x).testBit j
  have factors (x y) (same : G x = G y) : ∑ j ∈ S, N j x = ∑ j ∈ S, N j y := by
    have := sum x; have := sum y; have := small x; have := small y
    have := inj (a := u x) (b := u y) (by omega) (by omega) fun j => by
      simpa only [G, Fin.append_left] using congrFun same (Fin.castAdd n j)
    have := inj (a := v x) (b := v y) (by omega) (by omega) fun j => by
      simpa only [G, Fin.append_right] using congrFun same (Fin.natAdd n j)
    omega
  have digits (i : Fin (n + n)) : InDepth (fun x => G x i) (d + 6 * k) := by
    induction i using Fin.addCases with
    | left j => simpa only [G, Fin.append_left] using hu j
    | right j => simpa only [G, Fin.append_right] using hv j
  refine (((of_fin fun z => decide (∃ y, G y = z ∧ φ (∑ j ∈ S, N j y) = true)).comp digits).mono (by omega)).congr fun x => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨y, same, h⟩ => factors y x same ▸ h⟩

/-- **A symmetric function of `2 ^ k` bits, such as majority, has depth at most `10 k + 4`.** -/
theorem InDepth.symmetric [Fintype ι] (short : Fintype.card ι ≤ 2 ^ k) (φ : ℕ → Bool) :
    InDepth (fun x : ι → Bool => φ (Finset.univ.filter fun i => x i = true).card) (10 * k + 4) := by
  have digits (i : ι) : DigitsInDepth (fun x => if x i = true then 1 else 0) 0 := by
    rintro (_ | j)
    exacts [(input i).congr fun x => by cases h : x i <;> simp [h],
      (const false).congr fun x => by cases h : x i <;> simp [h, Nat.testBit_succ]]
  refine ((of_sum digits (S := Finset.univ) short (n := k + 1) (fun x => ?_) φ).mono (by omega)).congr fun x => by
    rw [Finset.card_filter]
  rw [← Finset.card_filter]
  exact ((Finset.card_le_univ _).trans short).trans_lt (Nat.pow_lt_pow_right (by omega) k.lt_succ_self)

end Complexity
