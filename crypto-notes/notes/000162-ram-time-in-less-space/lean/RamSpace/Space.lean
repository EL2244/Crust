import RamSpace.Background.Recursion
import RamSpace.Correctness
import RamSpace.Estimates
import RamSpace.Oracle

/-!
# Section 6: the space bound

`Correctness` has counted the stack. It remains to carry out the operations between two calls, and to choose the field. Only one
such operation is in progress at a time, so it may use as much scratch space as a register takes. Each of them is a nest of loops
over words and coordinates, which the tactic `space` reads off its definition.

The field is `ZMod p`, for a prime `p` that Bertrand's postulate provides.
-/

namespace RamSpace

open Finset Context

variable {ι : Type} {Γ : Context ι} {w a b p m n : ι → ℕ} {M : ∀ x, Machine (w x)} {old α v : ∀ x, Word (w x)}
  {g : ∀ x, Guess (a x) (w x)}

/-! ## Guesses -/

@[space_rule] theorem computes_entry {β : ι → Type} [∀ x, Numbered (β x)] [∀ x, Counted (β x)] [∀ x, Zero (β x)]
    {f : ∀ x, Fin (n x) → β x} (small : Γ.Small β) (zero : Γ.Computes fun x => (0 : β x)) (hn : Γ.Computes n)
    (hf : Γ.Computes f) (hm : Γ.Computes m) : Γ.Computes fun x => entry (f x) (m x) :=
  (hm.lt hn).cases
    ((Computes.entry (fun x : {x // m x < n x} => f x.1) (fun x => ⟨m x.1, x.2⟩) (Computes.comap small _) (hf.comap _)
      (hm.comap _)).congr fun x => dite_eq_left x.2)
    ((zero.comap _).congr fun x => dite_eq_right x.2)

@[space_rule] theorem computes_zero_word : Γ.Computes fun x => (0 : Word (w x)) := (Computes.const 0).of_num fun _ => rfl

@[space_rule] theorem computes_guessState (hM : Γ.Oracle M) (words : Γ.Small fun x => Word (w x)) (ha : Γ.Computes a)
    (hg : Γ.Computes g) (hn : Γ.Computes n) : Γ.Computes fun x => guessState (M x) (g x) (n x) :=
  words.recurrence (fun x => guessState (M x) (g x)) (fun x i q => (M x).next q (entry (g x) (i + 1))) (fun _ _ => rfl) hn
    (by simp only [guessState]; space) (by space)

section Operations

variable [∀ x, Fact (p x).Prime] {c : ∀ x, ZMod (p x)} {Z Z' : ∀ x, Fin (w x) → ZMod (p x)}
  {X X' : ∀ x, Register (ZMod (p x)) (b x) (w x)}

/-! ## Tests of one word -/

variable (hp : Γ.Computes p) (hw : Γ.Computes w) (fits : Γ.Fits w) (vectors : Γ.Small fun x => Fin (w x) → ZMod (p x))
include hp hw

@[space_rule] theorem computes_eqTest (hZ : Γ.Computes Z) (hv : Γ.Computes v) : Γ.Computes fun x => eqTest (Z x) (v x) := by
  unfold eqTest
  space

include fits in
@[space_rule] theorem computes_wordOf (hZ : Γ.Computes Z) : Γ.Computes fun x => wordOf (Z x) := by
  unfold wordOf
  space

include vectors

@[space_rule] theorem computes_zero_vector : Γ.Computes fun x => (0 : Fin (w x) → ZMod (p x)) :=
  show Γ.Computes fun x (_ : Fin (w x)) => (0 : ZMod (p x)) by space

@[space_rule] theorem computes_sub_vector (hZ : Γ.Computes Z) (hZ' : Γ.Computes Z') : Γ.Computes fun x => Z x - Z' x :=
  show Γ.Computes fun x ℓ => Z x ℓ - Z' x ℓ by space

/-! ## Tests of a history -/

section

variable (hb : Γ.Computes b)
include hb

@[space_rule] theorem computes_startTest (hm : Γ.Computes m) (hX : Γ.Computes X) (hold : Γ.Computes old) (hv : Γ.Computes v) :
    Γ.Computes fun x => startTest (m x) (X x) (old x) (v x) := by
  unfold startTest
  space

include fits in
@[space_rule] theorem computes_readTest (hM : Γ.Oracle M) (ha : Γ.Computes a) (hm : Γ.Computes m) (hX : Γ.Computes X)
    (hg : Γ.Computes g) (hold : Γ.Computes old) (hα : Γ.Computes α) (hv : Γ.Computes v) (hn : Γ.Computes n) :
    Γ.Computes fun x => readTest (M x) (m x) (X x) (g x) (old x) (α x) (v x) (n x) :=
  have memory := (Small.zmod hp).recurrence (fun x => memoryTest (M x) (X x) (old x) (α x) (v x))
    (fun x k t => hit (M x) (entry (X x) k) (α x) (v x) + miss (M x) (entry (X x) k) (α x) * t) (fun _ _ => rfl) hm
    (by simp only [memoryTest]; space) (by unfold hit miss; space)
  (Small.zmod hp).recurrence (fun x => readTest (M x) (m x) (X x) (g x) (old x) (α x) (v x))
    (fun x r t => let q := guessState (M x) (g x) (r + 1)
      if α x = (M x).waddr q then if (M x).wdata q = v x then 1 else 0 else t) (fun _ _ => rfl) hn memory (by space)

/-! ## Operations on registers -/

variable (registers : Γ.Small fun x => Register (ZMod (p x)) (b x) (w x))
include registers

@[space_rule] theorem computes_add_register (hX : Γ.Computes X) (hX' : Γ.Computes X') : Γ.Computes fun x => X x + X' x :=
  show Γ.Computes fun x k ℓ => X x k ℓ + X' x k ℓ by space

@[space_rule] theorem computes_smul_register (hc : Γ.Computes c) (hX : Γ.Computes X) : Γ.Computes fun x => c x • X x :=
  show Γ.Computes fun x k ℓ => c x * X x k ℓ by space

@[space_rule] theorem computes_firstWords (hm : Γ.Computes m) (hX : Γ.Computes X) :
    Γ.Computes fun x => firstWords (m x) (X x) := by
  unfold firstWords
  space

include fits in
@[space_rule] theorem computes_blockOf (hM : Γ.Oracle M) (ha : Γ.Computes a) (hm : Γ.Computes m) (hg : Γ.Computes g) :
    Γ.Computes fun x => (blockOf (M x) (m x) (g x) : Register (ZMod (p x)) (b x) (w x)) := by
  unfold blockOf vectorOf
  space

end

/-! ## The procedures -/

variable (hM : Γ.Oracle M) (ha : Γ.Computes a)
include fits hM ha

@[space_rule] theorem uniform_state (hn : Γ.Computes n) : Γ.Uniform fun x => State (ZMod (p x)) (M x) (a x) (n x) := by
  unfold State
  space

@[space_rule] theorem uniform_cell (hn : Γ.Computes n) (hα : Γ.Computes α) :
    Γ.Uniform fun x => Cell (ZMod (p x)) (M x) (a x) (n x) (α x) := by
  unfold Cell
  space

@[space_rule] theorem uniform_weight (hn : Γ.Computes n) (hm : Γ.Computes m) (hg : Γ.Computes g) :
    Γ.Uniform fun x => Weight (ZMod (p x)) (M x) (a x) (n x) (m x) (g x) := by
  unfold Weight
  space

variable (registers : Γ.Small fun x => Register (ZMod (p x)) (a x * a x) (w x)) (guesses : Γ.Small fun x => Guess (a x) (w x))
include registers guesses

@[space_rule] theorem uniform_evaluate (hn : Γ.Computes n) (hm : Γ.Computes m) (hc : Γ.Computes c) :
    Γ.Uniform fun x => Evaluate (ZMod (p x)) (M x) (a x) (n x) (m x) (c x) := by
  unfold Evaluate
  space

@[space_rule] theorem uniform_add (hn : Γ.Computes n) (hm : Γ.Computes m) (hc : Γ.Computes c) :
    Γ.Uniform fun x => Add (ZMod (p x)) (M x) (a x) (n x) (m x) (c x) := by
  unfold Add AddToFirst
  space

end Operations

/-! ## The field -/

/-- Trial division. -/
@[space_rule] theorem decides_prime (hn : Γ.Computes n) : Γ.Decides fun x => (n x).Prime :=
  .congr (p := fun x => 2 ≤ n x ∧ ∀ k < n x, ¬ k ∣ n x ∨ k = 1) (by space) fun _ => by
    simp only [Nat.prime_def_lt, imp_iff_not_or (a := _ ∣ _)]

/-- A prime between `n` and `2n` is found by search. -/
theorem exists_computed_prime (hn : Γ.Computes n) (pos : ∀ x, n x ≠ 0) :
    ∃ p : ι → ℕ, Γ.Computes p ∧ ∀ x, (p x).Prime ∧ n x < p x ∧ p x ≤ 2 * n x := by
  classical
  have bertrand (x) := Nat.exists_prime_lt_and_le_two_mul (n x) (pos x)
  refine ⟨fun x => Nat.find (bertrand x), ?_, fun x => Nat.find_spec (bertrand x)⟩
  refine .least (fun x i => i.Prime ∧ n x < i ∧ i ≤ 2 * n x)
    (fun x i le => ⟨fun h => le.antisymm (Nat.find_le h), fun h => h ▸ Nat.find_spec (bertrand x)⟩)
    (((Computes.const 2).mul hn).fits.of_le fun x => Nat.size_le_size (Nat.find_spec (bertrand x)).2.2) (by space)

/-- With such a prime above the degree, a scalar has `O(log(aw))` bits. -/
theorem parameters {a w p : ℕ} [Fact p.Prime] (ha : 0 < a) (hw : 0 < w) (large : (a + 1) * (a * a) * w + 1 < p)
    (small : p ≤ 2 * ((a + 1) * (a * a) * w + 1)) : Parameters (ZMod p) w a (6 * Nat.size (a * w)) := by
  have steps : a * (a * a) ≤ (a + 1) * (a * a) * w := le_trans (by gcongr; omega) (Nat.le_mul_of_pos_right _ hw)
  have scalars : p ≤ 2 ^ (6 * Nat.size (a * w)) := by
    have lt := Nat.lt_size_self (a * w)
    have := Nat.le_mul_of_pos_right a hw
    rw [pow_mul']
    generalize 2 ^ Nat.size (a * w) = N at lt
    have degree : (a + 1) * a * (a * w) < N * N * N :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) lt (Nat.mul_pos (by omega) (by omega))
    calc p ≤ N * (N * N * N) := small.trans (Nat.mul_le_mul (by omega) (lt_of_eq_of_lt (by ring) degree))
      _ = N ^ 4 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨ha, by rwa [ZMod.card], scalars, by omega⟩

/-! ## Three faces of a cube -/

/-- The bookmarks of all `a` epochs together are no larger than a register, up to a constant. -/
theorem bookmarks_le {a w L : ℕ} (ha : 0 < a) (hw : 0 < w) (hL : 0 < L) : a * bookmark w a L ≤ 34 * (a * a * (L * w)) := by
  obtain ⟨⟨a, rfl⟩, ⟨w, rfl⟩, ⟨L, rfl⟩⟩ :=
    And.intro (Nat.exists_eq_add_of_le' ha) (And.intro (Nat.exists_eq_add_of_le' hw) (Nat.exists_eq_add_of_le' hL))
  rw [mul_assoc, mul_left_comm 34, bookmark]
  refine Nat.mul_le_mul_left _ ?_
  nlinarith [Nat.zero_le (a * w * L), Nat.zero_le (a * w), Nat.zero_le (a * L), Nat.zero_le (w * L)]

/-- **The simulation.** Given the maps of a machine, any of its first `a³` states is computed in space `O(a² w log(aw))`. -/
theorem Context.Oracle.state_in_cube (hM : Γ.Oracle M) (hw : Γ.Computes w) (ha : Γ.Computes a) (hn : Γ.Computes n)
    (w_pos : ∀ x, 0 < w x) (a_pos : ∀ x, 0 < a x) (within : ∀ x, n x ≤ a x ^ 3)
    (room : Γ.Fits fun x => cubeSpace (a x) (w x)) : Γ.Computes fun x => (M x).state (n x) := by
  obtain ⟨p, hp, spec⟩ := exists_computed_prime (Γ := Γ) (n := fun x => (a x + 1) * (a x * a x) * w x + 1) (by space)
    fun _ => Nat.succ_ne_zero _
  have prime (x) : Fact (p x).Prime := ⟨(spec x).1⟩
  let L (x) := 6 * Nat.size (a x * w x)
  have par (x) : Parameters (ZMod (p x)) (w x) (a x) (L x) := parameters (a_pos x) (w_pos x) (spec x).2.1 (spec x).2.2
  have L_pos (x) : 0 < L x := Nat.pos_of_ne_zero fun zero =>
    (spec x).1.one_lt.not_ge ((par x).scalars.trans_eq (congrArg (2 ^ ·) zero))
  -- The registers fit, and so does the stack.
  have layer : Γ.Fits fun x => a x * a x * (L x * w x) :=
    (room.const_mul 6).of_le fun x => le_of_eq (by simp only [L, cubeSpace]; ring)
  have stack : Γ.Fits fun x => a x * bookmark (w x) (a x) (L x) :=
    (layer.const_mul 34).of_le fun x => bookmarks_le (a_pos x) (w_pos x) (L_pos x)
  have one : Γ.Fits fun x => bookmark (w x) (a x) (L x) := stack.of_le fun x => Nat.le_mul_of_pos_left _ (a_pos x)
  have fits : Γ.Fits w := one.of_le fun x => by unfold bookmark; omega
  have guesses : Γ.Small fun x => Guess (a x) (w x) := (Small.word hw fits).table ha.succ (fun _ => le_rfl)
    (one.of_le fun x => by simp only [bookmark, Nat.add_mul]; omega)
  have vectors : Γ.Small fun x => Fin (w x) → ZMod (p x) := (Small.zmod hp).table hw (fun x => (par x).scalars)
    (one.of_le fun x => by rw [bookmark, mul_comm]; omega)
  have registers : Γ.Small fun x => Register (ZMod (p x)) (a x * a x) (w x) := vectors.table (ha.mul ha)
    (fun x => (Nat.pow_le_pow_left (par x).scalars _).trans (pow_mul ..).ge) layer
  -- Run `State n` with both registers zero.
  exact .of_runs (fun x => state_returns (par x) le_rfl (n x) ((within x).trans_eq (by ring)) (fun _ _ => 0, fun _ _ => 0))
    stack ((((Computes.fits registers).const_mul 2).add (.const 1)).add (Computes.fits registers))
    (fun x R => (size_pair_le R.1 R.2).trans (by gcongr <;> exact Nat.size_le_size (num_lt _).le))
    (by space) (by space) (by space)

/-- **Theorem 3.2**, in the calculus. -/
theorem Context.Oracle.state (hM : Γ.Oracle M) (hw : Γ.Computes w) (hn : Γ.Computes n) (two_le : ∀ x, 2 ≤ w x)
    (pos : ∀ x, 1 ≤ n x) (room : Γ.Fits fun x => spaceBound (n x) (w x)) : Γ.Computes fun x => (M x).state (n x) :=
  have side : Γ.Computes fun x => cubeRoot (n x) := .least (fun x a => n x ≤ a ^ 3) (fun x a le => by rw [← cubeRoot_le]; omega)
    (hn.fits.of_le fun x => Nat.size_le_size (cubeRoot_le.2 (Nat.le_self_pow (by decide) _))) (by space)
  hM.state_in_cube hw side hn (fun x => Nat.zero_lt_of_lt (two_le x))
    (fun x => Nat.lt_of_not_le fun zero => absurd (cubeRoot_le.1 zero) (Nat.not_le.2 (pos x))) (fun _ => cubeRoot_le.1 le_rfl)
    ((room.const_mul 8).of_le fun x => cubeSpace_le (pos x) (two_le x))

end RamSpace
