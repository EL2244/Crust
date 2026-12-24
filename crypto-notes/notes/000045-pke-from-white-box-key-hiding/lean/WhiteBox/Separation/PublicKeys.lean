import WhiteBox.Separation.Machines
import WhiteBox.Separation.PublicKeys.Circuit
import WhiteBox.Separation.PublicKeys.Lockbox
import WhiteBox.Statements.Sanity

/-!
# The oracles of Theorem 8.2 give encryption and oblivious transfer

This is the second paragraph after Corollary 8.3. Our `f` is itself a pseudorandom generator, so a public key is `y = f x`.
A bit is locked under `y` by obfuscating the circuit that outputs it on the preimages of `y`. A uniform `y` almost never has
a preimage, and then the circuits for the two bits compute the same function.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter

namespace Lockbox

/-! ## Strings of a fixed length, and lists -/

def toList {n : ℕ} (x : Str n) : BitString := List.ofFn fun i => decide (x i = 1)

def ofList (n : ℕ) (l : BitString) : Str n := fun i => if l.getD i.val false then 1 else 0

@[simp] theorem length_toList {n : ℕ} (x : Str n) : (toList x).length = n := List.length_ofFn

@[simp] theorem ofList_toList {n : ℕ} (x : Str n) : ofList n (toList x) = x :=
  funext fun i => by simpa [ofList, toList] using (F2.eq_ite (x i)).symm

theorem toList_ofList {n : ℕ} {l : BitString} (length : l.length = n) : toList (ofList n l) = l :=
  List.ext_getElem (by simp [length]) fun i _ h => by simp [toList, ofList, h]

theorem randomString_eq (n : ℕ) : randomString n = law (toList (n := n)) :=
  (law_comp (law_bijective (Function.Bijective.comp_left (g := fun c : F2 => decide (c = 1)) (by decide))) List.ofFn).symm

/-- The first `n` bits of an answer of `Γ`. -/
def answer (Γ : ObfuscationOracle) (n : ℕ) (q : Query BitString) : Str n := ofList n (Γ.ask q)

section
variable {α : Type} {e : α → Tree} {n : α → ℕ}

@[ptime] theorem ptime_toList {x : ∀ a, Str (n a)} (hn : PTime e n) (hx : PTime e x) : PTime e fun a => toList (x a) := by
  unfold toList; ptime

@[ptime] theorem ptime_ofList {l : α → BitString} (hn : PTime e n) (hl : PTime e l) :
    PTime e fun a => ofList (n a) (l a) := by
  unfold ofList; ptime

@[ptime] theorem time_answer {Γ : ObfuscationOracle} {q : α → Query BitString} (hn : PTime e n) (hq : PTime e q) :
    Time e (fun a => answer Γ (n a) (q a)) (.of Γ.oracle) :=
  (Time.name _ (fun a => ofList (n a)) (Separation.time_readAnswer Γ.ask q n hq hn) (.of_ptime (by ptime))).congr
    fun a => funext fun i => by simp [answer, ofList]

end

/-! ## The lockbox -/

variable (Γ : ObfuscationOracle) {B : Oracle}

/-- The function `f`, on strings of `t` bits. -/
def stretch (t : ℕ) (x : Str t) : Str (2 * t) := answer Γ (2 * t) (.f (toList x))

theorem toList_stretch {t : ℕ} (x : Str t) : toList (stretch Γ t x) = Γ.ask (.f (toList x)) :=
  toList_ofList (by simp [Γ.length_f])

def boxLength (t : ℕ) : ℕ := codeLength (circuit t [] false) + 4 * t + 1

/-- The obfuscated circuit for the bit `μ`, the public key `z.1` and the coins `z.2`. -/
def box (t : ℕ) (μ : F2) (z : Str (2 * t) × Str t) : Str (boxLength t) :=
  answer Γ (boxLength t) (.obf (encode (circuit t (toList z.1) (decide (μ = 1)))) (toList z.2))

theorem box_opens (t : ℕ) (μ : F2) (x r : Str t) :
    answer Γ 1 (.eval (toList (box Γ t μ (stretch Γ t x, r))) (toList x)) 0 = μ := by
  have input : bitsAt (toList x) (List.range t) = toList x := by simpa using bitsAt_range (toList x) []
  rw [box, answer, answer, toList_ofList (by rw [Γ.length_obf, ← codeLength, codeLength_circuit, length_toList, boxLength]),
    Γ.eval_obf, run_circuit Γ (length_toList _), input, toList_stretch, ite_eq_left rfl]
  simpa [ofList] using (F2.eq_ite μ).symm

variable {Γ}

theorem stretch_looks_uniform (h : Γ.IsPseudorandom B) :
    LooksLike (.of (Γ.oracle.join B)) (fun t => law (stretch Γ t)) fun _ => unif _ := fun D hD => by
  obtain ⟨A, result⟩ := exists_queryAdversary (O := Γ.oracle.join B)
    (fun t y => (D t (ofList (2 * t) y)).map fun c => decide (c = 1)) (by relative)
  have small := h A
  simp only [result, randomString_eq, ex_law, Law.pr_map, decide_eq_true_eq, ofList_toList] at small
  exact small.trans_abs_le fun t => (abs_abs _).le

/-- A uniform string seldom has a preimage. -/
theorem pr_preimage_le (t : ℕ) : ((unif (Str (2 * t))).pr fun y => ∃ x, y = stretch Γ t x) ≤ 1 / 2 ^ t := by
  refine (Law.pr_exists_le_card_mul_const _ fun x => (pr_unif_eq (stretch Γ t x)).le).trans_eq ?_
  simp [two_mul, pow_add]

/-- Without a preimage, the circuits for the two bits are equivalent. -/
theorem circuits_equivalent {t : ℕ} {y : Str (2 * t)} (outside : ¬∃ x, y = stretch Γ t x) :
    (circuit t (toList y) false).run Γ.ask = (circuit t (toList y) true).run Γ.ask := funext fun x => by
  have miss : Γ.ask (.f (bitsAt x (List.range t))) ≠ toList y := fun hit => outside ⟨ofList t (bitsAt x (List.range t)), by
    rw [stretch, toList_ofList (by simp [bitsAt]), answer, hit, ofList_toList]⟩
  simp only [run_circuit Γ (length_toList y), ite_eq_right miss]

/-- A test that tells the boxes for 1 and 0 apart, under a uniform key, wins the indistinguishability game. -/
theorem box_hides (h : Γ.Withstands B) : LooksLike (.of (Γ.oracle.join B))
    (fun t => law fun z => (z.1, box Γ t 1 z)) fun t => law fun z => (z.1, box Γ t 0 z) := fun D hD => by
  classical
  have : Nonempty OracleCircuit := ⟨circuit 0 [] false⟩
  have : PTime enc boxLength := by unfold boxLength; ptime
  -- The adversary draws `y`, chooses its two circuits, and shows `y` and the challenge to the test.
  obtain ⟨choose, chosen⟩ := Sample.exists_queryAdversary (O := Γ.oracle.join B)
    (A := fun t : ℕ => law fun y : Str (2 * t) => (circuit t (toList y) false, circuit t (toList y) true, toList y))
    (by relative) (recognized_circuit.prod (recognized_circuit.prod (by ptime)))
  obtain ⟨guess, guessed⟩ := exists_queryAdversary (O := Γ.oracle.join B)
    (fun t (x : BitString × BitString) => (D t (ofList _ x.1, ofList _ x.2)).map fun c => decide (c = 1)) (by relative)
  have small := h.obfuscates choose guess
  simp only [chosen, guessed] at small
  refine (Negligible.add (small.trans_abs_le fun _ => (abs_abs _).le) .inv_two_pow).of_le (.of_forall fun t => ?_)
  -- For each `y` without a preimage, its payoff is exactly the signed advantage of the test.
  let accepts (μ : F2) (y : Str (2 * t)) : ℝ := ((law fun r => (y, box Γ t μ (y, r))).bind (D t)).pr (· = 1)
  have total (μ : F2) : ((law fun z => (z.1, box Γ t μ z)).bind (D t)).pr (· = 1) = (unif _).ex (accepts μ) := by
    rw [law_prod]; rfl
  rw [advantage, abs_abs, total, total, ← Law.ex_sub, ← sub_le_iff_le_add']
  refine (abs_sub_abs_le_abs_sub ..).trans (le_trans (Law.abs_ex_sub_le (unif _) fun y => ?_) (pr_preimage_le (Γ := Γ) t))
  have won (μ : F2) (ν : Law F2) : (ν.ex fun c => if decide (c = 1) = decide (μ = 1) then 1 else -1) =
      (if μ = 1 then 1 else -1) * (2 * ν.pr (· = 1) - 1) := by
    by_cases one : μ = 1 <;> simp [one, Law.ex_ite] <;> ring
  have game (μ : F2) : ((unif (Str t)).ex fun r => (D t (y, box Γ t μ (y, r))).ex
      fun c => if decide (c = 1) = decide (μ = 1) then 1 else -1) = _ :=
    won μ ((law fun r => (y, box Γ t μ (y, r))).bind (D t))
  simp only [Law.ex_pure, ex_unif_bool, randomString_eq, ex_law, Law.ex_map, ofList_toList]
  erw [game 0, game 1]
  have range (μ : F2) : 0 ≤ accepts μ y ∧ accepts μ y ≤ 1 := ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩
  by_cases equivalent : (circuit t (toList y) false).run Γ.ask = (circuit t (toList y) true).run Γ.ask
  · rw [ite_eq_left ⟨by rw [codeLength_circuit, codeLength_circuit t (toList y)], equivalent⟩, ite_eq_right zero_ne_one, ite_eq_left rfl,
      show accepts 1 y - accepts 0 y - (-1 * (2 * accepts 0 y - 1) + 1 * (2 * accepts 1 y - 1)) / 2 = 0 by ring]
    split_ifs <;> simp
  · rw [ite_eq_right fun both => equivalent both.2, ite_eq_left (not_not.1 (mt circuits_equivalent equivalent)), abs_le]
    constructor <;> linarith [range 0, range 1]

end Lockbox

open Lockbox
variable {Γ : ObfuscationOracle} {B : Oracle}

/-- A box is opened by running the obfuscated circuit on the secret. -/
def ObfuscationOracle.Withstands.lockbox (h : Γ.Withstands B) (pseudorandom : Γ.IsPseudorandom B) :
    Lockbox (.oracles Γ.oracle B) where
  length := boxLength
  key := stretch Γ
  lock := box Γ
  unlock _ x c := answer Γ 1 (.eval (toList c) (toList x)) 0
  timeLength := by unfold boxLength; ptime
  timeKey := by unfold stretch Setting.honest; relative
  timeLock := by unfold box boxLength Setting.honest; relative
  timeUnlock := by unfold boxLength Setting.honest; relative
  opens := box_opens Γ
  pseudorandom := stretch_looks_uniform pseudorandom
  hides μ := by
    rcases F2.eq_zero_or_one μ with rfl | rfl
    exacts [.refl _, box_hides h]

theorem ObfuscationOracle.Withstands.hasOneWayFunction (h : Γ.Withstands B) :
    (Setting.oracles Γ.oracle B).HasOneWayFunction := by
  refine ⟨_, stretch Γ, PTime.polyTime (by ptime), efficientWith_iff.2 (by unfold stretch; relative), fun A hA => ?_⟩
  replace hA := (pptWith_iff).1 hA
  obtain ⟨M, result⟩ := exists_queryAdversary (O := Γ.oracle.join B)
    (fun t y => (A t (ofList (2 * t) y)).map fun z => toList z) (by relative)
  refine (h.oneWay M).of_le (.of_forall fun t => ?_)
  rw [abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..), ObfuscationOracle.inversion, randomString_eq]
  simp only [result]
  exact (unif _).ex_mono fun x => (A t _).pr_mono fun z same => by simpa only [toList_stretch] using congrArg toList same

/-- The box always opens, so the encryption scheme never errs. -/
theorem ObfuscationOracle.Withstands.perfectly_correct_encryption (h : Γ.Withstands B) (pseudorandom : Γ.IsPseudorandom B) :
    ∃ (pk sk c : ℕ → ℕ) (E : ∀ t, Encryption (Str (pk t)) (Str (sk t)) F2 (Str (c t))),
      IsEncryption (.oracles Γ.oracle B) E ∧ ∀ t, (E t).Correct 0 :=
  ⟨_, _, _, _, (h.lockbox pseudorandom).isEncryption, (h.lockbox pseudorandom).encryption_correct⟩

/-- The oblivious transfer never errs either. It has two messages, after an empty one from the sender. -/
theorem ObfuscationOracle.Withstands.perfectly_correct_transfer (h : Γ.Withstands B) (pseudorandom : Γ.IsPseudorandom B) :
    ∃ (a b m : ℕ → ℕ) (T : ∀ t, Transfer (a t) (b t) (m t)),
      IsTransfer (.oracles Γ.oracle B) T ∧ (∀ t μ σ, ((T t).run μ σ).error = 0) ∧
        ∀ t, (T t).messages = 3 ∧ ∃ empty, ∀ μ x, (T t).sender μ x [] = empty :=
  (h.lockbox pseudorandom).exists_transfer

theorem obfuscation_gives_public_keys : ObfuscationGivesPublicKeys := fun _ _ withstands pseudorandom =>
  let ⟨_, _, _, E, encrypts, _⟩ := withstands.perfectly_correct_encryption pseudorandom
  let ⟨_, _, _, T, transfers, _⟩ := withstands.perfectly_correct_transfer pseudorandom
  ⟨⟨_, _, _, E, encrypts⟩, _, _, _, T, transfers⟩

end WhiteBox
