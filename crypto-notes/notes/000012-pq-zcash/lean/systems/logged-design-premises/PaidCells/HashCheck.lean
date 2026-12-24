import PaidCells.MixedSponge
import PayingToy.ChainLedgerSide
/-! The toy sponge as the ledger's hash, and a check for pairs on a list of calls. -/
set_option exponentiation.threshold 2000
set_option linter.deprecated false
namespace PaidCells
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems PayingToy LoggedLedger.NarrowNodeRig.Mixed
def spH (s : Str) : Wd 64 := hN (31, s)
/-- The toy sponge's output, mod 2^512, from the key of a string that fills its blocks but for one byte. -/
def mix0 (n : ℕ) : ℕ := spN (n + 158 * 2 ^ n.log2) (n.log2 / 1088 + 1) % 2 ^ 512
def mix (n : ℕ) : ℕ := if n / 2 ^ 1080 = 1 then spN (n + 158 * 2 ^ 1080) 1 % 2 ^ 512 else mix0 n
theorem mix_eq (n) : mix n = mix0 n := by
  unfold mix
  split_ifs with c
  · rw [mix0, Nat.log2_eq_log_two, Nat.log_eq_of_pow_le_of_lt_pow (b := 2) (m := 1080) (by omega) (by omega)]
  · rfl
def strict (v : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], acc, k => k acc
  | a :: l, acc, k => force a fun x => force (v x) fun y => strict v l ((x, y) :: acc) k
def chk (v : ℕ → ℕ) (l : List Cl) (g : ℕ → ℕ) (c d : Cl) : Bool := force (key (str c)) fun x => force (key (str d)) fun y =>
  strict v (l.map (fun c => key (str c)) ++ (fam g x ++ fam g y)) [] (apart 10)
def gn (n : ℕ) : ℕ := mix n + 2 ^ 1024 * (2 ^ 51 * 12 + 2 ^ 56)
def y0 : Wd 64 := h spH (.vk (num 48 0))
/-- Low bits that spread the values over the buckets of the check. -/
def sc (y : ℕ) : ℕ := y * 2 ^ 13 + 2 * (y % 4093)
def vw (n : ℕ) : ℕ := sc (mix n % 2 ^ 496)
def vs (n : ℕ) : ℕ := sc (mix n % 2 ^ 256 / 2)
/-- The toy permutation is linear. -/
theorem pN_xor (a b) : pN (a ^^^ b) = pN a ^^^ pN b := by
  have f : ∀ l a b, foldN l (a ^^^ b) = foldN l a ^^^ foldN l b := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons z l ih =>
      intro a b; simp only [foldN, now_eq, ← ih, fzN, shN, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib, Nat.xor_mod_two_pow, Nat.and_xor_distrib_right]
      ac_rfl
  have m : ∀ l a b, moveN (a ^^^ b) l = moveN a l ^^^ moveN b l := fun l a b => by
    induction l with
    | nil => exact (Nat.xor_self 0).symm
    | cons z l ih => simp only [moveN, ih, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib, Nat.xor_mod_two_pow]; ac_rfl
  simp only [pN, now_eq, f, m]
/-- A linear F at m, with the ten bits that vary in a family taken out in two parts; each part recurs, so that F is run on few numbers. -/
def inParts (F : ℕ → ℕ) (m : ℕ) : ℕ := now (m &&& 31 * 2 ^ 1024) fun a => now (m &&& 31 * 2 ^ 1029) fun b => now (m ^^^ a ^^^ b) fun c => F c ^^^ F b ^^^ F a
theorem inParts_eq {F} (h : ∀ a b, F (a ^^^ b) = F a ^^^ F b) (m) : inParts F m = F m := by
  simp only [inParts, now_eq, ← h, Nat.xor_xor_cancel_right]
/-- The block of a string of one block, from its key. -/
def blk1 (n : ℕ) : ℕ := (n + 158 * 2 ^ 1080) % 2 ^ 1088
def mixParts (n : ℕ) : ℕ := if n / 2 ^ 1080 = 1 then inParts pN (blk1 n) % 2 ^ 512 else mix0 n
theorem mix_parts : mix = mixParts := funext fun n => by
  simp only [mix, mixParts, inParts_eq pN_xor, blk1, spN, Nat.mul_zero, Nat.shiftRight_zero, Nat.xor_zero]
end PaidCells
