import Vrf.Symmetric.Rows.Statement.AesRows
import Vrf.Symmetric.Rows.Statement.Short
import Vrf.Math.Ascon.Main
import Vrf.Symmetric.AesSum.Statement
import Vrf.Symmetric.AesMode.Statement
import Vrf.Symmetric.Statement.SecrecyCounts
/-! # The listing games of the AES-sum and AES-mode rows (designs/d-symmetric/proofs.md, sections 4 and 7) -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Aes
variable (In : Type)

/-- At most h calls that o marks, n requests for values, g early guesses and m listed offsets. -/
structure Budget {Q O : Type} {A : Q → Type} {C : Keyed Q A O} (B : C.values.guessing.Player (List O)) (o : Q → Bool) (h n g m : ℕ) : Prop where
  (calls : ∀ pk, Law.Calls (onOracle o) (B pk) h) (ask : ∀ pk, Law.Calls onValue (B pk) n)
  (guess : ∀ pk, Law.Calls onGuess (B pk) g) (list : ∀ pk, Ends (·.length ≤ m) (B pk))

/-! ## The AES-sum VRF -/
/-- Theorem 4 at AES-128 itself, with the hash of seeds as a uniform table. -/
@[reducible] def sumSetting : AesSum.Setting where
  Q := Blk
  R _ := Blk
  Ω := Blk → Blk
  K := Blk
  X := Blk
  Seed := Blk
  In := In
  xor x := funext fun i => CharTwo.add_self_eq_zero (x i)
  τ := unif _
  tab := id
  enc k x := pure (aes 128 k x)
  base s := call s
  one := one
  step := by simp
  plain := ⟨fun _ _ => trivial, fun _ _ => trivial⟩
/-- The laws of the two hashes. -/
def sumLaw : (z : Blk ⊕ Aes.PK × In) → PMF (SumHash In z) | .inl _ => unif _ | .inr _ => unif _
/-- The distinguisher against AES runs B on its permutation, and tests the first m listed keys. The input x is not read. -/
def sumLister (x : In) (m : ℕ) (B : ((aesSum In).keyed id).values.guessing.Player (List Blk)) :=
  (sumSetting In).lister.run (fun pk => (·.take m, x, []) <$> B pk) ()
/-- **Listing.** The count q covers h hashes of inputs, n ≤ 2^64 values and g early guesses. The distinguisher calls its permutation
2 n + 4 times, and runs AES twice for each listed key. -/
def SumListing : Prop := ∀ (In : Type) (x : In) B (h n g m q : ℕ), Budget B Sum.isRight h n g m → n ≤ 2 ^ 64 → h + n + 1 ≤ q → g ≤ q →
  q ≤ 2 ^ 126 → let C := sumSetting In; let D := sumLister In x m B
  ((aesSum In).keyed id).listing (.random (sumLaw In)) B ≤ prp C.world C.aes D + 10 * q / 2 ^ 128 ∧ ∀ u, (∀ pk, Law.Calls (onOracle Sum.isLeft) (B pk) u) →
    Law.Calls Sum.isRight D (2 * n + 4) ∧ Law.Calls (onBelow Sum.isRight) D (h + n + 1) ∧ Law.Calls (onBelow Sum.isLeft) D (u + (3 * m + 1))

/-! ## The AES-mode VRF, with its ciphers as oracles -/
abbrev Ciphers := (Bits (Fin 192) ⊕ Blk) × Bool × Blk
abbrev OnE : (Blk × Fin 2 ⊕ Aes.PK × In) ⊕ Ciphers → Type := Two (ModeHash In) fun _ => Blk
@[reducible] def modeOn : Keyed _ (OnE In) Blk :=
  let mode (k : Blk) (a : Bits (Fin 192) ⊕ Blk) (b : Blk) : Prog _ (OnE In) Blk := (· + k) <$> call (R := OnE In) (.inr (a, true, b + k))
  { PK := Aes.PK, Key := Blk, In := In, Val := Blk, offset := id
    keygen := do
      let k ← sample (unif Blk); let s ← sample (unif Blk); let d ← left (modeRead In s)
      pure ((s, ← mode k (.inr d.1.1) d.1.2, ← mode k (.inr d.2.1) d.2.2), k)
    value := fun pk k x => do let e ← left (call (R := ModeHash In) (.inr (pk, x))); mode k (.inl e.1) e.2 }
/-- AES-192 and AES-128, forwards and backwards. -/
def aesBoth (c : Ciphers) : Blk := let E := c.1.elim (aes 192) (aes 128); if c.2.1 then E c.2.2 else Function.invFun E c.2.2
/-- A player that computes a primitive itself. -/
def computed {Q Z M α : Type} {A : Q → Type} {V : Z → Type} {RM : M → Type} (g : (z : Z) → V z)
    (p : Prog ((Q ⊕ Z) ⊕ M) (Two (Two A V) RM) α) : Prog (Q ⊕ M) (Two A RM) α :=
  p.via fun | .inl (.inl c) => left (call c) | .inl (.inr z) => pure (g z) | .inr m => right (call m)
def modeLaw : (z : Blk × Fin 2 ⊕ Aes.PK × In) → PMF (ModeHash In z) | .inl _ => unif _ | .inr _ => unif _
/-- **Listing.** At AES itself the game is that of the row. For ideal ciphers, q counts all calls, requests and guesses. -/
def ModeListing : Prop := ∀ (In : Type) (B : (modeOn In).values.guessing.Player (List Blk)),
  (∀ E, (modeOn In).listing (beside E (.fixed aesBoth)) B = ((aesMode In).keyed id).listing E fun pk => computed aesBoth (B pk)) ∧
  ∀ u h n g m q : ℕ, (∀ pk, Law.Calls (onOracle Sum.isRight) (B pk) u) → Budget B Sum.isLeft h n g m → u + h + n + g + m ≤ q → q ≤ 2 ^ 120 →
    (modeOn In).listing (beside (.random (modeLaw In)) (idealCipher _ _)) B ≤ 2.04 * q / 2 ^ 128 + q ^ 3 / 2 ^ 386

/-! ## Ascon's 128-bit form, with its permutation as an oracle -/
open Ascon128 in
abbrev OnP : Hash In ⊕ Bool × Block → Type := Two (fun _ => Block) fun _ => Block
open Ascon128 Ascon in
@[reducible] def shortOn : Keyed _ (OnP In) Blk :=
  let F (k : Blk) (z : Hash In) : Prog _ (OnP In) Block := do
    let h ← Common.call (R := OnP In) (.inl z); (· + lin (put 3 (key k))) <$> Common.call (R := OnP In) (.inr (true, h + put 1 (key k)))
  { PK := Blk × Block, Key := Blk, In := In, Val := Block, offset := id
    keygen := do let s ← sample (unif Blk); let k ← sample (unif Blk); (fun y => ((s, y), k)) <$> F k (.inl s)
    value := fun pk k x => F k (.inr (pk, x)) }
/-- **Listing.** At Ascon's permutation the game is that of the row. For an ideal permutation a call of it tests at most two keys. -/
def ShortListing : Prop := ∀ (In : Type) (B : (shortOn In).values.guessing.Player (List Blk)),
  (∀ E, (shortOn In).listing (beside E (.fixed (both Ascon.P))) B =
    ((Ascon128.short In).keyed id).listing E fun pk => computed (both Ascon.P) (B pk)) ∧
  ∀ u h n g m : ℕ, (∀ pk, Law.Calls (onOracle Sum.isRight) (B pk) u) → Budget B Sum.isLeft h n g m → let W : ℝ := h + n + 2
    (shortOn In).listing (beside (.random fun _ => unif _) (idealPerm _)) B ≤
      (2 * u + m) / 2 ^ 128 + n.choose 2 / 2 ^ 192 + (W ^ 2 + g + (u + n + 1) * (2 * u + 2 * n + W)) / 2 ^ 320 + W ^ 3 / 2 ^ 384
end Vrf.Symmetric.Rows
