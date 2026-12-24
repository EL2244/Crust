import Vrf.Symmetric.ManyIdeal.Main
/-! # The figures for an ideal permutation, with numbers -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Qrom
set_option exponentiation.threshold 600
/-- With AES-256 in counter mode and at most 2^60 classical calls, hashes, requests, guesses and owners, each chance is at most 2^-64,
and 2^-63 for the 128-bit form. -/
def ClassicalAt : Prop := ∀ (In : Type) (P : Vole.Cipher.Params), let C := keyedOn expand In (shared P)
  let I := idealWorld expand In (Vole.Cipher.ideal P); let c := 2 ^ 60
  (∀ B, (∀ pk, Law.Calls onP (B pk) c ∧ Law.Calls onH (B pk) c ∧ Law.Calls requests (B pk) c ∧ Law.Calls guesses (B pk) c ∧
    Leaves (·.length ≤ c) (B pk)) → C.listing I B ≤ 1 / 2 ^ 64) ∧
  (∀ B, (∀ pk, Law.Calls onP (B pk) c ∧ Law.Calls onH (B pk) c ∧ Law.Calls requests (B pk) c) →
    C.telling I (unif _) (unif _) B ≤ 1 / 2 ^ 64) ∧
  (∀ B, Classic B c c c c c → C.listingAny c I B ≤ 1 / 2 ^ 64) ∧
  (∀ B, (∀ pk, Law.Calls onP (B pk) c ∧ Law.Calls onH (B pk) c ∧ Law.Calls requests (B pk) c) →
    C.tellingAny c I (unif _) (unif _) B ≤ 1 / 2 ^ 64) ∧
  let M := short In (Vole.Cipher.V P); ∀ B, Ideal.Mode.Spends B c c c → (∀ pk, Law.Calls Ideal.Mode.guesses (B pk) c) →
    (∀ pk, Leaves (·.length ≤ c) (B pk)) → M.keyed.listing (M.world (fun _ => unif Block) (Vole.Cipher.ideal P)) B ≤ 1 / 2 ^ 63
/-- With 2^32 quantum queries in 2^32 layers, 2^64 classical calls and fewer than 2^32 requests, each chance is at most 2^-28, for one
owner and for 2^32. -/
def QuantumAt : Prop := ∀ (In : Type) (P : Vole.Cipher.Params), let C := keyedOn expand In (shared P)
  let I := idealWorld expand In (Vole.Cipher.ideal P); let q := 2 ^ 32; let h := 2 ^ 64; let n := 2 ^ 32 - 1
  (∀ B, Budget B q q h q q (h - 2) n → C.telling I (unif _) (unif _) B ≤ 1 / 2 ^ 28) ∧
  (∀ B, BudgetAny B q q h q q (h - q - 1) n → C.tellingAny q I (unif _) (unif _) B ≤ 1 / 2 ^ 28) ∧
  ∀ B, BudgetAny B q q h q q (h - q - 1) n → (∀ pk, Law.Calls guesses (B pk) h) → (∀ pk, Leaves (·.length ≤ h) (B pk)) →
    C.listingAny q I B ≤ 1 / 2 ^ 28
attribute [local irreducible] NoDraw in
theorem at_aes {C : ∀ {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type),
    ((z : Z') → Prog Z V (V' z)) → Env Z V → Prop} (H : EachWorld C) (In P) : C expand In (shared P) (Vole.Cipher.ideal P) :=
  H _ _ _ _ _ _ _ _ (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream (Proof.whole_beside (Proof.whole_random _)
    (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..)))
theorem classicalAt : ClassicalAt := fun In P => by
  intro C I c
  have f := (Ideal.Main.thin In).2 P
  refine ⟨fun B b => ((at_aes Sharp.asconListing In P B _ _ _ _ _ (2 ^ 63) b f).2 ?_ ?_ ?_ ?_).trans ?_,
    fun B b => ((at_aes Sharp.asconTelling In P B _ _ _ (2 ^ 63) b f).2 ?_ ?_ ?_ ?_).trans ?_,
    fun B b => ((at_aes Sharp.asconListingAny In P _ B _ _ _ _ _ b f).2 (2 ^ 63) ?_ ?_ ?_ ?_).trans ?_,
    fun B b => ((at_aes Sharp.asconTellingAny In P _ B _ _ _ (2 ^ 63) b f).2 ?_ ?_ ?_ ?_).trans ?_,
    fun B a b d => (Sharp.short In _ _ _ (at_aes (C := fun _ _ _ E => Whole E) (fun _ _ _ _ _ _ _ _ _ _ _ h => h) In P)
      B _ _ _ _ _ (2 ^ 63) a b d ?_ ?_ ?_ ?_).trans ?_⟩ <;> norm_num [c]
theorem quantumAt : QuantumAt := fun In P => by
  intro C I q h n
  have f := (Ideal.Main.thin In).2 P
  have w : work (2 ^ 32) (2 ^ 32) (2 ^ 64) ≤ 2 ^ 68 := by
    have a : √(2 ^ 64 : ℝ) = 2 ^ 32 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have b : √(2 ^ 32 * 2 ^ 32 : ℝ) = 2 ^ 32 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [work, a, b]; norm_num
  have w₁ : work q (max (q : ℝ) (n + 1)) h ≤ 2 ^ 68 := by convert w using 2 <;> norm_num [q, h, n]
  have w₂ : work q q (h - 2 + 2 : ℕ) ≤ 2 ^ 68 := by convert w using 2 <;> norm_num [q, h]
  have w₃ : work q q (h - q - 1 + q + 1 : ℕ) ≤ 2 ^ 68 := by convert w using 2 <;> norm_num [q, h]
  have r : √(8.07 * 2 ^ 68 / 2 ^ 128 : ℝ) ≤ 3 / 2 ^ 30 ∧ √(8.19 * 2 ^ 68 / 2 ^ 128 : ℝ) ≤ 3 / 2 ^ 30 := by
    constructor <;> exact Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have : (h : ℝ) = 2 ^ 64 := by norm_num [h]
  refine ⟨fun B b => (at_aes Ideal.Main.asconTelling128 In P B _ _ _ _ _ _ _ _ b (by norm_num [n]) w₁ w₂ (by norm_num) f).trans ?_,
    fun B b => (at_aes ManyIdeal.Main.asconTelling128 In P _ B _ _ _ _ _ _ _ _ b (by norm_num [n, q]) w₁ w₃ (by norm_num) f).trans ?_,
    fun B b c d => (at_aes ManyIdeal.Main.quantumListing128 In P _ B _ _ _ _ _ _ _ _ _ _ b c d (by norm_num [n, q]) w₁ w₃
      (by norm_num) f).trans ?_⟩ <;>
  linarith [r.1, r.2]
end Vrf.Symmetric.AsconVrf
