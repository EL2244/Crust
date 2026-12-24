import VrfRefine.TableVrfHash.Main
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Nat.Prime.Defs
/-! # Known answers, the origin of the constants, and altered calls that fail the claim -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf_hash Vrf.Hash TableVrf
open Common (Bytes)
open Sha256 (sha256)
open Standards.Fips180 (Word SHA256.K SHA256.H0)

/-! ## Known answers -/
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- NIST's examples: the empty string and messages of 3, 56 and 112 bytes. -/
theorem nist :
    sha256 [] = be 32 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 ∧
    sha256 (ascii "abc") = be 32 0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad ∧
    sha256 (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
      be 32 0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1 ∧
    sha256 (ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") =
      be 32 0xcf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1 := by
  simp only [Sha256.sha256_eq]; decide +kernel
/-- The bytes 0, 1, .., n - 1. -/
def counting (n : ℕ) : Bytes := (List.range n).map (.ofNat 256)
/-- Lengths at the edges of the padding, with the digests of Python's hashlib. -/
theorem edges :
    sha256 (counting 55) = be 32 0x463eb28e72f82e0a96c0a4cc53690c571281131f672aa229e0d45ae59b598b59 ∧
    sha256 (counting 56) = be 32 0xda2ae4d6b36748f2a318f23e7ab1dfdf45acdc9d049bd80e59de82a60895f562 ∧
    sha256 (counting 63) = be 32 0x29af2686fd53374a36b0846694cc342177e428d1647515f078784d69cdb9e488 ∧
    sha256 (counting 64) = be 32 0xfdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108 := by
  simp only [Sha256.sha256_eq]; decide +kernel

/-! ## The constants -/
def primes : List ℕ := (List.range 312).filter Nat.Prime
/-- The word x holds the first 32 fractional bits of the k-th root of p. -/
def Fraction (k p : ℕ) (x : Word 32) : Prop := ∃ n, n ^ k ≤ p * (2 ^ 32) ^ k ∧ p * (2 ^ 32) ^ k < (n + 1) ^ k ∧ x.toNat = n % 2 ^ 32
/-- K comes from the cube roots of the first 64 primes, and H0 from the square roots of the first eight. -/
theorem roots : List.Forall₂ (Fraction 3) primes SHA256.K.toList ∧ List.Forall₂ (Fraction 2) (primes.take 8) SHA256.H0.toList := by
  have k (k) (l : List ℕ) (m : List (Word 32)) (h : List.Forall₂ (fun p x => let n := k.nthRoot (p * (2 ^ 32) ^ k)
      n ^ k ≤ p * (2 ^ 32) ^ k ∧ p * (2 ^ 32) ^ k < (n + 1) ^ k ∧ x.toNat = n % 2 ^ 32) l m) : List.Forall₂ (Fraction k) l m :=
    h.imp fun _ _ h => ⟨_, h⟩
  exact ⟨k _ _ _ (by decide +kernel), k _ _ _ (by decide +kernel)⟩

/-! ## A pin -/
/-- The outside calls of Joins are the functions of hash.rs, and a state of draws passes unchanged. -/
theorem crate_calls :
    crate.hash_salt = hash.salt ∧ crate.hash_chain_end = hash.chain_end ∧ crate.hash_chain_end_lanes = hash.chain_end_lanes ∧
    crate.hash_table_secret = hash.table_secret ∧ crate.hash_table_secret_lanes = hash.table_secret_lanes ∧
    crate.hash_step = hash.step ∧ crate.hash_step_lanes = hash.step_lanes ∧ crate.hash_leaf = hash.leaf ∧
    crate.hash_leaf_lanes = hash.leaf_lanes ∧ crate.hash_parent = hash.parent ∧ crate.hash_parent_lanes = hash.parent_lanes ∧
    crate.hash_table_output = hash.table_output ∧ crate.hash_chain_output = hash.chain_output ∧
    (∀ r a c j x d, hash.draws r a c j x = ok d → ∃ d', crate.hash_draws r a c j x = ok d' ∧
      crate.hash_gap_draw d' = hash.gap_draw d ∧ crate.hash_value_draw d' = hash.value_draw d) ∧
    ∀ r a c j x d, hash.draws_lanes r a c j x = ok d → ∃ d', crate.hash_draws_lanes r a c j x = ok d' ∧
      crate.hash_gap_draw_lanes d' = hash.gap_draw_lanes d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   fun _ _ _ _ _ d e => ⟨there d, (congrArg (· >>= _) e).trans (bind_tc_ok ..), rfl, rfl⟩,
   fun _ _ _ _ _ d e => ⟨there d, (congrArg (· >>= _) e).trans (bind_tc_ok ..), rfl⟩⟩

/-! ## Controls -/
def zero : Words 8#usize := .repeat 8#usize 0#u32
theorem differ {m m' : Bytes} (h : sha256 m ≠ sha256 m') : sha m ≠ sha m' := fun e =>
  h (by rw [← ofFn_fix 32 _ (sha256_length m), ← ofFn_fix 32 _ (sha256_length m')]; exact congrArg _ e)
/-- The step, with the label of the salt. -/
def mislabelled (x : Words 8#usize) : Result (Words 8#usize) := do
  let s ← hash.begin single hash.SALT
  let s ← sha256.Sha256.absorb single s x.to_slice
  sha256.Sha256.finish single s
theorem label_matters : ¬ Computes sha { crate with hash_step := mislabelled } := fun c => by
  have : mislabelled zero ⦃ y => full y = onChains sha (.salt (full zero)) ⦄ :=
    spec_bind (begin_spec one _) fun _ h => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
      spec_mono (finish_spec h (by simp)) fun _ h => digest_full (one_map () _ ▸ h ()) (by
        simp only [List.map_append, List.map_singleton, Reading.map_all, Reading.get_all]
        simp only [one_map, one_get, spell_append, spell_one, labels, Point.bytes, ofFn_full, to_slice_val])
  obtain ⟨y, e, h⟩ := spec_imp_exists this
  have h' : mislabelled zero ⦃ _ ⦄ := c.step zero
  rw [e, spec_ok, h] at h'
  refine differ ?_ h'
  simp only [Point.bytes, ofFn_full, zero, Array.repeat_val, Sha256.sha256_eq]
  decide +kernel
/-- The ends of sixteen chains, with the end of the first in every lane. -/
def firstLane (s : Words 8#usize) (c : node.Lanes) : Result (Wide 8#usize) := do
  let y ← hash.chain_end_lanes s c
  ok (.from (y.val.map fun l => .repeat 16#usize l.val[0]!) (by simp))
theorem lanes_matter : ¬ Computes sha { crate with hash_chain_end_lanes := firstLane } := fun c => by
  let k : node.Lanes := .from (0#u32 :: List.replicate 15 1#u32) rfl
  obtain ⟨y, e, h⟩ := spec_imp_exists (chain_end_wide zero k)
  have h' : firstLane zero k ⦃ _ ⦄ := c.chainEnds zero k
  rw [firstLane, e, bind_tc_ok, spec_ok] at h'
  have h1 := h' 1 (by decide)
  rw [show lane _ 1 = lane y 0 from Aeneas.Std.Array.ext _ _ (by simp), h 0 (by decide)] at h1
  refine differ ?_ h1
  simp only [Point.bytes, ofFn_full, zero, Array.repeat_val, index_val, k, Sha256.sha256_eq]
  decide +kernel
end VrfRefine.TableVrfHash
