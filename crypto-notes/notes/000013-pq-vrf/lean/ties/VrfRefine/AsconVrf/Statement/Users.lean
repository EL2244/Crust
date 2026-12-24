import VrfRefine.AsconVrf.Statement.Games
import Vrf.Symmetric.Sets.Statement.Crate
/-! # Many users, who prove under any of the three parameter sets

The three sets share one family of tables H, at the longest length that a set reads, and one module of outside calls serves them all. -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Result Rust ascon_vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded MeasureTheory
open Common (Bytes Prog Env unif sample)
open Common.Law (Calls)
open Cipher (Blk Dg)
open lean.params (Params)
open scoped BigOperators

abbrev Shared := (y : Coded.Raw) → Wide y
instance (z) : MeasurableSpace (WideHashes z) := ⊤
/-- The values g of the hashes, and a permutation for each key of the two ciphers. -/
def shared (g : (z : _) → WideHashes z) (a : Blk → Equiv.Perm Blk) (b : Dg → Equiv.Perm Blk) : Shared
  | .inl z => g z | .inr (.inl c) => both (a c.1) c.2 | .inr (.inr c) => both (b c.1) c.2
/-- The mean over uniform shared tables. -/
def avgAll (f : Shared → ℝ) : ℝ := 𝔼 a, 𝔼 b, ∫ g, f (shared g a b) ∂Measure.infinitePi fun z => (WideHashes.law z).toMeasure
/-- A chance in the world of the model is the mean of the chances at fixed tables, and these are integrable. -/
def MeansAll : Prop := ∀ q : Prog Coded.Raw Wide Prop, avgAll (fun H => (Env.fixed H).Pr q) = wideWorld.Pr q ∧
  ∀ a b, Integrable (fun g => (Env.fixed (shared g a b)).Pr q) (Measure.infinitePi fun z => (WideHashes.law z).toMeasure)
/-- The set s reads the first bits of each value. -/
def narrow (s : Size) (H : Shared) : Tables s
  | .inl (.inl z) => H (.inl (.inl z)) ∘ Fin.castLE (z.1.le_wide s) | .inl (.inr x) => H (.inl (.inr x)) | .inr c => H (.inr c)
def param : Size → Params | .recommended => .Recommended | .fast => .Fast | .slow => .Slow
/-- The crate's calls, where a request and a proof name their set. Key generation and evaluation take no set. -/
@[reducible] def allCode (X : Ext) : Scheme Coded.Raw Wide := (anyScheme text).recode ((code X .Fast).keygen.via (trim _))
  (fun pk k x => ((code X .Fast).eval pk k x).via (trim _))
  (fun pk k x s => Prod.map (Prod.map (Option.map (s, ·)) id) id <$> ((code X (param s)).prove pk k x ()).via (trim _))
  fun pk x π => ((code X (param π.1)).verify pk x π.2).via (trim _)
/-- For all outside calls, each part is what the crate's call returns, and the name of a set runs that set. -/
def PinsAll : Prop := ∀ (X : Ext) (p : Params), let C := allCode X; let s := size p
  (∀ f : Array U8 33#usize → vrf.SecretKey, (∀ b, vrf.SecretKey.from_bytes b = ok (f b)) → C.keygen = (fun b =>
    (pub (f (arr 33#usize b)).public_key s, secret (f (arr 33#usize b)).key)) <$> sample (unif (Fin 33 → Fin 256))) ∧
  (∀ (k : vrf.SecretKey) x y, k.evaluate x = ok y → C.eval (pub k.public_key s) (secret k.key) x = pure (some (bytes y.val))) ∧
  (∀ (k : vrf.SecretKey) x, Made k → let run := C.prove (pub k.public_key s) (secret k.key) x s
    (∀ y π, k.prove p x = ok (y, π) → run = pure ((some (s, bytes π.bytes.val), ()), secret k.key)) ∧
    ∀ e, k.prove p x = fail e → run = pure ((none, ()), secret k.key)) ∧
  ∀ k x π o, check p k x π = ok o → C.verify (pub k s) x (s, text π) = pure o
/-- **At each table** the four calls have the laws of the model, and each pair from key generation runs the crate's prover. -/
def FitsAll : Prop := ∀ (X : Ext) (H : Shared), (∀ s, Nonempty (@Computes X s (narrow s H))) → let S := anyScheme text; let C := allCode X
  (Agree (.fixed H) S.keygen C.keygen ∧ (∀ pk k x, Agree (.fixed H) (S.eval pk k x) (C.eval pk k x)) ∧
    (∀ pk k x s, Agree (.fixed H) (S.prove pk k x s) (C.prove pk k x s)) ∧ ∀ pk x π, Agree (.fixed H) (S.verify pk x π) (C.verify pk x π)) ∧
  ∀ y ∈ (Common.fixed H C.keygen).support, Made (owner y.1 y.2)
/-- **The game has the model's value.** -/
def CarriesAll : Prop := ∀ X : Shared → Ext, (∀ H s, Nonempty (@Computes (X H) s (narrow s H))) → ∀ (U : (anyScheme text).Users) μ A,
  avgAll (fun H => ((allCode (X H)).system U).pseudorandom (.fixed H) μ A) = ((anyScheme text).system U).pseudorandom wideWorld μ A
/-- **Pseudorandomness** for m users who are not corrupted, proofs of any set and classical queries, up to the listing game of B, with
the bound and the figure of Vrf.Symmetric.Coded.AllSecret and AllFigure, and the counts of B for l challenges. A request counts as three proofs. -/
def HidesAll : Prop := ∀ X : Shared → Ext, (∀ H s, Nonempty (@Computes (X H) s (narrow s H))) →
  ∀ (m ν : ℕ) (A : (onStrings text m).Tester) q n, (∀ k, Calls Sum.isLeft (A k) q) → (∀ k, Calls onRequest (A k) n) →
    let B := allLister text m ν A; let lists := (jointFrame (Slice U8)).keyed.listingAny m (jointWorld _) B
    let wins := avgAll fun H => ((allCode (X H)).system ((anyScheme text).lasting m false true)).pseudorandom (.fixed H) (fun _ => uniform) A
    let nv := nvAll (Slice U8); let N : ℝ := q + m * 1920 + 9 * n * nv
    (0 < ν → wins ≤ setsErr (2 ^ 10) nv (1 / 2 ^ 128) ν (q + m * 1920) (n * 3) + lists + AsconVrf.twinErr m) ∧
    (∀ e : ℝ, (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) → n * 3 ≤ 2 ^ 64 → m ≤ 2 ^ 64 →
      wins ≤ e + N / 2 ^ 131 + (ν * N / 2 ^ 128) ^ 2 + m / 2 ^ 130 + lists) ∧
    ∀ l pk, (∀ k, Calls onChallenge (A k) l) → Calls onValue (B pk) (n + l) ∧ Calls onGuess (B pk) (q + q + m * 640) ∧
      Ends (·.length ≤ 2 * ν * (q + m * 640 + n * (3 * nv))) (B pk)
end VrfRefine.AsconVrf
