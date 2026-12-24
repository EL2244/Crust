import VrfRefine.AsconVrf.Statement
import Vrf.Core.Statement.Laws
import Vrf.Symmetric.Statement.Strings
/-! # The games of Vrf.Core, played with the crate

At fixed tables H the honest parties and the verifier run the translated calls, over any outside calls that compute H. The attacker
calls H as oracles on strings. A game with random oracles and ideal ciphers is the mean of these games over H.
A game here runs at one parameter set, and Statement/Sets.lean and Statement/Users.lean join the three. -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Result Rust ascon_vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded MeasureTheory
open Common (Bytes Prog Env unif sample)
open Common.Law (Calls)
open Cipher (Blk Dg)
open lean.params (Params)
open scoped BigOperators

/-! ## The mean over tables -/
instance (s z) : MeasurableSpace (Hashes s z) := ⊤
/-- The values g of the hashes, and a permutation for each key of the two ciphers. -/
def tables {s : Size} (g : (z : Use × Bytes ⊕ Bytes) → Hashes s z) (a : Blk → Equiv.Perm Blk) (b : Dg → Equiv.Perm Blk) : Tables s
  | .inl z => g z | .inr (.inl c) => both (a c.1) c.2 | .inr (.inr c) => both (b c.1) c.2
/-- The mean over uniform tables. -/
def avg {s : Size} (f : Tables s → ℝ) : ℝ := 𝔼 a, 𝔼 b, ∫ g, f (tables g a b) ∂Measure.infinitePi fun z => (Hashes.law s z).toMeasure
/-- A chance in the world of the model is the mean of the chances at fixed tables, and these are integrable. By Fits each value under
a mean below is, at each H, a chance in the model's game, or for pseudorandomness a difference of two. -/
def Means : Prop := ∀ (s : Size) (q : Prog Raw (Ans s) Prop), avg (fun H => (Env.fixed H).Pr q) = (world s).Pr q ∧
  ∀ a b, Integrable (fun g => (Env.fixed (tables g a b)).Pr q) (Measure.infinitePi fun z => (Hashes.law s z).toMeasure)

/-! ## The scheme of the crate's calls -/
/-- What a call returns, or nothing if it panics or does not return. -/
def got {α : Type} (c : Result α) : Option α := if h : ∃ a, c = ok a then some h.choose else none
/-- The crate's value for a pair of keys of the model. -/
def owner (pk : {x : Bytes // x.length = 56}) (k : Keys.Key) : vrf.SecretKey :=
  ⟨⟨⟨.ofFin (Coded.number 64 (k.1 ·))⟩, ⟨.ofFin (Coded.number 64 (k.2.1 ·))⟩, ⟨.ofFin (Coded.number 8 fun j => k.2.2 (.ofNat 8 j))⟩⟩,
    arr 56#usize (fix 56 pk)⟩
section
variable [Ext] (p : Params)
/-- The key comes back from its 33 bytes, which are the seed in the public key and the secret. -/
def Made (k : vrf.SecretKey) : Prop := ∃ b, k.to_bytes = ok b ∧ vrf.SecretKey.from_bytes b = ok k
def keygen : Prog Raw (Ans (size p)) ((model (size p)).PK × Keys.Key) := do
  let b ← sample (unif (Fin 33 → Fin 256))
  pure ((got do
    let k ← vrf.SecretKey.from_bytes (arr 33#usize b); let u ← vrf.SecretKey.impl.public_key k
    ok (pub u _, secret k.key)).getD (⟨.replicate 56 0, rfl⟩, 0))
end
/-- The crate's calls at the set p. A game hands an owner a pair of keys that key generation gave. For other pairs, which no run reaches
(Reaches) and no public call of the crate makes, the model's prover stands. A proof too long for a slice is refused. -/
@[reducible] def code (X : Ext) (p : Params) : Scheme Raw (Ans (size p)) := (model (size p)).recode (keygen p)
  (fun pk k x => pure (got do let y ← (owner pk k).evaluate x; let y ← y.to_bytes; ok (bytes y.val)))
  (fun pk k x a => if Made (owner pk k) then
    pure ((got do let r ← (owner pk k).prove p x; let π ← r.2.to_bytes; ok (bytes π.val), ()), k) else (model _).prove pk k x a)
  fun pk x π => pure (got (vec π >>= fun π => check p (arr 56#usize (fix 56 pk)) x π.deref)).join
/-- For all outside calls, each part of the scheme is what the crate's call returns, on the crate's own values. -/
def Pins : Prop := ∀ (X : Ext) (p : Params), let C := code X p; let s := size p
  (∀ f : Array U8 33#usize → vrf.SecretKey, (∀ b, vrf.SecretKey.from_bytes b = ok (f b)) → C.keygen = (fun b =>
    (pub (f (arr 33#usize b)).public_key s, secret (f (arr 33#usize b)).key)) <$> sample (unif (Fin 33 → Fin 256))) ∧
  (∀ (k : vrf.SecretKey) x y, k.evaluate x = ok y → C.eval (pub k.public_key s) (secret k.key) x = pure (some (bytes y.val))) ∧
  (∀ (k : vrf.SecretKey) x, Made k → let run := C.prove (pub k.public_key s) (secret k.key) x ()
    (∀ y π, k.prove p x = ok (y, π) → run = pure ((some (bytes π.bytes.val), ()), secret k.key)) ∧
    ∀ e, k.prove p x = fail e → run = pure ((none, ()), secret k.key)) ∧
  ∀ k x π o, check p k x π = ok o → C.verify (pub k s) x (text π) = pure o
/-- Each key that the crate makes is the owner of its pair, and each pair from key generation has such an owner. So the crate's prover runs. -/
def Reaches : Prop := All fun p H =>
  (∀ b k, vrf.SecretKey.from_bytes b = ok k → owner (pub k.public_key (size p)) (secret k.key) = k ∧ Made k) ∧
  ∀ y ∈ (Common.fixed H (keygen p)).support, Made (owner y.1 y.2)
/-- **At each table** the four calls have the laws of the model. -/
def Fits : Prop := All fun {X} p H => let S := model (size p); let C := code X p
  Agree (.fixed H) S.keygen C.keygen ∧ (∀ pk k x, Agree (.fixed H) (S.eval pk k x) (C.eval pk k x)) ∧
  (∀ pk k x a, Agree (.fixed H) (S.prove pk k x a) (C.prove pk k x a)) ∧ ∀ pk x π, Agree (.fixed H) (S.verify pk x π) (C.verify pk x π)

/-! ## The games -/
/-- A claim for every parameter set and every choice, for each table, of outside calls that compute it. -/
def Each (claim : ∀ (p : Params) (_ : Tables (size p) → Ext), Prop) : Prop :=
  ∀ p X, (∀ H, Nonempty (@Computes (X H) (size p) H)) → claim p X
/-- **These games have the model's value,** for each attacker, and so for the shadows of quantum ones. -/
def Carries : Prop := Each fun p X => let S := model (size p); let E := world (size p); let C H := code (X H) p
  (∀ T A, avg (fun H => (C H).wrong (.fixed H) T A) = S.wrong E T A) ∧
  (∀ A, avg (fun H => (C H).forks (.fixed H) A) = S.forks E A) ∧
  (∀ A, avg (fun H => (C H).collides (.fixed H) A) = S.collides E A) ∧
  (∀ T A, avg (fun H => (C H).hits (.fixed H) T A) = S.hits E T A) ∧
  (∀ w A, avg (fun H => (C H).displays (.fixed H) w A) = S.displays E w A) ∧
  (∀ m N χ w (A : S.Owner m N), avg (fun H => (C H).steers (.fixed H) χ w A) = S.steers E χ w A ∧
    ∀ μ, avg (fun H => (C H).allowed (.fixed H) χ w A μ) = S.allowed E χ w A μ) ∧
  (∀ (Y : Type) (list : Bytes → Finset Y), (∀ A, avg (fun H => (C H).splits (.fixed H) list A) = S.splits E list A) ∧
    ∀ (M : S.Menu Y) A, avg (fun H => (C H).escapes (.fixed H) list ⟨M.at', M.plain⟩ A) = S.escapes E list M A) ∧
  (∀ x, avg (fun H => (C H).gapAt (.fixed H) x ()) = S.gapAt E x ()) ∧
  ∀ U : S.Users, let T := S.system U; let T' H := (C H).system U
    (∀ A, avg (fun H => (T' H).real (.fixed H) A) = T.real E A) ∧
    (∀ (M : T.Sim) μ A, |avg (fun H => (T' H).real (.fixed H) A) - E.Pr ((M.game μ).run A ())| = M.delta E μ A) ∧
    (∀ μ A, avg (fun H => (T' H).pseudorandom (.fixed H) μ A) = T.pseudorandom E μ A) ∧
    (∀ n A, avg (fun H => (T' H).chance (.fixed H) ((T' H).predicts n) A) = T.chance E (T.predicts n) A) ∧
    (∀ due A, avg (fun H => (T' H).chance (.fixed H) (Scheme.gaps (S := C H) U due) A) = T.chance E (Scheme.gaps U due) A) ∧
    (∀ A, avg (fun H => (T' H).chance (.fixed H) (Scheme.errs (S := C H) U) A) = T.chance E (Scheme.errs U) A) ∧
    (∀ A, avg (fun H => (T' H).chance (.fixed H) (Scheme.lies (S := C H) U) A) = T.chance E (Scheme.lies U) A) ∧
    ∀ A, avg (fun H => (T' H).chance (.fixed H) (Scheme.mauls (S := C H) U) A) = T.chance E (Scheme.mauls U) A

/-! ## The bounds of the design, for the crate -/
/-- Distinct inputs have distinct bytes, and there are finitely many. -/
def Inputs : Prop := Function.Injective text ∧ Finite (Slice U8)
/-- The true output of a public key at an input. -/
def truth (s : Size) : (model s).Truth := (writing s text).truth ((AsconVrf.aesFrame _ (P s (Slice U8))).truth.hashed _)
/-- The law of outputs: 32 uniform bytes. -/
def uniform : PMF Bytes := (unif Dg).map str
/-- **Under any key,** at one set, against classical and quantum owners: the four bounds of Vrf.Symmetric.AnyKey. -/
def Unique : Prop := Each fun p X => let S := model (size p); let C H := code (X H) p
  let b := AsconVrf.crateErr (P (size p) (Slice U8)); ∀ e : Effort,
  (∀ m (A : Unit → Prog _ _ (List S.Claim)), e.Fits Vrf.Qrom.all (A ()) → Short m A →
    avg (fun H => (C H).wrong (.fixed H) (truth _) A) ≤ b e m) ∧
  (∀ A : Unit → Prog _ _ (S.Claim × Bytes), e.Fits Vrf.Qrom.all (A ()) → avg (fun H => (C H).forks (.fixed H) A) ≤ b e 2) ∧
  (∀ (target : S.PK → S.In → Set Bytes) (A : Unit → Prog _ _ S.Claim) (r : ℝ), e.Fits Vrf.Qrom.all (A ()) → 0 ≤ r → (∀ k x, mass uniform (target k x) ≤ r) →
    avg (fun H => (C H).hits (.fixed H) target A) ≤ e.work 1 * r) ∧
  ∀ m N (χ : PMF (Fin m → S.In)) (want : S.Fixed m N → (Fin m → Option Bytes) → Prop) (A : S.Owner m N) (ε : ℝ), e.Fits Sum.isLeft (A ()) → 0 ≤ ε →
    (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) →
    avg (fun H => (C H).steers (.fixed H) χ want A) ≤
      avg (fun H => (C H).allowed (.fixed H) χ want A uniform) + b e m + √(e.work 0 * ε)
/-- **At each table, a proof that the prover returns is accepted** with its output. So no attacker finds a false proof of any users. -/
def Accepts : Prop := All fun {X} p H =>
  (∀ b k x y π, vrf.SecretKey.from_bytes b = ok k → k.prove p x = ok (y, π) →
    k.evaluate x = ok y ∧ check p k.public_key x π.bytes.deref = ok (some (bytes y.val))) ∧
  ∀ U A, ((code X p).system U).chance (.fixed H) (Scheme.errs U) A = 0
/-- **The prover panics** with chance at most 2^-1044, for any users and any attacker. -/
def Complete : Prop := Each fun p X => let S := model (size p); let C H := code (X H) p
  ∀ (U : S.Users) (due : (S.system U).Log → Fin U.n × S.In → Prop) (A : (S.system U).Player (Fin U.n × S.In × Unit)),
    avg (fun H => ((C H).system U).chance (.fixed H) (Scheme.gaps (S := C H) U due) A) ≤ 1 / 2 ^ 1044
/-- **Pseudorandomness** for one user at one set and classical queries, up to the listing game of B, as in Vrf.Symmetric.Coded.Secret.
The figure and the counts of B, for l challenges, are those of Vrf.Symmetric.AsconVrf.CrateFigure. -/
def Hides : Prop := Each fun p X => let s := size p; let U := (AsconVrf.crate (Slice U8) (setting s)).lasting 1 false true
  ∀ (ν : ℕ) (A : ((model s).system U).Tester) q n, (∀ k, Calls Sum.isLeft (A k) q) → (∀ k, Calls onRequest (A k) n) →
    let B := AsconVrf.crateLister _ (setting s) ν (((writing s text).tester (back s text) U (Hashes.law s)).run A)
    let lists := (AsconVrf.aesFrame _ _).keyed.listing (AsconVrf.aesWorld _ (setting s)) B
    let wins := avg fun H => ((code (X H) p).system U).pseudorandom (.fixed H) (fun _ => uniform) A
    let nv := Cipher.nvHide (P s (Slice U8)); let N : ℝ := q + 1920 + 3 * n * nv
    (0 < ν → wins ≤ Cipher.hideErr₂ (P s (Slice U8)) ν (q + 1920) n + lists) ∧
    ∀ e : ℝ, (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) → (n ≤ 2 ^ 64 → wins ≤ e + N / 2 ^ 131 + (ν * N / 2 ^ 128) ^ 2 + lists) ∧
      ∀ l pk, (∀ k, Calls onChallenge (A k) l) → Calls onValue (B pk) (n + l) ∧ Calls onGuess (B pk) (q + q + 640) ∧
        Ends (·.length ≤ 2 * ν * (q + 640 + n * nv)) (B pk)
end VrfRefine.AsconVrf
