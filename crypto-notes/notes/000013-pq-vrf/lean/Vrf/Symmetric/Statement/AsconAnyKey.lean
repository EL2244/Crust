import Vrf.Symmetric.Statement.AsconClaims
import Vrf.Vole.Statement.CipherSound
import Vrf.Vole.Statement.Complete
import Vrf.Vole.Statement.Numbers
/-! # The Ascon VRF under any key, and correctness

Uniqueness (designs/d-symmetric/proofs.md, section 6) and unbiasability (section 8), for owners who are
bounded in their queries alone. Every call of an oracle counts, and the bounds add the calls that check the claims. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Fintype
open Qrom (Counted)
open Select (chainBound sharedBound)
variable {Q α : Type} {R : Q → Type}

/-- h classical calls, or also q quantum queries in d layers. -/
inductive Effort | classical (h : ℕ) | quantum (q d h : ℕ)
/-- The calls that a marks are calls of oracles. -/
def Effort.Fits (a : Q → Bool) (p : Prog Q R α) : Effort → Prop
  | .classical h => Law.Calls a p h | .quantum q d h => Counted a a 1 q d h p
/-- The work with n further classical calls. It is h + n for a classical owner. -/
def Effort.work : Effort → ℕ → ℝ | .classical h, n => h + n | .quantum q d h, n => Core.work q d (h + n : ℕ)

/-- With the effort e, m claims hold a wrong output with chance at most b e m. Outputs have the law μ. -/
structure AnyKey (S : Verifier Q R) (E : Env Q R) (T : S.Truth) (μ : PMF S.Out) (b : Effort → ℕ → ℝ) : Prop where
  wrong : ∀ (e : Effort) m A, e.Fits Qrom.all (A ()) → Short m A → S.wrong E T A ≤ b e m
  forks : ∀ (e : Effort) A, e.Fits Qrom.all (A ()) → S.forks E A ≤ b e 2
  hits : ∀ (e : Effort) target A (p : ℝ), e.Fits Qrom.all (A ()) → 0 ≤ p → (∀ k x, mass μ (target k x) ≤ p) →
    S.hits E target A ≤ e.work 1 * p
  steers : ∀ (e : Effort) m N χ want (A : S.Owner m N) (ε : ℝ), e.Fits Sum.isLeft (A ()) → 0 ≤ ε →
    (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) → S.steers E χ want A ≤ S.allowed E χ want A μ + b e m + √(e.work 0 * ε)
/-- For any users and any attacker, a proof that is given is right, and one is missing with chance at most δ. -/
structure Correct (S : Scheme Q R) (E : Env Q R) (δ : ℝ) : Prop where
  errs : ∀ U A, (S.system U).chance E (Scheme.errs U) A = 0
  gaps : ∀ U due A, (S.system U).chance E (Scheme.gaps U due) A ≤ δ

namespace AsconVrf
variable (In : Type)
/-- H′ beside the other oracles. -/
abbrev withOuter (E : Env Q R) : Env (Q ⊕ (PK × In) × Block) (Two R fun _ => Cipher.Dg) := beside E (.random fun _ => unif Cipher.Dg)

/-! ## The crate -/
/-- Soundness, where each claim costs c = 640 + nv calls, and the binding of the key. The quantum bound passes 1 near W = 2^121. -/
def crateErr (P : Cipher.Params) (e : Effort) (m : ℕ) : ℝ := let c := 640 + Cipher.nv P
  (match e with
    | .classical _ => let N := e.work ((m + 1) * c + 653); 1.001 * N / 2 ^ 128 + 18 * N ^ 2 / 2 ^ 256
    | .quantum .. => let W := e.work ((m + 1) * c + 641); W / 2 ^ 140 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12) +
  1 / 2 ^ 1000 + 1.01 * e.work (2 * m) / 2 ^ 141
/-- **The VRF of the crate under any key.** The true output reads the hashes of the key and the input, AES-256 and H′, and
nothing that depends on the parameter set. Coded.AllSets (Statement/Strings.lean) covers one key under all sets. -/
def CrateAnyKey : Prop := ∀ (In : Type) (u : Setting), u.Crate → u.Wired →
  AnyKey (crate In u).toVerifier (withOuter In (aesWorld In u)) ((aesFrame In (params In u)).truth.hashed _) (unif Cipher.Dg)
    (crateErr (params In u))
/-- The bound is 1.01 N/2^128 up to N = 2^110 classical calls, and 1.01 W/2^128 up to the work W = 2^100. -/
def CrateFigures : Prop := ∀ (P : Cipher.Params) (e : Effort) (m : ℕ), let N := e.work ((m + 1) * (640 + Cipher.nv P) + 653)
  N ≤ (match e with | .classical _ => 2 ^ 110 | .quantum .. => 2 ^ 100) → crateErr P e m ≤ 1.01 * N / 2 ^ 128
/-- **It is correct,** against any number of calls. -/
def CrateCorrect : Prop := ∀ (In : Type) (u : Setting), u.Crate → u.Wired →
  Correct (crate In u) (withOuter In (aesWorld In u)) (1 / 2 ^ 1044)

/-! ## Hashed trees -/
variable (G : Gadget) (c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent)
/-- The salt hashes name s. With Stmt.name this is AsconVrf.hashed. -/
def hashedBy (name : St In → St In) := (hashFrame In _).scheme (hashSystem (lean In G c s co 0) ((), fun _ _ => ()) name) Cipher.Dg
/-- Each challenge hashes the statement and all messages so far. -/
def scripted (e : Script (S := (lean In G c s co 0).S) (rel In G.K) s.Salt ↪ s.D) := let F := lean In G c s co 0
  (hashFrame In _).scheme ((F.running e).system (leanFaker G s (Vole.running (S := F.S) F.R _ e) e rfl F.sa co)
    (.fixed (S := F.S) F.R ((), fun _ _ => ())) co.once 0) Cipher.Dg
/-- Soundness, where each claim costs nv calls, and the binding of the key. -/
def hashedErr (nv : ℕ) (digests : Bool) (e : Effort) (m : ℕ) : ℝ :=
  (match e, digests with
    | .classical _, true => boundTwo (e.work ((m + 1) * nv))
    | _, true => let W := e.work ((m + 2) * nv); W / 2 ^ 134 + chainBound W (1 / 2 ^ 128) (2 ^ 256) 4
    | _, false => e.work ((m + 2) * nv) / 2 ^ 128) + e.work (2 * m) / 2 ^ 141
/-- **With hashed trees,** at each set among which lean.price chooses: digests with the salt on (pk, x, y) or on the whole
statement, and a running transcript. A map e into D exists only for finitely many inputs. -/
def HashedAnyKey : Prop := ∀ (In : Type) (G : Gadget) (c b : ℕ) (s : Sizes) co, let F := lean In G c s co 0
  F.toForm.Page b → F.toForm.Ground b → (∃ y ∈ Count.sets, F.Shaped y) →
  let E := withOuter In (hashWorld In G c s); let T := (hashFrame In _).truth.hashed _
  (2 ^ 256 ≤ card s.Salt → ∀ name, name = Stmt.name ∨ name = id →
    AnyKey (hashedBy In G c s co name).toVerifier E T (unif Cipher.Dg) (hashedErr (nv F.S F.R) true)) ∧
  ∀ e, AnyKey (scripted In G c s co e).toVerifier E T (unif Cipher.Dg) (hashedErr (nv F.S F.R) false)
/-- **It is correct:** all counters fail at one of the digests. -/
def HashedCorrect : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (s : Sizes) co name, G.Exact →
  Correct (hashedBy In G c s co name) (withOuter In (hashWorld In G c s)) (card s.D * (1 - valid G s fun _ => True) ^ s.counters)
end AsconVrf
end Vrf.Symmetric
