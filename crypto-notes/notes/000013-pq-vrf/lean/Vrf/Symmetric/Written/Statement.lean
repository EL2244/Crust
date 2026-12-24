import Vrf.Symmetric.Statement.Strings
import Vrf.Symmetric.Many.Statement.Delta
import Vrf.Symmetric.Many.Statement.Ascon
import Vrf.Qrom.Statement.Played
import Vrf.Qrom.Statement.Normal
/-! # Simulators, quantum counts and the ideal permutation, on strings

Statement/Strings.lean carries the games under any key and pseudorandomness from typed oracles to strings. Here a simulator is
carried too. It answers the hashes on strings from oracles of its own, and hands the calls of the ciphers to the typed simulator. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Function
open Common hiding right
open Quantum (Tabled)
open Qrom (Played)
variable {Q Q' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
namespace Writing
variable {S : Scheme Q R} (C : Writing S R') (back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)) (U : S.Users) (ρ : (z : Z) → PMF (V z))
/-- **The player of the typed scheme** that runs a player on strings. -/
@[reducible] def player (α : Type) : Layer (C.scheme.system U).Pub (Two R' (C.scheme.system U).Reply) α (S.system U).Pub (Two R (S.system U).Reply) α :=
  let ask (c) := left (R' := V) (call (R := Two R (S.system U).Reply) c)
  { σ := Unit, Z, V, ν := ρ, first := fun pk => pure (C.put ∘ pk, ()), last := fun a _ => pure a
    host
      | .inl y, s => (·, s) <$> (back y).via fun | .inl c => ask (.inl c) | .inr z => right (call z)
      | .inr c, s => (C.reply U c ·, s) <$> ask (.inr c) }
/-- The typed oracles E are those of E' beside random oracles ρ', read by one call of own. -/
structure Owned (own : (z : Q) → Prog (Q' ⊕ Z') (Two R' V') (R z)) (E : Env Q R) (E' : Env Q' R') (ρ' : (z : Z') → PMF (V' z)) : Prop where
  law : ∀ (α : Type) (p : Prog Q R α), E.law p = (beside E' (.random ρ')).law (p.via own)
  one : ∀ z, Law.Plain (fun _ => true) (own z) 1
variable (own : (z : Q) → Prog (Q' ⊕ Z') (Two R' V') (R z)) (ρ' : (z : Z') → PMF (V' z)) (M : (S.system U).Sim) [Nonempty S.Out]
/-- Code of the simulator M, on strings. -/
def up {α : Type} (p : (S.system U).Reads M.V α) : (C.scheme.system U).Reads (Two (Two V V') M.V) α :=
  let mine (z : (Z ⊕ Z') ⊕ M.Z) : (C.scheme.system U).Reads (Two (Two V V') M.V) (Two (Two V V') M.V z) := left (right (call z))
  p.via fun
    | .inl (.inl z) => (own z).via fun | .inl y => left (left (call y)) | .inr t => mine (.inl (.inr t))
    | .inl (.inr z) => mine (.inr z)
    | .inr e => Option.map (invFun C.str) <$> right (call (R := fun _ => Option C.Out) e)
/-- **The simulator on strings.** -/
def sim : (C.scheme.system U).Sim where
  τ := M.τ
  Z := (Z ⊕ Z') ⊕ M.Z
  V := Two (Two V V') M.V
  ν | .inl (.inl z) => ρ z | .inl (.inr z) => ρ' z | .inr z => M.ν z
  start := Prod.map (C.put ∘ ·) id <$> C.up U own M M.start
  oracle y := (back y).serve fun
    | .inl z, t => C.up U own M (M.oracle z t) | .inr z, t => (·, t) <$> left (right (call (R := Two (Two V V') M.V) (.inl (.inl z))))
  defined e t := C.up U own M (M.defined e t)
  agrees a t := C.up U own M (M.agrees a t)
  act a b t := Prod.map (C.reply U (.act a)) id <$> C.up U own M (M.act a b t)
  keeps a t := Hop.leaves_bind (f := pure) (Qrom.Normal.leaves_via (M.keeps a t) _) (fun _ h => Hop.leaves_bind (Qrom.Normal.leaves_via h _)
    fun r h => by rcases a with _ | _; exacts [by rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> exact h, h]) |> (bind_pure _).subst
end Writing
/-- A claim on each faithful writing and each crowd of users. -/
def EachWriting (P : ∀ {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {S : Scheme Q R}, Writing S R' →
    ((y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)) → Env Q R → Env Q' R' → ((z : Z) → PMF (V z)) → S.Users → Prop) : Prop :=
  ∀ (Q Q' Z : Type) (R : Q → Type) (R' : Q' → Type) (V : Z → Type) (S : Scheme Q R) (C : Writing S R')
    (back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)) E E' ρ U, C.Faithful back E E' ρ → P C back E E' ρ U
/-- **Strings keep δ,** and a simulator that answers superposition queries still does. -/
def WrittenDelta : Prop := EachWriting fun {_ _ _ _ _ _ S} C back E E' ρ U => ∀ (Z' : Type) (V' : Z' → Type) own (ρ' : (z : Z') → PMF (V' z))
  (M : (S.system U).Sim) [Nonempty S.Out] μ, Writing.Owned own E E' ρ' → let M' := C.sim back U ρ own ρ' M; let μ' e := (μ e).map C.str
  (∀ A, M'.delta E' μ' A = M.delta E μ ((C.player back U ρ Prop).run A)) ∧ ∀ k, 1 ≤ k → M.Still μ k → M'.Still μ' k
/-- The player and the tester make one call at most for each call, pass requests on, and keep slots and layers. -/
def WrittenCounts : Prop := EachWriting fun {_ _ _ R R' _ _} C back _ _ ρ U =>
  (∀ (α : Type) (A : (C.scheme.system U).Player α) n, let B := (C.player back U ρ α).run A
    ((∀ k, Law.Calls Sum.isLeft (A k) n) → ∀ k, Law.Calls Sum.isLeft (B k) n) ∧ ((∀ k, Law.Calls Sum.isRight (A k) n) → ∀ k, Law.Calls Sum.isRight (B k) n)) ∧
  ((∀ z, Finite (R z)) → (∀ y, Nonempty (R' y)) → Nonempty C.scheme.Leak → ∀ j q d h,
    (∀ (α : Type) [Nonempty α] (A : (C.scheme.system U).Player α), Played Sum.isLeft Sum.isLeft j q d h A →
      Played Sum.isLeft Sum.isLeft j q d h ((C.player back U ρ α).run A)) ∧
    ∀ A : (C.scheme.system U).Tester, Played Sum.isLeft Sum.isLeft j q d h A → Played Sum.isLeft Sum.isLeft j q d h ((C.tester back U ρ).run A))

namespace Coded
open AsconVrf Vrf.Ascon
open Cipher (Dg)
variable (s : Size) (In : Type)
/-- The typed hashes, which the simulator on bytes holds. -/
abbrev Kept := (Hash In ⊕ Cipher.Pt (P s In)) ⊕ (AsconVrf.PK × In) × Block
abbrev Kept.Ans : Kept s In → Type := Two (Two (AsconVrf.Ans expand In) Cipher.Pt.Ans) fun _ => Dg
def Kept.law : (z : Kept s In) → PMF (z.Ans s In) | .inl (.inl z) => AsconVrf.law expand In z | .inl (.inr z) => unif z.Ans | .inr _ => unif Dg
def own : (z : Point s In) → Prog (Raw ⊕ Kept s In) (Two (Ans s) (Kept.Ans s In)) (z.Ans s)
  | .inl (.inl z) => right (call (R := Kept.Ans s In) (.inl (.inl z))) | .inl (.inr (.inl z)) => right (call (R := Kept.Ans s In) (.inl (.inr z)))
  | .inl (.inr (.inr c)) => left (call (R := Ans s) (.inr c)) | .inr z => right (call (R := Kept.Ans s In) (.inr z))
variable {In} (bytes : In → Bytes) (m : ℕ)
instance : Nonempty (crate In (setting s)).Out := ⟨(0 : Dg)⟩
abbrev crowd := (crate In (setting s)).lasting m false true
/-- m users of the crate on bytes. -/
abbrev users := (scheme s bytes).system (crowd s m)
/-- Each simulator for the typed crate gives one on bytes with the same δ, for any number of users. The player keeps quantum counts. -/
def Simulators : Prop := ∀ (s : Size) (In : Type) (bytes : In → Bytes) (m : ℕ), bytes.Injective →
  let C := writing s bytes; let B := (C.player (back s bytes) (crowd s m) (Hashes.law s) Prop).run
  (∀ (M : ((crate In (setting s)).system (crowd s m)).Sim) (A : (users s bytes m).Player Prop),
    (C.sim (back s bytes) _ (Hashes.law s) (own s In) (Kept.law s In) M).delta (world s) (fun _ => (unif Dg).map str) A =
      M.delta (typedWorld s) (fun _ => unif Dg) (B A)) ∧
  ∀ (A : (users s bytes m).Player Prop) j q d h, Played Sum.isLeft Sum.isLeft j q d h A → Played Sum.isLeft Sum.isLeft j q d h (B A)
/-- **Pseudorandomness for m users,** for a tester with h calls of the permutation, q calls of oracles, n requests and l challenges.
One player bounds the advantage at Ascon's permutation, and has a small chance at an ideal one. -/
def Bridge : Prop := ∀ (s : Size) (In : Type) [Finite In] (bytes : In → Bytes) (m ν : ℕ), bytes.Injective → 0 < ν → let S := users s bytes m
  ∀ (A : S.Pub → Prog _ (Two S.Tests fun _ : Bool × Block => Block) Prop) h q n l, (∀ k, Law.Calls Sum.isRight (A k) h) →
    (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) q) → (∀ k, Law.Calls (onOracle onRequest) (A k) n) → (∀ k, Law.Calls (onOracle onChallenge) (A k) l) →
    let A' : Many.Caller expand _ _ _ _ m (aesSystem (P s In) Stmt.name 0) :=
      (passingLayer _ ((writing s bytes).tester (back s bytes) (crowd s m) (Hashes.law s))).run A
    let B := A'.lister (Cipher.system₂ (P s In) (2 * ν)) saltSubjects dress (wary _) True; let C := keyedOn expand In (shared (P s In))
    S.pseudorandom (world s) (fun _ => (unif Dg).map str) (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
      Cipher.hideErr₂ (P s In) ν (q + m * 1920) n + C.listingAny m (beside (aesWorld In (setting s)) (.fixed (both Ascon.P))) B + twinErr m ∧
    C.listingAny m (idealWorld expand In (Cipher.ideal _)) B ≤ idealErrAny h (2 * q + 2 * n + l + 3 * m + 1) (n + l) m (2 * q + m * 640)
      (2 * ν * (q + m * 640 + n * Cipher.nvHide (P s In)))
/-- **δ for m users,** for a player with h calls of the permutation, q calls of oracles and n requests. -/
def DeltaBridge : Prop := ∀ (s : Size) (In : Type) [Finite In] (bytes : In → Bytes) (m ν : ℕ), bytes.Injective → 0 < ν → let S := users s bytes m
  let Γ' := aesSystem (P s In) Stmt.name 0; let Γ := Cipher.system₂ (P s In) (2 * ν)
  let M := Many.simulator (aesFrame In (P s In)) m Γ' Γ saltSubjects dress True Dg (unif AsconVrf.PK) (unif Block)
  ∀ (A : S.Pub → Prog _ (Two (Two (Ans s) S.Reply) fun _ : Bool × Block => Block) Prop) h q n, (∀ k, Law.Calls Sum.isRight (A k) h) →
    (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) q) → (∀ k, Law.Calls (onOracle Sum.isRight) (A k) n) →
    let A' : Many.Judge expand _ _ _ _ m Γ' := (passingLayer _ ((writing s bytes).player (back s bytes) (crowd s m) (Hashes.law s) Prop)).run A
    let B := A'.listed Γ saltSubjects dress (wary _) True; let D := A'.told Γ saltSubjects dress True
    let C := keyedOn expand In (shared (P s In)); let E := beside (aesWorld In (setting s)) (.fixed (both Ascon.P))
    let I := idealWorld expand In (Cipher.ideal (P s In))
    ((writing s bytes).sim (back s bytes) _ (Hashes.law s) (own s In) (Kept.law s In) M).delta (world s) (fun _ => (unif Dg).map str)
      (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
        Cipher.hideErr₂ (P s In) ν (q + m * 1920) n + C.listingAny m E B + C.tellingAny m E (unif _) (unif _) D + twinErr m ∧
    C.listingAny m I B ≤ idealErrAny h (2 * q + 3 * n + 3 * m + 1) (2 * n) m (2 * q + m * 640)
      (2 * ν * (q + m * 640 + n * Cipher.nvHide (P s In))) ∧
    C.tellingAny m I (unif _) (unif _) D ≤ idealErrAny h (2 * q + 2 * n + 2 * m + 1) n m 0 0
end Coded
end Vrf.Symmetric
