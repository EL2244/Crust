import Vrf.Qrom.Statement.Normal
/-! # No forks, yet full bias

A one-shot signer (2020/107) makes a classical key and later signs any one message. Verifiers of a VRF also accept such keys, with a
signature on the value as the proof. That one-shot signatures exist is cited and not proved here (2025/486): the claims hold
for each signer that signs with chance 1 - η, and name the program that would sign twice. -/
noncomputable section
namespace Vrf.Qrom.OneShot
open Classical Quantum Vrf.Core Function Vrf.Qrom.Normal
open Common hiding right
variable {Q M : Type} {R : Q → Type}

structure Signature (Q : Type) (R : Q → Type) (M : Type) where (VK Sig : Type) (verify : VK → M → Sig → Prog Q R Bool)
namespace Signature
variable (Γ : Signature Q R M) (E : Env Q R)
/-- A signer sends its key, gets a message and returns a signature. -/
abbrev Asks : Q ⊕ Γ.VK → Type := Two R fun _ => M
/-- The chance of a valid signature on a message drawn after the key. The first key counts. -/
def signs (pick : Γ.VK → PMF M) (A : Unit → Prog _ Γ.Asks Γ.Sig) : ℝ :=
  E.Pr (Code.run ⟨Option (Γ.VK × M), fun _ => pure ((), none), fun
    | .inl x, s => (·, s) <$> call x
    | .inr k, s => s.elim ((fun m => (m, some (k, m))) <$> sample (pick k)) fun f => pure (f.2, s),
    fun σ s => s.elim (pure False) fun f => (· = true) <$> Γ.verify f.1 f.2 σ⟩ A ())
/-- The chance of signatures on two messages under one key. -/
def twice (B : Unit → Prog Q R (Option (Γ.VK × (M × Γ.Sig) × M × Γ.Sig))) : ℝ := E.Pr do
  (← B ()).elim (pure False) fun c => do
    pure (c.2.1.1 ≠ c.2.2.1 ∧ (← Γ.verify c.1 c.2.1.1 c.2.1.2) ∧ (← Γ.verify c.1 c.2.2.1 c.2.2.2))
end Signature
variable (S : Scheme Q R) (Γ : Signature Q R S.Out) (Y : Type)
/-- The scheme of values whose verifier accepts keys of both kinds. Honest users make keys of the first kind. -/
@[reducible] def wide : Scheme Q R := { S with
  PK := S.PK ⊕ Γ.VK, Proof := S.Proof ⊕ S.Out × Γ.Sig, Leak := Option S.Leak, keygen := (fun k => (.inl k.1, k.2)) <$> S.keygen,
  eval := fun pk k x => pk.elim (S.eval · k x) fun _ => pure none,
  prove := fun pk k x a => pk.elim (fun pk => (fun r => ((r.1.1.map .inl, some r.1.2), r.2)) <$> S.prove pk k x a)
    fun _ => pure ((none, none), k),
  verify := fun
    | .inl pk, x, .inl p => S.verify pk x p
    | .inr vk, _, .inr p => (fun b => if b then some p.1 else none) <$> Γ.verify vk p.1 p.2
    | _, _, _ => pure none }
variable (μ : PMF Y) (U : S.Users)
/-- A tester of the new scheme, run on the old one. H′ under keys of the second kind is a private oracle. -/
def narrow : Layer (Fin U.n → S.PK ⊕ Γ.VK) (((wide S Γ).hashed Y).system U).Tests Prop (Fin U.n → S.PK) ((S.hashed Y).system U).Tests Prop :=
  let T := (S.hashed Y).system U
  let ask (c : T.Ask) : Prog _ (Two T.Tests fun _ : (Γ.VK × S.In) × S.Out => Y) (T.Reply c) := left (right (left (call c)))
  ⟨Unit, (Γ.VK × S.In) × S.Out, fun _ => Y, fun _ => μ, fun k => pure (fun i => .inl (k i), ()), fun c _ => (·, ()) <$> match c with
    | .inl (.inl x) => left (left (left (call x)))
    | .inl (.inr ((.inl pk, x), v)) => left (left (right (call (R := fun _ => Y) ((pk, x), v))))
    | .inl (.inr ((.inr vk, x), v)) => right (call (R := fun _ => Y) ((vk, x), v))
    | .inr (.inl (.output e)) => ask (.output e)
    | .inr (.inl (.act (.prove i x a))) => (fun r => (r.1.map .inl, some r.2)) <$> ask (.act (.prove i x a))
    | .inr (.inl (.act (.corrupt i))) => ask (.act (.corrupt i))
    | .inr (.inr e) => left (right (right (call (R := fun _ => Option Y) e))), fun a _ => pure a⟩
/-- A fork under a key of the first kind, or else c, and one under a key of the second kind. -/
def first (c : S.Claim × S.Proof) : (wide S Γ).Claim × (wide S Γ).Proof → S.Claim × S.Proof
  | ((.inl pk, x, .inl p), .inl p') => ((pk, x, p), p') | _ => c
def second : (wide S Γ).Claim × (wide S Γ).Proof → Option (Γ.VK × (S.Out × Γ.Sig) × S.Out × Γ.Sig)
  | ((.inr vk, _, .inr p), .inr p') => some (vk, p, p') | _ => none
/-- The first value of the list whose output lies in T, and else v₀. -/
def choose (T : Set Y) (k : (wide S Γ).PK × S.In) (v₀ : S.Out) : List S.Out → Prog _ (Hash R (Point (wide S Γ).toVerifier) Y) S.Out
  | [] => pure v₀
  | v :: l => do if (← right (call (R := fun _ => Y) (k, v))) ∈ T then pure v else choose T k v₀ l
/-- **The owner** announces the signer's key, waits for the input, tries values until it likes the output, and has that value signed. -/
def owner (T : Set Y) (v₀ : S.Out) (tries : List S.Out) :
    Code Unit Γ.Asks Γ.Sig Unit (((wide S Γ).hashed Y).Fixes 1 Unit) (Fin 1 → Option (wide S Γ).Proof) :=
  ⟨Option S.Out, fun _ => pure ((), none), fun
    | .inl x, s => (·, s) <$> left (left (call x))
    | .inr vk, s => s.elim (do
        let x ← right (call (R := fun _ => Fin 1 → S.In) (fun _ => .inr vk, ()))
        (fun v => (v, some v)) <$> left (choose S Γ Y T (.inr vk, x 0) v₀ tries)) fun v => pure (v, s),
    fun σ s => pure fun _ => s.map fun v => .inr (v, σ)⟩
/-- A claim on each scheme of values, signature scheme and outer hash. -/
def Each (P : ∀ {Q : Type} {R : Q → Type} (S : Scheme Q R) (_ : Signature Q R S.Out) (Y : Type) (_ : PMF Y) (_ : Env Q R), Prop) : Prop :=
  ∀ (Q Y : Type) (R : Q → Type) (S : Scheme Q R) Γ (μ : PMF Y) E, P S Γ Y μ E
/-- Honest keys are as pseudorandom as before, and the reduction adds no query. -/
def Honest : Prop := Each fun S Γ Y μ E => ∀ U, (∀ A, (((wide S Γ).hashed Y).system U).pseudorandom (world E _ μ) (fun _ => μ) A =
    ((S.hashed Y).system U).pseudorandom (world E _ μ) (fun _ => μ) ((narrow S Γ Y μ U).run A)) ∧
  Law.Pointwise Sum.isLeft (Sum.elim Sum.isLeft fun _ => true) 1 (narrow S Γ Y μ U).host
/-- A fork is one of the old scheme, or two signatures under one key. -/
def NoForks : Prop := Each fun S Γ Y μ E => ∀ A c, Tabled E all → ((wide S Γ).hashed Y).forks (world E _ μ) A ≤
  S.forks E ((holding μ (first S Γ c)).run A) + Γ.twice E ((holding μ (second S Γ)).run A)
/-- **Full bias.** For a set T of chance p, part (f) allows p, and the owner reaches 1 - η - (1 - p)^t with t hashes. -/
def Biased : Prop := Each fun S Γ Y μ E => ∀ (T : Set Y) v₀ (tries : List S.Out) (χ : PMF (Fin 1 → S.In)) (η : ℝ),
  let V := ((wide S Γ).hashed Y).toVerifier; let want : V.Fixed 1 Unit → (Fin 1 → Option Y) → Prop := fun _ y => ∃ u ∈ y 0, u ∈ T
  (∀ A, V.allowed (world E _ μ) χ want A μ ≤ Core.mass μ T) ∧
  (∀ A, tries.Nodup → (∀ pick, 1 - η ≤ Γ.signs E pick A) →
    1 - η - (1 - Core.mass μ T) ^ tries.length ≤ V.steers (world E _ μ) χ want ((owner S Γ Y T v₀ tries).run A)) ∧
  ∀ (A : Attacker Unit _ Γ.Asks Γ.Sig) q d h, A.Caps Sum.isLeft 1 q d h → let B := A.inside (owner S Γ Y T v₀ tries)
    B.Within Sum.isLeft (Law.Plain Sum.isLeft · 1) q d (tries.length + h) ∧ Same ((owner S Γ Y T v₀ tries).run A.shadow ()) (B.shadow ())
/-- So no function pins the value: by part (f), the owner's claims are wrong against each true output T, with the chance that it reaches
less p + √(W ε), where p is the chance of the set G. -/
def Unpinned : Prop := Each fun S Γ Y μ E => ∀ (G : Set Y) v₀ (tries : List S.Out) (χ : PMF (Fin 1 → S.In)) (η ε : ℝ) A
  (T : (wide S Γ).Truth) j q d h, let B := (owner S Γ Y G v₀ tries).run A
  Tabled E all → 0 ≤ ε → (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ ε) → Counted Sum.isLeft onHash j q d h (B ()) → tries.Nodup →
  (∀ pick, 1 - η ≤ Γ.signs E pick A) → 1 - η - (1 - Core.mass μ G) ^ tries.length - Core.mass μ G - √(work (j * q) d h * ε) ≤
    (wide S Γ).wrong E T ((toClaims (S := (wide S Γ).toVerifier) μ χ).run B)
end Vrf.Qrom.OneShot
