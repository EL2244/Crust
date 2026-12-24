import Run.Domain
import Standards.Rfc7919

/-! A group is given by its codepoint, and a list by its length and its elements. -/
namespace Run.Rfc7919
open Standards Standards.Rfc7919 Run.Domain

instance {S : Type} (f : S → Bool) (x e) : Decidable (RecommendedSuites f x e) := by unfold RecommendedSuites; infer_instance
instance {S : Type} (f : S → Bool) (x s) : Decidable (RecommendedRetry f x s) := by unfold RecommendedRetry; infer_instance
instance (e a) (x : List Nat) (s) : Decidable (RecommendedSelection e a x s) := by
  unfold RecommendedSelection; infer_instance
instance (t x) : Decidable (RecommendedSupport t x) := by unfold RecommendedSupport; infer_instance
instance (p) : Decidable (PermittedModulus p) := by unfold PermittedModulus IsPrime; infer_instance
instance (G) : Decidable (PermittedCodepoint G) := by unfold PermittedCodepoint; infer_instance
instance (e w) : Decidable (PermittedOffer e w) := by unfold PermittedOffer; infer_instance
instance (G p g) : Decidable (PermittedParameters G p g) := by unfold PermittedParameters; infer_instance
instance (G) : Decidable (RecommendedFutureSize G) := by unfold RecommendedFutureSize; infer_instance
instance (e a f) : Decidable (PermittedSuite e a f) := by unfold PermittedSuite; infer_instance

def list : Reader (List Nat) := do (List.range (← nat)).mapM fun _ => nat

/-- The number of the alert, `fail` for an end without one, and 0 to continue. -/
def shown : Outcome → List Value
  | .terminate => [.fail]
  | o => [.int (o.alert.getD 0)]

def ops : List Op := [
  op "group" do
    let some G := named (← nat) | pure [.fail]
    pure [.int G.b, .int G.p.toNat, .int G.g, .int G.q.toNat],
  op "estimates" do let G ← named (← nat); pure [.int G.strength, .int G.least],
  op "codepoint" do let c ← nat; pure [truth (isFFDHE c), truth (isPrivateUse c)],
  op "size" do let p ← nat; pure [truth (allowedSize p), truth (advisedSize p)],
  op "validate" do pure [truth (validate (← nat) (← nat))],
  -- The policy accepts one generator and the moduli from a bound on.
  op "client" do
    let (offered, signature, g, least) := (← (← list).mapM fun c => named c, ← flag, ← nat, ← nat)
    pure (shown (client offered signature (fun p g' => g' = g ∧ least ≤ p) (← nat) (← nat) (← nat))),
  op "hello" do let (e, a) := (← list, ← list); pure (shown (onClientHello e (· ∈ a) (← flag))),
  op "exchange" do pure (shown (onClientKeyExchange (← nat) (← nat))),
  -- A cipher suite is a number, which is odd for FFDHE.
  op "preferred" do
    let (suites, e, a) := (← list, ← list, ← list)
    pure ((preferred (· % 2 = 1) suites e (· ∈ a)).elim [.fail] fun (s, c) => [.int s, .int c]),
  op "suites" do pure [truth (RecommendedSuites (· % 2 = 1) (← list) (← list))],
  op "retry" do pure [truth (RecommendedRetry (· % 2 = 1) (← list) (← flag))],
  op "selection" do
    let (e, a) := (← list, ← list)
    pure [truth (RecommendedSelection e (· ∈ a) (← list) (← list).head?)],
  op "support" do pure [truth (RecommendedSupport (← nat) (← list))],
  op "modulus" do pure [truth (PermittedModulus (← nat))],
  -- Here a cipher suite is 1 for FFDHE, 2 for ECDHE and 0 for neither.
  op "sendable" do pure [truth (sendable (· = 1) (· = 2) (← list))],
  op "allocated" do pure [truth (PermittedCodepoint { ffdhe2048 with value := ← nat })],
  op "offer" do let (e, a) := (← list, ← list); pure [truth (PermittedOffer e (· ∈ a))],
  -- A small group with the modulus and the generator given first.
  op "parameters" do
    pure [truth (PermittedParameters { ffdhe2048 with p := .ofNat _ (← nat), g := ← nat } (← nat) (← nat))],
  op "registry" (pure ((supported_groups :: dtlsOK).map fun n : Nat => .int n)),
  op "curve" do pure [truth (isEllipticCurve (← nat))],
  op "future" do let b ← nat; pure [truth (RecommendedFutureSize ⟨0, b, 0, 0, 0, 0, 0⟩)],
  op "suite" do let (e, a) := (← list, ← list); pure [truth (PermittedSuite e (· ∈ a) (← flag))],
  op "selectable" do pure [truth (selectable (← list) (← flag) (named (← nat)))],
  op "traditional" do pure [truth (traditional (← nat) (← nat))],
  op "short" do
    let (G, m, x) := (← named (← nat), ← nat, ← nat)
    pure [if h : _ then truth (short G m x h) else .fail]]

end Run.Rfc7919
