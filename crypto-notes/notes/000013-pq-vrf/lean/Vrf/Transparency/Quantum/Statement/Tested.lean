import Vrf.Vole.Statement.QuantumCipher
/-! # Proof systems against quantum queries

Soundness is the game of `Vrf.Nizk`. For hiding, the simulator has no witness, and may test one guess at it for each query.
Oracles may be called in superposition, and requests for proofs are classical. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom
variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}

/-- `guess` reads a query as a guess at the witness of a statement, and `set` gives the programmed answer, which may depend on
whether the guess is right. -/
structure Tester (S W P : Type) (V : Z → Type) : Type 1 where
  (σ : Type) (start : σ)
  simulate : S → σ → Prog Z V (Option P × σ)
  guess : σ → Z → Option (S × W)
  set : σ → Bool → (z : Z) → Option (V z)
/-- The answer to a query, once the guess is tested. -/
def Tester.answer (T : Tester S W P V) (u : T.σ) (right : Bool) (z : Z) : Prog Z V (V z) := (T.set u right z).elim (call z) pure
/-- A request names a statement, and `wit` gives its witness. -/
def proving (Γ : System rel V P K) (wit : S → Option W) : (c : Ask G Z S Unit) → World RG V (c.Reply RG V P)
  | .other g => call (Sum.inl g)
  | .hash z => call (Sum.inr z)
  | .prove s _ => (wit s).elim (pure none) fun w => own (Γ.prove s w)
/-- The simulated world. Only guesses at statements that were simulated can be right. -/
def Tester.host (T : Tester S W P V) (wit : S → Option W) : (c : Ask G Z S Unit) → T.σ × List S →
    World RG V (c.Reply RG V P × T.σ × List S)
  | .other g, u => (·, u) <$> call (Sum.inl g)
  | .hash z, u => (·, u) <$> own (T.answer u.1 ((T.guess u.1 z).any fun x => x.1 ∈ u.2 ∧ wit x.1 = some x.2) z)
  | .prove s _, u => if (wit s).isSome then (fun r => (r.1, r.2, s :: u.2)) <$> own (T.simulate s u.1) else pure (none, u)
/-- With `keep`, a statement that comes again gets the same reply. -/
def kept (keep : Bool) (B : Asker RG V S Unit P α) : Asker RG V S Unit P α :=
  if keep then Prod.fst <$> B.serve Vole.remember [] else B
/-- The gap between real and simulated proofs. -/
def gap (Γ : System rel V P K) (T : Tester S W P V) (E : Env (G ⊕ Z) (Two RG V)) (wit : S → Option W)
    (B : Asker RG V S Unit P Prop) : ℝ :=
  |E.Pr (B.via (proving Γ wit)) - E.Pr (Prod.fst <$> B.serve (T.host wit) (T.start, []))|

/-- **Soundness** on the oracles `E₀`, beside any side world, for `q` quantum queries in `d` rounds and `h` classical ones. -/
def Sound (Γ : System rel V P K) (E₀ : Env Z V) (ε : (q d h : ℕ) → ℝ) : Prop :=
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) a B q d h, Quantum.Tabled E a →
    Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B → Γ.sound (beside E E₀) B ≤ ε q d h
/-- **Hiding,** for `n` requests and each assignment of witnesses. -/
def Hides (Γ : System rel V P K) (T : Tester S W P V) (E₀ : Env Z V) (keep : Bool) (ε : (q d h n : ℕ) → ℝ) : Prop :=
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) (wit : S → Option W) B q d h n, Math.Steady E → (∀ s, ∀ w ∈ wit s, rel s w) →
    Vole.Plays 1 q d h n B → gap Γ T (beside E E₀) wit (kept keep B) ≤ ε q d h n
/-- The verifier draws nothing, and the prover, the verifier and the simulator make at most `np`, `nv` and `ns` calls. -/
structure Lawful (Γ : System rel V P K) (T : Tester S W P V) (np nv ns : ℕ) : Prop where
  plain : ∀ s π, NoDraw (Γ.verify s π)
  prove : ∀ s w, Law.Calls Qrom.all (Γ.prove s w) np
  verify : ∀ s π, Law.Calls Qrom.all (Γ.verify s π) nv
  simulate : ∀ s u, Law.Calls Qrom.all (T.simulate s u) ns

/-- Two keys open `p`. -/
def Double {Pub Key : Type} (opens : Pub → Key → Prop) (p : Pub) : Prop := ∃ k k', k ≠ k' ∧ opens p k ∧ opens p k'
/-- **Binding without extraction:** the chance of naming a public key that two keys open. The keys need not be shown. -/
def doubles {Q Pub Key : Type} {A : Q → Type} (opens : Pub → Key → Prop) (E : Env Q A) (B : Prog Q A (List Pub)) : ℝ :=
  E.Pr ((fun l => ∃ p ∈ l, Double opens p) <$> B)
end Vrf.Transparency.Post
