import Vrf.Transparency.Quantum.Statement.Links
import Vrf.Transparency.Witness.PrivacySpec
/-! # Pins, witnesses and controls for Theorem 2 against quantum queries -/
noncomputable section
namespace Vrf.Transparency.Post.Small
open Classical Common Vrf.Nizk Vrf.Core Toy

/-- On random oracles the world is that of the classical game, and with no test so is the game of one generation. -/
def SameGames : Prop := ∀ (G X U Y Key Pub Z : Type) (R : G → Type) (V : Z → Type) (L : Labelling R U Y Key Pub),
  (∀ (E : Env G R) (νX : X → PMF U) (ν : (z : Z) → PMF (V z)) (α : Type) (p : Prog _ _ α),
    (Post.world E νX (.random ν)).law p = (Transparency.world E νX ν).law p) ∧
  ∀ W j (D : Teller R X U Y Pub V Prop), fresh L W j (D.via fun c => call (Sum.inl c)) = L.fresh W j D
/-- What is stored, and what the real world answers. -/
def Stores : Prop := ∀ (G X U Y Key Pub Z S W P K α : Type) (R : G → Type) (V : Z → Type) (N : ℕ) (s s' : S) (j : Fin N) (rel : S → W → Prop)
    (Γ : System rel V P K) (wit : S → Option W), s' ≠ s →
  let ask (s : S) : Asker R V S Unit P _ := call (Ask.prove s ())
  let get (s : S) : Front R X U Y Key Pub V P S N _ := call (Back.prove s j j false)
  (∀ B : Asker R V S Unit P α, kept false B = B) ∧ (∀ F : Front R X U Y Key Pub V P S N α, stored false F = F) ∧
  kept true (do pure (← ask s, ← ask s, ← ask s')) = (do let π ← ask s; pure (π, π, ← ask s')) ∧
  stored true (do pure (← get s, ← get s, ← get s')) = (do let π ← get s; pure (π, π, ← get s')) ∧
  noting (do pure (← get s, ← get s')) = (do pure ((← get s, ← get s'), [s', s])) ∧
  (∀ w ∈ wit s, proving (RG := R) Γ wit (.prove s ()) = own (Γ.prove s w)) ∧ (wit s = none → proving (RG := R) Γ wit (.prove s ()) = pure none) ∧
  ∀ z, proving (RG := R) Γ wit (.hash z) = call (Sum.inr z)
/-- The only witness, and public keys with two keys. -/
def Singles : Prop := ∀ (S Key Pub Q : Type) (A : Q → Type) (rel : S → Key × Key → Prop) (opens : Pub → Key → Prop) (E : Env Q A),
  (∀ s w, only rel s = some w ↔ rel s w ∧ ∀ w', rel s w' → w' = w) ∧
  (∀ p, ¬ Double opens p ↔ ∀ k k', opens p k → opens p k' → k = k') ∧
  ∀ l, doubles opens E (pure l) = if ∃ p ∈ l, Double opens p then 1 else 0
/-- A simulator that reads a point as a guess, and answers whether it is right. -/
def echo (S W : Type) (s : S) : Tester S W Unit fun _ : W => Bool := ⟨Unit, (), fun _ u => pure (some (), u), fun _ z => some (s, z), fun _ b _ => some b⟩
/-- A guess is right only at the witness and after the request. The distinguisher tests it against the keys that it holds, passes
it to the generation under test, and rejects it for an ideal generation. -/
def Tests : Prop := (∀ before z : Bool,
    Prod.fst <$> ((if before then pure none else call (Ask.prove () ())) >>= fun _ => call (Ask.hash z) : Asker (fun _ : Empty => Unit) _ Unit Unit Unit Bool).serve
      ((echo Unit Bool ()).host fun _ => some true) ((), []) = pure (!before && z)) ∧
  ∀ (two : Bool) (k k' : Bool), let B s := (·.1) <$> back (X := Bool) (U := Bool) (N := 2) lab (echo Unit _ ()) two 1 (.pass (.inr (k, k'))) (s, (), [((), 0, 1)])
    B ⟨![some (true, true), some (false, true)], fun _ => none, fun _ => [], []⟩ = pure (k && !k') ∧
    B ⟨![some (true, true), none], fun _ => none, fun _ => [], []⟩ = (k && ·) <$> call (Sum.inr k') ∧
    B ⟨![some (true, true), none], fun _ => some true, fun _ => [], []⟩ = pure false
/-- The simulator that sends a fixed bit. -/
def fixed (S W : Type) {Z : Type} (V : Z → Type) : Tester S W Bool V := ⟨Unit, (), fun _ u => pure (some false, u), fun _ _ => none, fun _ _ _ => none⟩
/-- Fixed proofs hide, and no simulator hides proofs that send the witness. -/
def Gaps : Prop := (∀ (S W Z : Type) (V : Z → Type) (rel : S → W → Prop) E₀ keep, Hides (mute rel V) (fixed S W V) E₀ keep fun _ _ _ _ => 0) ∧
  ∀ T keep ε, Hides (Witness.sending (mute (fun (_ : Unit) (_ : Bool) => True) fun _ : Empty => Unit) id) T .closed keep ε → 1 / 2 ≤ ε 0 0 0 1
abbrev W := Post.world (X := Bool) (R := fun _ : Empty => Unit) (V := fun _ : Empty => Unit) .closed PMF.pure (.random fun _ => .pure ())
/-- A test of a key of one bit gains a half once the key is made, and nothing before. A single label gains nothing. -/
def Tested : Prop := fresh lab W 0 (do let _ ← call (Sum.inl Tell.pub); (· = true) <$> call (Sum.inr true)) = 1 / 2 ∧
  fresh lab W 0 ((· = true) <$> call (Sum.inr true)) = 0 ∧ fresh lab W 0 ((· = true) <$> call (Sum.inl (Tell.label true))) = 0
/-- **The term for second keys is needed.** Both keys open the public key of `lab`. Proofs that send the new key lose the game, while
all gaps and all advantages against a generation are zero. -/
def Doubled : Prop := let Γ : Sys := Witness.sending (mute _ _) (·.2); let T := fixed _ (Bool × Bool) fun _ : Empty => Unit
  let F b := run (fun l => [l]) b readProof
  W.Pr (lab.real Γ (Prod.fst <$> F true)) - W.Pr (lab.real Γ (Prod.fst <$> F false)) = 1 ∧ ∀ b,
  (∀ f, gap Γ T W (only lab.rel) (asker lab Says.pubs (f <$> F b)) = 0) ∧ doubles lab.opens W (namer lab Γ Says.pubs false (F b)) = 1 ∧
  ∀ two (t : Fin 2), fresh lab W t (teller lab T two t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> F b)) = 0
/-- A public key that is the key. -/
def shown : Labelling (G := Empty) (fun _ => Unit) Bool Bool Bool Bool :=
  { lab with keygen := fun _ => (fun k => (k, k)) <$> sample (unif Bool), opens := Eq, honest := fun _ _ => ⟨rfl, trivial⟩ }
def readKey : Att Prop := do
  let a : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [])
  let y : Option Bool ← call (Call.challenge false true)
  pure (y = a.map (!·.1))
/-- **The premises of the bound hold together, and the terms for generations are needed:** hiding is perfect and keys are single,
but the attacker wins. -/
def Shown : Prop := let Γ := mute shown.rel fun _ : Empty => Unit
  Math.Steady (Env.closed) ∧ Math.Steady W ∧ Queries Sum.isRight 0 0 0 readKey ∧ (∀ j, lonely shown W j = 0) ∧ ∀ keep b,
    Law.Calls onProve (run (fun l => [l]) b readKey) 1 ∧ ¬ Law.Calls onProve (run (fun l => [l]) b readKey) 0 ∧
    W.Pr (shown.real Γ (Prod.fst <$> stored keep (run (fun l => [l]) b readKey))) = if b then 1 else 0
/-- What each mark counts, and which calls may be made in superposition. -/
def Marks : Prop := ∀ (H X S Key : Type) (N : ℕ) (o : H → Bool) (r l : Bool) (c : H) (x : X) (s : S) (k : Key) (j : Fin N),
  let back (m : Back H X S N → Bool) := [m (.pass c), m (.pub j l), m (.label j l x), m (.key j), m (.prove s j j l)]
  let tell (m : Tell H X ⊕ Key → Bool) := [m (.inl (.pass c)), m (.inl .pub), m (.inl (.label x)), m (.inr k)]
  back onPass = [true, false, false, false, false] ∧ back (onMark o) = [o c, false, false, false, false] ∧
  back onPub = [false, true, false, false, false] ∧ back onLabel = [false, false, true, false, false] ∧
  back onProve = [false, false, false, false, true] ∧ tell (toMark o r) = [o c, false, r, false] ∧
  tell toPub = [false, true, false, false] ∧ tell Prober.oracle = [true, false, false, true]
end Vrf.Transparency.Post.Small
