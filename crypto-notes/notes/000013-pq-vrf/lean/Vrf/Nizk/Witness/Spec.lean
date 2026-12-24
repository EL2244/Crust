import Vrf.Nizk.Statement.Reductions
/-! # Small systems that meet the bounds, and broken ones that lose -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common
variable {F S W Z P K Y : Type} {V : Z → Type} {rel : S → W → Prop}

/-- A witness, found by search. For a linear map this is the solution of a linear system. -/
def solve (rel : S → W → Prop) (s : S) : Option W := if h : ∃ w, rel s w then some h.choose else none

section
variable (Γ : System rel V P K)
def apart : System rel V P K := { Γ with same := Eq }
def unguessed : System rel V P K := { Γ with guess := fun _ _ => [] }
def often : System rel V P K := { Γ with once := False }
def accepting : System rel V P K := { Γ with verify := fun _ _ => pure true }
def refusing : System rel V P K := { Γ with verify := fun _ _ => pure false }
def quitting : System rel V P K := { Γ with prove := fun _ _ => pure none }
def deciding (o : Option W) : System rel V P K := { Γ with verify := fun s _ => pure (∃ w, rel s w), extract := fun _ _ _ => o }
def sending (code : W → P) : System rel V P K := { Γ with prove := fun _ w => pure (some (code w)), guess := fun _ _ => [] }
end

/-! ## A three-move proof for a linear map, made non-interactive by a hash that reads the label `κ s` -/
section Linear
variable [Field F] [Fintype F] [AddCommGroup S] [Module F S] [AddCommGroup W] [Module F W] [Fintype W]
def linear (φ : W →ₗ[F] S) (κ : S → S) : System (fun s w => φ w = s) (fun _ : S × S => F) (S × W) Unit where
  prove s w := do
    let r ← sample (unif W)
    let c ← call (κ s, φ r)
    pure (some (φ r, r + c • w))
  verify s π := (fun c => φ π.2 = π.1 + c • s) <$> call (κ s, π.1)
  once := False
  same s s' := κ s = κ s'
  σ := S × S → Option F
  start _ := none
  set u := u
  simulate s u := do
    let z ← sample (unif W)
    let c ← sample (unif F)
    pure (some (φ z - c • s, z), fun y => if y = (κ s, φ z - c • s) then some c else u y)
  secret _ := ()
  guess _ _ := []
  extract _ s _ := solve (fun s w => φ w = s) s
end Linear
def Linear : Prop := ∀ (F S W : Type) [Field F] [Fintype F] [AddCommGroup S] [Module F S] [AddCommGroup W] [Module F W] [Fintype W]
  (φ : W →ₗ[F] S) (κ : S → S) (γ : ℝ), (∀ a, ((unif W).map φ a).toReal ≤ γ) → (∀ s s', κ s = κ s' → ∃ d, φ d = s - s') →
  let Γ := linear φ κ; let ν := fun _ : S × S => unif F
  Γ.Lawful 0 1 1 0 ∧ Γ.Complete ν (fun _ => 0) ∧ Γ.Hides ν (fun q n => n * ((q + n) * γ)) ∧
    Γ.Extracts ν fun q _ m => (q + m) / Fintype.card F
abbrev Big := GaloisField 2 128
instance : Fintype Big := Fintype.ofFinite _
/-- Statements `(x, 0)` are true, each with the witnesses `(x, y)`. -/
def flat : Big × Big →ₗ[Big] Big × Big := (LinearMap.inl ..).comp (LinearMap.fst ..)
/-- Bounds below `2⁻²⁰` for `2⁶⁰` queries, `2⁴⁰` proofs and `2⁴⁰` checks, for a relation with false statements and many witnesses. -/
def Figures : Prop := let Γ := linear flat id; let ν := fun _ : (Big × Big) × Big × Big => unif Big
  (∃ s, ¬ ∃ w, flat w = s) ∧ (∃ w w', w ≠ w' ∧ flat w = flat w') ∧ Γ.same = Eq ∧ Γ.Lawful 0 1 1 0 ∧ Γ.Complete ν (fun _ => 0) ∧
  Γ.Hides ν (fun q n => n * (q + n) / 2 ^ 128) ∧ Γ.Sound ν (fun q => (q + 1) / 2 ^ 128) ∧
  Γ.SimSound ν (fun q _ m => (q + m) / 2 ^ 128) ∧ Γ.Extracts ν (fun q _ m => (q + m) / 2 ^ 128) ∧
  (2 ^ 40 * (2 ^ 60 + 2 ^ 40) / 2 ^ 128 : ℝ) < 1 / 2 ^ 20
/-- Malleable proofs. The hash reads only the second half of the statement. The system is sound, and it keeps the bound if
statements with one label count as the same. If they count as different, one simulated proof gives a false one. -/
def Malleable : Prop := let Γ := linear flat fun s => (0, s.2); let ν := fun _ : (Big × Big) × Big × Big => unif Big
  let Γ' := apart Γ
  Γ.Extracts ν (fun q _ m => (q + m) / 2 ^ 128) ∧ Γ'.Lawful 0 1 1 0 ∧ Γ'.Sound ν (fun q => (q + 1) / 2 ^ 128) ∧
  ∀ ε, ε 1 1 1 < 1 → ¬ Γ'.SimSound ν ε ∧ ¬ Γ'.Extracts ν ε

/-! ## Proofs that are a hash of the witness -/
def tag (rel : S → W → Prop) (Y : Type) [Fintype Y] [Nonempty Y] : System rel (fun _ : S × W => Y) Y W where
  prove s w := some <$> call (s, w)
  verify s _ := pure (∃ w, rel s w)
  once := True
  σ := S → Option Y
  start _ := none
  set _ _ := none
  simulate s u := match u s with
    | some y => pure (some y, u)
    | none => (fun y => (some y, Function.update u s (some y))) <$> sample (unif Y)
  secret := id
  guess _ x := [x.1]
  extract _ s _ := solve rel s
/-- The system hides up to a right guess and is not zero knowledge outright. With two witnesses for a statement it needs `once`. -/
def Tag : Prop := ∀ (S W Y : Type) [Fintype Y] [Nonempty Y] (rel : S → W → Prop), let Γ := tag rel Y; let ν := fun _ : S × W => unif Y
  Γ.Lawful 1 1 0 0 ∧ Γ.Complete ν (fun _ => 0) ∧ Γ.Hides ν (fun _ _ => 0) ∧ Γ.Extracts ν (fun _ _ _ => 0) ∧
  (∀ s w, rel s w → ∀ ε, ε 1 1 < 1 - 1 / (Fintype.card Y : ℝ) → ¬ (unguessed Γ).Hides ν ε) ∧
  ∀ s w w', rel s w → rel s w' → w ≠ w' → ∀ ε, ε 0 2 < 1 - 1 / (Fintype.card Y : ℝ) → ¬ (often Γ).Hides ν ε

/-! ## Broken systems, from any system `Γ` -/
def Broken : Prop := ∀ (S W Z P K : Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K) (ν : (z : Z) → PMF (V z)),
  -- A verifier that accepts all.
  (∀ s (_ : P), (¬ ∃ w, rel s w) → let Γ' := accepting Γ
    (∀ ε, ε 0 < 1 → ¬ Γ'.Sound ν ε) ∧ ∀ ε, ε 0 0 1 < 1 → ¬ Γ'.SimSound ν ε ∧ ¬ Γ'.Extracts ν ε) ∧
  -- A verifier that refuses all, and a prover that gives up.
  (∀ s w, rel s w → ∀ ε, ε 0 < 1 → ¬ (refusing Γ).Complete ν ε ∧ ¬ (quitting Γ).Complete ν ε) ∧
  -- An extractor that gives up or returns no witness, beside a sound verifier.
  (∀ s w w' (_ : P), rel s w → ¬ rel s w' → ∀ o ∈ [none, some w'], let Γ' := deciding Γ o
    Γ'.SimSound ν (fun _ _ _ => 0) ∧ ∀ ε, ε 0 0 1 < 1 → ¬ Γ'.Extracts ν ε) ∧
  -- A prover that sends the witness, whatever the simulator does.
  ∀ (code : W → P) s w w', rel s w → rel s w' → code w ≠ code w' → ∀ ε, ε 0 1 < 1 / 2 → ¬ (sending Γ code).Hides ν ε
end Vrf.Nizk.Witness
