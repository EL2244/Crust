import VrfRefine.AsconRing.Statement.Games
import VrfRefine.AsconRingHash.Statement
import Vrf.Ring.Cipher.Statement.Suite
import Vrf.Ring.Quantum.Statement.Games
/-! # The crate against the model on its own calls, and the suite Aes

Here the model makes the calls of the crate: hashes, and in the suite Aes two ciphers. The attacker calls the same oracles, in
both directions, and no reduction stands between them. A game with ideal oracles is the mean of the games at fixed tables. -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core Common MeasureTheory
open Vrf.Vole (val)

/-! ## Means -/
section
variable {Ω Q : Type} {R : Q → Type} [MeasurableSpace Ω] (μ : Measure Ω)
def Averages (f : Ω → ℝ) (b : ℝ) : Prop := Integrable f μ ∧ ∫ o, f o ∂μ = b
/-- A function above f has a mean of at most b. -/
def Capped (f : Ω → ℝ) (b : ℝ) : Prop := ∃ h c, f ≤ h ∧ Averages μ h c ∧ c ≤ b
variable (t : Ω → (z : Q) → R z) (E : Env Q R)
/-- The oracles E are the tables t o, for o drawn from μ. -/
def Mixes : Prop := ∀ p : Prog Q R Prop, Averages μ (fun o => (Env.fixed (t o)).Pr p) (E.Pr p)
/-- `Wire.Carries` in the mean, where the code c o runs at the tables t o. -/
def Wire.Means {M : Ring Q R} (w : Wire M) (c : Ω → w.Code) : Prop := let C o := (c o).ring R; let at' o := Env.fixed (t o)
  (∀ T A, Capped μ (fun o => (C o).wrong (at' o) (w.truth T) A) (M.wrong E T (w.claims A))) ∧
  (∀ A, Capped μ (fun o => (C o).exceeds (at' o) A) (M.exceeds E (w.claims A))) ∧
  (∀ T (A : Unit → Prog Q R w.Claim), Capped μ (fun o => (C o).hits (at' o) (T ∘ w.inp) A) (M.hits E T fun _ => w.claim <$> A ())) ∧
  ∀ n b, let S o := (C o).system n b; let S' := M.system n b
    (∀ A : w.Player R n _, Capped μ (fun o => (S o).chance (at' o) (C o).gaps A) (S'.chance E M.gaps ((w.relay n b w.request).run A))) ∧
    (∀ A : w.Player R n _, Capped μ (fun o => (S o).chance (at' o) (C o).forges A) (S'.chance E M.forges ((w.relay n b w.claim).run A))) ∧
    (∀ A : w.Player R n _, Capped μ (fun o => (S o).chance (at' o) (C o).frames A) (S'.chance E M.frames ((w.relay n b w.frame).run A))) ∧
    ∀ A : w.Player R n _, Averages μ (fun o => (S o).real (at' o) A) (S'.real E ((w.relay n b id).run A))
end

/-! ## The model on calls Z, from which ρ computes its hashes -/
section
variable {Z : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] (ρ : (z : design.Z) → Prog Z R (design.RZ z))
abbrev routed := design.routed ρ (setup.tag lanes In Bytes .none)
def ringsOn : (routed ρ).Listed := { rings with }
abbrev Reach := (routed ρ).Hashes Out
/-- As `strings`, but a proof of this model holds the spare bits, so that writing it takes no call. -/
def spelt : Wire ((ringsOn ρ).vrf Out) := { strings with
  read b := (decode (bytes b.val)).map fun d => (d.1, d.2.1, d.2.2.toNat)
  write _ _ _ π := pure (π.elim empty fun π => encode (π.1, π.2.1, .ofNat 7 π.2.2)) }
def crateCode (X : Ext) (u : params.Suite) : (spelt ρ).Code := { code X u with }
/-- The tables that the calls give. -/
def tablesOf (t : (y : _) → Reach ρ y) : Tables := tables fun
  | .inl (.inl z) => t (.inl (.inl z)) | .inl (.inr z) => val (fun y => t (.inl (.inr y))) (ρ z) | .inr a => t (.inr a)
/-- Outside calls for each draw. -/
def Drawn {Ω : Type} (u : params.Suite) (t : Ω → (y : _) → Reach ρ y) (F : Ω → Ext) : Prop := ∀ o, Computes (F o) u (tablesOf ρ (t o))
end
/-- **At all tables of the calls** an attacker on the crate is one on the model. The relay adds no call. -/
def Routes : Prop := ∀ (Z : Type) (R : Z → Type) [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] (ρ : (z : design.Z) → Prog Z R (design.RZ z)),
  (∀ z, NoDraw (ρ z)) → (spelt ρ).Lifts 0 ∧ ∀ t X u, Computes X u (tablesOf ρ t) → (spelt ρ).Carries (crateCode ρ X u) (.fixed t)

/-! ## The two suites -/
variable (ω : setup.Outputs lanes In Bytes)
def suite : setup.Aes In Bytes := aes 128 In Bytes
instance (z) : Fintype (Setup.Aes.Ans ω z) :=
  (inferInstance : ∀ S ℓ X M (u : Setup.Outputs S ℓ X M) z, Fintype (Setup.Aes.Ans u z)) _ _ _ _ ω z
instance (z) : Nonempty (Setup.Aes.Ans ω z) :=
  (inferInstance : ∀ S ℓ X M (u : Setup.Outputs S ℓ X M) z, Nonempty (Setup.Aes.Ans u z)) _ _ _ _ ω z
abbrev aesRun := suite.run ω
abbrev shakeRun := (blocks ω).run
/-- A permutation for each key of 128 bits, and one for each key of 256 bits. -/
abbrev Perms := (BitVec 128 → Equiv.Perm (BitVec 128)) × (BitVec 256 → Equiv.Perm (BitVec 128))
instance : MeasurableSpace Perms := ⊤
abbrev Draw := ((y : _) → Calls ω y) × Perms
/-- Uniform answers of the hashes, and uniform permutations. -/
def draws : Measure (Draw ω) := (uniform ω).prod (unif Perms).toMeasure
variable {ω} in
def withPerms (o : Draw ω) : (y : _) → Reach (aesRun ω) y
  | .inl (.inl z) => o.1 (.inl (.inl z)) | .inl (.inr (.inl c)) => o.1 (.inl (.inr c)) | .inr a => o.1 (.inr a)
  | .inl (.inr (.inr (.inl c))) => both (o.2.1 c.1) c.2 | .inl (.inr (.inr (.inr c))) => both (o.2.2 c.1) c.2
/-- The oracles of the model's theorems. -/
abbrev aesOracles := (suite.scheme ω .none).upon (Setup.Aes.ideal ω) Out
abbrev shakeOracles := (routed (shakeRun ω)).upon (.random fun _ => unif _) Out
/-- **The suite Aes, with random oracles and ideal ciphers.** No attacker does better on the crate than on the model. -/
def AesCarries : Prop := ∀ ω, Mixes (draws ω) withPerms (aesOracles ω) ∧ ∀ F, Drawn (aesRun ω) .Aes withPerms F →
  (spelt (aesRun ω)).Means (draws ω) withPerms (aesOracles ω) fun o => crateCode _ (F o) .Aes
/-- **The suite Shake, with random oracles.** The families are those of Statement/Games.lean. -/
def ShakeCarries : Prop := ∀ ω, Mixes (uniform ω) id (shakeOracles ω) ∧ ∀ u F, Family ω u F →
  (spelt (shakeRun ω)).Means (uniform ω) id (shakeOracles ω) fun t => crateCode _ (F t) u

/-! ## The crate's own hashes and ciphers -/
open VrfRefine.AsconRingHash (crate Use use lead Stream Hash)
/-- The use of SHAKE128 in the suite Aes that stands for a use in the suite Shake. Seeds and challenges go to AES. -/
def inAes : Use → Option Use
  | .statement _ d x m v r => some (.statement .Aes d x m v r) | .seed .. | .challenge .. => none | x => some x
/-- AES-128 and AES-256 are permutations π. One rule cuts the answers of the hash calls from the bits of any function G, on strings
that differ from call to call. With π they give the tables of the module oracle at G, and at SHAKE128 the crate is the member
of a family. -/
def AesOwn : Prop := ∃ π : Perms, (∀ k x, π.1 k x = Faest.aes 128 k x) ∧ (∀ k x, π.2 k x = Faest.aes 256 k x) ∧
  (∀ (c c' : Σ b : Hash, Fin b.calls) y, (use c.1 c.2).bind inAes = some y → (use c'.1 c'.2).bind inAes = some y → c = c') ∧
  ∃ (ω : _) (e : ∀ b j x, use b j = some x → (Fin 76992 → Bool) ≃ ω.U b) (cut : (Bytes → Stream) → (y : _) → Calls ω y),
    (∀ G, (∀ a, cut G (.inl (.inl (.inl a))) = block (lead (G (Use.point a).string) 40) 0) ∧
      (∀ b j x h, ∀ y ∈ inAes x, cut G (.inl (.inr ⟨b, j⟩)) = e b j x h fun i => (G y.string (i / 8)).val.testBit (i % 8)) ∧
      (∀ x v, cut G (.inr (x, v)) = fun i : Fin 32 => G (Use.output x v).string i) ∧
      ∃ fill, AsconRingHash.tables G .Aes fill = tablesOf (aesRun ω) (withPerms (cut G, π))) ∧
    ∃ F, Drawn (aesRun ω) .Aes withPerms F ∧ F (cut Fips204.Keccak.shake128, π) = crate
end VrfRefine.AsconRing
