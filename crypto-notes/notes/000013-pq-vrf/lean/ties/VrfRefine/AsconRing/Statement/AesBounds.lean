import VrfRefine.AsconRing.Statement.Aes
import Vrf.Ring.Cipher.Statement.Headline
/-! # Bounds for the crate against quantum queries, in both suites

An attacker makes q queries in d layers and h classical calls to the hashes and ciphers together (Vrf.Qrom.Counted). Classical
attackers have q = 0. What is left are ε_twin and ε_tell for Ascon's mode, at named programs with their budgets. -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Function Vrf.Ring Vrf.Ring.Code Vrf.Ring.Scheme Vrf.Core Vrf.Qrom Common MeasureTheory

section
variable {Z Ω : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {ρ : (z : design.Z) → Prog Z R (design.RZ z)}
/-- An owner shows keys, gets coins and hands in claims. The goal judges the outputs that the code c accepts. -/
def steered {N B : Type} (c : (spelt ρ).Code) (t : (y : _) → Reach ρ y) (β : PMF B) (Φ : QGoal In Block Out N B)
    (A : Talks (Reach ρ) Block N B (List (spelt ρ).Claim)) : ℝ := (Env.fixed t).Pr <|
  (fun r => Φ r.2 (r.1.filterMap fun d => (c.verify d.1 d.2.1 d.2.2.1 d.2.2.2).map (⟨d.1.map strings.pk, input d.2.1, ·⟩))) <$> A.run β
variable [MeasurableSpace Ω] (μ : Measure Ω) (t : Ω → (y : _) → Reach ρ y) (E₀ : Env Z R) (c : Ω → (spelt ρ).Code)
/-- **Uniqueness under any key,** against the true output and by count. -/
def Unique (A : Unit → Prog _ (Reach ρ) (List (spelt ρ).Claim)) (ε : ℝ) : Prop :=
  let C o := (c o).ring (Reach ρ); let e := ε + twin design.F (side E₀) ((ringsOn ρ).keysOf ((spelt ρ).claims A ()))
  (∀ plain, Capped μ (fun o => (C o).wrong (.fixed (t o)) ((spelt ρ).truth ((routed ρ).truth Out plain)) A) e) ∧
  Capped μ (fun o => (C o).exceeds (.fixed (t o)) A) e
/-- **Parts 1 and 2,** with n claims, as `Scheme.Listed.Owned`. -/
def Owned (ε : (q d h n : ℕ) → ℝ) : Prop := ∀ q d h n : ℕ, let w := spelt ρ; let L := ringsOn ρ
  (∀ A, Short n A → Counted all all 1 q d h (A ()) →
    Lists (L.keysOf (w.claims A ())) all 1 q d h (n * 1024) ∧ Unique μ t E₀ c A (ε q d h n)) ∧
  (∀ (D : Slice U8 → Set Out) (p : ℝ) (A : Unit → Prog _ _ w.Claim), (∀ x, mass (unif Out) (D x) ≤ p) → Counted all second 1 q d h (A ()) →
    Capped μ (fun o => ((c o).ring (Reach ρ)).hits (.fixed (t o)) D A) (work q d (h + 1) * p)) ∧
  ∀ (N B : Type) (β : PMF B) (A : Talks (Reach ρ) Block N B (List w.Claim)) (p : ℝ), Leaves (·.length ≤ n) A → Counted first first 1 q d h A →
    let B' := L.pairsOf (Prod.fst <$> Talks.run β (List.map w.claim <$> A)); let e := ε q d h n + twin design.F (side E₀) B'
    Lists B' all 1 q d h (n * 1025) ∧
    (∀ (j : ℕ) (x : Fin j → In) (D : Fin j → Finset Out), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * 2 ^ 256) →
      Capped μ (fun o => steered (c o) (t o) β (qhitsAll x D) A) (work q d (h + n + 1) * p ^ j + e)) ∧
    ∀ (m k : ℕ) (f : B → In) (D : Said Block N B → Finset Out) (η : ℝ), (∀ s, ((D s).card : ℝ) ≤ p * 2 ^ 256) → Spread (β.map f) η →
      Capped μ (fun o => steered (c o) (t o) β (qsteers m k f D) A) (k * p + √(work q d (h + n) * η) + e)
/-- The budget of an attacker beside honest members, with n requests. -/
def Meets {I C α : Type} {RC : C → Type} (A : I → Prog _ (Two (Reach ρ) RC) α) (q d h n : ℕ) : Prop :=
  Played Sum.isLeft Sum.isLeft 1 q d h A ∧ Sends Sum.isLeft A n
/-- **Parts 3 and 4,** as `Scheme.Listed.Kept`: secrecy with anonymity, left-or-right anonymity, pseudorandomness, forgery and framing.
The simulator answers oracle calls as the model's does. The ideal game and the named players read the types of c₀ alone. -/
def Kept (T : (routed ρ).Told) (z s : (q d h n : ℕ) → ℝ) (v : ℕ) : Prop := ∀ (U q d h n : ℕ) (c₀ : (spelt ρ).Code),
  let w := spelt ρ; let L := ringsOn ρ; let C o := (c o).ring (Reach ρ); let C₀ := c₀.ring (Reach ρ); let S o := (C o).system U false
  let told (A : L.Player Out U Prop) := tell design.F (side E₀) (L.teller T A); let sim := w.blind (L.told T Out U) c₀
  let hid (A : w.Player (Reach ρ) U Prop) := z q d h n + told ((w.relay U false id).run A)
    + √(work q d h * (U / 2 ^ 320)) + n * U / 2 ^ 320 + n * U / 2 ^ 256
  let Lands (A : w.Player (Reach ρ) U Prop) := L.Lands T ((w.relay U false id).run A) q d h n
  (L.told T Out U).Still (unif Out) 1 ∧
  (∀ A : w.Player (Reach ρ) U Prop, Meets A q d h n → Lands A ∧ ∃ p, Averages μ (fun o => (S o).real (.fixed (t o)) A) p ∧
    |p - ((routed ρ).upon E₀ Out).Pr ((sim.game (unif Out)).run A ())| ≤ hid A) ∧
  (∀ A : _ → Prog _ (C₀.Sides U) Prop, Meets A q d h n → let side b := (C₀.side U b).run A
    (∀ b, Lands (side b)) ∧ ∃ p, Averages μ (fun o => (C o).anonymous U (.fixed (t o)) A) p ∧ |p| ≤ hid (side true) + hid (side false)) ∧
  (∀ A : (C₀.system U false).Tester, Meets A q d h n → let world b := ((C₀.system U false).answers (fun _ => unif Out) b).run A
    (∀ b, Lands (world b)) ∧ ∃ p, Averages μ (fun o => (S o).pseudorandom (.fixed (t o)) (fun _ => unif Out) A) p ∧
      |p| ≤ hid (world true) + hid (world false)) ∧
  (∀ A : w.Player (Reach ρ) U w.Claim, Meets A q d h n → let B := L.forging ((w.relay U false w.claim).run A)
    L.Lands T B q d (h + (2 + v)) n ∧ Capped μ (fun o => (S o).chance (.fixed (t o)) (C o).forges A)
      (z q d (h + v) n + told B + s q d h n + U / 2 ^ 160)) ∧
  ∀ A : w.Player (Reach ρ) U (Fin U × Slice U8 × w.Claim), Meets A q d h n → let B := L.framing ((w.relay U false w.frame).run A)
    L.Lands T B q d (h + (2 + v)) (n + 1) ∧ Capped μ (fun o => (S o).chance (.fixed (t o)) (C o).frames A)
      (z q d (h + v) n + told B + s q d h n + work q d (h + n + 1) ^ 2 / 2 ^ 256 + (n + 1) * (2 ^ 160 + U) / 2 ^ 320)
/-- **Correctness,** for any number of queries, if the last list has 1,024 keys. -/
def Correct (η : ℝ) : Prop := ∀ (U : ℕ) (A : (spelt ρ).Player (Reach ρ) U ((spelt ρ).Request U)), (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) →
  let C o := (c o).ring (Reach ρ); Capped μ (fun o => ((C o).system U false).chance (.fixed (t o)) (C o).gaps A) η
end
/-- **The model's bounds pass to the crate** with the same counts, on any calls whose oracles are a mean over tables. -/
def Transfers : Prop := ∀ (Z Ω : Type) (R : Z → Type) [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] [MeasurableSpace Ω]
    (ρ : (z : design.Z) → Prog Z R (design.RZ z)) (μ : Measure Ω) t (E₀ : Env Z R) u F, (∀ z, NoDraw (ρ z)) → Quantum.Tabled E₀ all →
  Mixes μ t ((routed ρ).upon E₀ Out) → Drawn ρ u t F → let c o := crateCode ρ (F o) u; let L := ringsOn ρ
  (∀ ε, L.Owned E₀ 1024 ε → Owned μ t E₀ c ε) ∧ (∀ T z s v, L.Kept T E₀ z s v → Kept μ t E₀ c T z s v) ∧
  ∀ η, L.Correct E₀ 1024 η → Correct μ t c η

/-! ## The suite Aes -/
/-- A claim on the crate in the suite Aes, over random oracles and ideal ciphers. -/
def InAes (P : ∀ ω, (Draw ω → (spelt (aesRun ω)).Code) → Prop) : Prop :=
  ∀ ω F, Drawn (aesRun ω) .Aes withPerms F → P ω fun o => crateCode _ (F o) .Aes
/-- **Any key.** The verifier makes fewer than 2^22 calls. The second bound is for h classical calls of the proof system's oracles. -/
def AesAnyKey : Prop := InAes fun ω c =>
  Owned (draws ω) withPerms (Setup.Aes.ideal ω) c (fun q d h n => aesErr (work q d (h + (n + 1) * 2 ^ 22))) ∧
  ∀ A (h n : ℕ), Short n A → Law.Calls onProof (A ()) h → let N : ℝ := h + (n + 1) * 2 ^ 22
    Unique (draws ω) withPerms (Setup.Aes.ideal ω) c A (6 * N / 2 ^ 128 + 3 * N ^ 2 / 2 ^ 256)
def AesCorrect : Prop := InAes fun ω c => Correct (draws ω) withPerms c (1 / 2 ^ 744)
/-- **Honest members,** for each bound m on the proofs that share 108 bits of salt. -/
def AesHonest : Prop := InAes fun ω c => ∀ m, Kept (draws ω) withPerms (Setup.Aes.ideal ω) c (suite.told ω .none)
  (fun q d h n => suite.hideErr (2 ^ 108) m (work q d h) n)
  (fun q d h n => let W := work q d (h + (n + 3) * suite.calls); aesErr W + W ^ 2 / 2 ^ 256) (2 * suite.calls)

/-! ## The suite Shake -/
def InShake (P : ∀ ω, (((y : _) → Calls ω y) → (spelt (shakeRun ω)).Code) → Prop) : Prop :=
  ∀ ω u F, Family ω u F → P ω fun t => crateCode _ (F t) u
def ShakeAnyKey : Prop := InShake fun ω c =>
  Owned (uniform ω) id (.random fun _ => unif _) c fun q d h n => soundErr 13 (work q d (h + (n + 1) * 2 ^ 18))
def ShakeHonest : Prop := InShake fun ω c => let k := nv + 32
  Kept (uniform ω) id (.random fun _ => unif _) c (Setup.told ω .none)
    (fun q d h n => let W := work q d h; √(W / 2 ^ 128) + n / 2 ^ 1000 + 2 * prefixes (2 ^ 128) W n + 8 * prefixes (2 ^ 256) W n)
    (fun q d h n => let W := work q d (h + (n + 3) * k); soundErr 13 W + W ^ 2 / 2 ^ 256) (2 * k) ∧
  Correct (uniform ω) id c (1 / 2 ^ 744)
end VrfRefine.AsconRing
