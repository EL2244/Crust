import Vrf.Symmetric.Statement.AsconIdeal
/-! # Prediction with tests and checks, for a keyed ideal permutation

The owner of Ideal/Statement.lean also holds a further secret, such as pads. Tests may read both secrets, and a check says
whether a value is right. All of them may be made in superposition. -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Classical Common Vrf.Core Qrom Fintype Function
variable {Z G K A Pk Q : Type} {V : Z → Type} {RG : G → Type} {R : Q → Type} [Fintype A] [Nonempty A] {Seen : Pk → Type}
@[reducible] def probedBy (C : Keyed Q R K) (see : Option (C.Key × A) → (p : Pk) → Seen p) : System Q R :=
  { C.values with
    σ := C.Key × A
    start := do let y ← C.keygen; let a ← sample (unif A); pure (y.1, y.2, a)
    output := fun pk x k => some <$> C.value pk k.1 x, act := fun _ a => a.elim
    Peek := Pk ⊕ C.In × C.Val, Seen := Two Seen fun _ => Bool
    peek := fun pk => fun | .inl p, k => pure (see (some k) p) | .inr g, k => (decide <| · = g.2) <$> C.value pk k.1 g.1 }
variable (M : Mode V RG K) (see : Option (M.Key × A) → (p : Pk) → Seen p)
namespace Mode
abbrev probed := probedBy M.keyed see
/-- Counted hashes, requests for values and checks of values. -/
def onChecks : M.Call ⊕ (M.probed see).Ask → Bool
  | .inl (.inl (.inl z)) => M.counts z | .inr (.output _) | .inr (.peek (.inr _)) => true | _ => false
/-- More than m keys put one input and one output on the permutation, or more than j of n values meet those of one input. -/
def thick (m j n : ℕ) : ℝ := 2 * card M.X ^ 2 * card M.Key ^ (m + 1) / (card M.X).descFactorial (m + 1) +
  card M.X * n.choose (j + 1) * (card M.Key / card M.X) ^ (j + 1)
end Mode
/-- **Prediction,** with g guesses, where a slot makes r calls of the permutation, tests or checks.
The last term is the chance that some input has the point of the seed. -/
def Predicting : Prop := Each fun M ν E μ m ε _ => ∀ (A Pk : Type) [Fintype A] [Nonempty A] (Seen : Pk → Type) [Fintype M.In]
  (see : Option (M.Key × A) → (p : Pk) → Seen p) (B : (M.probed see).Player (List _)) (r q d h q' d' u n g m' j : ℕ) (η : ℝ),
  (∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ η) → ((j + 2) * m' : ℝ) / card M.Key ≤ η → m' < card M.X →
  (∀ pk, Counted (M.probed see).mark Mode.onP r q d h (B pk)) → (∀ pk, Counted (M.probed see).mark (M.onChecks see) 1 q' d' u (B pk)) →
  (∀ pk, Law.Calls Mode.requests (B pk) n) → let μ' := max (2 * ε) η + M.thick m' j (n + 1)
  (M.probed see).chance (M.world ν E) ((M.probed see).predicts g) B ≤
    (√(M.rare μ (n + 1) (work q' d' (2 * u + g + 3 : ℕ)) + M.fat ν E m + μ' * (h + g) + 2 * (n + 2) * ε) + 2 * √(μ' * (r * q) * d) +
      √(8 * ε * (r * q) * (n + 2))) ^ 2 + card M.In / card M.X
end Vrf.Symmetric.Ideal

namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vrf.Ascon Qrom Fintype Symmetric.Ideal
open Keys (Key)
/-- Hashes to points, requests for values and checks of values. -/
def onChecks {Z In A Pk : Type} : Calls In Z ⊕ Asks In A (Pk ⊕ In × Block) → Bool
  | .inl (.inl (.inl (.inl (.point _)))) | .inl (.inl (.inl (.inr _))) | .inr (.output _) | .inr (.peek (.inr _)) => true | _ => false
/-- **The figure for the Ascon mode.** Each test passes for a share 2^-128 at most. W bounds the work on P, tests and checks,
with requests as rounds and guesses as calls, and the work on hashes. -/
def Predicting128 : Prop := EachWorld fun X In e E => ∀ (A Pk : Type) [Fintype A] [Nonempty A] (Seen : Pk → Type) [Fintype In]
  (see : Option (Key × A) → (p : Pk) → Seen p) (B : (probedBy (keyedOn X In e) see).Player (List _)) (r q d h q' d' u n g : ℕ) (W : ℝ),
  let S := probedBy (keyedOn X In e) see
  (∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ 1 / 2 ^ 128) → (∀ pk, Counted S.mark onP r q d h (B pk)) →
  (∀ pk, Counted S.mark onChecks 1 q' d' u (B pk)) → (∀ pk, Law.Calls requests (B pk) n) → n ≤ 2 ^ 64 →
  work (r * q) (max d (n + 2)) (h + g) ≤ W → work q' d' (2 * u + g + 3 : ℕ) ≤ W → W ≤ 2 ^ 128 → fat X In e E ≤ 1 / 2 ^ 234 →
  S.chance (idealWorld X In E) (S.predicts g) B ≤ (√(8.08 * W / 2 ^ 128) + √((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62)) ^ 2 + card In / 2 ^ 320
/-- The crate's tests (x, δ) and padded checks (x, group, f, y). Both give the key and the pads of x. -/
def padded {In Gp : Type} (o : Option (Key × (In → Gp → Math.Bits 128))) :
    (In × Math.Bits 128) ⊕ In × Gp × (Key → Math.Bits 128) × Math.Bits 128 → Option (Key × (Gp → Math.Bits 128))
  | .inl g => o.bind fun k => if offset k.1 = g.2 then some (k.1, k.2 g.1) else none
  | .inr g => o.bind fun k => if k.2 g.1 g.2.1 + g.2.2.1 k.1 = g.2.2.2 then some (k.1, k.2 g.1) else none
/-- Each passes for a share 2^-128 at most. -/
def PaddedShare : Prop := ∀ (In Gp : Type) [Fintype In] [Fintype Gp] p,
  mass (unif (Key × (In → Gp → Math.Bits 128))) {s | padded (some s) p ≠ padded none p} ≤ 1 / 2 ^ 128
/-- At Ascon's permutation this is the game of the frame. -/
def PredictsAtAscon : Prop := ∀ (Z Z' : Type) (V : Z → Type) (V' : Z' → Type) (X : Keys.Expand T V') (In : Type)
  (e : (z : Z') → Prog Z V (V' z)) he h₁ h₂ (E : Env _ (Two (Ans X In) V)) (A Pk : Type) [Fintype A] [Nonempty A] (Seen : Pk → Type)
  (see : Option (Key × A) → (p : Pk) → Seen p) g B, let S := probedBy (keyedOn X In e) see; let S' := probedBy (frame X In e he h₁ h₂).keyed see
  S.chance (beside E (.fixed (both Ascon.P))) (S.predicts g) B = S'.chance E (S'.predicts g) fun pk => computed X In (B pk)
end Vrf.Symmetric.AsconVrf
