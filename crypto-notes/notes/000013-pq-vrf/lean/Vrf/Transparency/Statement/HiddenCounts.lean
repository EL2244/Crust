import Vrf.Transparency.Statement.HiddenMany
import Vrf.Transparency.Statement.Even
/-! # What the distinguishers of Theorem 4 ask, counted by the calls of the attacker -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh C Sd Z P : Type} [Field F] {V : Z → Type} {N : ℕ}

/-- The hashes of key generation, of the further points of labels, of challenges, of the arguments of a generation's key, and
of the proofs. -/
inductive Family | keys | points | challenges | args | proofs deriving DecidableEq
def family : All X S F C P Sd Z → Family
  | .inl (.inl (.inl _)) => .keys | .inl (.inl (.inr (.inl _))) => .points | .inl (.inl (.inr (.inr _))) => .challenges
  | .inl (.inr _) => .args | .inr _ => .proofs
/-- At most `a` registrations and updates, `u` audits, `l` lookups, and `q f` queries to the family `f`. -/
def Attacker.Makes (A : Attacker X Key S F Sh C P Sd V N) (a u l : ℕ) (q : Family → ℕ) : Prop :=
  Law.Calls (· matches .put ..) A a ∧ Law.Calls (· matches .audit _) A u ∧ Law.Calls (· matches .lookup _) A l ∧
  ∀ f, Law.Calls (fun | .pass x => family x = f | _ => false) A (q f)
/-- With at most `s` shards to a list of rows, the server makes at most `n` proofs and `aN` entries, so the premises of Theorem 4
on counts hold. Each distinguisher makes at most `all f` calls to the family `f`. For one generation, the labels that it asks
count with the arguments, as in `Ideal.TightGeneration`, and the reduction to the weak PRF takes one pair more. -/
def HiddenCounts : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (V : Z → Type) (N : ℕ) [NeZero N] (c : Cipher Key F Sh)
    (Γ : System (c.rel (S := S)) V P K) (read : K → Key × Key) (dig : Placed S F C → F) (le : F → F → Bool)
    (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
    (first : ℕ) (hidden : X → Prop) (b : Bool) (g np nv ns a u l s : ℕ) (q : Family → ℕ) (A : Attacker X Key S F Sh C P Sd V N),
  Γ.Lawful g np nv ns → (∀ r, r.length ≤ a → (cutA r).length ≤ s) → (∀ r, r.length ≤ a → (cut r).length ≤ s) → A.Makes a u l q →
  let T := run c dig le cutA cut first hidden b A
  let n := u + l + (N - 1) * (3 * s + 2)
  let all f := q f + match f with
    | .keys => 2 * N | .points => a * N | .challenges => N - 1 | .args => 2 * l + 7 * a * N | .proofs => n * max np ns
  (Front.Fits (sealed c T) (q .proofs) n ∧ Law.Calls Sum.isRight T (a * N) ∧
    Law.Calls (· matches .inr (_, true, true, _)) T (a * N) ∧ A.Fits a (q .points)) ∧
  (∀ i f, Law.Calls (fun | .inl x => family x = f | _ => false) (sealer c Γ i T) (all f) ∧
    Law.Calls (fun | .inl x => family x = f | _ => false) (sealerAll c Γ i T) (all f)) ∧
  ∀ test t, let D := (labelling c.E).teller Γ read Says.pubs false test t (sealed c T)
    (∀ f, Law.Calls (fun | .pass x => family x = f | .label _ => f = .args | .pub => false) D (all f)) ∧
    Law.Calls (fun | .pass (.inl (.inr _)) | .label _ => true | _ => false) D (all .args) ∧
    Law.Calls Sum.isRight (reduction D) (all .args + 1) ∧
    Law.Calls Sum.isLeft (reduction D) (all .keys + all .points + all .challenges + all .args + all .proofs)
end Vrf.Transparency.Anchored
