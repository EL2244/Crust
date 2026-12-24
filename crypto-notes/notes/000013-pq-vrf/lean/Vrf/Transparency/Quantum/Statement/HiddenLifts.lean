import Vrf.Transparency.Quantum.Statement.Hidden
import Vrf.Transparency.Quantum.Statement.Lifts
import Vrf.Transparency.Statement.HiddenCounts
import Vrf.Core.Statement.Reductions
/-! # The reductions of Theorem 4 keep superposition, and the bound from hiding -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Anchored
variable {X Key S F Sh C Sd Z P : Type} [Field F] {V : Z → Type} {N : ℕ}

/-- At most `a` registrations and updates, `u` audits and `l` lookups. -/
def Orders (A : Anchored.Attacker X Key S F Sh C P Sd V N) (a u l : ℕ) : Prop :=
  Law.Calls (· matches .put ..) A a ∧ Law.Calls (· matches .audit _) A u ∧ Law.Calls (· matches .lookup _) A l
/-- A quantum attacker plays `A`, with `q` queries in `d` rounds and `h` classical ones to the oracles that `o` marks. All oracles
may be called in superposition, and all other calls are classical. -/
def Asks (o : All X S F C P Sd Z → Bool) (q d h : ℕ) (A : Anchored.Attacker X Key S F Sh C P Sd V N) : Prop :=
  Counted (· matches .pass _) (fun | .pass x => o x | _ => false) 1 q d h A
/-- The places that a program names, the newest first. -/
def places {Q Pl α : Type} {A : Q ⊕ Pl → Type} (D : Prog (Q ⊕ Pl) A α) : Prog (Q ⊕ Pl) A (α × List Pl) :=
  D.serve (fun c l => (·, c.getRight?.toList ++ l) <$> call c) []

/-- **Lifts,** for each family `f` of oracles. With at most `s` shards to a list of rows, the server is a front with `N` keys, `m`
labels and `n` proofs, so `Post.Lifts` counts the reductions to hiding, binding and one generation. The distinguisher on entry keys
keeps the queries and rounds, and makes at most `aN` requests, at different places. With `r` they count among its classical calls. -/
def HiddenLifts : Prop := ∀ (X Key S F Sh C Sd Z P : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (V : Z → Type) [∀ z, Nonempty (V z)] (N : ℕ) [NeZero N]
    (c : Cipher Key F Sh) (T : Tester (Anchored.Says S F Sh) (Key × Key) P V) (keep : Bool) (dig : Placed S F C → F) (le : F → F → Bool)
    (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
    (first : ℕ) (hidden : X → Prop) (b : Bool) (a u l s ns : ℕ) (A : Anchored.Attacker X Key S F Sh C P Sd V N),
  (∀ r, r.length ≤ a → (cutA r).length ≤ s) → (∀ r, r.length ≤ a → (cut r).length ≤ s) → Orders A a u l →
  let M := Anchored.run c dig le cutA cut first hidden b A
  let m := l + 4 * a * N
  let n := u + l + (N - 1) * (3 * s + 2)
  (∀ f o q d h, (∀ x, o x = decide (family x = f)) → Asks o q d h A →
    let own := match f with | .points => a * N | .challenges => N - 1 | .args => l + 3 * a * N | _ => 0
    let below := match f with | .keys => 2 * (N + m) | .args => m | .proofs => ns * n | _ => 0
    Fronts o q d (h + own) N m n (sealed c M) ∧ ∀ r : Bool, (∀ s u, Law.Calls all (T.simulate s u) ns) →
      Counted Sum.isLeft (Sum.elim o fun _ => r) 1 q d (h + own + below + r.toNat * (a * N)) (sealer c T keep M)) ∧
  Law.Calls Sum.isRight (sealer c T keep M) (a * N) ∧ Leaves (·.2.Nodup) (places (sealer c T keep M))

/-- **Theorem 4 from hiding,** for `q` quantum queries in `d` rounds and `h` classical ones to the oracles of the proofs. Queries to
the other oracles are free here. The term for second keys is that of key generation alone. -/
def HiddenBound : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (V : Z → Type) [∀ z, Nonempty (V z)] (N : ℕ) [NeZero N]
    (c : Cipher Key F Sh) (Γ : System (c.rel (S := S)) V P K) (T : Tester _ (Key × Key) P V) (keep : Bool) (dig : Placed S F C → F)
    (le : F → F → Bool) (cutA : List (AnchorRow F) → List (List (AnchorRow F)))
    (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh))) (first : ℕ) (hidden : X → Prop) (E₀ : Env Z V)
    (ε : ℕ → ℕ → ℕ → ℕ → ℝ) (a u l s q d h : ℕ) (A : Anchored.Attacker X Key S F Sh C P Sd V N),
  let M b := Anchored.run c dig le cutA cut first hidden b A
  let B b := stored keep (sealed c (M b))
  let L := Anchored.labelling c.E
  let W := anchoredWorld E₀
  Setting F Sh → (unif F).map c.cut = unif Key → (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  (∀ r, r.length ≤ a → (cutA r).length ≤ s) → (∀ r, r.length ≤ a → (cut r).length ≤ s) →
  Hides Γ T E₀ keep ε → Whole E₀ → Orders A a u l → Asks Sum.isRight q d h A →
  |W.Pr (L.real Γ (B false)) - W.Pr (L.real Γ (B true))| ≤
    2 * ε q d h (u + l + (N - 1) * (3 * s + 2)) + 2 * ∑ j : Fin N, lonely L W j +
    ∑ b, ∑ t : Fin N, |fresh L W t (teller L T false t (B b))| +
    ∑ b, |sealing W further (fun k => c.E k) (sealer c T keep (M b))| + 2 * (a * N) ^ 2 / Fintype.card F
end Vrf.Transparency.Post
