import Vrf.Ring.Statement.AnyKey
/-! # Theorem 1: the calls of each reduction, and the bounds that follow -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk

/-- Of the calls to the public oracles that `o` marks, the function makes at most `f`, a statement's public data `i`, a
witness `w` and a ring's root `r`. -/
structure Scheme.Costs {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) (o : W.Z → Bool) (f i w r : ℕ) : Prop where
  F : ∀ k a, (S.F k a).prog.Calls o f
  inst : ∀ s, (S.inst s).prog.Calls o i
  wit : ∀ s k p, (S.wit s k p).prog.Calls o w
  root : ∀ g, (S.T.root g).prog.Calls o r

section AnyKey
/-- An owner makes at most `a` marked calls to the public oracles, `h` to the proof system's hashes and `q` to `H′`, shows at
most `s` keys, and ends with at most `n` proofs for rings of at most `c` keys. -/
structure Scheme.Owner.Fits {W : Ideal.World} {K X M V Y B : Type} {S : Scheme W K X M V} (A : S.Owner Y B) (o : W.Z → Bool)
    (a h q s n c : ℕ) : Prop where
  world : A.Calls (fun | .world z => o z | _ => false) a
  hash : A.Calls (· matches .hash _) h
  out : A.Calls (· matches .out ..) q
  shows : A.Calls (· matches .show _) s
  proofs : Leaves (fun l => l.length ≤ n ∧ ∀ u ∈ l, (S.T.keys u.ring).length ≤ c) A

/-- Each reduction runs the owner once and, for each proof, computes the root, the public data and one public key. The one
against extraction makes the owner's hash queries and one check a proof. The one against committing presents each key that
is shown or listed and each value that is hashed, and lists two keys a proof. -/
def AnyKeyCounts : Prop := ∀ (W : Ideal.World) (K X M V Y B : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (β : PMF B)
    (A : S.Owner Y B) (o : W.Z → Bool) (f i w r a h q s n c : ℕ), S.Costs o f i w r → A.Fits o a h q s n c →
  (S.extR β A).Fits h 0 n ∧ (S.extR β A).Calls (fun | .other z => o z | _ => false) (a + n * (r + i + f)) ∧
  (S.comR β A).Calls (Sum.elim o fun _ => true) (a + n * (r + i + f) + (q + s + n * (c + 1))) ∧
  Leaves (·.length ≤ 2 * n) (S.comR β A) ∧
  (S.strayR β A).Calls o (a + n * (r + i + f)) ∧ (S.collR β A).Calls o (a + n * (r + i + f))

/-- One key hits `j ≥ 1` fixed inputs' target sets of density `p` with chance at most (q + n)·p^j and the errors, where the
`n` further tries are the verifier's. -/
def OwnerHits : Prop := ∀ (W : Ideal.World) (K X M V Y B : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (β : PMF B)
    (L : Labeller S.F) (A : S.Owner Y B) (o : W.Z → Bool) (a h q s n c : ℕ) (ε : ℕ → ℕ → ℕ → ℝ) (j : ℕ) (x : Fin j → X)
    (T : Fin j → Finset Y) (p : ℝ), A.Fits o a h q s n c → S.Γ.Extracts S.ν ε → 0 < j → Injective x →
  (∀ i, ((T i).card : ℝ) ≤ p * Fintype.card Y) →
  S.reaches β (hitsAll x T) A ≤ (q + n) * p ^ j + ε h 0 n + stray S.T (S.strayR β A) + com L (S.comR β A)
/-- `d` keys that are shown before an input is named reach a set of density `p` with chance at most d·p and the errors. -/
def OwnerSteers : Prop := ∀ (W : Ideal.World) (K X M V Y B : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (β : PMF B)
    (L : Labeller S.F) (A : S.Owner Y B) (o : W.Z → Bool) (a h q s n c : ℕ) (ε : ℕ → ℕ → ℕ → ℝ) (m d : ℕ) (input : B → X)
    (T : List (Event X V Y B) → B → Finset Y) (p : ℝ), A.Fits o a h q s n c → S.Γ.Extracts S.ν ε →
  (∀ e b, ((T e b).card : ℝ) ≤ p * Fintype.card Y) →
  S.reaches β (steers m d input T) A ≤ d * p + ε h 0 n + stray S.T (S.strayR β A) + com L (S.comR β A)
end AnyKey

end Vrf.Ring
