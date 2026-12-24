import StatelessSigner.ChanceLibrary
/-! The security games. Hidden draws are indexed by the tweak (or by a label in ITSR) instead of the number of the query; the challenge tweaks of a valid run are distinct and collection tweaks avoid them. No time is modelled. -/
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
/-- First-stage queries: to the challenge oracle, to the collection oracle. -/
inductive SQ (Tw X Msg : Type) | chal (τ : Tw) (x : X) | coll (τ : Tw) (M : Msg)
def SQ.ctw {Tw X Msg : Type} : SQ Tw X Msg → Option Tw
  | .chal τ _ => some τ | .coll .. => none
/-- Challenge tweaks are distinct; collection tweaks lie outside them; at most p queries. -/
def valid {Tw X Msg : Type} (p : ℕ) (l : List (SQ Tw X Msg)) : Prop :=
  (l.filterMap SQ.ctw).Nodup ∧ (∀ τ M, .coll τ M ∈ l → τ ∉ l.filterMap SQ.ctw) ∧ l.length ≤ p
/-- A two-stage algorithm with coins: the first stage does not get the parameter. -/
structure Two (C P Tw X Msg Val St R : Type) where
  b1 : C → Prog (SQ Tw X Msg) Val St
  b2 : C → P → St → R

variable {C P Tw Msg Val St : Type} [Fintype C] [Fintype P] [Fintype Tw] [Fintype Val]
def orc {X : Type} (ch : Tw → X → Val) (co : Tw → Msg → Val) : SQ Tw X Msg → Val
  | .chal τ x => ch τ x | .coll τ M => co τ M
/-- The first stage keeps the rules whatever the answers. -/
def Two.Valid {X R : Type} (B : Two C P Tw X Msg Val St R) (p : ℕ) : Prop :=
  ∀ c o, valid p ((B.b1 c).qs o)
variable (Th : P → Tw → Msg → Val)
/-- SM-TCR, jointly for the members that dom allows. -/
noncomputable def tcr (dom : Tw → Msg → Prop) (B : Two C P Tw Msg Msg Val St (Tw × Msg)) : ℝ :=
  pr fun ω : P × C =>
    let o := orc (Th ω.1) (Th ω.1)
    let r := B.b2 ω.2 ω.1 ((B.b1 ω.2).eval o)
    ∃ M, .chal r.1 M ∈ (B.b1 ω.2).qs o ∧ dom r.1 M ∧ dom r.1 r.2 ∧ r.2 ≠ M ∧ Th ω.1 r.1 r.2 = Th ω.1 r.1 M
/-- SM-PRE for the member with messages emb x. -/
noncomputable def pre (emb : Val → Msg) (B : Two C P Tw Unit Msg Val St (Tw × Val)) : ℝ :=
  pr fun ω : (P × C) × (Tw → Val) =>
    let o := orc (fun τ _ => Th ω.1.1 τ (emb (ω.2 τ))) (Th ω.1.1)
    let r := B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval o)
    .chal r.1 () ∈ (B.b1 ω.1.2).qs o ∧ Th ω.1.1 r.1 (emb r.2) = Th ω.1.1 r.1 (emb (ω.2 r.1))
/-- SM-UD. -/
noncomputable def ud (emb : Val → Msg) (B : Two C P Tw Unit Msg Val St Prop) : ℝ :=
  |pr (fun ω : (P × C) × (Tw → Val) => B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval
      (orc (fun τ _ => Th ω.1.1 τ (emb (ω.2 τ))) (Th ω.1.1)))) -
   pr (fun ω : (P × C) × (Tw → Val) => B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval
      (orc (fun τ _ => ω.2 τ) (Th ω.1.1))))|
/-- x has a second preimage under the tweak. -/
def SP (emb : Val → Msg) (p : P) (τ : Tw) (x : Val) : Prop := ∃ x', x' ≠ x ∧ Th p τ (emb x') = Th p τ (emb x)
/-- SM-DSPR; the output names a challenge query (see Names) and a bit. -/
noncomputable def dspr (emb : Val → Msg) (B : Two C P Tw Msg Msg Val St ((Tw × Val) × Prop)) : ℝ :=
  let r := fun ω : P × C => B.b2 ω.2 ω.1 ((B.b1 ω.2).eval (orc (Th ω.1) (Th ω.1)))
  max 0 (pr (fun ω => SP Th emb ω.1 (r ω).1.1 (r ω).1.2 ↔ (r ω).2) -
    pr fun ω => SP Th emb ω.1 (r ω).1.1 (r ω).1.2)
def Two.Names (emb : Val → Msg) (B : Two C P Tw Msg Msg Val St ((Tw × Val) × Prop)) : Prop :=
  ∀ c p o, let r := B.b2 c p ((B.b1 c).eval o); .chal r.1.1 (emb r.1.2) ∈ (B.b1 c).qs o
/-- ITSR: P first; a query is a label and a message, the answer the key drawn for that label. -/
noncomputable def itsr {L R M S : Type} [Fintype L] [Fintype R] (G : P → R → M → Set S)
    (B : C → P → Prog (L × M) R (R × M)) : ℝ :=
  pr fun ω : (P × C) × (L → R) =>
    let o := fun q : L × M => ω.2 q.1
    let r := (B ω.1.2 ω.1.1).eval o
    (∀ q ∈ (B ω.1.2 ω.1.1).qs o, r ≠ (o q, q.2)) ∧
      ∀ s ∈ G ω.1.1 r.1 r.2, ∃ q ∈ (B ω.1.2 ω.1.1).qs o, s ∈ G ω.1.1 (o q) q.2
/-- At most Q queries, each with a new label. -/
def itsrValid {L R M : Type} (B : C → P → Prog (L × M) R (R × M)) (Q : ℕ) : Prop :=
  ∀ c p (f : L → R), (((B c p).qs fun q => f q.1).map Prod.fst).Nodup ∧ ((B c p).qs fun q => f q.1).length ≤ Q
/-- PRF: F k is the table of the keyed function on the inputs in use. -/
noncomputable def prf {K Y : Type} [Fintype K] [Fintype Y] (F : K → Y) (D : C → Y → Prop) : ℝ :=
  |pr (fun ω : C × K => D ω.1 (F ω.2)) - pr (fun ω : C × Y => D ω.1 ω.2)|
/-- CR of a named algorithm. -/
noncomputable def cr {X Y : Type} (h : X → Y) (B : C → X × X) : ℝ :=
  pr fun c => (B c).1 ≠ (B c).2 ∧ h (B c).1 = h (B c).2
end HashSigs.MarkingChances
