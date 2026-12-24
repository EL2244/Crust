import Join.ColumnKnowledge
import Join.DecoderCoins
import LayoutProtocol.ColumnKnowledge
/-! Column knowledge with its error terms; a type that runs the protocol. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof

section levels
variable {B L H D U I P C E G St Pt Ω : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype H]
  [Fintype D] [Fintype U] [Fintype I] [Fintype P] [Fintype C] [Fintype E] [Fintype G] [Fintype St] [Fintype Pt]
  [Fintype Ω] {l : ℕ} (n : Inner B L D I P C) (κ : Module.Basis U B L) (x : I → B) (M : B[X])
  (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (d : ℕ) (pt : St × Pt ↪ B) (draw : Ω → ClaimLayer.Coin7 St Pt l) (dl : E → P → L)
/-- Column knowledge, with its error terms. -/
theorem knows (hx : Function.Injective x) (hM : M.natDegree ≤ Fintype.card I) {A : ℕ} (hA : d + Fintype.card I < A)
    (hΓ : Univ Γ) {ε : ℕ → ℝ} {εr : ℝ} (hr : 0 ≤ εr) (h1 : 0 ≤ ε 1)
    (h0 : epsA (Fintype.card (St × Pt)) d A (Fintype.card B) (Fintype.card H) + Lam (Fintype.card (St × Pt)) d A * εr ≤ ε 0)
    (sn : n.Sound εr) (ev : Evades dl (ε 1)) (cv : Cov pt draw A (ε 2)) : Knows n κ x M Γ d pt draw dl A ε :=
  knows_of n κ hx hM hA h0 hr (by unfold Lam; positivity) h1
    (fun O => by simpa using bad_hash_rare Γ hΓ (univ.map pt) d A (by omega) O)
    (fun O => by simpa only [card_map, card_univ] using short_list (univ.map pt) d A (by omega) O) sn ev cv
/-- The same weights and relation, with no test. -/
def Inner.free : Inner B L D I P C := { n with test := fun _ _ => _root_.True }
variable {Tl : Type} (chk : C → (P → L) → Tl → E → Prop)
/-- V runs a check on parts, a tail of message 2 and the second coin in place of the test. -/
def AccT (ok : Prop) (c : Pre B L H U P C G) (O : B → Col B H D U) (𝒜 : Finset B) (ω : Ω) : Prop :=
  ok ∧ Acc n.free κ x M Γ d pt draw c O 𝒜 ω
def KnowsT (A : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ O : B → Col B H D U, ClaimLayer.Off (ε 0) fun o : G × C => ∀ R y tl, ∃ φ : Rw D U → B[X], ClaimLayer.Off (ε 1) fun θ : E =>
  ∀ W 𝒜, ε 2 < ClaimLayer.Pr (AccT n κ x M Γ d pt draw (chk o.2 y tl θ) ⟨o.1, o.2, R, y, dl θ, W⟩ O 𝒜) →
    n.Wit (syms x φ) ∧ Low d φ ∧ (∀ a ∈ univ.map pt, FitR (Γ o.1) R a (O a) → On φ a (O a).2) ∧
    A ≤ #{a ∈ univ.map pt | a ∈ 𝒜 ∧ Fits n κ x M Γ ⟨o.1, o.2, R, y, dl θ, W⟩ a (O a)}
theorem Knows.tail {A ε} (h : Knows n κ x M Γ d pt draw dl A ε) (h2 : 0 ≤ ε 2)
    (ck : ∀ r y tl, ¬ n.test r y → ClaimLayer.Pr (chk r y tl) ≤ ε 1) : KnowsT n κ x M Γ d pt draw dl chk A ε :=
  fun O => (h O).mono le_rfl fun o h R y tl => by
    by_cases te : n.test o.2 y
    · exact (h R y).imp fun φ h => h.mono le_rfl fun θ h W 𝒜 big => h W 𝒜 (big.trans_le (ClaimLayer.Pr_mono fun ω a =>
        ⟨⟨a.2.1.1, te, a.2.1.2.2⟩, a.2.2⟩))
    · exact ⟨0, _, ck _ _ tl te, fun θ nb W 𝒜 big => absurd (big.trans_eq (ClaimLayer.Pr_false fun ω a => nb a.1)) (not_lt.2 h2)⟩
/-- Soundness alone: with no witness, off the bad sets the accepted last coins have density at most ε 2. -/
theorem KnowsT.sound {A ε} (h : KnowsT n κ x M Γ d pt draw dl chk A ε) (nw : ∀ t, ¬ n.Wit t) (O : B → Col B H D U) :
    ClaimLayer.Off (ε 0) fun o : G × C => ∀ R y tl, ClaimLayer.Off (ε 1) fun θ : E => ∀ W,
      ClaimLayer.Pr (AccT n κ x M Γ d pt draw (chk o.2 y tl θ) ⟨o.1, o.2, R, y, dl θ, W⟩ O univ) ≤ ε 2 :=
  (h O).mono le_rfl fun _ h R y tl => (h R y tl).elim fun _ h => h.mono le_rfl fun _ h W =>
    not_lt.1 fun b => nw _ (h W _ b).1
variable (ε : ℕ → ℝ) (O : B → Col B H D U)
def G3 (ok : Prop) (c : Pre B L H U P C G) : Prop := ε 2 < ClaimLayer.Pr (AccT n κ x M Γ d pt draw ok c O univ) →
  ∀ (𝒜 : Finset B) (u : B → Col B H D U), #𝒜 + (d + 1) ≤ 2 * #{a ∈ univ.map pt | a ∈ 𝒜 ∧ u a = O a ∧
    Fits n κ x M Γ c a (O a)} → n.Wit (syms x (Dec d 𝒜 fun a => (u a).2))
def G2 (o : G × C) (R : H → B[X]) (y : P → L) (tl : Tl) (θ : E) : Prop :=
  ∀ W, G3 n κ x M Γ d pt draw ε O (chk o.2 y tl θ) ⟨o.1, o.2, R, y, dl θ, W⟩
def G1 (o : G × C) : Prop := ∀ R y tl, ClaimLayer.Off (ε 1) (G2 n κ x M Γ d pt draw dl chk ε O o R y tl)
variable {n κ x M Γ d pt draw dl chk ε}
theorem knows_G {A : ℕ} (h : KnowsT n κ x M Γ d pt draw dl chk A ε) :
    ClaimLayer.Off (ε 0) (G1 n κ x M Γ d pt draw dl chk ε O) :=
  (h O).mono le_rfl fun o h R y tl => (h R y tl).elim fun φ h => h.mono le_rfl fun θ h W big 𝒜 u cnt => by
    obtain ⟨w, lo, on, -⟩ := h W univ big
    rwa [dec_eq d 𝒜 _ φ lo (cnt.trans (Nat.mul_le_mul_left _ (card_le_card fun a ha => by
      obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨a2, a3 ▸ on a a1 a4.1⟩)))]
end levels

/-- A type runs the protocol: its data, and how challenges, messages and columns are read. The inner layer may depend on
the header (the statement) and on the ports. -/
structure Three (Hd Port Msg Sym Chal B L : Type) [Field B] [Field L] [Algebra B L] where
  (H D U I P C E G St Pt Ω Tl : Type)
  [fH : Fintype H] [fD : Fintype D] [fU : Fintype U] [fI : Fintype I] [fP : Fintype P] [fC : Fintype C]
  [fE : Fintype E] [fG : Fintype G] [fSt : Fintype St] [fPt : Fintype Pt] [fΩ : Fintype Ω]
  (l d A : ℕ)
  n : Hd → Port → Inner B L D I P C
  chk : Hd → Port → C → (P → L) → Tl → E → Prop
  κ : Module.Basis U B L
  x : I → B
  M : B[X]
  Γ : G → (Rw D U → B) →ₗ[B] (H → B)
  pt : St × Pt ↪ B
  draw : Ω → ClaimLayer.Coin7 St Pt l
  dl : E → P → L
  /-- the position of a point -/
  ix : B → ℕ
  col : Sym → Col B H D U
  c1 : Chal → G × C
  c2 : Chal → E
  c3 : Chal → Ω
  mR : Msg → H → B[X]
  /-- the parts; those V derives may read header, ports and the first coin -/
  my : Hd → Port → Chal → Msg → P → L
  mT : Hd → Port → Chal → Msg → Tl
  /-- W; a coefficient V derives may read all that precedes -/
  mW : Hd → Port → Chal → Msg → Chal → Msg → U → B[X]
attribute [instance] Three.fH Three.fD Three.fU Three.fI Three.fP Three.fC Three.fE Three.fG Three.fSt Three.fPt Three.fΩ

namespace Three
variable {B L : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L]
section
variable {Hd Port Msg Sym Chal : Type} (Z : Three Hd Port Msg Sym Chal B L)
def orc (f : ℕ → Sym) (a : B) : Col B Z.H Z.D Z.U := Z.col (f (Z.ix a))
def pre (hd : Hd) (q : Port) (ρ0 ρ1 : Chal) (m1 m2 : Msg) : Pre B L Z.H Z.U Z.P Z.C Z.G :=
  ⟨(Z.c1 ρ0).1, (Z.c1 ρ0).2, Z.mR m1, Z.my hd q ρ0 m1, Z.dl (Z.c2 ρ1), Z.mW hd q ρ0 m1 ρ1 m2⟩
def ok (hd : Hd) (q : Port) (ρ0 ρ1 : Chal) (m1 : Msg) : Prop :=
  Z.chk hd q (Z.c1 ρ0).2 (Z.my hd q ρ0 m1) (Z.mT hd q ρ0 m1) (Z.c2 ρ1)
noncomputable def pos (ρ : Chal) : Finset ℕ :=
  (Z.draw (Z.c3 ρ)).1.1.image fun a => Z.ix (Z.pt (a, (Z.draw (Z.c3 ρ)).2 a))
structure Sound (ε : ℕ → ℝ) : Prop where
  knows : ∀ hd q, KnowsT (Z.n hd q) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw Z.dl (Z.chk hd q) Z.A ε
  last : Cov Z.pt Z.draw Z.A (ε 2)
  ε0 : ∀ i, 0 ≤ ε i
theorem Acc_local {n o c f f' ρ 𝒜} (h : ∀ p ∈ Z.pos ρ, f p = f' p)
    (a : AccT n Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw o c (Z.orc f) 𝒜 (Z.c3 ρ)) :
    AccT (C := Z.C) (P := Z.P) n Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw o c (Z.orc f') 𝒜 (Z.c3 ρ) :=
  ⟨a.1, a.2.1, fun b hb => by
    have := a.2.2 b hb
    simp only [orc] at this ⊢
    rwa [h _ (mem_image_of_mem _ hb)] at this⟩
theorem pos_card (ρ) : #(Z.pos ρ) ≤ Z.l := card_image_le.trans_eq (Z.draw (Z.c3 ρ)).1.2
theorem pos_ne (h : 0 < Z.l) (ρ) : (Z.pos ρ).Nonempty := (card_pos.1 (h.trans_eq (Z.draw (Z.c3 ρ)).1.2.symm)).image _
end
end Three
end LoggedLedger.ApprovalProof
