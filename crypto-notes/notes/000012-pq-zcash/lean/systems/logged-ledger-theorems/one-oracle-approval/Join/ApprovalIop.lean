import Join.ColumnKnowledgeLemmas
import MainLines.Model
/-! The approval proof as an IOP with column knowledge. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open TapeTheorems
/-- The parsed coin is uniform. -/
def UnifC {α β : Type} [Fintype α] [Fintype β] (μ : Law α) (c : α → β) : Prop := ∀ E, μ.P (fun ρ => E (c ρ)) = ClaimLayer.Pr E
def off {β : Type} [Fintype β] (e : ℝ) (P : β → Prop) (b : β) : Prop := ClaimLayer.Off e P ∧ ¬ P b

namespace Three
variable {B L : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L]
  {Hd Port Msg Sym Chal : Type} [Fintype Chal] [Inhabited Sym] (Z : Three Hd Port Msg Sym Chal B L) (ε : ℕ → ℝ)
  (X : Hd × Port) (O : B → Col B Z.H Z.D Z.U)
def KnowsTail (o : Z.G × Z.C) (R : Z.H → B[X]) (y : Z.P → L) (tl : Z.Tl) (θ : Z.E) : Prop := ∀ W 𝒜,
  ε 2 < ClaimLayer.Pr (AccT (Z.n X.1 X.2) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw (Z.chk X.1 X.2 o.2 y tl θ)
    ⟨o.1, o.2, R, y, Z.dl θ, W⟩ O 𝒜) →
  ∀ u, (∀ a ∈ 𝒜, u a = (O a).2) → (Z.n X.1 X.2).Wit (syms Z.x (Dec Z.d {a ∈ univ.map Z.pt | a ∈ 𝒜 ∧
    Fits (Z.n X.1 X.2) Z.κ Z.x Z.M Z.Γ ⟨o.1, o.2, R, y, Z.dl θ, W⟩ a (O a)} u))
def KnowsRows (o : Z.G × Z.C) : Prop := ∀ R y tl, ClaimLayer.Off (ε 1) (Z.KnowsTail ε X O o R y tl)
theorem knows_rows (h : Z.Sound ε) (hA : Z.d < Z.A) : ClaimLayer.Off (ε 0) (Z.KnowsRows ε X O) :=
  (h.knows X.1 X.2 O).mono le_rfl fun o h R y tl => (h R y tl).elim fun φ h => h.mono le_rfl fun θ h W 𝒜 big u hu => by
    obtain ⟨w, lo, on, c⟩ := h W 𝒜 big
    set T := {a ∈ univ.map Z.pt | a ∈ 𝒜 ∧ Fits (Z.n X.1 X.2) Z.κ Z.x Z.M Z.Γ ⟨o.1, o.2, R, y, Z.dl θ, W⟩ a (O a)}
    have e : #T ≤ #{a ∈ T | On φ a (u a)} := card_le_card fun a ha => mem_filter.2 ⟨ha,
      (hu a (mem_filter.1 ha).2.1).symm ▸ on a (mem_filter.1 ha).1 (mem_filter.1 ha).2.2.1⟩
    rwa [dec_eq _ T u φ lo (by omega)]
def accC : List (Chal × Msg) → Chal → (ℕ → Sym) → Prop
  | [e1, e0], ρ, f => AccT (Z.n X.1 X.2) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw (Z.ok X.1 X.2 e0.1 e1.1 e0.2)
      (Z.pre X.1 X.2 e0.1 e1.1 e0.2 e1.2) (Z.orc f) univ (Z.c3 ρ)
  | _, _, _ => False
def badC (f : ℕ → Sym) : List (Chal × Msg) → Chal → Prop
  | [], ρ => off (ε 0) (Z.KnowsRows ε X (Z.orc f)) (Z.c1 ρ)
  | [e0], ρ => off (ε 1) (Z.KnowsTail ε X (Z.orc f) (Z.c1 e0.1) (Z.mR e0.2) (Z.my X.1 X.2 e0.1 e0.2) (Z.mT X.1 X.2 e0.1 e0.2))
      (Z.c2 ρ)
  | _, _ => False
/-- Dec keeps the known columns that fit and takes the tuple through them. -/
noncomputable def decC : List (Chal × Msg) → (ℕ → Option Sym) → Z.D → Z.I → B
  | [e1, e0], g => syms Z.x (Dec Z.d {a ∈ univ.map Z.pt | ∃ s, g (Z.ix a) = some s ∧
      Fits (Z.n X.1 X.2) Z.κ Z.x Z.M Z.Γ (Z.pre X.1 X.2 e0.1 e1.1 e0.2 e1.2) a (Z.col s)}
      fun a => (Z.col ((g (Z.ix a)).getD default)).2)
  | _, _ => 0
noncomputable def iop (law : ℕ → Law Chal) (ℓ : ℕ) (h : Z.Sound ε)
    (co : UnifC (law 0) Z.c1 ∧ UnifC (law 1) Z.c2 ∧ UnifC (law 2) Z.c3) (hA : Z.d < Z.A) (hl : 0 < Z.l)
    (hix : ∀ a, Z.ix (Z.pt a) < ℓ) : IOP (Hd × Port) Msg Sym Chal (Z.D → Z.I → B) where
  last := 2
  ℓ := ℓ
  law := law
  pos := Z.pos
  pos_ne := Z.pos_ne hl
  pos_sub ρ p hp := by obtain ⟨a, -, rfl⟩ := mem_image.1 hp; exact mem_range.2 (hix _)
  V := Z.accC
  V_local X c ρ f f' e a := by
    unfold accC at a ⊢
    split at a
    · exact Z.Acc_local e a
    · exact a.elim
  R X w := (Z.n X.1 X.2).Wit w
  ε := ε
  ε0 := h.ε0
  B := Z.badC ε
  B_small X f c hc := match c, hc with
    | [], _ => (co.1 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (h.ε0 _))
    | [_], _ => (co.2.1 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (h.ε0 _))
  Dec := Z.decC
  CK X f c hc g A _ big := match c, hc, g, big with
    | [e1, e0], _, g, big => by
      have k : ∀ {β : Type} [Fintype β] {e : ℝ} {P : β → Prop} {x}, ¬ off e P x → ClaimLayer.Off e P → P x :=
        fun n a => not_not.mp fun l => n ⟨a, l⟩
      have g2 := k g.1 (k g.2.1 (Z.knows_rows ε X (Z.orc f) h hA) _ _ _) (Z.mW X.1 X.2 e0.1 e0.2 e1.1 e1.2)
        {a | Z.ix a ∈ A} (big.trans_le ((Law.P_mono _ fun ρ v => ⟨v.2.1, v.2.2.1, fun b hb =>
          ⟨mem_filter.2 ⟨mem_univ _, v.1 (mem_image_of_mem _ hb)⟩, (v.2.2.2 b hb).2⟩⟩).trans_eq (co.2.2 _)))
        (fun a => (Z.col ((if Z.ix a ∈ A then some (f (Z.ix a)) else none).getD default)).2)
        fun a ha => by rw [ite_eq_left (mem_filter.1 ha).2]; rfl
      simp only [decC]
      convert g2 using 4 with a
      by_cases ha : Z.ix a ∈ A <;> simp [ha, orc, pre]
end Three
end LoggedLedger.ApprovalProof
