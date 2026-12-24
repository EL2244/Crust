import TensorIsomorphism.Time.Parties
import TensorIsomorphism.Walk.Converse
import TensorIsomorphism.Walk.Estimates

/-! # On an efficient family of ladders, both reductions have polynomial size -/

noncomputable section
namespace TensorIsomorphism.Ladder.IsEfficient
open Complexity Cryptography

variable {α : Type} [Coded α] {𝓛 : α → Ladder} (h : IsEfficient 𝓛)
include h

private theorem written_parent : Written fun p : Σ a, (𝓛 a).Round => (𝓛 p.1).X p.2 :=
  h.written.comp (fun p : Σ a, (𝓛 a).Round => (p.1, p.2.val)) PTree.self

private theorem written_coins : Written fun p : Σ a, (𝓛 a).Round => (𝓛 p.1).Coins p.2 :=
  h.moves.written.comp (fun p : Σ a, (𝓛 a).Round => (p.1, p.2.val)) PTree.self

private theorem written_child : Written fun p : Σ a, (𝓛 a).Round => (𝓛 p.1).X (p.2 + 1) :=
  h.written.comp (fun p : Σ a, (𝓛 a).Round => (p.1, p.2.val + 1)) (by polytime)

private theorem computed_round : Computed enc fun p : Σ a, (𝓛 a).Round => 𝓛 p.1 := h.computed.pull _ PTree.self.fst

private theorem listed_children : Listed enc fun p : Σ a, (𝓛 a).Round => (𝓛 p.1).Child p.2 :=
  (computed_round h).children (by polytime)

theorem written_message : Written fun p : α × ℕ => Fin ((𝓛 p.1).N p.2) → (𝓛 p.1).Message := by
  have rounds : Listed enc fun a => (𝓛 a).Round := .fin h.computed.length
  have replies := (written_coins h).prod ((written_child h).arrow (listed_children h))
  have boxes : Written fun a =>
      (∀ j : (𝓛 a).Round, Option ((𝓛 a).X j)) × (∀ j : (𝓛 a).Round, Option ((𝓛 a).Reply j)) × Option F2 :=
    .prod (.pi rounds (written_parent h).option) (.prod (.pi rounds replies.option) (.const _))
  have computed : Computed enc fun p : α × ℕ => 𝓛 p.1 := h.computed.pull _ PTree.self.fst
  have messages : Written fun a => (𝓛 a).Message :=
    boxes.comap (fun a (m : (𝓛 a).Message) => (m.request, m.reply, m.last)) fun _ ⟨_, _, _⟩ ⟨_, _, _⟩ eq => by
      cases eq; rfl
  exact (messages.comp (Prod.fst : α × ℕ → α) PTime.self.fst).arrow (.fin (ptime_N computed PTime.self.snd))

theorem pbound_sessionBits : PBound enc fun p : α × ℕ => (𝓛 p.1).sessionBits p.2 :=
  ((h.written_message.arrow (.fin h.runsInPolyTime.messages.ptime)).prod (.const F2)).pbound_len

theorem exists_answersIn : ∃ size, PBound enc size ∧ ∀ a, (𝓛 a).AnswersIn (size a) := by
  have computed := computed_round h
  obtain ⟨_, inputs⟩ := (written_parent h).prod (written_coins h)
  obtain ⟨_, outputs⟩ := (written_child h).arrow (listed_children h)
  obtain ⟨s, hs, circuit⟩ := hasCirc_seeded
    (fun (p : Σ a, (𝓛 a).Round) (masks : (𝓛 p.1).Child p.2 → (𝓛 p.1).G (p.2 + 1))
      (y : (𝓛 p.1).X p.2 × (𝓛 p.1).Coins p.2) u =>
      (𝓛 p.1).mask (p.2 + 1) (masks u) (((𝓛 p.1).move p.2).child u y.1 y.2)) (by polytime) (by polytime) inputs outputs
  obtain ⟨size, small, le⟩ := PBound.exists_forall_le (e := enc) hs (Listed.fin h.computed.length).bounded
  exact ⟨size, small, fun a j lt masks => (circuit ⟨a, j, lt⟩ masks).mono (le _)⟩

theorem exists_child_circuits : ∃ size, PBound enc size ∧
    ∀ a (j : (𝓛 a).Round) u,
      HasCirc (fun y : (𝓛 a).X j × (𝓛 a).Coins j => ((𝓛 a).move j).child u y.1 y.2) (size a) := by
  have computed := computed_round h
  obtain ⟨_, inputs⟩ := (written_parent h).prod (written_coins h)
  obtain ⟨_, outputs⟩ := written_child h
  obtain ⟨s, hs, circuit⟩ := hasCirc_seeded
    (fun (p : Σ a, (𝓛 a).Round) u (y : (𝓛 p.1).X p.2 × (𝓛 p.1).Coins p.2) => ((𝓛 p.1).move p.2).child u y.1 y.2)
    (by polytime) (listed_children h).bounded inputs outputs
  obtain ⟨size, small, le⟩ := PBound.exists_forall_le (e := enc) hs (Listed.fin h.computed.length).bounded
  exact ⟨size, small, fun a j u => (circuit ⟨a, j⟩ u).mono (le _)⟩

/-- Theorem 7.4 with a polynomial `W`. -/
theorem secure {sampler : α → ℕ} (small : PBound enc sampler) : ∃ W : α × ℕ → ℕ, PBound enc W ∧
    ∀ a lam ⦃ζ δ⦄, (𝓛 a).Valid ζ δ (sampler a) → ∀ ⦃𝒜 S S' ε⦄, S + W (a, lam) ≤ S' →
      (∀ j ∈ Set.Icc 1 (𝓛 a).L, MasksHide 𝒜 ((𝓛 a).μ j) ((𝓛 a).mask j) S' ε) →
      0 ≤ ε ∧ Secure 𝒜 ((𝓛 a).walk lam) S ((𝓛 a).advantageBound lam ε ζ δ) := by
  obtain ⟨answers, few, fast⟩ := h.exists_answersIn
  refine ⟨fun p => 9 * (sampler p.1 + answers p.1) + 4 * (𝓛 p.1).sessionBits p.2 + 2,
    (((PBound.const 9).mul ((small.add few).pull Prod.fst PTree.self.fst)).add
      ((PBound.const 4).mul h.pbound_sessionBits)).add (.const 2), fun a lam ζ δ valid 𝒜 S S' ε le hide => ?_⟩
  have cost := 𝒜.cost_le (sampler a + answers a) ((𝓛 a).sessionBits lam)
  dsimp only at le
  exact ⟨(hide 1 ⟨le_rfl, valid.one_le⟩).nonneg (by omega),
    valid.secure (fast a) fun j hj => (hide j hj).mono (by omega) le_rfl⟩

/-- The converse with a polynomial `W`. -/
theorem masksHide : ∃ W : α × ℕ → ℕ, PBound enc W ∧
    ∀ a lam ⦃ζ δ size⦄, (𝓛 a).Valid ζ δ size → 1 ≤ lam → ∀ ⦃𝒜 S S' ε⦄, S + W (a, lam) ≤ S' →
      Secure 𝒜 ((𝓛 a).walk lam) S' ε →
      ∀ j ∈ Set.Icc 1 (𝓛 a).L, MasksHide 𝒜 ((𝓛 a).μ j) ((𝓛 a).mask j) S (2 * (𝓛 a).Λ * ε + (2 * ζ + δ)) := by
  obtain ⟨size, small, child⟩ := h.exists_child_circuits
  refine ⟨fun p => 9 * size p.1 + 30 * (𝓛 p.1).sessionBits p.2 + 17,
    (((PBound.const 9).mul (small.pull Prod.fst PTree.self.fst)).add ((PBound.const 30).mul h.pbound_sessionBits)).add
      (.const 17), ?_⟩
  rintro a lam ζ δ _ valid pos 𝒜 S S' ε le secure (_ | i) ⟨one, lt⟩
  · omega
  obtain ⟨u⟩ := nonempty_child (𝓛 := 𝓛 a) ⟨i, lt⟩
  exact valid.masksHide_of_secure ⟨i, lt⟩ u pos (child a _ u) (secure.mono le le_rfl)

end TensorIsomorphism.Ladder.IsEfficient
