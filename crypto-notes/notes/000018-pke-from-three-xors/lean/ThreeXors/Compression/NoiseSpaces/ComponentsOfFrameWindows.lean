import ThreeXors.Compression.NoiseSpaces.StatesAndMoves

/-! # The components of coarse windows

Lemma 24.27. Each component of a coarse window is simple: it is covered by a few window literals, an output grid and a
further window of the frame g_*. Window literals never conflict, so a feasible set has room for three such components
(`feasible_simple`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A] {w : Ground Nd C X A}
  {O : Srt → Prop}

namespace Ground

variable {c : Bool} {l l' : Lit Nd C}

section

omit [DecidableEq A]

variable {h h' : Helper}

theorem flagOf_part (s i) : w.flagOf (.part s (w.codes.part c) i) = some (c, none) := w.codes.own_part c

theorem flagOf_low (s j a) : w.flagOf (.reg s (w.codes.low c h) j a) = some (c, none) := w.codes.own_low c h

theorem flagOf_halfLit (s o j a) : w.flagOf ((w.codes.high c h).halfLit s o j a) = some (c, some h.1) :=
  w.codes.own_high c h o

theorem flagOf_cellLit (o) : w.flagOf ((w.codes.high c h).cellLit o) = some (c, some h.1) := w.codes.own_high_part c h

/-- The safe literals of a helper are factor literals of its sort. -/
theorem Calm.flagOf_eq (e : w.Calm c h l) : w.flagOf l = some (c, some h.1) := by
  rcases e with ⟨_, rfl⟩ | rfl
  exacts [flagOf_halfLit .., flagOf_cellLit _]

/-- No two safe literals conflict, even if their helpers differ. -/
theorem Calm.not_clash (e : w.Calm c h l) (e' : w.Calm c h' l') : ¬l.Clash l' := by
  have := @w.codes.high_part_inj c h h'
  rcases e with ⟨_, rfl⟩ | rfl <;> rcases e' with ⟨_, rfl⟩ | rfl <;> grind [Lit.Clash, Code.halfLit, Code.cellLit]

/-- Literals with different flags do not conflict. -/
theorem not_clash_of_flagOf_ne {o o'} (e : w.flagOf l = o) (e' : w.flagOf l' = o') (ne : o ≠ o') : ¬l.Clash l' :=
  fun k => ne (e ▸ e' ▸ flagOf_eq_of_clash k)

end

variable (w) in
/-- The window literals for the set `O` of sorts (Definition 24.26): nodes, safe literals of helpers of these sorts, and
the negative literals r⁻ of these sorts. -/
def WindowLit (c : Bool) (O : Srt → Prop) (l : Lit Nd C) : Prop :=
  (∃ ν, l = .node ν) ∨ (∃ h : Helper, O h.1 ∧ w.Calm c h l) ∨
    ∃ 𝔰, O 𝔰 ∧ l = .part false (w.codes.part c) (w.codes.cell 𝔰)

omit [DecidableEq A] in
/-- Window literals are flagged literals. -/
theorem WindowLit.local (h : w.WindowLit c O l) : w.Local c l := by
  rcases h with h | ⟨_, -, h⟩ | ⟨_, -, rfl⟩
  exacts [.inl h, .inr ⟨_, h.flagOf_eq⟩, .inr ⟨_, flagOf_part ..⟩]

omit [DecidableEq A] in
/-- Lemma 24.27(a): no two window literals conflict. -/
theorem WindowLit.not_clash (h : w.WindowLit c O l) (h' : w.WindowLit c O l') : ¬l.Clash l' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, -, h⟩ | ⟨_, -, rfl⟩
  · simp
  · rcases h' with ⟨_, rfl⟩ | ⟨_, -, h'⟩ | ⟨_, -, rfl⟩
    exacts [by simp, h.not_clash h', not_clash_of_flagOf_ne h.flagOf_eq (flagOf_part ..) (by simp)]
  · rcases h' with ⟨_, rfl⟩ | ⟨_, -, h'⟩ | ⟨_, -, rfl⟩
    exacts [by simp, not_clash_of_flagOf_ne (flagOf_part ..) h'.flagOf_eq (by simp), by simp [Lit.Clash]]

omit [DecidableEq A] in
/-- Every set of window literals is a consistent term. -/
theorem Term.of_windowLit {n} {T : Finset A} (h : ∀ a ∈ T, ∃ l, a = w.lit l ∧ w.WindowLit c O l) (card : #T ≤ n) :
    w.Term (w.WindowLit c O) n T := by
  have prop {l} (hl : w.lit l ∈ T) : w.WindowLit c O l :=
    let ⟨_, e, h⟩ := h _ hl
    w.lit_inj e ▸ h
  exact ⟨h, fun _ _ hl hl' => (prop hl).not_clash (prop hl'), card⟩

theorem Term.union_windowLit {n n'} {T T' : Finset A} (h : w.Term (w.WindowLit c O) n T)
    (h' : w.Term (w.WindowLit c O) n' T') : w.Term (w.WindowLit c O) (n + n') (T ∪ T') :=
  (h.union h' fun _ _ => WindowLit.not_clash).mono Subset.rfl (fun _ => or_self_iff.1) le_rfl

omit [DecidableEq A] in
theorem UpperNodes.isWindowTerm {n} {K : Finset A} (h : w.UpperNodes n K) : w.Term (w.WindowLit c O) n K :=
  .of_windowLit (fun a ha => let ⟨ν, e, _⟩ := h.of a ha; ⟨_, e, .inl ⟨ν, rfl⟩⟩) h.card_le

/-- A safe literal can be added to any term of window literals. -/
theorem Term.insert_calm {n h} {T : Finset A} (hT : w.Term (w.WindowLit c O) n T) (hl : w.Calm c h l) (hO : O h.1) :
    w.Term (w.WindowLit c O) (n + 1) (insert (w.lit l) T) :=
  .of_windowLit (forall_mem_insert .. |>.2 ⟨⟨_, rfl, .inr (.inl ⟨h, hO, hl⟩)⟩, hT.of⟩)
    ((card_insert_le _ _).trans (Nat.succ_le_succ hT.card_le))

/-- A factor core consists of a few window literals. -/
theorem IsLaneCore.term_windowLit {h lam} (hlam : w.IsLaneCore c h lam) (hO : O h.1) : w.Term (w.WindowLit c O) 5 lam :=
  let ⟨_, hK, sub⟩ := hlam
  (hK.isWindowTerm.insert_calm (.inr rfl) hO).mono sub (fun _ => id) (by decide)

/-- Each component of a coarse window of a helper is a short term of window literals. -/
theorem IsLaneCore.term_coarse {h lam} (hlam : w.IsLaneCore c h lam) (hO : O h.1) (a : C.Chunk) :
    ∀ z, w.Term (w.WindowLit c O) 6 (w.coarse c h lam a z)
  | false => .of_windowLit (fun _ e => ⟨_, mem_singleton.1 e, .inr (.inr ⟨_, hO, rfl⟩)⟩) (by simp [coarse])
  | true => (hlam.term_windowLit hO).insert_calm (.inl ⟨a, rfl⟩) hO

omit [DecidableEq A] in
theorem Terminals.singleton {φ} (h : w.Terminal c φ) : w.Terminals c 1 {φ} := ⟨by simpa, by simp⟩

end Ground

namespace Base

variable {b : Base w} {θ : Finset A}

variable (b O θ) in
/-- A simple set (Definition 24.26) is covered by six window literals for the sorts in `O`, one output grid of the other
sheet and one further window of the frame g_*. -/
def Simple : Prop :=
  ∃ T F K, θ ⊆ T ∪ F ∪ K ∧ w.Term (w.WindowLit b.me O) 6 T ∧ w.Terminals (!b.me) 1 F ∧ K ∈ insert ∅ b.KK

theorem simple_empty : b.Simple O ∅ := ⟨∅, ∅, ∅, by simp, .empty, .empty, Set.mem_insert _ _⟩

/-- Lemma 24.27(b): both components of a coarse window are simple. -/
theorem IsWin.simple {g W} (h : b.IsWin g W) (hO : ∀ h, g = some (b.me, h) → O h.1) (z : Bool) :
    b.Simple O (W z) := by
  rcases h with ⟨φ, h, rfl⟩ | ⟨K, h, -, rfl⟩ | ⟨h, lam, a, hlam, rfl, rfl⟩
  · exact ⟨∅, {φ}, ∅, by simp, .empty, .singleton h, Set.mem_insert _ _⟩
  · exact ⟨∅, ∅, K, by simp, .empty, .empty, Set.mem_insert_of_mem _ h⟩
  · exact ⟨_, ∅, ∅, by simp, hlam.term_coarse (hO h rfl) a z, .empty, Set.mem_insert _ _⟩

theorem Cuts.simple {g F W} (h : b.Cuts g F W) (hO : ∀ h, g = some (b.me, h) → O h.1) (z : Bool) :
    b.Simple O (W z) := by
  rcases h with ⟨-, h⟩ | ⟨-, rfl⟩
  exacts [h.simple hO z, simple_empty]

theorem UpperWin.simple {S} (h : b.UpperWin S θ) (hO : ∀ h, S (some (b.me, h)) → O h.1) : b.Simple O θ := by
  rcases h with rfl | ⟨g, W, hg, h, rfl⟩
  exacts [simple_empty, h.simple (fun h e => hO h (e ▸ hg)) true]

/-- **Lemma 24.27(c).** A feasible set has room for three simple sets and a term `H` of flagged literals that conflict
with no window literal, besides the other groups of Lemma 24.25. -/
theorem feasible_simple {ρ θ₁ θ₂ θ₃ H F P Q : Finset A} {L : Lit Nd C → Prop} (hρ : w.Real b.me ρ)
    (h₁ : b.Simple O θ₁) (h₂ : b.Simple O θ₂) (h₃ : b.Simple O θ₃) (hH : w.Term L (2 * w.nB) H)
    (hL : ∀ l, L l → w.Local b.me l) (hLO : ∀ l l', L l → w.WindowLit b.me O l' → ¬l.Clash l')
    (hF : w.Terminals (!b.me) 5 F) (hP : P ∈ insert ∅ b.PP) (hQ : w.Term (w.Local !b.me) 6 Q) :
    w.Feasible (ρ ∪ θ₁ ∪ θ₂ ∪ θ₃ ∪ H ∪ F ∪ P ∪ Q) := by
  obtain ⟨T₁, F₁, K₁, s₁, t₁, f₁, k₁⟩ := h₁
  obtain ⟨T₂, F₂, K₂, s₂, t₂, f₂, k₂⟩ := h₂
  obtain ⟨T₃, F₃, K₃, s₃, t₃, f₃, k₃⟩ := h₃
  -- The at most 18 window literals form a consistent term with H, and there are at most 5 + 3 output grids.
  refine (b.feasible_split hρ
    ((hH.union ((t₁.union_windowLit t₂).union_windowLit t₃) hLO).mono Subset.rfl
      (fun l h => h.elim (hL l) Ground.WindowLit.local) le_rfl)
    (hF.union ((f₁.union f₂).union f₃)) hP k₁ k₂ k₃ hQ).mono ?_
  simp only [subset_iff, mem_union] at s₁ s₂ s₃ ⊢
  clear * - s₁ s₂ s₃
  grind

end Base

end Pke.IndependentFactors.Noise
