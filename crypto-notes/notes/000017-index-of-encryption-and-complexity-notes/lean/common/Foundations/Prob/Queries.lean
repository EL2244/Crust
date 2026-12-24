import Foundations.Prob.Oracle

/-! Oracle circuits with queries given by oracle circuits, and oracles computed from other oracles. -/

noncomputable section

namespace Pke

variable {Q R Q' R' α β γ : Type} [Bits Q] [Bits R] [Bits Q'] [Bits R'] [Bits α] [Bits β] [Bits γ] {s s' t : ℕ} {ε : ℝ}

/-- An oracle circuit with `s` queries, each computed by an oracle circuit, whose answers determine its output. -/
structure QueryCirc (A : (Q → R) → α → β) (s : ℕ) : Prop where
  circ : OracleCirc A s
  queries : ∃ q : Fin s → (Q → R) → α → Q, (∀ j, OracleCirc (q j) s) ∧
    ∀ O O' x, (∀ j, O (q j O' x) = O' (q j O' x)) → A O x = A O' x

/-- `QueryCirc` is preserved when projections are applied to queries, answers, input and output. -/
theorem QueryCirc.proj {α' β' : Type} [Bits α'] [Bits β'] {A : (Q' → R') → α' → β'} (h : QueryCirc A s)
    {q : Q' → Q} {r : R → R'} {f : α → α'} {g : β' → β} (hq : IsProj q) (hr : IsProj r) (hf : IsProj f)
    (hg : IsProj g) : QueryCirc (fun O x => g (A (fun y => r (O (q y))) (f x))) s := by
  have pass {γ' γ : Type} [Bits γ'] [Bits γ] {B : (Q' → R') → α' → γ'} (hB : OracleCirc B s) {g : γ' → γ}
      (hg : IsProj g) : OracleCirc (fun O x => g (B (fun y => r (O (q y))) (f x))) s :=
    fun δ _ O c hO => hg.comp_circ (((hB.comp_oracle hq hr).comp_proj hf) δ O c hO)
  obtain ⟨circ, p, hp, determined⟩ := h
  exact ⟨pass circ hg, _, fun j => pass (hp j) hq,
    fun O O' x same => congrArg g (determined _ _ _ fun j => congrArg r (same j))⟩

end Pke
