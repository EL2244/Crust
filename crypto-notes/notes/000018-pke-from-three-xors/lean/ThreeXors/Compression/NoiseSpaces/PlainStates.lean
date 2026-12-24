import ThreeXors.Compression.NoiseSpaces.ComponentsOfFrameWindows

/-! # Plain states

Lemmas 24.29 and 24.36. In the upper zone, a feasible set has room for a sheet-feasible set, three coarse windows, and a
base term of each side whose variant avoids the frames of those windows (`Base.feasible_upper`). A state must survive
two cuts by coarse windows, so a zone term that leaves room for two of them is a state (`isState_upper`,
`isState_base`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A] {w : Ground Nd C X A}
  {S : Frame → Prop} {o : Fin 7} {ρ θ θ₁ θ₂ θ₃ β₀ β₁ P Q : Finset A}

theorem Ground.isBase_empty (c : Bool) (𝔰 : Srt) : w.IsBase c 𝔰 ∅ := ⟨∅, ∅, by simp, .empty, .empty⟩

theorem Base.IsWin.upperWin {b : Base w} {g W} (h : b.IsWin g W) (hg : S g) : b.UpperWin S (W true) :=
  .inr ⟨g, W, hg, h, rfl⟩

section

variable {c : Bool} {𝔰 𝔰' : Srt} {l l' : Lit Nd C}

omit [DecidableEq A]

/-- Base literals are flagged literals. -/
private theorem Ground.BaseLit.local (h : w.BaseLit c 𝔰 l) : w.Local c l := by
  rcases h with h | h | ⟨_, -, h⟩
  exacts [.inl h, .inr ⟨_, h⟩, .inr ⟨_, h.flagOf_eq⟩]

/-- A base literal conflicts with no window literal of the other variants. -/
private theorem Ground.BaseLit.not_clash_windowLit (h : w.BaseLit c 𝔰 l) (h' : w.WindowLit c (·.1 ≠ 𝔰.1) l') :
    ¬l.Clash l' := by
  rcases h with ⟨_, rfl⟩ | h | ⟨k, e, h⟩
  · simp
  · rcases h' with ⟨_, rfl⟩ | ⟨_, e, h'⟩ | ⟨_, -, rfl⟩
    exacts [by simp, not_clash_of_flagOf_ne h h'.flagOf_eq (by grind),
      not_clash_of_flagOf_ne h (flagOf_part ..) (by simp)]
  · exact WindowLit.not_clash (.inr (.inl ⟨k, e, h⟩)) h'

/-- Base literals of the two sides of one variant do not conflict. -/
private theorem Ground.BaseLit.not_clash (h : w.BaseLit c (o, false) l) (h' : w.BaseLit c (o, true) l') :
    ¬l.Clash l' := by
  rcases h' with h' | h' | h'
  · exact h.not_clash_windowLit (.inl h')
  · rcases h with ⟨_, rfl⟩ | h | ⟨k, e, h⟩
    exacts [by simp, not_clash_of_flagOf_ne h h' (by simp), not_clash_of_flagOf_ne h.flagOf_eq h' (by grind)]
  · exact h.not_clash_windowLit (.inr (.inl h'))

end

/-- **Lemma 24.29.** The union of these groups is feasible: a sheet-feasible set, the upper components of three coarse
windows, a base term of each side, a window of the space P, and a few flagged literals of the other sheet. If there is a
base term, its variant must avoid the frames of the coarse windows. -/
theorem Base.feasible_upper (b : Base w) (hρ : w.Real b.me ρ) (h₁ : b.UpperWin S θ₁) (h₂ : b.UpperWin S θ₂)
    (h₃ : b.UpperWin S θ₃) (hβ₀ : w.IsBase b.me (o, false) β₀) (hβ₁ : w.IsBase b.me (o, true) β₁)
    (hS : β₀ ∪ β₁ ≠ ∅ → ∀ g, S g → Avoids b.me o g) (hP : P ∈ insert ∅ b.PP) (hQ : w.Term (w.Local !b.me) 6 Q) :
    w.Feasible (ρ ∪ θ₁ ∪ θ₂ ∪ θ₃ ∪ β₀ ∪ β₁ ∪ P ∪ Q) := by
  by_cases e : β₀ ∪ β₁ = ∅
  -- Without base terms, the three windows are simple for the set of all sorts.
  · obtain ⟨rfl, rfl⟩ := union_eq_empty.1 e
    have triv : ∀ h : Helper, S (some (b.me, h)) → True := fun _ _ => trivial
    exact feasible_simple (O := fun _ => True) (L := fun _ => False) hρ (h₁.simple triv) (h₂.simple triv)
      (h₃.simple triv) .empty (fun _ => False.elim) (fun _ _ => False.elim) .empty hP hQ
  -- Otherwise they are simple for the sorts of the other variants, whose window literals conflict with no base literal.
  obtain ⟨F₀, T₀, s₀, f₀, t₀⟩ := hβ₀
  obtain ⟨F₁, T₁, s₁, f₁, t₁⟩ := hβ₁
  have avoid : ∀ h : Helper, S (some (b.me, h)) → h.1.1 ≠ o := fun h hh => hS e _ hh h rfl
  refine (feasible_simple (O := (·.1 ≠ o)) hρ (h₁.simple avoid) (h₂.simple avoid) (h₃.simple avoid)
    (two_mul w.nB ▸ t₀.union t₁ fun _ _ => Ground.BaseLit.not_clash) (fun _ h => h.elim (·.local) (·.local))
    (fun _ _ h h' => h.elim (·.not_clash_windowLit h') (·.not_clash_windowLit h'))
    ((f₀.union f₁).union (.empty (n := 1))) hP hQ).mono ?_
  simp only [subset_iff, mem_union] at s₀ s₁ ⊢
  clear * - s₀ s₁
  grind

/-- The upper component of a coarse window of a helper is a short term of flagged literals. -/
theorem Ground.term_coarse {c h lam} (hlam : w.IsLaneCore c h lam) (a : C.Chunk) :
    w.Term (w.Local c) 6 (w.coarse c h lam a true) :=
  (hlam.term_coarse (O := fun _ => True) trivial a true).mono Subset.rfl (fun _ => WindowLit.local) le_rfl

namespace Datum

variable {p : Datum w}

/-- A free side may be cut by every coarse window of its frame. -/
private theorem cuts_none {g W} : p.Cuts g none W ↔ p.IsWin g W := by simp [Base.Cuts]

/-- A zone term is a state if it stays feasible when it is cut by a coarse window of each frame. -/
theorem isState_plain {g : Slot} {t : ZTerm A}
    (h : ∀ a W W', p.IsWin (g a) W → p.IsWin (g !a) W' → w.Feasible (t.2 ∪ W t.1 ∪ W' t.1)) :
    p.IsState g (.plain t) :=
  ⟨nofun, fun a W W' hW hW' => h a W W' (cuts_none.1 hW) (cuts_none.1 hW'), nofun⟩

/-- **Lemma 24.36(a).** Without a base term, and with only one coarse window, the groups of `Base.feasible_upper` form a
state of every frame pair. -/
theorem isState_upper (hρ : w.Real p.me ρ) (hθ : p.UpperWin (fun _ => True) θ) (hP : P ∈ insert ∅ p.PP)
    (hQ : w.Term (w.Local !p.me) 6 Q) (g : Slot) : p.IsState g (.plain (true, ρ ∪ θ ∪ P ∪ Q)) := by
  refine isState_plain fun a W W' hW hW' => (p.feasible_upper (o := 0) hρ hθ (hW.upperWin trivial)
    (hW'.upperWin trivial) (w.isBase_empty _ _) (w.isBase_empty _ _) (by simp) hP hQ).mono ?_
  simp only [subset_iff, mem_union]
  tauto

/-- **Lemma 24.36(b).** A base term and a sheet-feasible set form a state of every frame pair that the variant of the
base term avoids. -/
theorem isState_base {𝔰 : Srt} {β : Finset A} (hβ : w.IsBase p.me 𝔰 β) (hρ : w.Real p.me ρ) {g : Slot}
    (hg : ∀ a, Avoids p.me 𝔰.1 (g a)) : p.IsState g (.plain (true, β ∪ ρ)) := by
  obtain ⟨o, s⟩ := 𝔰
  have key {β₀ β₁} (h₀ : w.IsBase p.me (o, false) β₀) (h₁ : w.IsBase p.me (o, true) β₁) :
      p.IsState g (.plain (true, β₀ ∪ β₁ ∪ ρ)) := by
    refine isState_plain fun a W W' hW hW' => (p.feasible_upper hρ (hW.upperWin (hg a)) (hW'.upperWin (hg !a))
      (.inl rfl) h₀ h₁ (fun _ _ => id) (Set.mem_insert _ _) .empty).mono ?_
    simp only [subset_iff, mem_union]
    tauto
  cases s
  · simpa using key hβ (w.isBase_empty _ _)
  · simpa using key (w.isBase_empty _ _) hβ

end Datum

end Pke.IndependentFactors.Noise
