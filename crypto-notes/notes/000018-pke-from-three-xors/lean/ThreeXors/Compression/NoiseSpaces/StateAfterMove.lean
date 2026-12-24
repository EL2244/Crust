import ThreeXors.Compression.NoiseSpaces.ComponentsOfFrameWindows
import ThreeXors.Compression.NoiseSpaces.SetsOfMoves

/-! # A move leads to a state

Lemma 24.35, the central fact about states: what a move leaves of a state, together with a new binding, is a state again
(`isState_child`). The old part and the kept part inherit their conditions from the first state. The residues of the new
binding have few atoms, and these conflict with no window literal of another sort, so there is room for two more
cuts. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise.Datum

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A] {w : Ground Nd C X A}
  {p : Datum w} {g : Slot} {Y : Triple A} {a : Bool} {ς : Opt C A}

/-- The literals that describe the half X(h, ω): the part of the helper's sort, and the literals of its code c⁰. -/
private def Inner (c : Bool) (h : Helper) (l : Lit Nd C) : Prop :=
  l = .part true (w.codes.part c) (w.codes.cell h.1) ∨ ∃ s j a, l = .reg s (w.codes.low c h) j a

section

variable {c : Bool} {h : Helper} {l l' : Lit Nd C}

omit [DecidableEq A] in
private theorem Inner.flagOf_eq_none (e : Inner (w := w) c h l) : w.flagOf l = some (c, none) := by
  rcases e with rfl | ⟨_, _, _, rfl⟩
  exacts [Ground.flagOf_part .., Ground.flagOf_low ..]

omit [DecidableEq A] in
private theorem Inner.local (e : Inner (w := w) c h l) : w.Local c l := .inr ⟨_, e.flagOf_eq_none⟩

omit [DecidableEq A] in
/-- The two helpers of a sort have the same part and different codes, so their literals do not conflict. -/
private theorem Inner.not_clash (e : Inner (w := w) c h l) (e' : Inner (w := w) c (h.1, !h.2) l') : ¬l.Clash l' := by
  have := @w.codes.low_inj c h (h.1, !h.2)
  rcases e with rfl | ⟨_, _, _, rfl⟩ <;> rcases e' with rfl | ⟨_, _, _, rfl⟩ <;> grind [Lit.Clash]

omit [DecidableEq A] in
/-- Nor do they conflict with the window literals of the other sorts. -/
private theorem Inner.not_clash_other_sorts (e : Inner (w := w) c h l) (e' : w.WindowLit c (· ≠ h.1) l') :
    ¬l.Clash l' := by
  have := w.codes.cell_inj
  rcases e' with ⟨_, rfl⟩ | ⟨_, -, e'⟩ | ⟨_, _, rfl⟩
  · simp
  · exact Ground.not_clash_of_flagOf_ne e.flagOf_eq_none e'.flagOf_eq (by simp)
  · rcases e with rfl | ⟨_, _, _, rfl⟩ <;> grind [Lit.Clash]

/-- The part of the sort and two compatible literals of the code c⁰ form a consistent term. -/
private theorem term_inner (s s' j a a') (e : a = a' → s = s') :
    w.Term (Inner (w := w) c h) 3 {w.home c true h.1, w.lowLit c s h j a, w.lowLit c s' h j a'} := by
  refine ⟨by simp [Inner, Ground.home, Ground.lowLit, w.lit_inj.eq_iff], fun l l' => ?_, card_le_three⟩
  simp only [Ground.home, Ground.lowLit, mem_insert, mem_singleton, w.lit_inj.eq_iff]
  rintro (rfl | rfl | rfl) (rfl | rfl | rfl) <;> grind [Lit.Clash]

end

/-- Besides the atoms of its binding, a residue has three such literals and at most one output grid. -/
private theorem IsRem.cover {F ξ} (h : p.IsRem F ξ) :
    ∃ T G, ξ.2 ⊆ T ∪ G ∪ F.rest ∧ w.Term (Inner (w := w) p.me F.h) 3 T ∧ w.Terminals (!p.me) 1 G := by
  rcases h with ⟨j, a, e, rfl⟩ | ⟨φ, h, rfl⟩
  · exact ⟨_, ∅, by simp [residueAtChunk], term_inner true false j _ a fun e' => absurd e'.symm e, .empty⟩
  · exact ⟨_, {φ}, by simp [residueAtGrid],
      term_inner true true (r₀ C) (p.enc₁ F.om (r₀ C)) (p.enc₁ F.om (r₀ C)) fun _ => rfl,
      .singleton h⟩

/-- The lower component of a helper tag is simple, or it consists of such literals for the other helper of the sort. -/
private theorem tag_cover {h : Helper} {g : Frame} {t : HTag C A} (ht : w.IsHTag p.me h g t)
    (hg : Avoids p.me h.1.1 g) :
    ∃ T θ, w.tagWin p.me h t false ⊆ T ∪ θ ∧ w.Term (Inner (w := w) p.me (h.1, !h.2)) 3 T ∧ p.Simple (· ≠ h.1) θ := by
  have avoid : ∀ h', g = some (p.me, h') → h'.1 ≠ h.1 := fun h' e e' => hg h' e (e' ▸ rfl)
  cases t with
  | none => exact ⟨∅, ∅, by simp [Ground.tagWin], .empty, Base.simple_empty⟩
  | final φ => exact ⟨∅, _, subset_union_right, .empty, (Base.IsWin.final g φ ht.2).simple avoid false⟩
  | coarse h' lam a =>
    exact ⟨∅, _, subset_union_right, .empty, (Base.IsWin.coarse h' lam a ht.2.2).simple (ht.2.1 ▸ avoid) false⟩
  | half s a lam a' =>
    exact ⟨_, ∅, by simp [Ground.tagWin, ht.1], term_inner s s (r₀ C) a a fun _ => rfl, Base.simple_empty⟩

/-- (Residues) for the new binding: its residues have room for two sets that are simple for the other sorts. -/
private theorem feasible_new {h : Helper} {g : Frame} {t : HTag C A} {θ θ₁ θ₂ : Finset A} {om ξ : ZTerm A}
    (ht : w.IsHTag p.me h g t) (hg : Avoids p.me h.1.1 g) (hθ : w.Real p.me θ)
    (hξ : p.IsRem ⟨h, om, w.tagWin p.me h t false ∪ θ⟩ ξ) (h₁ : p.Simple (· ≠ h.1) θ₁) (h₂ : p.Simple (· ≠ h.1) θ₂) :
    w.Feasible (ξ.2 ∪ θ₁ ∪ θ₂) := by
  obtain ⟨T, G, s, hT, hG⟩ := hξ.cover
  obtain ⟨T', θ₃, s', hT', h₃⟩ := tag_cover ht hg
  refine (Base.feasible_simple hθ h₁ h₂ h₃
    ((hT.union hT' fun _ _ => Inner.not_clash).mono Subset.rfl (fun _ => id) (by have := w.le_nB; omega))
    (fun _ e => e.elim (·.local) (·.local))
    (fun _ _ e e' => e.elim (·.not_clash_other_sorts e') (·.not_clash_other_sorts e'))
    (hG.union (.empty (n := 4))) (Set.mem_insert _ _) .empty).mono ?_
  simp only [subset_iff, mem_union] at s s' ⊢
  clear * - s s'
  grind

/-- The residues of a cut binding are the cuts of its residues. -/
private theorem IsRem.of_cut {F : Binding A} {W ξ} (h : p.IsRem (F.cut W) ξ) :
    ∃ ξ', p.IsRem F ξ' ∧ ξ.2 = ξ'.2 ∪ W false := by
  rcases h with ⟨j, a, e, rfl⟩ | ⟨φ, h, rfl⟩
  exacts [⟨_, .piece j a e, (union_assoc _ _ _).symm⟩, ⟨_, .final φ h, (union_assoc _ _ _).symm⟩]

/-- (Nesting) for the kept part. -/
private theorem nesting_kept (hY : p.IsState g Y) (hς : p.IsOpt (g a) ς) {F} (hF : p.keptPart Y a ς = some F) :
    g (!a) = some (p.me, F.h) ∧ F.h.1.2 = (!a) ∧ w.Feasible F.om.2 ∧
      w.ztermSet (p.oldPart Y a ς) ⊆ w.ztermSet F.om := by
  rcases move_cases hY hς with ⟨-, old, kept, -⟩ | ⟨_, -, -, -, old, kept, -⟩ | ⟨_, -, -, -, kept, -⟩
  · obtain ⟨F, hF', rfl⟩ := Option.map_eq_some_iff.1 (kept.symm.trans hF)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hY.nesting _ F hF'
    exact ⟨h₁, h₂, h₃, old ▸ (Ground.ztermSet_antitone subset_union_left).trans h₄⟩
  · exact old ▸ hY.nesting _ F (kept ▸ hF)
  · simp [kept] at hF

/-- (Cuts) for the old part. The side of the move is now bound, so only the other side can still cut it. -/
private theorem feasible_oldPart_cut (hY : p.IsState g Y) (hς : p.IsOpt (g a) ς) {W}
    (hW : p.Cuts (g !a) (p.keptPart Y a ς) W) : w.Feasible ((p.oldPart Y a ς).2 ∪ W (p.oldPart Y a ς).1) := by
  rcases move_cases hY hς with ⟨free, old, kept, -⟩ | ⟨_, bound, -, -, old, kept, -⟩ | ⟨_, bound, rem, -, kept, -⟩
  · exact old ▸ hY.cuts a _ W (.inl ⟨free, hς.isWin⟩) (by simpa [kept, Base.Cuts] using hW)
  · simpa [old] using hY.cuts a _ W (.inr ⟨by simp [bound], rfl⟩) (kept ▸ hW)
  · exact rem.fst ▸ hY.feasible_residue bound rem (by simpa [kept, Base.Cuts] using hW)

/-- (Residues) for the kept part. -/
private theorem feasible_residue_kept (hY : p.IsState g Y) (hς : p.IsOpt (g a) ς) {F ξ W}
    (hF : p.keptPart Y a ς = some F) (hξ : p.IsRem F ξ) (hW : p.SideWin (!!a) W) : w.Feasible (ξ.2 ∪ W false) := by
  rcases move_cases hY hς with ⟨free, -, kept, -⟩ | ⟨_, bound, -, -, -, kept, -⟩ | ⟨_, -, -, -, kept, -⟩
  · obtain ⟨F, hF', rfl⟩ := Option.map_eq_some_iff.1 (kept.symm.trans hF)
    obtain ⟨ξ', hξ', e⟩ := hξ.of_cut
    exact e ▸ hY.remainders _ F ξ' _ W hF' hξ' (.inl (by simpa using ⟨free, hς.isWin⟩)) hW
  · simpa using hY.remainders _ F ξ _ W (kept ▸ hF) hξ (.inr ⟨by simp [bound], rfl⟩) hW
  · simp [kept] at hF

/-- **Lemma 24.35.** Make a move from a state, and bind the side of the move to a helper `h` whose variant avoids both
frames. Let the zone term of the new binding contain the old part, and let its atoms come from a helper tag and a
sheet-feasible set. Then the result is a state of the frame pair that has `h` on this side. -/
theorem isState_child (hY : p.IsState g Y) (hς : p.IsOpt (g a) ς) {h : Helper} {t : HTag C A} {θ : Finset A}
    {om : ZTerm A} (ha : h.1.2 = a) (hg : ∀ c, Avoids p.me h.1.1 (g c)) (ht : w.IsHTag p.me h (g a) t)
    (hθ : w.Real p.me θ) (hom : w.Feasible om.2) (hsub : w.ztermSet (p.oldPart Y a ς) ⊆ w.ztermSet om) :
    p.IsState (Function.update g a (some (p.me, h))) (p.child Y a ς ⟨h, om, w.tagWin p.me h t false ∪ θ⟩) := by
  set F : Binding A := ⟨h, om, w.tagWin p.me h t false ∪ θ⟩
  have Fa : (p.child Y a ς F).F a = some F := by simp [child]
  have Fb : (p.child Y a ς F).F (!a) = p.keptPart Y a ς := by simp [child]
  have gb : Function.update g a (some (p.me, h)) (!a) = g !a := Function.update_of_ne (by simp) _ _
  have side (c) : c = a ∨ c = !a := by cases a <;> simp
  have bound {g W} (h : p.Cuts g (some F) W) : W = fun _ => ∅ := by simpa [Base.Cuts] using h
  -- We check each of the three conditions, first for the side of the move and then for the other side.
  refine ⟨fun c F' hF' => ?_, fun c W W' hW hW' => ?_, fun c F' ξ W W' hF' hξ hW hW' => ?_⟩ <;>
    rcases side c with rfl | rfl
  -- (Nesting).
  · obtain rfl := Option.some.inj (Fa ▸ hF')
    exact ⟨Function.update_self .., ha, hom, hsub⟩
  · exact gb ▸ nesting_kept hY hς (Fb ▸ hF')
  -- (Cuts).
  · obtain rfl := bound (Fa ▸ hW)
    simpa [child] using feasible_oldPart_cut hY hς (gb ▸ Fb ▸ hW')
  · rw [Bool.not_not, Fa] at hW'
    obtain rfl := bound hW'
    simpa [child] using feasible_oldPart_cut hY hς (gb ▸ Fb ▸ hW)
  -- (Residues). The two windows that may cut the new binding have other sorts than h: one is of a frame that the
  -- variant of h avoids, and one is of a helper of the other side.
  · obtain rfl := Option.some.inj (Fa ▸ hF')
    obtain ⟨h', e, hW'⟩ := hW'
    refine feasible_new ht (hg c) hθ hξ ((gb ▸ hW).simple (fun h' e e' => hg _ h' e (congrArg _ e')) false)
      (hW'.simple (fun h'' e' e'' => ?_) false)
    simp_all
  · rw [Bool.not_not, Fa] at hW
    obtain rfl := bound hW
    simpa using feasible_residue_kept hY hς (Fb ▸ hF') hξ hW'

end Pke.IndependentFactors.Noise.Datum
