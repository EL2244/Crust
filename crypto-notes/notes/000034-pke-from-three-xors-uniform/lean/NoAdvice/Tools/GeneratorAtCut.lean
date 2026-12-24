import NoAdvice.Tools.Generator
import NoAdvice.Tools.GeneratorWindows
import NoAdvice.Tools.GeneratorWords
import NoAdvice.Tools.Share

/-! # The quadratic generator of the scheme

Pads and rows realize the four tools of a computed frame, so its quadratic generator is pseudorandom. The generator at a
prescribed cut is the same generator on a set system with other labels, and pads and rows do not see the labels. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Quad hiding Item

/-- The generator of a frame, with one uniform component for each name, has the distribution of the generator with
uniform words. -/
theorem law_frame {X Nd J W Jx : Type} [Fintype X] [DecidableEq X] [Fintype Nd] [Fintype J] [Fintype W] [Fintype Jx]
    {C : Codes} {b : ℕ} (Φ : Quad.Frame Nd J W Jx C b) (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ)
    (top : Λ.B = b + 1) :
    (law fun t : ∀ γ, Bl (∅ ∪ (Φ.law lam Λ).win γ) => Quadratic.value (Φ.law lam Λ).word fun γ => (t γ : Table X)) =
      wordsLaw (Φ.setting lam Λ).words := by
  have : Nonempty C.Chunk := ⟨Φ.tag false⟩
  have words := (congrArg wordsLaw (funext (Φ.words_eq lam Λ))).symm.trans
    (wordsLaw_reindex (Φ.setting lam Λ).words ((Equiv.refl _).sumCongr (Φ.letterEquiv lam Λ)))
  refine (law_value_eq (fun o => (Φ.lists lam Λ o).space ⊔ Bl Finset.univ) _ fun o => ?_).trans
    ((wordsLaw_sup_const _ fun o => ?_).trans words)
  · rw [← Listing.iSup_window, iSup_prod]
    simp only [Quad.Frame.law, iSup_comm (ι' := _ = o), iSup_iSup_eq_left]
  · refine (sup_le (iSup_le fun γ => Bl_le_span ?_) (Bl_le_span ?_)).trans (Φ.space_terms σ none).ge
    exacts [(Φ.all_short lam Λ top o γ).mono le_top le_rfl subset_rfl subset_rfl, ⟨∅, .empty, Finset.subset_univ _⟩]

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X Nd J W Jx : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] {C : α → Codes} [∀ a, (C a).IsCoded]
  {b : ℕ} {Φ : ∀ a, Quad.Frame (Nd a) (J a) (W a) (Jx a) (C a) b} {lam idx cap : α → ℕ}

section Frame
variable {σ : ∀ a, System (Nd a) (template (C a) b) (X a)} {Λ : ∀ a, Levels (σ a)} (h : UQuad e Φ Λ)
  (tools : SystemTools e σ J W Jx lam idx) (few : ∀ a, Fintype.card (C a).Chunk ^ (7 * (Φ a).m + 3) ≤ 2 ^ idx a)
include h tools

theorem frame_pads : PadsOn e (fun a => (Φ a).tree (lam a) (Λ a)) idx := (tools .refl _ h.sys.last fun _ => le_rfl).1

include few

/-- The sharing of the products of the input wires is secure. -/
theorem frame_share : SecureShare e fun a => ((Φ a).share (lam a) (Λ a)).toShare := by
  have name := h.frame.wordPair.prod (h.wordCm (lam := lam))
  refine secure_fall b (F := fun a => (Φ a).fall (lam a) (Λ a)) (N := fun a => (Φ a).inputNames (lam a) (Λ a))
    (cls := fun _ _ => ()) h.fall (frame_pads h tools)
    (fun b' _ => (tools .refl _ (h.levels.dep (.const (b' + 1))) fun a => (Λ a).dep_le _).2)
    (fun b' _ a => le_trans ?_ (few a)) h.inputs name name (.const _) (.lam (h.inputs (lam := lam)).origins (.const ()))
  have two := (Φ a).two_le_card_chunk
  exact add_succ_le_pow two (((Φ a).fall (lam a) (Λ a)).card_row_le b') <|
    (((Φ a).fall (lam a) (Λ a)).card_col_le b').trans <|
    Nat.pow_le_pow_right (two_pos.trans_le two) (by dsimp only; omega)

/-- **The quadratic generator of a computed frame** is pseudorandom, given pads, rows and hard runs. -/
theorem secure_frame (top : ∀ a, (Λ a).B = b + 1) (runs : HasRuns e X W Jx cap)
    (inner : ∀ a, Nonempty ((Φ a).tree (lam a) (Λ a)).Node)
    (items : ∀ a, Fintype.card (Quad.Item (W a) ((Φ a).Cm (lam a) (Λ a))) ≤ cap a) :
    SecureQuadratic e (fun a => (Φ a).law (lam a) (Λ a)) fun _ => ∅ := by
  have pads := frame_pads h tools
  have each := h.pull _ (ptree_ext (e := e) (ι := fun a => Wire (W a) ((Φ a).Cm (lam a) (Λ a)) (Jx a)))
  have opening : SecureOpen e fun a => (Φ a).opening (lam a) (Λ a) :=
    secure_renaming pads (uRenaming_along lam h) (each.frame.wireBits each.wordCm .var)
  have norm := secure_plan_twice pads (uPairs_debts lam h) (uPlan_first lam h) (uPairs_next lam h) (uPlan_second lam h)
  have copy := secure_plan pads (uPairs_sides lam h) (uPlan_sides lam h)
  have words := secure_words (uSetting lam h pads.points) (fun a => (Φ a).good (lam a) (Λ a) (top a)) opening norm
    (frame_share h tools few) copy runs items
  exact words.congr (fun a => law_frame (Φ a) (lam a) (Λ a) (top a)) fun a => by rw [← unifOn_top, ← Bl_empty]; rfl

end Frame

variable {σ : ∀ a, System (Nd a) (C a) (X a)} {Λ : ∀ a, Levels (σ a)}

omit [∀ a, (C a).IsCoded] in
/-- Pads and rows do not depend on the labels. -/
theorem SystemTools.relabel {C' : α → Codes} (tools : SystemTools e σ J W Jx lam idx) (f : ∀ a, X a → (C' a).Label) :
    SystemTools e (fun a => relabel (σ a) (f a)) J W Jx lam idx := fun _ _ _ _ hφ d hd le => tools hφ d hd le

/-- **The quadratic generator at a cut** (Proposition 18.3). Given pads, rows and hard runs, no algorithm finds a
source, a name and a cut at which it tells the generator from a uniform table. -/
theorem SystemTools.secureLaw {Src : α → Type} [∀ a, Coded (Src a)] {Sr : ∀ a, Sources (C a) b (Src a)}
    (tools : SystemTools e σ J W Jx lam idx) (runs : HasRuns e X W Jx cap) (hσ : USystem e σ) (hΛ : ULevels e Λ)
    (hΦ : UFrame e Φ) (hSr : USources e Sr) (top : ∀ a, (Λ a).B = b + 1)
    (inner : ∀ a, Nonempty ((σ a).padTree (J a) (σ a).last (lam a)).Node)
    (items : ∀ a, let Node := ((σ a).padTree (J a) (σ a).last (lam a)).Node
      Fintype.card (Quad.Item (W a) (Node × Node)) ≤ cap a)
    (few : ∀ a, Fintype.card (C a).Chunk ^ (7 * (Φ a).m + 3) ≤ 2 ^ idx a) :
    SecureLaw e fun a => (Sr a).cutLaw (Φ a) (lam a) (Λ a) (top a) := by
  have each := Extends.fst (e := e) (ι := fun a => Src a × ((C a).Area → (C a).Chunk) × Finset (X a))
  have frame := hΦ.pull _ each.code
  have levels := hΛ.pull _ each.code
  have system := (hSr.pull _ each.code).system PTime.var.fst frame (hσ.pull _ each.code) PTime.var.snd.fst
    PTime.var.snd.snd
  have near := secure_frame (e := ext e fun a => Src a × ((C a).Area → (C a).Chunk) × Finset (X a))
    (σ := fun p => (Sr p.1).system (Φ p.1) (σ p.1) p.2.1 p.2.2.1 p.2.2.2) (Λ := fun p => (Λ p.1).relabel _)
    ⟨frame, system, levels.B, levels.lows, levels.deps⟩ ((tools.pull each).relabel _) (fun p => few p.1)
    (fun p => top p.1) (runs.pull each) (fun p => inner p.1) fun p => items p.1
  exact near

end NoAdvice
