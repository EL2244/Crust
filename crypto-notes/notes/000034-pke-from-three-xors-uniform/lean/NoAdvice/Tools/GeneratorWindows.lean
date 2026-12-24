import NoAdvice.Tools.GeneratorTables
import NoAdvice.Tools.Open

/-! # The windows of the quadratic generator are computed

Three XORs chooses the windows of the four tools by explicit formulas, and computes those that the scheme needs. The
reduction also needs the cuts of the pads. They are sets of the set system with computed names. This is the first half
of the proof of Proposition 18.3. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Quad hiding Item

variable {α : Type} {e : α → Unif.Tree} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-! ## The boards of plans, of composed copies and of openings -/
section Boards
variable {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {Cl : Type}
  [Coded Cl] [Fintype Cl] {Ta Nm : α → Type}

omit [∀ a, Fintype (X a)] [∀ a, (T a).IsCoded] in
theorem uBoard_plan (hP : UPairs e P) (π : ∀ a, Plan (P a) (T a) Cl (Ta a) (Nm a))
    (cls : PTime (ext e fun a => (P a).O) fun o => (π o.1).cls o.2) : UBoard e fun a => (π a).copy.toBoard :=
  ⟨hP.origins, .const _, by dsimp only [Plan.copy, Plan.board]; unfold Sum.map Function.comp; ptime,
    (uPosts_plan hP π).wins⟩

omit [∀ a, Fintype (X a)] in
theorem uBoard_twice (π : ∀ a, Plan (P a) (T a) Cl (Ta a) (Nm a)) (π' : ∀ a, Plan (π a).next (T a) Cl (Ta a) (Nm a))
    (hP : UPairs e P) (next : UPairs e fun a => (π a).next)
    (cls : PTime (ext e fun a => (P a).O) fun o => (π o.1).cls o.2)
    (cls' : PTime (ext e fun a => (P a).O) fun o => (π' o.1).cls o.2) :
    (UBoard e fun a => ((π a).copy.comp (π' a).copy).toBoard) ∧ UPosts e fun a => (π a).copy.comp (π' a).copy := by
  have first := uBoard_plan hP π cls
  have second := uBoard_plan next π' cls'
  have wins := first.win.sumElimTable second.win
  have left : PTime (ext e fun a => (P a).O) fun o i => (.inl ((π o.1).copy.letter o.2 i) : _ ⊕ Cl ⊕ Cl) :=
    .lam first.letter.listed first.letter.unlam.inl
  have right : PTime (ext e fun a => (P a).O) fun o i => (.inr ((π' o.1).copy.letter o.2 i) : (Cl ⊕ Cl) ⊕ _) :=
    .lam second.letter.listed second.letter.unlam.inr
  exact ⟨⟨hP.origins, first.letters.sum second.letters, left.sumElimTable right, wins⟩, wins,
    (uPosts_plan hP π).srcs.sumElimTable (.lam second.win.listed .none)⟩

/-- The tables of all the edges of one cell, as a single table. -/
theorem ptime_sigmaTable {I S β : α → Type} {K : ∀ a, I a × S a → Type} [∀ a, Coded (I a)] [∀ a, Coded (S a)]
    [∀ a, Finite (S a)] [∀ a, Coded (β a)] [∀ a o, Coded (K a o)] [∀ a o, Finite (K a o)]
    (f : ∀ a o, K a o → β a) (hS : Unif.Listed e S) (h : PTime (ext e fun a => I a × S a) fun o => f o.1 o.2) :
    PTime (ext e I) fun i (x : Σ s, K i.1 (i.2, s)) => f i.1 (i.2, x.1) x.2 := by
  have each : PTime (ext (ext e I) fun i => S i.1) fun s => f s.1.1 (s.1.2, s.2) := h⟪fun s => ⟨s.1.1, s.1.2, s.2⟩⟫
  exact .lam ((hS.pull _ ptree_ext).sigma each.listed) each.unlam⟪fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩⟫

omit [∀ a, Fintype (X a)] in
theorem URenaming.board {Cell Name : α → Type} [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)]
    [∀ a, DecidableEq (Cell a)] {m : α → ℕ} {ρ : ∀ a, Renaming (T a) (Cell a) (m a) Cl (Ta a) (Nm a)}
    (h : URenaming e ρ) (hT : UPadTree e T) (kind : PTime (ext e Cell) fun κ => (ρ κ.1).kind κ.2)
    (nm : ∀ a, Name a → IndependentFactors.Word (m a)) : UBoard e fun a => ((ρ a).opening (nm a)).toBoard := by
  have edges := uBoard_plan (h.rounds hT) (fun a => (ρ a).plan) (by dsimp only [Renaming.plan]; ptime)
  exact ⟨h.D.listed, edges.letters, ptime_sigmaTable (fun a => (ρ a).plan.copy.letter) h.steps edges.letter,
    ptime_sigmaTable (fun a => (ρ a).plan.copy.win) h.steps edges.win⟩

end Boards

/-! ## The four tools of a frame -/

variable {Nd J W Jx : α → Type} [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] {C : α → Codes} [∀ a, (C a).IsCoded]
  {b : ℕ} {Φ : ∀ a, Quad.Frame (Nd a) (J a) (W a) (Jx a) (C a) b} {σ : ∀ a, System (Nd a) (template (C a) b) (X a)}
  {Λ : ∀ a, Levels (σ a)}

section Codes
variable {X Nd J W Jx : Type} [Fintype X] [DecidableEq X] [Coded Nd] [Fintype Nd] [Coded J] [Fintype J] [Coded W]
  [Fintype W] [Coded Jx] [Fintype Jx] {C : Codes} (Φ : Quad.Frame Nd J W Jx C b) (lam : ℕ)
  {σ : System Nd (template C b) X} (Λ : Levels σ)

instance : ((Φ.windows lam Λ).debts.pairs (Φ.opening lam Λ)).IsCoded := debtCodes ..

instance : (Φ.joining lam Λ).first.next.IsCoded := {}

instance : SettingCodes (Φ.setting lam Λ) where
  c₁ := (inferInstance : Coded (Φ.opening lam Λ).L)
  c₂ := (inferInstance : ∀ κ, Coded ((Φ.opening lam Λ).Post κ))
  c₃ := (inferInstance : Coded (Φ.Cm lam Λ))
  c₄ := (inferInstance : Coded (Φ.joining lam Λ).copy.L)
  c₅ := (inferInstance : ∀ d, Coded ((Φ.joining lam Λ).copy.Post d))
  c₆ := (inferInstance : Coded (Φ.Cm lam Λ))
  c₇ := (inferInstance : Coded (Φ.sides lam Λ).copy.L)
  c₈ := (inferInstance : ∀ o, Coded ((Φ.sides lam Λ).copy.Post o))
  c₉ := (inferInstance : Coded (Φ.Cm lam Λ))
  letters := (inferInstance : Coded (Φ.share lam Λ).L)
  products := (inferInstance : Coded (Φ.share lam Λ).J)

end Codes

variable (lam : α → ℕ) (h : UQuad e Φ Λ)
include h

/-- Every cut is a set of this form. -/
theorem ptime_target {u : α → Use} {z : ∀ a, (C a).Area → (C a).Chunk} (hu : PTime e u) (hz : PTime e z) (s o) :
    PTime e fun a => (Quad.code (C a) b (u a)).named (σ a) s o (z a) :=
  ptime_named (ptime_quadCode hu) h.sys (.const s) (.const o) hz

@[ptime] theorem uNaming_wordNode : UNaming e fun a => (Φ a).wordNode (lam a) (Λ a) := (h.fall (lam := lam)).wordNode

/-- The opening of the masks, along the names of the wires. -/
theorem uRenaming_along : URenaming e fun a => (Φ a).along (lam a) (Λ a) := by
  have := h.frame
  have := h.frame.codes.area
  refine ⟨h.steps, .lam h.cells ((h.pull _ ptree_ext).cell .var), ?_, ?_, ?_, fun i => ?_⟩
  · exact ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (by ptime) (by dsimp only [Quad.Frame.along]; ptime) ..
  · exact ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (by ptime) (by dsimp only [Quad.Frame.along]; ptime) ..
  · exact ptime_target (h.pull _ ptree_ext) (by ptime) (by dsimp only [Quad.Frame.along]; ptime) ..
  · exact ptime_target (h.pull _ ((ptree_ext.pull _ ptree_ext).pull _ ptree_ext)) (by ptime)
      (by dsimp only [Quad.Frame.along, Quad.Frame.padName]; ptime) ..

/-- The debts, which are copied twice. -/
theorem uPairs_debts : UPairs e fun a => ((Φ a).windows (lam a) (Λ a)).debts.pairs ((Φ a).opening (lam a) (Λ a)) := by
  have h' {ι : α → Type} [∀ a, Coded (ι a)] := h.pull _ (ptree_ext (e := e) (ι := ι))
  have comps := h.cm (lam := lam)
  have left := (h.debts (lam := lam)).prod (comps.prod comps)
  have right := (h.debts (lam := lam)).prod comps
  refine ⟨h.debts, .lam left PTime.var.fst, .lam right PTime.var.fst,
    .lam left (.inter (h'.debt PTime.var.fst PTime.var.snd.fst) ?_), .lam right ?_⟩
  · exact h'.along PTime.var.fst.fst (h'.frame.wireBits h'.wordCm PTime.var.fst.snd) PTime.var.snd.snd (.const 0)
  · exact h'.along PTime.var.fst.fst (h'.frame.wireBits h'.wordCm PTime.var.fst.snd) PTime.var.snd (.const 1)

theorem uPlan_first : UPlan e fun a => ((Φ a).joining (lam a) (Λ a)).first := by
  have := h.frame
  have := h.frame.codes.area
  refine ⟨ptime_target (h.pull _ ptree_ext) (.const _) ?_ .., ptime_target (h.pull _ ptree_ext) (.const _) ?_ ..,
    ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (.const _) ?_ ..,
    ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (.const _) ?_ ..⟩ <;>
  dsimp only [Joining.first, Quad.Frame.joining, Quad.Frame.padName] <;> ptime

theorem uPairs_next : UPairs e fun a => ((Φ a).joining (lam a) (Λ a)).first.next := by
  have h' {ι : α → Type} [∀ a, Coded (ι a)] := h.pull _ (ptree_ext (e := e) (ι := ι))
  have all := (h.debts (lam := lam)).prod (h.cm (lam := lam))
  refine ⟨h.debts, .lam all PTime.var.fst, .lam all PTime.var.fst, .lam all ?_, .lam all ?_⟩ <;>
  exact h'.pair .empty (.const Use.join) (h'.frame.name (h'.frame.wordDebt h'.wordCm) PTime.var.fst) PTime.var.snd
    (.const _)

theorem uPlan_second : UPlan e fun a => ((Φ a).joining (lam a) (Λ a)).second := by
  have := h.frame
  have := uPairs_next lam h
  refine ⟨ptime_target (h.pull _ ptree_ext) (by ptime) ?_ .., ptime_target (h.pull _ ptree_ext) (by ptime) ?_ ..,
    ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (by ptime) ?_ ..,
    ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (by ptime) ?_ ..⟩ <;>
  dsimp only [Joining.second, Quad.Frame.joining, Quad.Frame.padName] <;> ptime

/-- The products of the sharing, which are copied once. -/
theorem uPairs_sides : UPairs e fun a => ((Φ a).share (lam a) (Λ a)).toShare.sides :=
  have τ := h.share (lam := lam)
  ⟨τ.prods, .lam τ.prods .var, .lam τ.prods .var, .lam τ.prods (τ.win.unlam.app _ _ (.const _)),
    .lam τ.prods (τ.win.unlam.app _ _ (.const _))⟩

theorem uPlan_sides : UPlan e fun a => (Φ a).sides (lam a) (Λ a) := by
  have := h.frame
  have := h.share (lam := lam)
  refine ⟨ptime_target (h.pull _ ptree_ext) (.const _) ?_ .., ptime_target (h.pull _ ptree_ext) (.const _) ?_ ..,
    ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (.const _) ?_ ..,
    ptime_target (h.pull _ (ptree_ext.pull _ ptree_ext)) (.const _) ?_ ..⟩ <;> dsimp only [Quad.Frame.sides] <;> ptime

/-! ## The spaces of the words -/

variable (hZ : Unif.Listed e fun a => X a → F2)
include hZ

/-- The space of a word is spanned by the tables on the windows of its short terms, which can be listed. -/
theorem uSpan_short (o) : USpan e fun a => span ((Φ a).Short (σ a) o) := by
  have points := listed_coordinates hZ
  have window : PTime (ext e fun a => Fin (Φ a).len → (C a).Chunk) fun c => ((Φ c.1).terms (σ c.1) o).window c.2 :=
    ((h.pull _ ptree_ext).terms o).window (by ptime) .var
  refine (USpan.iSup (U := fun a c => Bl (((Φ a).terms (σ a) o).window c)) h.frame.names (by ptime)).congr fun a => ?_
  have : Nonempty (C a).Chunk := ⟨(Φ a).tag false⟩
  rw [Listing.iSup_window, Quad.Frame.space_terms]
  exact (sup_eq_left.2 (Bl_le_span ⟨∅, .empty, Finset.subset_univ _⟩)).symm

/-- For the space of a cofactor, its letter is recognized by comparing it with each of the boundedly many letters. -/
theorem uSpan_cofactor :
    USpan (ext e fun a => ((Φ a).setting (lam a) (Λ a)).Letter) fun l => ((Φ l.1).setting (lam l.1) (Λ l.1)).Ξ l.2 := by
  let name (a) (t : Letter b) : ((Φ a).setting (lam a) (Λ a)).Letter := (Φ a).letterEquiv (lam a) (Λ a) t
  have names : PTime e name := .pi_const fun
    | .inl t => PTime.inl (.const t)
    | .inr (.inl t) => PTime.inr (.inl (.const t))
    | .inr (.inr (.inl t)) => PTime.inr (.inr (.inl (ptime_letters b _ _ t)))
    | .inr (.inr (.inr t)) => PTime.inr (.inr (.inr (.const t)))
  obtain ⟨t, ht, found⟩ := PDec.exists_ptime (e := ext e fun a => ((Φ a).setting (lam a) (Λ a)).Letter)
    (p := fun l t => name l.1 t = l.2) (.const (Letter b)) (.eq (names.weaken.weaken.app _ _ .var) PTime.var.weaken)
    fun l => ⟨_, Equiv.apply_symm_apply ..⟩
  choose gens hgens eq using uSpan_short h hZ
  have all : PTime e fun a (t : Letter b) => gens (some (.inr t, 1)) a := .pi_const fun _ => hgens _
  refine ⟨fun l => gens (some (.inr (t l), 1)) l.1, all.weaken.app _ _ ht, fun l => ?_⟩
  dsimp only
  rw [(Equiv.eq_symm_apply _).2 (found l)]
  exact eq ..

/-- **The setting of a computed frame is computed.** -/
theorem uSetting : USetting e fun a => (Φ a).setting (lam a) (Λ a) := by
  have τ := h.share (lam := lam)
  have opening := (uRenaming_along lam h).board h.tree (ptime_cellSigns .var)
    fun a => (Φ a).wireBits ((Φ a).wordCm (lam a) (Λ a))
  have ⟨norm, normPosts⟩ := uBoard_twice (fun a => ((Φ a).joining (lam a) (Λ a)).first)
    (fun a => ((Φ a).joining (lam a) (Λ a)).second) (uPairs_debts lam h) (uPairs_next lam h)
    (ptime_cellSigns PTime.var.fst) (ptime_cellSigns PTime.var.fst)
  have sides := uBoard_plan (uPairs_sides lam h) (fun a => (Φ a).sides (lam a) (Λ a)) τ.kind.unlam
  have letters : Unif.Listed e fun a => ((Φ a).setting (lam a) (Λ a)).Letter :=
    opening.letters.sum (norm.letters.sum (τ.letters.sum sides.letters))
  exact ⟨hZ, h.frame.V, h.frame.Jx, h.cm, τ.letters, (uRenaming_along lam h).D, τ.org, τ.side, .lam h.cm .var,
    .lam h.cm .var, opening, norm, sides, normPosts,
    uPosts_plan (uPairs_sides lam h) fun a => (Φ a).sides (lam a) (Λ a),
    .prod (.subspace (uSpan_short h hZ none) (by ptime)) (.pi letters (.subspace (uSpan_cofactor lam h hZ) (by ptime)))⟩

end NoAdvice
