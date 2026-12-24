import ThreeXors.Compression.NoiseSpaces.FewLargeWindows
import ThreeXors.Compression.NoiseSystem.CoinsFromOneRow
import ThreeXors.Compression.NoiseSystem.InputAndGuessSpaces

/-! # The windows of the coins

This file takes the place of Step 3 in the proof of Theorem 28.1. The coins come from a pair of noise designs on the
same set system with another palette, whose colored sources are neutral for the noise. Outside H, a window of their
spaces S and L(l) contains the set of an input term (`Extras.Bl_window_le`). This gives (Large windows), and so the coin
maps. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

/-- The configuration with the same set system and constants, but another palette and other helper codes. -/
abbrev World.recode (w : World Nd C X) (L : Palette w.p Nd C) (H : HelperCodes C L.Chain) : World Nd C X :=
  { w with L := L, codes := H }

/-- The base datum of the coins on the sheet `c`. Its space P consists of the functions of the column. -/
def World.coinBase (w : World Nd C X) {row : C.Plain} (free : w.ground.NeutralSource (.inr (.inl row))) (h : 1 ≤ w.nP)
    (c : Bool) : Base w.ground where
  me := c
  KK := ∅
  PP := {{.lit (.plain true row)}}
  cover P hP K₁ h₁ K₂ h₂ K₃ h₃ := by
    refine ⟨∅, {.lit (.plain true row)}, ?_, .empty, fun a ha => ⟨_, mem_singleton.1 ha, ?_⟩, fun l l' hl hl' => ?_, h⟩
    · rcases hP with rfl | rfl <;> simp_all
    · exact free.neutral rfl
    · rw [Atom.lit.inj (mem_singleton.1 hl), Atom.lit.inj (mem_singleton.1 hl')]
      exact Lit.not_clash_self _

variable {w : World Nd C X}

/-- Each window of S and of L(l) contains the set of a sheet-feasible set of atoms. -/
private theorem exists_sheetFeasible_subset {N : Sys w} {s o} (hs : s = .S ∨ ∃ l, s = .L l) (h : N.IsIdx s o) :
    ∃ θ, w.ground.Real N.me θ ∧ w.meet θ ⊆ N.indexWindow o := by
  rcases hs with rfl | ⟨l, rfl⟩ <;> cases o <;> try exact h.elim
  next φ =>
    exact ⟨{φ}, w.ground.real_terminal _ _ (by simp) fun _ e => mem_singleton.1 e ▸ h, by simp [Sys.indexWindow]⟩
  · exact ⟨_, Sys.real_inside h.1, Sys.meet_inside_subset⟩

/-- A window that contains the set of an input term is large, and the tables blind to it lie in V. -/
theorem Extras.IsInputTerm.Bl_le {t : Extras w.ground} {L : Finset (Lit Nd C)} (h : t.IsInputTerm L) {d : ℕ}
    (hσ : w.σ.Meets w.ground.κ d) {W : Finset X} (hW : w.σ.meet L ⊆ W) :
    Bl W ≤ w.ground.spanOf (t.words 0) ∧ d ≤ #W := by
  have e : w.ground.meet (L.image w.ground.lit) ⊆ W := by
    refine Eq.trans_subset ?_ hW
    rw [Ground.meet, inf_image, System.meet]
    exact inf_congr rfl fun l _ => w.ground.set_lit l
  exact ⟨Ground.le_spanOf (Extras.mem_words_of_isInputTerm h) e, ((Extras.feasible_of_word
    (Extras.mem_words_of_isInputTerm (r := 0) h) (by omega)).thick_meet.mono e).le_card hσ⟩

/-- The set `W` contains a window of the space `s` of the noise design. -/
def Sys.IsWindow (N : Sys w) (s : Spc w.p) (W : Finset X) : Prop := ∃ o, N.IsIdx s o ∧ N.indexWindow o ⊆ W

namespace Extras
variable (t : Extras w.ground) {L : Palette w.p Nd C} {H : HelperCodes C L.Chain} {d : ℕ}
  (meets : w.σ.Meets w.ground.κ d)
include meets

/-- (Large windows) for H: the functions of the column lie in V, and H is large. -/
theorem Bl_rows_le : Bl t.rows ≤ w.ground.spanOf (t.words 0) ∧ d ≤ #t.rows :=
  IsInputTerm.Bl_le (t := t) (.inr (.inl rfl)) meets (System.meet_singleton ..).subset

/-- (Large windows) for the part outside H of a window that contains the set of a term of the coins. -/
private theorem Bl_coinTerm_le {T} (h : t.IsCoinTerm T) {W} (hW : w.σ.meet T ⊆ W) :
    Bl (W ∩ t.rowsᶜ) ≤ w.ground.spanOf (t.words 0) ∧ d ≤ #(W ∩ t.rowsᶜ) :=
  IsInputTerm.Bl_le (.inr (.inr ⟨T, h, rfl⟩)) meets <| by
    rw [insert_eq, System.meet_union, System.meet_singleton, Extras.rows, System.compl_real_plain, inter_comm]
    exact inter_subset_inter_right hW

/-- (Large windows) for the complement of H: the functions of the row lie in V, and the complement is large. -/
theorem Bl_compl_rows_le : Bl t.rowsᶜ ≤ w.ground.spanOf (t.words 0) ∧ d ≤ #t.rowsᶜ :=
  univ_inter t.rowsᶜ ▸ t.Bl_coinTerm_le meets Fresh.empty (subset_univ _)

/-- (Large windows) for the part outside H of a window of S or L(l), in a noise design whose colored sources are those
of the coins. -/
theorem Bl_window_le (co : ∀ c r, L.Chain c r → t.Co r) {A : Sys (w.recode L H)} {s}
    (hs : s = .S ∨ ∃ l, s = .L l) {W} (h : A.IsWindow s W) :
    Bl (W ∩ t.rowsᶜ) ≤ w.ground.spanOf (t.words 0) ∧ d ≤ #(W ∩ t.rowsᶜ) :=
  let ⟨_, ho, le⟩ := h
  let ⟨_, hθ, sub⟩ := exists_sheetFeasible_subset hs ho
  let ⟨_, fresh, sub'⟩ := (w.recode L H).ground.real_term _ _ hθ
  t.Bl_coinTerm_le meets (fresh.mono (fun _ ⟨v, e, h⟩ => ⟨v, e, co _ v h⟩) le_rfl) (sub'.trans (sub.trans le))

omit meets in
/-- The space P of the design for the coins contains the functions of the column. -/
theorem Bl_rows_le_P {A : Sys (w.recode L H)} (rows : {.lit (.plain true t.row)} ∈ A.PP) : Bl t.rows ≤ A.chart.P :=
  Sys.Bl_le_space (s := .P) (o := .set _) rows inf_singleton.subset

end Extras

omit [Fintype X] [DecidableEq X] in
/-- A bound on the number of tables in the second seed also bounds the number of noise products. There are 57 frames. -/
theorem planes_le {A : Chart X Frame} {ι : Type} [Fintype ι] {p : ℕ} (hp : Fintype.card (ι ⊕ Frame ⊕ A.Lane) ≤ p) :
    2 * Fintype.card A.Plane + 57 ≤ p := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod A.Plane, Fintype.card_bool, card_frame] at hp
  omega

/-- Two noise designs for the palette of the coins give coin maps with the bounds that `Layout.exists_system` needs.
They are secure if the pair is invariant under shifts. -/
theorem Extras.exists_coinMaps [Finite Nd] (t : Extras w.ground) {L : Palette w.p Nd C} {H : HelperCodes C L.Chain}
    (co : ∀ c r, L.Chain c r → t.Co r) (A B : Sys (w.recode L H)) (rows : {.lit (.plain true t.row)} ∈ A.PP)
    {k u a b l p : ℕ} (small : (w.recode L H).Small A.L₀ k u) (ha : A.nLeg ≤ (2 ^ u) ^ a)
    (hb : ∀ e, A.nH e ≤ (2 ^ u) ^ b) (hl : (2 ^ u) ^ (17 * w.Q k + a + b) ≤ 2 ^ l)
    (meets : w.σ.Meets w.ground.κ (10 * l)) {ι : Type} [Fintype ι] (V : ι → Keys.Sub X)
    (hp : Fintype.card (ι ⊕ Frame ⊕ A.chart.Lane) ≤ p) (hpl : p ≤ 2 ^ l) :
    ∃ (r : ℕ) (Γ : CoinMaps (w.ground.spanOf (t.words 0)) (ι ⊕ Frame ⊕ A.chart.Lane → Table X) (Fin r → F2)),
      10 * l ≤ #Γ.rows ∧ 2 ^ #Γ.rows * (r + 1) * 2 ^ (10 * l) ≤ 2 ^ (Fintype.card X + 2 * l) ∧
      Fintype.card Γ.Pr ≤ p ∧ (∀ x, 1 / 2 ^ p ≤ (unifOn Γ.seeds).pr fun k => Γ.sel k x = 1) ∧
      (∀ a x, HasCirc (Γ.part a · x) (2 ^ l)) ∧ HasCirc Γ.sel (2 ^ Fintype.card X * p) ∧
      ∀ s s' ε, Chart.Shifts V A.chart B.chart none s ε → s' + 2 ^ Fintype.card X * (p + 1) ≤ s → Γ.Secure s' ε := by
  -- The spaces S and L(l) have at most 2^ℓ windows, which satisfy (Large windows).
  have wide {s} (hs : s = .S ∨ ∃ l, s = .L l) : Spanned (A.space s) l fun W =>
      Bl (W ∩ t.rowsᶜ) ≤ w.ground.spanOf (t.words 0) ∧ 10 * l ≤ #(W ∩ t.rowsᶜ) :=
    .biSup ((small.indices ha hb).of_imp fun _ ho => ⟨s, ho⟩) hl fun o ho =>
      t.Bl_window_le meets co hs ⟨o, ho, Subset.rfl⟩
  -- So they give coin maps, whose bounds are weakened to the parameter `p`.
  obtain ⟨r, Γ, eq, products, short, circ, sel, selected, secure⟩ := BiasedNoise.exists_coinMaps V A.chart B.chart
    (Sys.pointed A) (Sys.pointed B).H_eq (t.Bl_rows_le_P rows) (t.Bl_compl_rows_le meets).1 (t.Bl_rows_le meets).1
    (wide (.inl rfl)) fun l => wide (.inr ⟨_, rfl⟩)
  have planes := planes_le hp
  exact ⟨r, Γ, eq ▸ (t.Bl_rows_le meets).2, eq ▸ rows_short short (t.Bl_compl_rows_le meets).2 (by omega), by omega,
    fun x => le_trans (by gcongr; exact one_le_two) (selected x), circ, sel.mono (by gcongr),
    fun s s' ε h hs => secure s s' ε h (le_trans (by gcongr) hs)⟩

end Pke.IndependentFactors.Noise
