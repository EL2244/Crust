import ThreeXors.Compression.NoiseSystem.SystemFromNoisePolynomials
import ThreeXors.Compression.NoiseSystem.WindowsOfCoins

/-! # A noise system from noise designs

The proof of Theorem 28.1, given invariance under shifts. Noise designs for the four base data satisfy the conditions of
Proposition 13.16 (`layout`), and two more designs give the coins. This yields a secure noise system (`hasBlockSystem`).
`SecureSystemFromInvariance` repeats the last step with running times. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise Ground

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

/-- The conclusion of Theorem 27.20(b) for a configuration. Any two noise designs of different sheets are invariant
under shifts, in both orders, with at most `P` aggregates. The designs have the bound `L₀` for levels, `nLeg` indices
for names and `nH` for helper names. -/
def World.Shifts (w : World Nd C X) (L₀ nLeg nH P s : ℕ) (ε : ℝ) : Prop :=
  ∀ N : Bool → Sys w, (∀ c, (N c).me = c ∧ (N c).L₀ = L₀ ∧ (N c).nLeg = nLeg ∧ (N c).nH = fun _ => nH) → ∀ c,
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Keys.Sub X), Fintype.card ι ≤ P ∧
      Chart.Shifts V (N !c).chart (N c).chart none s ε

namespace Extras

variable [Finite Nd] {w : World Nd C X} (t : Extras w.ground)

/-- The base datum of the noise `j` on the sheet `c`. -/
noncomputable def base (j : Fin 2) (c : Bool) : Base w.ground := bif c then t.baseB j else t.baseA j

omit [Finite Nd] in
/-- This base datum has the sheet `c`. -/
theorem base_me (j : Fin 2) (c : Bool) : (t.base j c).me = c := by cases c <;> rfl

/-- Step 2: noise designs `N` for the four base data satisfy the conditions of Proposition 13.16. Here Σ is spanned by
the output grids of the sheet 1, Γ by pairs of them and V by the input terms, and U is U_κ. -/
noncomputable def layout (N : Fin 2 → Bool → Sys w) (base : ∀ j c, (N j c).toBase = t.base j c) {L₀ k u a b l p : ℕ}
    (levels : ∀ j c, (N j c).L₀ = L₀) (small : w.Small L₀ k u) (ha : ∀ j c, (N j c).nLeg ≤ (2 ^ u) ^ a)
    (hb : ∀ j c e, (N j c).nH e ≤ (2 ^ u) ^ b) (hl : (2 ^ u) ^ (17 * w.Q k + a + b) ≤ 2 ^ l)
    (meets : w.σ.Meets w.ground.κ (10 * l))
    (dim : Module.finrank F2 w.ground.U * 2 ^ (9 * l) ≤ 2 ^ Fintype.card X)
    (hp : 57 + 2 * planeBound w.p L₀ w.L.nI ≤ p) : Layout X Frame none l p :=
  have me (j c) : (N j c).me = c := (congrArg Base.me (base j c)).trans (t.base_me j c)
  have other (j c) : (N j (!c)).me = !(N j c).me := by rw [me, me]
  have mark_le : (⨆ (φ) (_ : w.ground.Terminal true φ), Bl (w.real φ)) ≤ w.ground.gridSpan 1 := iSup₂_le fun φ hφ =>
    le_spanOf (S := {θ | w.ground.Terminals true 1 θ}) (θ := {φ}) ⟨by simpa, by simp⟩ meet_singleton.subset
  have wide (j c) := Sys.spanned_chart (other j c) (levels j c ▸ small) (ha _ _) (hb _ _) (levels j (!c) ▸ small)
    (ha _ _) (hb _ _) hl meets
  { C := t.part
    mark := ⨆ (φ) (_ : w.ground.Terminal true φ), Bl (w.real φ)
    guess := w.ground.gridSpan 2
    word := w.ground.spanOf (t.words 0)
    thin := w.ground.U
    A j := (N j false).chart
    B j := (N j true).chart
    S_eq j := Sys.space_S.trans (by rw [me])
    one_guess := one_mem_gridSpan
    one_word := one_mem_words
    mark_mul := (mul_le_mul' mark_le mark_le).trans gridSpan_mul
    subst_guess _ hf y := comp_piecewise_mem_spanOf hf _ y
    subst_word _ hf y := comp_piecewise_mem_spanOf hf _ y
    cof j := (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left mark_le _) _) _).trans <|
      (mul_onPart_le j).trans_eq (Sys.space_P.trans (by rw [base]; rfl)).symm
    thin_mul := mul_le_U
    thinA j := Sys.thin (other j false)
    thinB j := Sys.thin (other j true)
    pointedA _ := Sys.pointed _
    pointedB _ := Sys.pointed _
    disjoint j := Sys.H_eq_bot_or (other j false)
    onPart_le j := (t.onPart_eq j).trans_le <|
      Sys.Bl_le_space (s := .P) (o := .set {.lit (t.blindLit j)}) (show _ ∈ Base.PP _ by rw [base]; rfl) Subset.rfl
    leg j i hi := t.onPart_eq j ▸ Sys.Bl_mul_L hi (by rw [base]; rfl)
    wideA j := wide j false
    wideB j := wide j true
    wide_guess := .biSup (small.feasible.of_range Subtype.val fun θ hθ =>
        ⟨⟨θ, feasible_of_word (mem_words_of_terminals (t := t) hθ le_rfl) (by omega)⟩, rfl⟩)
      ((Nat.pow_le_pow_right (Nat.two_pow_pos u) (by omega)).trans hl) fun θ hθ =>
        (feasible_of_word (mem_words_of_terminals (t := t) hθ le_rfl) (by omega)).thick_meet.le_card meets
    card_le j := by
      have planes (c) := (N j c).card_chart_plane_le.trans_eq (congrArg (planeBound _ · _) (levels j c))
      have := planes false
      have := planes true
      rw [card_frame]
      omega
    dim_le := dim }

/-- If invariance under shifts holds for the palette of the noise and for the palette `L` of the coins, then there is a
secure noise system with compression exponent `l`. -/
theorem hasBlockSystem {L : Palette w.p Nd C} {H : HelperCodes C L.Chain} (co : ∀ c v, L.Chain c v → t.Co v)
    (row : H.own (.inr (.inl t.row)) = none) (ids : L.nI = w.L.nI) {L₀ k u a b l P p e s s' : ℕ} {ε : ℝ}
    (shift : w.Shifts L₀ ((2 ^ u) ^ a) ((2 ^ u) ^ b) P s ε)
    (shift' : (w.recode L H).Shifts L₀ ((2 ^ u) ^ a) ((2 ^ u) ^ b) P s ε)
    (small : w.Small L₀ k u) (hl : (2 ^ u) ^ (17 * w.Q k + a + b) ≤ 2 ^ l)
    (names : (2 ^ u) ^ (17 * w.Q k + a + b) ≤ Nat.card (C.Area → C.Chunk)) (meets : w.σ.Meets w.ground.κ (10 * l))
    (dim : Module.finrank F2 w.ground.U * 2 ^ (9 * l) ≤ 2 ^ Fintype.card X)
    (hp : 4 * P + 57 + 2 * planeBound w.p L₀ w.L.nI ≤ p) (hpe : p ≤ 2 ^ e) (he : e + 6 ≤ l)
    (hs : s' + 2 ^ Fintype.card X * (8 * p + 3) ≤ s) : HasBlockSystem p (Fintype.card X + e) l s' (2 * ε) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have wide := (meets .all ∅ (by simp) (by simp)).trans (card_le_univ _)
  -- Take four noise designs for the two noises, and the spaces of the aggregates for each ordered pair.
  choose N base levels legs helpers using fun j c =>
    (t.base j c).exists_sys (nH := fun _ => (2 ^ u) ^ b) small le_rfl (fun _ => le_rfl) names
  choose ι _ V few shifts using fun i : Fin 2 × Bool => shift (N i.1)
    (fun c => ⟨(congrArg Base.me (base _ c)).trans (t.base_me _ c), levels _ c, legs _ c, helpers _ c⟩) i.2
  -- Take two designs with the other palette for the coins, and their aggregates.
  have small' : (w.recode L H).Small L₀ k u := ⟨small.codes, small.nodes, small.consts, ids ▸ small.planes⟩
  choose N' base' levels' legs' helpers' using fun c =>
    ((w.recode L H).coinBase ⟨fun c h => t.not_co_row (co c _ h), row⟩ (le_trans (by omega) t.le_nP) c).exists_sys
      (nH := fun _ => (2 ^ u) ^ b) small' le_rfl (fun _ => le_rfl) names
  obtain ⟨ι', _, V', few', shifts'⟩ :=
    shift' N' (fun c => ⟨congrArg Base.me (base' c), levels' c, legs' c, helpers' c⟩) true
  -- They give the coin maps, with a second seed of at most `p` tables.
  have tables : Fintype.card (ι' ⊕ Frame ⊕ (N' false).chart.Lane) ≤ p := by
    have : _ ≤ planeBound w.p L₀ w.L.nI :=
      (N' false).card_chart_plane_le.trans_eq (congrArg₂ (planeBound _) (levels' false) ids)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod (N' false).chart.Plane, Fintype.card_bool, card_frame]
    omega
  obtain ⟨r, Γ, cols, rows, products, selected, circ, sel, coins⟩ := t.exists_coinMaps co (N' false) (N' true)
    (by rw [base']; rfl) (levels' false ▸ small') (legs' _).le (fun e => (congrFun (helpers' _) e).le) hl meets V'
    tables (hpe.trans (pow (by omega)))
  -- The four families have at most `p` aggregates together, so Proposition 13.16 applies.
  have seeds : Fintype.card (Σ i, ι i) ≤ p := by
    rw [Fintype.card_sigma]
    exact (sum_le_card_nsmul _ _ _ fun i _ => few i).trans (by simp; omega)
  have size : 2 ^ Fintype.card X * p ≤ 2 ^ (Fintype.card X + e) :=
    (Nat.mul_le_mul_left _ hpe).trans_eq (pow_add ..).symm
  obtain ⟨S, secure⟩ := (t.layout N base levels small (fun _ _ => (legs _ _).le)
    (fun _ _ e => (congrFun (helpers _ _) e).le) hl meets dim (p := p) (by omega)).exists_system V Γ seeds hpe he
    (by omega) products selected (fun a x => (circ a x).mono (pow (by omega))) (sel.mono size) tables rows cols size
  refine ⟨X, _, _, _, _, S, by omega, by positivity, by rw [← pow_add, ← pow_add]; exact pow (by omega),
    secure s s' ε (fun j => shifts (j, true)) (fun j => shifts (j, false)) ?_ hs⟩
  -- The coins are secure because their pair of designs is invariant under shifts.
  have := coins s s' ε shifts' (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) hs)
  exact Indist.mono this le_rfl (le_mul_of_one_le_left (Indist.nonneg this) one_le_two)

end Extras

end Pke.IndependentFactors.Noise
