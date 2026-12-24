import ThreeXors.IndependentFactors.CopyAndOpen.OpeningsFromPads
import ThreeXors.IndependentFactors.Share.FromPadsAndRows
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ToolsFromCodes

/-! # Realizing the gadgets

A form of Lemma 25.19: pads and pseudorandom rows (`Laws`) realize the five gadgets. The advantage grows by a factor `M
^ 8`, where `M` bounds the index sets (`Laws.holds`). The last theorem counts the aggregates. -/

noncomputable section

namespace Pke.IndependentFactors.Lane.Coding

open Pke.Keys Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {g : Geo X} {σ : System Nd C X}
  (κ : Coding g σ)

/-- What the gadgets need at `(s, ε)`: pads on the whole and the truncated tree, and for the sharing of each sort, pads
and pseudorandom rows at every stage. -/
structure Laws (s : ℕ) (ε : ℝ) : Prop where
  full : ∃ idx size, κ.full.Holds idx size s ε
  upper : ∃ idx size, κ.upper.Holds idx size s ε
  fall : ∀ t, ∃ idx size, (κ.fall t).full.Holds idx size s ε
  rows : ∀ t, ∃ idx, ∀ b < κ.b, Fintype.card ((κ.fall t).Row b) + Fintype.card ((κ.fall t).Col b) + 1 ≤ 2 ^ idx ∧
    ∀ D Sg S, Disjoint D Sg → (rows ((κ.fall t).cut b) (κ.fall t).V (κ.fall t).Jx D Sg S).Holds idx s ε

/-- Truncating the tree leaves at most as many indices as the whole tree has. -/
theorem card_node_le (e : ℕ) : Fintype.card (σ.padTree κ.J e κ.lam).Node ≤ Fintype.card (Nd × κ.J) :=
  Fintype.card_le_of_injective κ.forget fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- A form of Lemma 25.19: all five gadgets are secure, where `M` bounds the numbers of bit strings, indices of pads,
stages, sorts and names of shares. -/
theorem Laws.holds {s M : ℕ} {ε : ℝ} (h : κ.Laws s ε) (hε : 0 ≤ ε) (two : 2 ≤ M) (m : 3 ^ κ.m ≤ M)
    (nodes : Fintype.card (Nd × κ.J) ≤ M) (b : κ.b ≤ M) (sorts : Fintype.card κ.Sr ≤ M)
    (words : ∀ t, Fintype.card C.Chunk ^ (κ.fall t).width κ.b κ.l ≤ M) :
    κ.setting.opening.Holds s (M ^ 8 * ε) ∧ κ.setting.norm.Holds s (M ^ 8 * ε) ∧
      κ.setting.second.Holds s (M ^ 8 * ε) ∧ κ.setting.share.Holds (fun _ _ => True) s (M ^ 8 * ε) ∧
      κ.setting.third.Holds s (M ^ 8 * ε) := by
  obtain ⟨_, _, full⟩ := h.full
  obtain ⟨_, _, upper⟩ := h.upper
  have loss {n : ℕ} {δ : ℝ} (le : n ≤ M ^ 8) (eq : δ = n * ε) : δ ≤ M ^ 8 * ε := by
    rw [eq]
    gcongr
    exact_mod_cast le
  have pos : 0 < M := by omega
  -- a copy loses `2 * ε` for each component, and there are at most `M ^ 2` components
  have comps : Fintype.card (κ.full.Node × κ.full.Node) ≤ M ^ 2 := by
    rw [Fintype.card_prod, sq]
    exact Nat.mul_le_mul ((κ.card_node_le _).trans nodes) ((κ.card_node_le _).trans nodes)
  have copy : 2 * M ^ 2 ≤ M ^ 8 :=
    calc _ ≤ M * M ^ 2 := by gcongr
      _ = M ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  -- (G1) loses that much for each bit string
  have opening : κ.opening.Holds s (M ^ 8 * ε) := by
    refine (Open.Holds.glue (ο := fun t => (κ.chain t).opening κ.bits) (fun _ => .refl _)
      fun t => (κ.chain t).holds full κ.bits).mono le_rfl
      (loss (n := 1 + 3 ^ κ.m * (2 * Fintype.card (κ.full.Node × κ.full.Node))) ?_ (by push_cast; ring))
    calc _ ≤ M ^ 4 + M * (M * M ^ 2) := by
          gcongr
          exact Nat.one_le_pow _ _ pos
      _ = 2 * M ^ 4 := by ring
      _ ≤ M * M ^ 4 := by gcongr
      _ = M ^ 5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  -- (G2) and (G3)
  have norm : κ.norm.copy.Holds s (M ^ 8 * ε) :=
    (κ.norm.holds full (fun _ => (card_fiber_fst _).trans ((Fintype.card_congr (Equiv.punitProd _)).trans_le comps))
      fun _ => (card_fiber_fst _).trans comps).mono le_rfl (loss copy (by push_cast; ring))
  have second : κ.second.copy.Holds s (M ^ 8 * ε) :=
    (κ.second.holds upper (fun _ => (card_fiber_fst _).trans comps) fun _ => (card_fiber_fst _).trans comps).mono le_rfl
      (loss copy (by push_cast; ring))
  -- (G4), for one sort and then for all sorts together
  have fall (t) : (κ.listed t).toShare.Holds (fun _ _ => True) s (3 * M * M ^ 2 * (ε + ε)) := by
    obtain ⟨_, _, pad⟩ := h.fall t
    obtain ⟨_, rows⟩ := h.rows t
    refine ((κ.fall t).holds_fall _ _ hε hε pad (fun b hb => (rows b hb).2) fun b hb => (rows b hb).1).mono
      (fun _ _ => id) le_rfl ?_
    gcongr
    exact_mod_cast words t
  have share : κ.share.Holds (fun _ _ => True) s (M ^ 8 * ε) := by
    refine (Share.Holds.glue fall).mono (fun _ _ => id) le_rfl
      (loss (n := Fintype.card κ.Sr * (6 * M ^ 3)) ?_ (by push_cast; ring))
    calc _ ≤ M * (M ^ 3 * M ^ 3) := by
          gcongr
          exact le_trans (by omega) (Nat.pow_le_pow_left two 3)
      _ = M ^ 7 := by ring
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  -- in (G5) each origin has a single component on each side
  have one (j : κ.share.J) (_ : Fintype {i // i = j}) : Fintype.card {i // i = j} ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.2 inferInstance
  have third : κ.third.copy.Holds s (M ^ 8 * ε) :=
    (κ.third.holds upper (fun j => one j _) fun j => one j _).mono le_rfl
      (loss (two.trans (Nat.le_self_pow (by omega) M)) (by push_cast; ring))
  exact ⟨opening, norm, second, share, third⟩

/-- A form of Lemma 25.20(a): the number of aggregates depends only on the numbers of sorts, classes, frames and
stages. -/
theorem card_letter_le : Fintype.card κ.setting.Letter ≤
    Fintype.card κ.Sr * (4 + 2 + (1 + 8 * κ.b) + 6 * (κ.b + 1)) + 2 * Fintype.card κ.Cl + 3 * Fintype.card g.G := by
  have opening : Fintype.card κ.opening.L = Fintype.card κ.Sr * 4 :=
    (Fintype.card_congr (Equiv.sigmaEquivProd κ.Sr (Unit × Bool ⊕ Unit × Bool))).trans (by simp)
  have share : Fintype.card κ.share.L ≤ Fintype.card κ.Sr * (1 + 8 * κ.b) :=
    Fintype.card_sigma.trans_le (Finset.sum_le_card_nsmul _ _ _
      fun t _ => ((κ.fall t).card_aggregates_fall (Cl := Unit) ..).trans_eq (by rw [Fintype.card_unique]))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ZMod.card, opening]
  refine (by gcongr : _ ≤ _ + (_ + (_ + (Fintype.card κ.Sr * (1 + 8 * κ.b) + _)))).trans_eq ?_
  ring

end Pke.IndependentFactors.Lane.Coding
