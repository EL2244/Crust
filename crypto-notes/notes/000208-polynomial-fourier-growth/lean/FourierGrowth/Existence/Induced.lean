import FourierGrowth.Existence.Adjunction
import FourierGrowth.Existence.Tilting
/-!
# The provisional cuts (Section 4.4)

We tentatively give an object the phases that it has after its new variable is forgotten. To cut `E` at `b`, we cut
Res E into a high part `X` and a low part `Y`, and subtract Ind X from `E`. This removes X(-1) as well, which creates
the error `ϑ`. It may also leave a new high part, so we repeat, possibly forever. But the low part eventually stops
changing. From then on the high part drifts away along the complex until the standard t-structure cuts it off.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits Real Set Arrows

variable {C D : Type*}
  [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] {ϑ : ℝ}

/-- **Lemma 4.5, Step 1.** If objects `G k` with phases above b - ϑ are removed one after the other from an object, and
what is left always has phases at most `b`, then eventually nothing is removed. The reason is that the part of `Y k`
above b - ϑ advances less and less in the direction `b`, but never goes backwards. -/
theorem Stability.eventually_isZero {Z : C → ℂ} (P : Stability Z) (pos : 0 < ϑ) (narrow : ϑ < π / 2) {b : ℝ}
    {G Y : ℕ → C} (t : ∀ k, IsExtension (G k) (Y k) (Y (k + 1))) (hG : ∀ k, P.cuts.above (b - ϑ) (G k))
    (hY : ∀ k, P.cuts.atMost b (Y k)) : ∃ k₀, ∀ k, IsZero (G (k₀ + k)) := by
  have step_pos : 0 < P.μ * cos ϑ := mul_pos P.μ_pos (cos_pos_of_mem_Ioo ⟨by linarith, narrow⟩)
  have advances {E} (hE : P.cuts.Between (b - ϑ) b E) (nonzero : ¬ IsZero E) : P.μ * cos ϑ ≤ along b (Z E) :=
    (P.inSector (P.between_iff.1 hE) nonzero).le_along narrow.le pos.le fun _ h => ⟨h.1.le, by linarith [h.2]⟩
  have nonneg {E} (hE : P.cuts.Between (b - ϑ) b E) : 0 ≤ along b (Z E) :=
    P.along_nonneg ⟨P.cuts.above_mono hE.above (by linarith), P.cuts.atMost_mono hE.atMost (by linarith)⟩
  replace hG (k) : P.cuts.Between (b - ϑ) b (G k) := ⟨hG k, (P.cuts.cut b).cocone_low (t k) (hY k) (hY (k + 1))⟩
  choose top rest split h_top h_rest using fun k => P.cuts.truncate_atMost (hY k) (sub_le_self b pos.le)
  have drop (k) : along b (Z (top k)) = along b (Z (G k)) + along b (Z (top (k + 1))) := by
    obtain ⟨U, tU, split'⟩ := (t k).regroup_left (split (k + 1))
    have same : top k ≅ U := (P.cuts.cut (b - ϑ)).truncationIso (split k) split' (h_top k).above (h_rest k)
      (ExtClosed.extension _ tU (hG k).above (h_top (k + 1)).above) (h_rest (k + 1))
    rw [P.additive.congr same, P.additive tU, map_add]
  have decreasing : Antitone fun k => along b (Z (top k)) :=
    antitone_nat_of_succ_le fun k => by linarith [drop k, nonneg (hG k)]
  refine induction_on_size (fun k => along b (Z (top k))) step_pos (motive := fun _ => _) (fun k₀ ih => ?_) 0
  by_cases done : ∀ k, IsZero (G (k₀ + k))
  · exact ⟨k₀, done⟩
  obtain ⟨k, nonzero⟩ := not_forall.1 done
  have later : along b (Z (top (k₀ + k))) ≤ along b (Z (top k₀)) := decreasing (Nat.le_add_right k₀ k)
  exact ih (k₀ + k + 1) (nonneg (h_top _)) (by linarith [drop (k₀ + k), advances (hG _) nonzero])

namespace NewVariable
variable [Arrows C ϑ] [Arrows D ϑ] (V : NewVariable ϑ C D) (P : Stability (Z : C → ℂ)) {b : ℝ} {X : C} {E E' : D}

/-- The class Q(≤ b): the phases are at most `b` after the variable is forgotten. -/
abbrev low (b : ℝ) : ObjectProperty D := (P.cuts.atMost b).inverseImage V.Res

/-- The class Q(> b): there are no maps to Q(≤ b). -/
abbrev high (b : ℝ) : ObjectProperty D := (V.low P b).leftOrthogonal

/-- `E` can be cut at `b`, and the phases of its high part exceed b - ϑ after the variable is forgotten. -/
def CanCut (b : ℝ) (E : D) : Prop :=
  ∃ F L, IsExtension F E L ∧ V.high P b F ∧ V.low P b L ∧ P.cuts.above (b - ϑ) (V.Res.obj F)

/-- A stage of the process: an object `E`, with a truncation X → Res E → Y at `b`. -/
structure Stage (b : ℝ) where
  E : D
  X : C
  Y : C
  triangle : IsExtension X (V.Res.obj E) Y
  high : P.cuts.above b X
  low : P.cuts.atMost b Y

/-- The stage `S'` is obtained from `S` by subtracting Ind X. The low part loses `G`, which is an extension of the new
high part by X(-1), as in (4.3). -/
structure Subtraction (S S' : V.Stage P b) (G : C) : Prop where
  triangle : IsExtension (V.Ind.obj S.X) S.E S'.E
  high : IsExtension ((twist (-1)).obj S.X) G S'.X
  low : IsExtension G S.Y S'.Y

variable {P}

/-- **Lemma 4.5 (a).** -/
theorem Ind_high (hX : P.cuts.above b X) : V.high P b (V.Ind.obj X) :=
  fun _ f low => V.orthogonal_Ind ((P.cuts.cut b).orthogonal hX low) f

theorem shift_low : V.low P (b + π) (E⟦(1 : ℤ)⟧) ↔ V.low P b E :=
  (ExtClosed.congr_iff (P.cuts.atMost _) ((V.Res.commShiftIso (1 : ℤ)).app E)).trans P.cuts.shift_turns.atMost

theorem shift_high (hE : V.high P b E) : V.high P (b + π) (E⟦(1 : ℤ)⟧) := fun T f low =>
  have e := shiftNegShift T (1 : ℤ)
  ((orthogonal_map_iff _).2 fun g => hE g (V.shift_low.1 (ExtClosed.congr _ e.symm low))).congr (.refl _) e f

theorem high_mono {a : ℝ} (hE : V.high P b E) (le : a ≤ b) : V.high P a E :=
  fun _ f low => hE f (P.cuts.atMost_mono low le)

variable (twists : P.Twist) (angle : ϑ ∈ Ioo 0 (π / 5))
include twists angle

/-- **Lemma 4.5 (a).** -/
theorem Ind_low (hX : P.cuts.atMost b X) : V.low P b (V.Ind.obj X) :=
  ExtClosed.extension (P.cuts.atMost b) (V.triangle_Res_Ind X) hX (twists.atMost hX angle.1.le)

/-- **Lemma 4.5 (b).** A map from `E` to a low object `T` vanishes on Ind Res E, so it comes from E^ι(-1)[1]. Repeating
this moves `E` along the complex until it has passed `T`. -/
theorem high_of_Res (hE : P.cuts.above b (V.Res.obj E)) : V.high P b E := by
  intro T f low
  obtain ⟨⟨ν, _⟩, -⟩ := bounded T
  suffices ∀ (k : ℕ) (E : D), standard.IsLE E (ν - 1 + k) → P.cuts.above b (V.Res.obj E) → E ⟂ T by
    obtain ⟨-, N, _⟩ := bounded E
    exact this (N + 1 - ν).toNat E (standard.isLE_of_le E N _ (by omega)) hE f
  intro k
  induction k with
  | zero => exact fun E _ _ f => standard.zero f (ν - 1 + (0 : ℕ)) ν (by omega)
  | succ k ih =>
    intro E le hE
    have := twist_isLE (-1) <| V.isLE_Res.1 <|
      have := V.isLE_Res.2 le
      standard.isLE_of_iso (V.Res_negate E).symm (ν - 1 + (k + 1 : ℕ))
    have turned : P.cuts.above (b - ϑ) (V.Res.obj ((twist (-1)).obj (V.negate.obj E))) :=
      ExtClosed.congr _ (V.Res_twist _ _).symm (twists.above (ExtClosed.congr _ (V.Res_negate E).symm hE))
    refine (V.triangle_Ind_Res E).rotate.orthogonal_left (V.Ind_high hE · low) <|
      ih _ (standard.isLE_shift _ (ν - 1 + (k + 1 : ℕ)) 1 _ (by omega)) ?_
    exact ExtClosed.congr _ ((V.Res.commShiftIso (1 : ℤ)).app _).symm <|
      P.cuts.above_mono (P.cuts.shift_above turned) (by linarith [angle.2, pi_pos])

/-- **Lemma 4.5, Step 2.** If the low part no longer changes, then each step moves the high part along the complex.
Once it has passed the low part, the standard t-structure makes the cut. -/
theorem canCut_of_stable (S : ℕ → V.Stage P b) {G : ℕ → C} (step : ∀ k, V.Subtraction P (S k) (S (k + 1)) (G k))
    (stable : ∀ k, IsZero (G k)) : ∃ k, V.CanCut P b (S k).E := by
  obtain ⟨-, N, first⟩ := bounded (S 0).X
  obtain ⟨⟨ν, second⟩, -⟩ := bounded (S 0).Y
  obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
  have drifts (k : ℕ) : standard.IsLE (S k).X (N - k) ∧ standard.IsGE (S k).Y (ν + 1) := by
    induction k with
    | zero => exact ⟨by simpa using first, second⟩
    | succ k ih =>
      obtain ⟨le, _⟩ := ih
      have := twist_isLE (-1) le
      have := standard.isLE_shift ((twist (-1)).obj (S k).X) (N - k) 1 (N - (k + 1 : ℕ)) (by omega)
      exact ⟨standard.isLE_of_iso ((step k).high.rotate.isoRight (stable k)).symm _,
        standard.isGE_of_iso ((step k).low.isoRight (stable k)) _⟩
  obtain ⟨k, far⟩ : ∃ k : ℕ, N - k ≤ ν := ⟨(N - ν).toNat, by omega⟩
  obtain ⟨_, stays⟩ := drifts k
  obtain ⟨F, L, hF, hL, t : IsExtension F (S k).E L⟩ := standard.exists_triangle (S k).E ν _ rfl
  obtain ⟨isoF, isoL⟩ := (S k).triangle.truncation_unique (t.map V.Res) (standard.isLE_of_le _ _ _ far) stays
    (V.isLE_Res.2 ⟨hF⟩) (V.isGE_Res.2 ⟨hL⟩)
  have above := ExtClosed.congr (P.cuts.above b) isoF (S k).high
  exact ⟨k, F, L, t, V.high_of_Res twists angle above, ExtClosed.congr (P.cuts.atMost b) isoL (S k).low,
    P.cuts.above_mono above (sub_le_self b angle.1.le)⟩

variable [IsTriangulated D]

/-- The process can always go on. -/
theorem exists_subtraction (S : V.Stage P b) : ∃ S' G, V.Subtraction P S S' G ∧ P.cuts.above (b - ϑ) G := by
  obtain ⟨E', t, removed, -⟩ := V.subtract S.triangle
  obtain ⟨X', Y', t', hX', hY'⟩ := (P.cuts.cut b).truncate (V.Res.obj E')
  obtain ⟨G, high, low⟩ := removed.regroup_left t'
  exact ⟨⟨E', X', Y', t', hX', hY'⟩, G, ⟨t, high, low⟩,
    ExtClosed.extension _ high (twists.above S.high) (P.cuts.above_mono hX' (sub_le_self b angle.1.le))⟩

/-- What has been subtracted can be put back into the high part. -/
theorem CanCut.of_subtraction (t : IsExtension (V.Ind.obj X) E E') (hX : P.cuts.above b X) :
    V.CanCut P b E' → V.CanCut P b E := by
  rintro ⟨F, L, t', high, low, error⟩
  obtain ⟨U, tU, tL⟩ := t.regroup_left t'
  refine ⟨U, L, tL, ExtClosed.extension _ tU (V.Ind_high hX) high, low, ExtClosed.extension _ (tU.map V.Res) ?_ error⟩
  exact ExtClosed.extension _ (V.triangle_Res_Ind X) (P.cuts.above_mono hX (sub_le_self b angle.1.le)) (twists.above hX)

/-- **Lemma 4.5 (c).** Every object can be cut. -/
theorem canCut (b : ℝ) (E : D) : V.CanCut P b E := by
  obtain ⟨X, Y, t, hX, hY⟩ := (P.cuts.cut b).truncate (V.Res.obj E)
  choose next G step above using V.exists_subtraction twists angle (b := b)
  let S (k : ℕ) : V.Stage P b := Nat.rec ⟨E, X, Y, t, hX, hY⟩ (fun _ => next) k
  obtain ⟨k₀, stable⟩ := P.eventually_isZero angle.1 (by linarith [angle.2, pi_pos]) (Y := fun k => (S k).Y)
    (fun k => (step (S k)).low) (fun k => above (S k)) fun k => (S k).low
  have back (k) : V.CanCut P b (S k).E → V.CanCut P b E := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (h.of_subtraction V twists angle (step (S k)).triangle (S k).high)
  obtain ⟨k, cut⟩ := V.canCut_of_stable twists angle (fun k => S (k₀ + k)) (fun k => step (S (k₀ + k))) stable
  exact back _ cut

/-- **Lemma 4.5 (c).** The provisional cut at `b`. -/
theorem inducedCut (b : ℝ) : IsTStructure (V.high P b) (V.low P b) :=
  .mk (fun high => V.high_mono (V.shift_high high) (by linarith [pi_pos])) (fun high low f => high f low) fun E =>
    let ⟨F, L, t, high, low, _⟩ := V.canCut twists angle b E
    ⟨F, L, t, high, low⟩

/-- **Lemma 4.5 (d).** The error of the provisional cut is at most `ϑ`. -/
theorem Res_high (hE : V.high P b E) : P.cuts.above (b - ϑ) (V.Res.obj E) := by
  obtain ⟨F, L, t, high, low, error⟩ := V.canCut twists angle b E
  exact ExtClosed.congr _ (V.Res.mapIso ((V.inducedCut twists angle b).isoOfHigh t high low hE)) error

/-- The provisional cuts, with the estimate (4.4) of their error. -/
def induced : RoughCuts (Z : D → ℂ) ϑ where
  above := V.high P
  atMost := V.low P
  cut := V.inducedCut twists angle
  above_mono := V.high_mono
  shift_above := V.shift_high
  shift_atMost := V.shift_low.2
  bounded E := by
    obtain ⟨a, b, above, atMost⟩ := P.cuts.bounded (V.Res.obj E)
    exact ⟨a, b, V.high_of_Res twists angle above, atMost⟩
  additive := Z_additive
  ϑ_pos := angle.1
  ϑ_small := angle.2
  μ := P.μ
  μ_pos := P.μ_pos
  inSector {_ _ E} hE nonzero := V.Z_Res E ▸
    P.inSector (P.between_iff.1 ⟨V.Res_high twists angle hE.above, hE.atMost⟩) (mt V.isZero_of_Res nonzero)

theorem induced_twist (k : ℤ) : (V.induced twists angle).TurnedBy (twist k) (k * ϑ) :=
  .of_atMost (.of_isTriangulated _) <|
    (ExtClosed.congr_iff (P.cuts.atMost _) (V.Res_twist k _)).trans (twists.turns k).atMost

theorem induced_negate : (V.induced twists angle).TurnedBy V.negate 0 :=
  .of_atMost (.of_isTriangulated _) fun {b E} => by
    rw [add_zero]
    exact ExtClosed.congr_iff (P.cuts.atMost b) (V.Res_negate E)

end NewVariable

end FourierGrowth
