import AnyHardCode.Exponential.Cycle.Ends
import AnyHardCode.Exponential.Layouts.Main
import AnyHardCode.Exponential.Layouts.Setting

/-! # The two ends of the derivation for a layout

For an active layout, Bob can read the last line. For a layout that hides, the eavesdropper cannot read the first. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Equiv.Perm
open Setting (goodCycle)

/-- Masking by a group that acts through a homomorphism is masking by its image. -/
theorem Masking.draw_map {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G'] (H : Masking G) (φ : G →* G') :
    H.draw.map φ = Masking.draw (Subgroup.map φ H) :=
  have uniform : law (φ.subgroupMap H) = unif _ := law_of_surjective (φ.subgroupMap H).toAdditive (φ.subgroupMap_surjective H)
  congrArg (Law.map · Subtype.val) uniform

namespace Layout
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Coded F] {c n y cap ℓ : ℕ} {L : Layout F n y} {valid : L.Valid cap}
  {R : Frame F c n y cap} {x : Code F n}

theorem lift_goodCycle {w : (L.setting valid R x).W} (real : w ∈ (L.setting valid R x).real) :
    L.lift (ofSubtype (p := (· ∈ L.named)) (goodCycle _ w)) = L.cycle (L.anchor 0) (L.anchor 1) w.1 := by
  rw [goodCycle, threeCycle_rotate (Setting.mem_real.1 real).1 (Setting.mem_real.1 real).2 (by simp)]
  exact congrArg L.lift ((map_mul _ _ _).trans (congrArg₂ _ (ofSubtype_swap_eq ..) (ofSubtype_swap_eq ..)))

/-- A mask that fixes all the points is its permutation of the names, up to a mask on the free columns. Bob's test
ignores those. -/
theorem resembles_iff_of_fits {g} {a : L.Masks} (h : (L.setting valid R x).Fits g Finset.univ Finset.univ.diag a) :
    Resembles ℓ L.free x (L.toMask valid a • x) ↔ Resembles ℓ L.free x (L.lift (ofSubtype (p := (· ∈ L.named)) g) • x) := by
  obtain rfl : a.1 = g := Equiv.ext fun w => h.1 w (Finset.mem_univ _)
  have points : a.2.1 = 1 := Subtype.ext <| eq_of_smul_eq_smul fun s : Point F n =>
    ((Setting.fits_diag.1 h).2 s (Finset.mem_univ _)).trans (one_smul (Mask F n) s).symm
  have parts : L.toMask valid a = a.2.2.1 * L.lift (ofSubtype a.1) := by
    conv_lhs => rw [show a = (1, 1, a.2.2) * (a.1, 1, 1) by ext : 2 <;> simp [points], map_mul]
    simp [toMask]
  rw [parts, mul_smul, resembles_smul_iff a.2.2.2]

/-- **For an active layout, Bob's test reads the last line.** -/
theorem Active.refutes (active : L.Active ℓ cap x) (R : Frame F c n y cap) :
    (L.setting active.1 R x).Refutes (Resembles ℓ L.free x) where
  accepts _ h := (resembles_iff_of_fits h).2 (by erw [map_one, map_one, one_smul]; exact .refl x)
  rejects _ h passes := active.2 <| by
    have := (resembles_iff_of_fits h).1 passes
    rwa [lift_goodCycle (by simp)] at this

variable {S : ℕ} {γ : ℝ} {T : Word → ℝ}

omit [DecidableEq F] in
/-- The letters look alike under any group of masks that fixes no more than the names and the column `p`. -/
theorem SeemsTwin.alike {i : Fin n} (twin : L.SeemsTwin x S γ i) (H : Masking L.Masks) (p : Fin n)
    (large : ∀ a : L.Masks, a.1 = 1 → (∀ s : Point F n, s.1 = p → a.2.1.1 • s = s) → a ∈ H) :
    Alike S γ (H.draw.map (L.toMask valid · • x))
      (H.draw.map (L.toMask valid · • L.cycle (L.anchor 0) (L.anchor 1) i • x)) := by
  have copy (z : Code F n) : H.draw.map (L.toMask valid · • z) = masked (Subgroup.map (L.toMask valid) H) z :=
    congrArg (Law.map · (· • z)) (H.draw_map (L.toMask valid))
  rw [copy, copy]
  refine twin p _ (fun g free => ⟨(1, 1, ⟨g, free⟩), ?_, by simp [toMask]⟩)
    fun g rest => ⟨(1, ⟨g, Mask.on_le_on (Finset.erase_subset _ _) rest⟩, 1), ?_, by simp [toMask]⟩
  · exact large _ rfl fun s _ => one_smul (Mask F n) s
  · exact large _ rfl fun s column => Mask.mem_on.1 rest s (by simp [column])

theorem SeemsTwin.hides {w : (L.setting valid R x).W} (twin : L.SeemsTwin x S γ w.1) (real : w ∈ (L.setting valid R x).real)
    (nonneg : 0 ≤ γ) (blind : ∀ μ ν : Law (Code F n), Alike S γ μ ν → Blind T γ μ ν) (s : (L.setting valid R x).P) (B)
    (one : B ⊆ {s}) : ((L.setting valid R x).good w B).Hides T (2 * γ) := by
  let 𝒮 := L.setting valid R x
  let a : L.Masks := (goodCycle 𝒮 w, 1)
  have fits : 𝒮.Fits (goodCycle 𝒮 w) Finset.univ B.diag a :=
    Setting.fits_diag.2 ⟨fun _ _ => rfl, fun (t : Point F n) _ => one_smul (Mask F n) t⟩
  have cycle : L.toMask valid a = L.cycle (L.anchor 0) (L.anchor 1) w.1 :=
    ((congrArg (_ * ·) (mul_one 1)).trans (mul_one _)).trans (lift_goodCycle real)
  have alike := twin.alike (valid := valid) (𝒮.coset (goodCycle 𝒮 w) Finset.univ B.diag).group s.1 fun b names points =>
    𝒮.mem_group_diag.2 ⟨fun v _ => congrArg (fun σ : Perm L.named => σ (goodCycle 𝒮 w v)) names,
      fun t mem => points t (congrArg Prod.fst (Finset.mem_singleton.1 (one mem)))⟩
  rw [← cycle] at alike
  exact fits.hides nonneg (blind _ _ alike)

/-- A bound on the number of inputs of the gates of the first line. -/
def fanIn (F : Type) [Field F] [Fintype F] [DecidableEq F] (n y : ℕ) : ℕ := 13 + y + n + n * Fintype.card Fˣ

/-- **The first line of a layout that hides.** -/
theorem Hides.stage (h : L.Hides x S γ) (nonneg : 0 ≤ γ) (blind : ∀ μ ν : Law (Code F n), Alike S γ μ ν → Blind T γ μ ν) :
    ((L.setting valid R x).stage ∅).Hides T (8 * fanIn F n y ^ 2 * γ) := by
  let 𝒮 := L.setting valid R x
  refine (𝒮.hides_stage (N := fanIn F n y) (ε := 2 * γ) (by positivity) ?_ (fun a real => ?_) fun C => ?_).mono (by linarith)
  · have cells : Fintype.card (Cell 𝒮.h 𝒮.logH) = y := (Fintype.card_congr R.number).trans (Fintype.card_fin y)
    have names : Fintype.card 𝒮.W ≤ n := (Fintype.card_coe L.named).trans_le (by simpa using L.named.card_le_univ)
    have points : Fintype.card 𝒮.P = n * Fintype.card Fˣ := (Fintype.card_prod (Fin n) Fˣ).trans (by simp)
    unfold fanIn
    omega
  · have twin := h.anchors _ (Anchor.index.injective.ne (real true)) (Anchor.index.injective.ne (real false))
    exact SeemsTwin.hides (w := 𝒮.anchor a) twin (by simp [𝒮, real]) nonneg blind
  · obtain ⟨i, mem, twin⟩ := h.cells (R.number C)
    let o : 𝒮.Opt C := ⟨⟨i, L.mem_named.2 (.inr ⟨_, mem⟩)⟩, ((L.hasRole_iff valid R _ _).1 (.inr ⟨C, rfl, mem⟩)).symm⟩
    exact ⟨o, SeemsTwin.hides (w := o.1) twin (Setting.mem_real.2 ⟨Setting.option_ne_anchor _ o, Setting.option_ne_anchor _ o⟩)
      nonneg blind ((i, 1) : Point F n) ∅ (Finset.empty_subset _)⟩

end Layout

end AnyHardCode
