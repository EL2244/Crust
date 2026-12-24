import AESIndependence.AnySBox.Forms
import AESIndependence.Angles.Orbits
import AESIndependence.Blocks.Shears
import Shared.Probability.Part

/-!
# Lemma 8.3 for the linear maps of the words

Let `f` be fixed by the group `K` that applies any invertible linear map to each word of a column. If `f` is almost
fixed by some maps `x ↦ x + h x`, then it is almost fixed by their conjugates under `K`, and so by the larger group over
which these are spread. `Covers` names this relation between two sets of functions `h`. To establish it, we hold the
maps of all words but one, and bound the probability that a character escapes as the last one varies.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Equiv Function

variable {V ι F : Type} [AddCommGroup V] [Field F]

/-- The group that the maps `x ↦ x + h x` with `h ∈ B` generate. -/
def adding (B : Set (V → V)) : Subgroup (Perm V) := Subgroup.closure {g | ∃ h ∈ B, ∀ x, g x = x + h x}

theorem mem_adding {B : Set (V → V)} {g : Perm V} {h : V → V} (hB : h ∈ B) (e : ∀ x, g x = x + h x) : g ∈ adding B :=
  Subgroup.subset_closure ⟨h, hB, e⟩

theorem adding_le {B : Set (V → V)} {X : Subgroup (Perm V)} (h : ∀ h ∈ B, ∀ g : Perm V, (∀ x, g x = x + h x) → g ∈ X) :
    adding B ≤ X :=
  (Subgroup.closure_le _).2 fun g ⟨_, hB, e⟩ => h _ hB g e

/-- `h` takes its values in `U` and does not change along `U`. For one `U`, the maps `x ↦ x + h x` are commuting
involutions. -/
def IsShear (U : Set V) (h : V → V) : Prop := (∀ x, h x ∈ U) ∧ ∀ x, ∀ u ∈ U, h (x + u) = h x

theorem exists_involutions [Module (ZMod 2) V] (U : Set V) :
    ∃ N : Involutions (Submodule.span (ZMod 2) {h | IsShear U h}) (Perm V), ∀ h x, N h x = x + h.1 x := by
  have along {h} (hh : h ∈ Submodule.span (ZMod 2) {h | IsShear U h}) (x u) (hu : u ∈ U) : h (x + u) = h x := by
    induction hh using Submodule.span_induction with
    | mem h hh => exact hh.2 x u hu
    | zero => rfl
    | add _ _ _ _ e e' => exact congrArg₂ (· + ·) e e'
    | smul c _ _ e => exact congrArg (c • ·) e
  have ignores (h h' : Submodule.span (ZMod 2) {h | IsShear U h}) (x y : V) : h.1 (x + h'.1 y) = h.1 x := by
    obtain ⟨h', hh'⟩ := h'
    dsimp only
    induction hh' using Submodule.span_induction generalizing x with
    | mem h' hh' => exact along h.2 x _ (hh'.1 y)
    | zero => simp
    | add _ _ _ _ e e' => rw [Pi.add_apply, ← add_assoc, e', e]
    | smul c _ _ e => rcases Binary.bit_cases c with rfl | rfl <;> simp [e]
  refine ⟨⟨fun h => Involutive.toPerm (fun x => x + h.1 x) fun x => by simp only [ignores, Binary.add_cancel],
    fun h h' => Equiv.ext fun x => ?_, ZModModule.add_self⟩, fun _ _ => rfl⟩
  show x + (h.1 x + h'.1 x) = x + h'.1 x + h.1 (x + h'.1 x)
  rw [ignores, add_comm (h.1 x), add_assoc]

variable (ι F) in
/-- The group `K`, which applies an invertible linear map to the bits of each word. -/
abbrev wordwise : Subgroup (Perm (ι → F)) := each ι (linearGroup F)

theorem wordwise_le_linearGroup : wordwise ι F ≤ linearGroup (ι → F) := fun _ h => by
  obtain ⟨g, hg, rfl⟩ := mem_each.1 h
  exact fun x y => funext fun i => hg i (x i) (y i)

theorem linear_zero {g : Perm V} (h : g ∈ linearGroup V) : g 0 = 0 := (AddMonoidHom.mk' g h).map_zero

theorem linear_smul [Module (ZMod 2) V] {g : Perm V} (h : g ∈ linearGroup V) (c : ZMod 2) (x : V) :
    g (c • x) = c • g x :=
  ZMod.map_smul (AddMonoidHom.mk' g h) c x

/-- The character `χ` is trivial on the conjugate of `B` by the maps `g i` of the words. -/
def Escapes (U : Set (ι → F)) (B : Set ((ι → F) → ι → F)) (χ : Character ((ι → F) → ι → F)) (g : ι → Perm F) : Prop :=
  ∀ h, IsShear U h → ∀ h₀ ∈ B, (∀ x i, g i (h x i) = h₀ (layer g x) i) → χ h = 0

variable [Fintype ι] [DecidableEq ι] [Fintype F] {B₀ B B' : Set ((ι → F) → ι → F)} {c c' p : ℝ}

/-- A vector that `K` fixes is at least `c` times as far from being fixed by `B₀` as from being fixed by `B`, in squared
distance. -/
def Covers (B₀ B : Set ((ι → F) → ι → F)) (c : ℝ) : Prop :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Perm (ι → F)) E) (f : E),
    ρ.Fixed (wordwise ι F) f → c * ‖f - ρ.avg (adding B) f‖ ^ 2 ≤ ‖f - ρ.avg (adding B₀) f‖ ^ 2

namespace Covers

theorem mono (h : Covers B₀ B c) (hc : c' ≤ c) : Covers B₀ B c' := fun _ _ _ ρ f hf =>
  (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (h ρ f hf)

theorem trans (h : Covers B₀ B c) (h' : Covers B B' c') (hc : 0 ≤ c) : Covers B₀ B' (c * c') := fun _ _ _ ρ f hf => by
  linarith [h ρ f hf, mul_le_mul_of_nonneg_left (h' ρ f hf) hc]

theorem le_sup (h : Covers B₀ B c) (hc : 0 < c) : adding B ≤ wordwise ι F ⊔ adding B₀ := le_of_fixed fun ρ f hf => by
  have close := h ρ f (OrthRep.fixed_sup.1 hf).1
  rw [(OrthRep.fixed_sup.1 hf).2.avg_eq, sub_self, norm_zero] at close
  refine ρ.avg_eq_self_iff.1 (by_contra fun ne => ?_)
  linarith [mul_pos hc (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm ne))) 2)]

/-- **Lemma 8.3**, when word `i` is conjugated by `g i γ` for a uniform `γ`, independently of the other words. -/
theorem of_escape [Module (ZMod 2) F] {Γ : Type} [Finite Γ] [Nonempty Γ] (U : Set (ι → F)) (g : ι → Γ → Perm F)
    (linear : ∀ i γ, g i γ ∈ linearGroup F) (shears : ∀ h ∈ B, IsShear U h)
    (escape : ∀ χ : Character ((ι → F) → ι → F), ∀ h ∈ B, χ h ≠ 0 → ∃ j, ∀ γ : ι → Γ,
      ((unif Γ).pr fun δ => Escapes U B₀ χ fun i => g i (update γ j δ i)) ≤ p) : Covers B₀ B (1 - p) := by
  intro E _ _ ρ f hf
  obtain ⟨N, hN⟩ := exists_involutions U
  have mem (γ : ι → Γ) : layer (fun i => g i (γ i)) ∈ wordwise ι F := layer_mem_each fun i => linear i _
  have inside : adding B ≤ N.span {h | h.1 ∈ B} := adding_le fun h hB k e => by
    rw [show k = N ⟨h, Submodule.subset_span (shears h hB)⟩ from Equiv.ext fun x => by rw [e, hN]]
    exact N.mem_span hB
  have bound := ρ.sq_norm_avg_le_of_characters (X := adding B₀) (p := min p 1) N {h | h.1 ∈ B} (unif (ι → Γ))
    (fun γ => layer fun i => g i (γ i)) ?_ fun γ => hf _ (mem γ)
  · refine (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left p 1) 1) (sq_nonneg _)).trans ?_
    rw [(ρ.isProjection _).sq_norm_sub, (ρ.isProjection _).sq_norm_sub]
    linarith [mul_le_mul_of_nonneg_left (ρ.sq_norm_avg_anti inside f) (sub_nonneg.2 (min_le_right p 1))]
  rintro χ ⟨h, hB, ne⟩
  obtain ⟨χ', agrees⟩ := (χ.toZModLinearMap 2).exists_extend
  have value (h : Submodule.span (ZMod 2) {h | IsShear U h}) : χ' h = χ h := DFunLike.congr_fun agrees h
  obtain ⟨j, rare⟩ := escape χ'.toAddMonoidHom h hB fun zero => ne ((value h).symm.trans zero)
  refine le_min ?_ (Law.pr_le_one _ _)
  rw [← law_update (K := fun _ : ι => Γ) j, pr_law, pr_unif_prod]
  refine Law.ex_le_const _ fun γ => (Law.pr_mono _ fun δ trivial k shear k₀ hk₀ conj => ?_).trans (rare γ)
  refine (value ⟨k, Submodule.subset_span shear⟩).trans (trivial _ (mem_adding hk₀ fun x => ?_))
  obtain ⟨x, rfl⟩ := (layer fun i => g i (update γ j δ i)).surjective x
  rw [← Perm.mul_apply, inv_mul_cancel_right, Perm.mul_apply, hN, wordwise_le_linearGroup (mem _)]
  exact congrArg _ (funext (conj x))

end Covers
end AESIndependence.AnySBox
