import HyperbolicNonsofic.Hyperbolicity
import HyperbolicNonsofic.NoFiniteQuotients.Divergence
import HyperbolicNonsofic.NoFiniteQuotients.SmallCancellation

/-!
# Gluing two free products along words that hardly overlap

The free products are of copies of a hyperbolic group `E`, and we show that the result is hyperbolic too. By
`Divergence`, it is enough that areas in its Cayley graph are linear. So, given a map to the plane that stretches no
edge, we must write the area that an edge sweeps out as the increment of a function, up to a bounded error. By
`LinearArea`, this can be done separately for the edges of each copy. The sums of the increments along the two sides of
a relation then differ by a bounded amount, which `SmallCancellation` corrects, and after that the functions fit
together.
-/

noncomputable section

namespace HyperbolicNonsofic

open Monoid SimpleGraph

variable {E ι J Q : Type} [Group E] [Group Q]

/-- Along the edges that come from `S`, the increments of `P` are within `C` of the area that `f` sweeps out. -/
def MeasuresArea (f : Q → ℝ × ℝ) (ψ : E →* Q) (S : Set E) (P : Q → ℝ) (C : ℝ) : Prop :=
  ∀ g, ∀ s ∈ S, |P (g * ψ s) - P g - cross (f g) (f (g * ψ s))| ≤ C

/-- For the edges of a hyperbolic subgroup, such a function exists, since it does on each coset. -/
theorem HasLinearArea.exists_measuresArea {S : Set E} (h : HasLinearArea (mulCayley S)) : ∃ C : ℕ,
    ∀ (ψ : E →* Q) (f : Q → ℝ × ℝ), Function.Injective ψ → (∀ g, ∀ s ∈ S, Dist.dist (f g) (f (g * ψ s)) ≤ 1) →
      ∃ P, MeasuresArea f ψ S P C := by
  obtain ⟨C, area⟩ := hasLinearArea_mulCayley_iff.1 h
  refine ⟨C, fun ψ f injective short => ?_⟩
  obtain ⟨r, hr⟩ := exists_coordinate injective
  choose P hP using fun t => area (fun x => f (t * ψ x)) fun x => by simpa [mul_assoc] using short (t * ψ x)
  exact ⟨fun g => P (g * (ψ (r g))⁻¹) (r g), fun g => by simpa [hr, mul_assoc] using hP (g * (ψ (r g))⁻¹) (r g)⟩

/-- The integral of such functions along a short path depends, up to a bounded error, only on its ends. -/
theorem Words.abs_integral_sub_le (w : Words E ι J) {ψ : FreePower E ι →* Q} {f : Q → ℝ × ℝ} {S : Set E}
    {P : ι → Q → ℝ} {C : ℝ} (letters : ∀ j k, w.letter j k ∈ S)
    (short : ∀ i g, ∀ s ∈ S, Dist.dist (f g) (f (g * ψ (FreePower.of i s))) ≤ 1)
    (hP : ∀ i, MeasuresArea f (ψ.comp (FreePower.of i)) S (P i) C) (j : J) (g : Q) (n : ℕ) :
    Dist.dist (f g) (f (g * ψ (w.initial j n))) ≤ n ∧
      |w.integral ψ P j g n - cross (f g) (f (g * ψ (w.initial j n)))| ≤ n * C + n ^ 2 := by
  induction n with
  | zero => simp [initial, integral]
  | succ n ih =>
    simp only [integral, Finset.sum_range_succ, initial, map_mul, ← mul_assoc] at ih ⊢
    generalize g * ψ (w.initial j n) = h at ih ⊢
    have step := short (w.factor j n) h _ (letters j n)
    have area := hP (w.factor j n) h _ (letters j n)
    rw [MonoidHom.comp_apply] at area
    generalize h * ψ _ = h' at step area ⊢
    have triangle := abs_cross_triangle (f g) (f h) (f h')
    grw [step, ih.1] at triangle
    push_cast [abs_le] at ih area triangle ⊢
    exact ⟨by linarith [_root_.dist_triangle (f g) (f h) (f h')], by linarith, by linarith⟩

/-- Two free products, with each word in the first made equal to the corresponding word in the second. -/
abbrev Amalgam (w : Bool → Words E ι J) : Type := PushoutI fun b => FreeGroup.lift (w b).word

namespace Amalgam

variable (w : Bool → Words E ι J)

/-- One of the two free products. -/
abbrev side (b : Bool) : FreePower E ι →* Amalgam w := PushoutI.of (φ := fun b => FreeGroup.lift (w b).word) b

/-- One of the copies of `E`. -/
abbrev copy (b : Bool) (i : ι) : E →* Amalgam w := (side w b).comp (FreePower.of i)

theorem side_word (b b' : Bool) (j : J) : side w b ((w b).word j) = side w b' ((w b').word j) := by
  have base (b) := PushoutI.of_apply_eq_base (fun b => FreeGroup.lift (w b).word) b (.of j)
  simpa using (base b).trans (base b').symm

variable {w} in
/-- The copies generate the amalgam. -/
theorem eq_top {S : Set E} (generates : Subgroup.closure S = ⊤) {H : Subgroup (Amalgam w)}
    (h : ∀ b i, ∀ s ∈ S, copy w b i s ∈ H) : H = ⊤ := by
  have copies (b i x) : copy w b i x ∈ H :=
    (Subgroup.closure_le (H.comap (copy w b i))).2 (h b i) (generates ▸ Subgroup.mem_top x)
  have sides (b a) : side w b a ∈ H :=
    CoprodI.induction_on (motive := (· ∈ H.comap (side w b))) a (one_mem _) (copies b) fun _ _ => mul_mem
  refine H.eq_top_iff'.2 fun g => PushoutI.induction_on g sides (fun x => ?_) fun _ _ => mul_mem
  rw [← PushoutI.of_apply_eq_base _ true]
  exact sides ..

/-- The increments of a function, as a homomorphism to the wreath product. -/
def increments (P : Q → ℝ) : Q →* Multiplicative ℝ ≀ᵣ Q :=
  .mk' (fun x => ⟨fun g => .ofAdd (P (g⁻¹ * x) - P g⁻¹), x⟩) fun x y => by ext <;> simp [mul_assoc]

/-- Functions for the separate copies fit together, if they give the two sides of each relation the same integral. Their
increments are homomorphisms from the copies to the wreath product. These respect the relations, so they extend to the
amalgam, and the extension again consists of the increments of a function. -/
theorem exists_potential (P : Bool → ι → Amalgam w → ℝ)
    (agree : ∀ b j g, (w b).integral (side w b) (P b) j g = (w true).integral (side w true) (P true) j g) :
    ∃ F : Amalgam w → ℝ, ∀ b i g x, F (g * copy w b i x) - F g = P b i (g * copy w b i x) - P b i g := by
  let lift (b) : FreePower E ι →* _ := CoprodI.lift fun i => (increments (P b i)).comp (copy w b i)
  have initial (b j n) : lift b ((w b).initial j n) =
      ⟨fun g => .ofAdd ((w b).integral (side w b) (P b) j g⁻¹ n), side w b ((w b).initial j n)⟩ := by
    induction n with
    | zero => ext <;> simp [Words.initial, Words.integral]
    | succ n ih =>
      rw [Words.initial, map_mul, ih]
      ext <;> simp [lift, increments, Words.integral, Words.initial, Finset.sum_range_succ, mul_assoc,
        -Finset.sum_sub_distrib]
  let hom := PushoutI.lift (φ := fun b => FreeGroup.lift (w b).word) lift
    ((lift true).comp (FreeGroup.lift (w true).word)) fun b => FreeGroup.ext_hom _ _ fun j => by
      simpa [Words.word, initial, agree b] using side_word w b true j
  have hom_copy (b i x) : hom (copy w b i x) = increments (P b i) (copy w b i x) := by simp [hom, lift]
  have right : ∀ g, (hom g).right = g := (Subgroup.eq_top_iff' _).1 <|
    eq_top Subgroup.closure_univ (H := (RegularWreathProduct.rightHom.comp hom).eqLocus (.id _))
      fun b i x _ => congr($(hom_copy b i x).right)
  refine ⟨fun g => ((hom g).left 1).toAdd, fun b i g x => ?_⟩
  simp only [map_mul, hom_copy]
  simp [right, increments]

variable [Nontrivial J]

theorem side_injective (b : Bool) : Function.Injective (side w b) :=
  PushoutI.of_injective (fun b => (w b).injective_lift) b

theorem copy_injective (b : Bool) (i : ι) : Function.Injective (copy w b i) :=
  (side_injective w b).comp (CoprodI.of_injective (M := fun _ => E) i)

/-- **The amalgam is hyperbolic.** -/
theorem wordHyperbolic [Finite ι] [Nonempty ι] {S : Finset E} (hyperbolic : IsHyperbolic (mulCayley (S : Set E)))
    (letters : ∀ b j k, (w b).letter j k ∈ S) : WordHyperbolic (Amalgam w) := by
  let T := Set.range fun x : Bool × ι × S => copy w x.1 x.2.1 x.2.2
  have mem (b i s) (hs : s ∈ S) : copy w b i s ∈ T := ⟨(b, i, ⟨s, hs⟩), rfl⟩
  have generates : Subgroup.closure T = ⊤ :=
    eq_top (mulCayley_connected_iff.1 hyperbolic.connected) fun b i s hs => Subgroup.subset_closure (mem b i s hs)
  suffices HasLinearArea (mulCayley T) from
    (this.isHyperbolic (mulCayley_connected_iff.2 generates)).wordHyperbolic (Set.finite_range _)
  obtain ⟨C, area⟩ := hyperbolic.hasLinearArea.exists_measuresArea (Q := Amalgam w)
  -- The error will be `C`, plus a correction of at most `5 C + 25` at each end of the edge.
  refine hasLinearArea_mulCayley_iff.2 ⟨11 * C + 50, fun f short => ?_⟩
  replace short (b i g s hs) := short g _ (mem b i s hs)
  choose P hP using fun b i => area (copy w b i) f (copy_injective w b i) (short b i)
  -- Correct the functions so that the integral along any word is the area that its chord sweeps out.
  choose θ small integrals using fun b => (w b).exists_integral_eq (side_injective w b) (by positivity) fun j g =>
    (abs_sub_comm ..).trans_le ((w b).abs_integral_sub_le (letters b) (short b) (hP b) j g 5).2
  obtain ⟨F, hF⟩ := exists_potential w (fun b => P b + θ b) fun b j g => by
    simp only [Words.integral_add, integrals, add_sub_cancel]
    exact congr(cross (f g) (f (g * $(side_word w b true j))))
  refine ⟨F, fun g => Set.forall_mem_range.2 fun (b, i, s) => ?_⟩
  have := abs_le.1 (hP b i g s s.2)
  have := abs_le.1 (small b i g)
  have := abs_le.1 (small b i (g * copy w b i s))
  simp only [hF, Pi.add_apply, abs_le]
  push_cast at *
  constructor <;> linarith

end Amalgam

end HyperbolicNonsofic
