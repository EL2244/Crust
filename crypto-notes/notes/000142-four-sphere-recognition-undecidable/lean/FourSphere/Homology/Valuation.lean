import Mathlib

/-!
# Counting convex sets

Write a function as a signed sum of indicators of nonempty compact convex sets. Hadwiger observed that the signed number
of these sets depends only on the function. On the line it is the total jump to the right, and in higher dimensions one
slices by parallel hyperplanes.
-/
noncomputable section

namespace FourSphere.Homology

open Set Filter Topology

variable {E : Type} {𝒞 : Set (Set E)} {f g : E → ℤ} {m n : ℤ}

/-- The function is a signed sum of indicators of nonempty members of `𝒞`, and the signs add up to the given number. -/
inductive Counts (𝒞 : Set (Set E)) : (E → ℤ) → ℤ → Prop
  | zero : Counts 𝒞 0 0
  | piece {C : Set E} : C ∈ 𝒞 → C.Nonempty → Counts 𝒞 (C.indicator 1) 1
  | sub {f g : E → ℤ} {m n : ℤ} : Counts 𝒞 f m → Counts 𝒞 g n → Counts 𝒞 (f - g) (m - n)

namespace Counts

theorem congr (h : Counts 𝒞 f n) (eq : ∀ x, f x = g x) : Counts 𝒞 g n := funext eq ▸ h

theorem add (hf : Counts 𝒞 f m) (hg : Counts 𝒞 g n) : Counts 𝒞 (f + g) (m + n) := by simpa using hf.sub (zero.sub hg)

theorem sum {ι : Type} {s : Finset ι} {f : ι → E → ℤ} {n : ι → ℤ} (h : ∀ i ∈ s, Counts 𝒞 (f i) (n i)) :
    Counts 𝒞 (∑ i ∈ s, f i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s new ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert new, Finset.sum_insert new]
    exact h.1.add (ih h.2)

theorem mono {𝒟 : Set (Set E)} (h : Counts 𝒞 f n) (le : 𝒞 ⊆ 𝒟) : Counts 𝒟 f n := by
  induction h with
  | zero => exact zero
  | piece mem ne => exact piece (le mem) ne
  | sub _ _ hf hg => exact hf.sub hg

open Classical in
theorem of_mem {C : Set E} (h : C ∈ 𝒞) : Counts 𝒞 (C.indicator 1) (if C.Nonempty then 1 else 0) := by
  split_ifs with ne
  exacts [piece h ne, zero.congr fun x => (indicator_of_notMem (fun hx => ne ⟨x, hx⟩) _).symm]

end Counts

/-- Inclusion and exclusion. -/
theorem exists_counts (inter : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞) (L : List (Set E)) (mem : ∀ C ∈ L, C ∈ 𝒞) :
    ∃ n, Counts 𝒞 ({x | ∃ C ∈ L, x ∈ C}.indicator 1) n := by
  induction L with
  | nil => exact ⟨0, Counts.zero.congr (by simp)⟩
  | cons C L ih =>
    rw [List.forall_mem_cons] at mem
    have restrict {f n} (h : Counts 𝒞 f n) : ∃ m, Counts 𝒞 (C.indicator 1 * f) m := by
      induction h with
      | zero => exact ⟨0, Counts.zero.congr (by simp)⟩
      | piece hD => exact ⟨_, (Counts.of_mem (inter _ mem.1 _ hD)).congr (congrFun inter_indicator_one)⟩
      | sub _ _ hf hg => exact ⟨_, (hf.choose_spec.sub hg.choose_spec).congr fun _ => (mul_sub ..).symm⟩
    obtain ⟨n, rest⟩ := ih mem.2
    obtain ⟨m, both⟩ := restrict rest
    refine ⟨_, (((Counts.of_mem mem.1).add rest).sub both).congr fun x => ?_⟩
    by_cases hC : x ∈ C <;> by_cases hL : ∃ D ∈ L, x ∈ D <;> simp [hC, hL]

/-- On the line, the count is the sum of the jumps to the right. -/
theorem Counts.exists_jumps {f : ℝ → ℤ} (h : Counts {C | IsCompact C ∧ Convex ℝ C} f n) :
    ∃ jump : ℝ →₀ ℤ, (jump.sum fun _ j => j) = n ∧ ∀ t, ∀ᶠ s in 𝓝[>] t, f t - f s = jump t := by
  induction h with
  | zero => exact ⟨0, by simp, by simp⟩
  | @piece C hC ne =>
    obtain ⟨a, ha, least⟩ := hC.1.exists_isLeast ne
    obtain ⟨b, hb, greatest⟩ := hC.1.exists_isGreatest ne
    have le : a ≤ b := least hb
    have mem (t) : t ∈ C ↔ a ≤ t ∧ t ≤ b := ⟨fun h => ⟨least h, greatest h⟩, fun h => hC.2.ordConnected.out ha hb h⟩
    refine ⟨Finsupp.single b 1, by simp, fun t => ?_⟩
    have before (c : ℝ) : ∀ᶠ s in 𝓝[>] t, t < c → s < c := by
      by_cases lt : t < c
      · exact eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds lt).mono fun _ h _ => h)
      · exact .of_forall fun _ h => (lt h).elim
    filter_upwards [before a, before b, self_mem_nhdsWithin] with s _ _ (_ : t < s)
    simp only [indicator, mem, Pi.one_apply, Finsupp.single_apply, le_antisymm_iff (a := b)]
    grind
  | sub _ _ hf hg =>
    obtain ⟨j, rfl, hj⟩ := hf
    obtain ⟨k, rfl, hk⟩ := hg
    refine ⟨j - k, Finsupp.sum_sub_index fun _ _ _ => rfl, fun t => ?_⟩
    filter_upwards [hj t, hk t] with s _ _
    simp only [Pi.sub_apply, Finsupp.sub_apply]
    omega

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {X : Set E}

/-- The compact convex subsets of `X`. -/
def convexBodies (X : Set E) : Set (Set E) := {C | C ⊆ X ∧ IsCompact C ∧ Convex ℝ C}

/-- Finitely many coordinates tell the points of `X` apart. -/
def HasFewCoordinates (X : Set E) : Prop :=
  ∃ L : List (E →ₗ[ℝ] ℝ), (∀ ℓ ∈ L, Continuous ℓ) ∧ ∀ x ∈ X, ∀ y ∈ X, (∀ ℓ ∈ L, ℓ x = ℓ y) → x = y

/-- One can count slice by slice. -/
theorem Counts.slice (h : Counts (convexBodies X) f n) {ℓ : E →ₗ[ℝ] ℝ} (cont : Continuous ℓ) :
    ∃ g : ℝ → ℤ, Counts {C | IsCompact C ∧ Convex ℝ C} g n ∧
      ∀ t, Counts (convexBodies (X ∩ ℓ ⁻¹' {t})) (f * (ℓ ⁻¹' {t}).indicator 1) (g t) := by
  induction h with
  | zero => exact ⟨0, .zero, fun _ => Counts.zero.congr (by simp)⟩
  | @piece C hC ne =>
    refine ⟨_, .piece ⟨hC.2.1.image cont, hC.2.2.linear_image ℓ⟩ (ne.image ℓ), fun t => ?_⟩
    exact (Counts.of_mem (𝒞 := convexBodies _) (C := C ∩ ℓ ⁻¹' {t}) ⟨inter_subset_inter_left _ hC.1,
      hC.2.1.inter_right (isClosed_singleton.preimage cont),
      hC.2.2.inter ((convex_singleton t).linear_preimage ℓ)⟩).congr (congrFun inter_indicator_one)
  | sub _ _ hf hg =>
    obtain ⟨g, hg₁, hg₂⟩ := hf
    obtain ⟨k, hk₁, hk₂⟩ := hg
    exact ⟨g - k, hg₁.sub hk₁, fun t => ((hg₂ t).sub (hk₂ t)).congr fun _ => (sub_mul ..).symm⟩

/-- **The count depends only on the function.** -/
theorem Counts.unique (hX : HasFewCoordinates X) (hm : Counts (convexBodies X) f m) (hn : Counts (convexBodies X) f n) :
    m = n := by
  obtain ⟨L, cont, apart⟩ := hX
  suffices ∀ n, Counts (convexBodies X) 0 n → n = 0 from sub_eq_zero.1 (this _ (sub_self f ▸ hm.sub hn))
  clear hm hn
  induction L generalizing X with
  | nil =>
    have value {f n} (h : Counts (convexBodies X) f n) : (∀ x ∈ X, n = f x) ∧ (¬X.Nonempty → n = 0) := by
      induction h with
      | zero => simp
      | piece hC ne =>
        obtain ⟨y, hy⟩ := ne
        exact ⟨fun x hx => (indicator_of_mem (apart y (hC.1 hy) x hx nofun ▸ hy) 1).symm, fun no => (no ⟨y, hC.1 hy⟩).elim⟩
      | sub _ _ hf hg => exact ⟨fun x hx => by rw [hf.1 x hx, hg.1 x hx]; rfl, fun no => by rw [hf.2 no, hg.2 no]; rfl⟩
    exact fun n h => (em X.Nonempty).elim (fun ⟨x, hx⟩ => (value h).1 x hx) (value h).2
  | cons ℓ L ih =>
    intro n h
    rw [List.forall_mem_cons] at cont
    obtain ⟨g, line, slices⟩ := h.slice cont.1
    have zero (t) : g t = 0 := ih (X := X ∩ ℓ ⁻¹' {t}) cont.2
      (fun x hx y hy same => apart x hx.1 y hy.1 (List.forall_mem_cons.2 ⟨Eq.trans hx.2 (Eq.symm hy.2), same⟩)) _
      ((slices t).congr fun _ => zero_mul _)
    obtain ⟨jump, rfl, jumps⟩ := line.exists_jumps
    obtain rfl : jump = 0 := Finsupp.ext fun t => (jumps t).exists.elim fun s e => by simpa [zero] using e.symm
    simp

end FourSphere.Homology
