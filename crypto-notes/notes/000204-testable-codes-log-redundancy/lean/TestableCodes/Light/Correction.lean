import TestableCodes.Light.Sections
import TestableCodes.Robust

/-!
# Each sheet is close to a label (Section 6.3)

A sheet is a function on most of `G` that looks like a label in every window. The constraints on the two sides together
form a locally testable code (Proposition 6.3), so the sheet is close to a function that satisfies them everywhere. The
nearby function inherits the symmetries, which makes it a true label.
-/

namespace TestableCodes

variable {F : Type} [Field F] {r ν n K D : ℕ} {δ η : ℝ} {f f' : G F ν → F} {k : ZMod 3} {O : Set (G F ν)}

/-- The left cosets of `Hₖ` partition `G`. -/
private theorem window_mul_heis (g : G F ν) (x : Fin 3 → F) : window (.left k) (g * heis k x) = window (.left k) g := by
  have closed (g : G F ν) (x : Fin 3 → F) : window (.left k) (g * heis k x) ⊆ window (.left k) g := by
    rintro _ ⟨y, rfl⟩
    simp only [WindowType.point, mul_assoc, heis_mul]
    exact ⟨_, rfl⟩
  obtain ⟨y, back⟩ : ∃ y, g * heis k x * heis k y = g := ⟨_, by rw [← heis_inv k x, mul_inv_cancel_right]⟩
  have reverse := closed (g * heis k x) y
  rw [back] at reverse
  exact Set.Subset.antisymm (closed g x) reverse

variable [Fintype F] [Alphabet F] {Λ : LocalCodes F r δ}

namespace LocalCodes

/-- The constraints of `𝒜ₖ` lie on disjoint cosets. So words of `𝒜ₖ` that agree with `f` on the part of `O` in each
coset can be glued into one. -/
theorem exists_eqOn (cosets : ∀ g ∈ O, ∃ f' ∈ Λ.left ν k, (O ∩ window (.left k) g).EqOn f f') :
    ∃ f' ∈ Λ.left ν k, O.EqOn f f' := by
  have piece (W : Set (G F ν)) : ∃ f' ∈ Λ.left ν k, ∀ a ∈ O, window (.left k) a = W → f a = f' a := by
    by_cases meets : ∃ g ∈ O, window (.left k) g = W
    · obtain ⟨g, hg, rfl⟩ := meets
      obtain ⟨f', codeword, agrees⟩ := cosets g hg
      exact ⟨f', codeword, fun a ha same => agrees ⟨ha, same ▸ mem_window_self _ a⟩⟩
    · exact ⟨0, zero_mem _, fun a ha same => (meets ⟨a, ha, same⟩).elim⟩
  choose f' codeword agrees using piece
  refine ⟨fun g => f' (window (.left k) g) g, Λ.mem_left.2 fun g => ?_, fun g hg => agrees _ g hg rfl⟩
  simpa only [window_mul_heis] using Λ.mem_left.1 (codeword _) g

variable [NeZero ν]

/-- Suppose that on each left coset of `Hₖ`, the function `f` follows one codeword from step to step, as long as it
stays in a saturated set `O`. The part of `O` in the coset is connected, so the two agree on all of it. Hence `f` is
close to `𝒜ₖ`. -/
theorem isClose_left (hO : Saturated η O) (small : η ≤ 1 / 100) (nonempty : O.Nonempty)
    (follows : ∀ g ∈ O, ∃ f' ∈ Λ.left ν k, f' g = f g ∧ ∀ a i x, a ∈ O ∩ window (.left k) g →
      a * u i x ∈ O ∩ window (.left k) g → f' a = f a → f' (a * u i x) = f (a * u i x)) :
    IsClose (4 * η) f (Λ.left ν k) := by
  have cosets (g) (hg : g ∈ O) : ∃ f' ∈ Λ.left ν k, (O ∩ window (.left k) g).EqOn f f' := by
    obtain ⟨f', codeword, start, step⟩ := follows g hg
    let Agree (a : G F ν) := a ∈ window (.left k) g ∧ f' a = f a
    have spreads (a i) (ne : i ≠ k) (x) (ha : a ∈ O) (hx : a * u i x ∈ O) (agree : Agree a) : Agree (a * u i x) :=
      have inside : a * u i x ∈ window (.left k) g := step_in_coset ne agree.1 ⟨x, rfl⟩
      ⟨inside, step a i x ⟨ha, agree.1⟩ ⟨hx, inside⟩ agree.2⟩
    refine ⟨f', codeword, ?_⟩
    rintro _ ⟨ha, x, rfl⟩
    exact ((hO.mono small).induction_coset spreads hg ⟨mem_window_self .., start⟩ ha).2.symm
  obtain ⟨f', codeword, agrees⟩ := exists_eqOn cosets
  exact ⟨f', codeword, (Law.pr_mono _ fun _ => mt (agrees ·)).trans (hO.large nonempty)⟩

/-- A word of `ℬ` that is close to a nearly symmetric function is exactly symmetric. For the two sides of equation (4.2)
are both words of `ℬ`, and they agree too often to be different. -/
theorem mem_eigenspace_of_close {χ : Torus F →* F} (codeword : f' ∈ Λ.twoSided ν) (close : relDist f f' ≤ 1 / 4)
    (large : (unif (G F ν)).pr (· ∉ O) ≤ 1 / 4) (symmetric : ∀ (τ : Torus F) {g}, g ∈ O → f (τ • g) = χ τ * f g) :
    f' ∈ Λ.eigenspace ν χ := by
  refine Λ.mem_eigenspace.2 ⟨codeword, fun τ => funext_iff.1 (by_contra fun ne => ?_)⟩
  have rarely_agree : ((unif (G F ν)).pr fun g => f' (τ • g) = χ τ * f' g) ≤ 4 * δ :=
    Λ.few_agreements (Λ.conjugate_mem_twoSided codeword τ) (Submodule.smul_mem _ (χ τ) codeword) ne
  have moved : ((unif (G F ν)).pr fun g => f (τ • g) ≠ f' (τ • g)) = relDist f f' :=
    pr_unif_comp (law_bijective (MulAction.bijective τ)) fun g => f g ≠ f' g
  have rarely_differ : ((unif (G F ν)).pr fun g => ¬f' (τ • g) = χ τ * f' g) ≤ 1 / 4 + (1 / 4 + 1 / 4) := calc
    _ ≤ (unif (G F ν)).pr (· ∉ O) + (unif (G F ν)).pr fun g => f (τ • g) ≠ f' (τ • g) ∨ f g ≠ f' g := by
      refine Law.pr_le_add _ fun g => ?_
      contrapose!
      rintro ⟨hg, there, here⟩
      rw [← there, ← here, symmetric τ hg]
    _ ≤ _ := add_le_add large ((Law.pr_or_le ..).trans (add_le_add (moved.trans_le close) close))
  rw [Law.pr_not] at rarely_differ
  linarith [Λ.δ_le]

end LocalCodes

namespace LocalLists.IsSheet
variable [NeZero ν] {Z : Labels Λ ν n} {w : Word n} {L : LocalLists Z K D w} (sheet : L.IsSheet f)
include sheet

/-- On a left `H`-coset, a sheet follows the label of one member of the list. -/
theorem isClose_left (k : ZMod 3) : IsClose (4 * (D ^ 2 * δ)) f (Λ.left ν k) := by
  refine Λ.isClose_left L.saturated_full (by linarith [L.δ_small]) L.nonempty_full fun g hg => ?_
  obtain ⟨z, member, start⟩ := L.exists_member (mem_window_self (.left k) g) (sheet.symbols_ne_zero hg)
  exact ⟨_, (Λ.mem_twoSided.1 (Z.label_mem z) k).1, start, fun a i x ha hx => sheet.right a i x ha hx member⟩

/-- Inversion exchanges the two sides, so the same holds on a right `H`-coset. -/
theorem isClose_right (k : ZMod 3) : IsClose (4 * (D ^ 2 * δ)) f (Λ.right ν k) := by
  have mirror {a g : G F ν} (coset : a ∈ window (.left k) g) : a⁻¹ ∈ window (.right k) g⁻¹ := by
    obtain ⟨x, rfl⟩ := coset
    exact ⟨x, (mul_inv_rev g (heis k x)).symm⟩
  obtain ⟨f', codeword, close⟩ : IsClose (4 * (D ^ 2 * δ)) (fun g => f g⁻¹) (Λ.left ν k) := by
    refine Λ.isClose_left L.saturated_inv_full (by linarith [L.δ_small]) (L.nonempty_full.preimage inv_surjective)
      fun g hg => ?_
    obtain ⟨z, member, start⟩ := L.exists_member (mem_window_self (.right k) g⁻¹) (sheet.symbols_ne_zero hg)
    refine ⟨_, Λ.mem_right.1 (Λ.mem_twoSided.1 (Z.label_mem z) k).2, start, fun a i x ha hx => ?_⟩
    have step := sheet.left a⁻¹ i (-x)
    rw [u_neg, ← mul_inv_rev] at step
    exact step ⟨ha.1, mirror ha.2⟩ ⟨hx.1, mirror hx.2⟩ member
  refine ⟨fun g => f' g⁻¹, by simpa only [Λ.mem_right, inv_inv] using codeword, ?_⟩
  rw [relDist, ← pr_unif_comp law_inv]
  simpa only [relDist, inv_inv] using close

/-- **A sheet is close to the label of some position.** -/
theorem exists_label (small : 4 * (D ^ 2 * δ) ≤ 1 / 10 ^ 9) :
    ∃ z, relDist f (Z.label z) ≤ 8 * 10 ^ 6 * (D ^ 2 * δ) := by
  obtain ⟨f', codeword, close⟩ := Λ.isClose_twoSided small sheet.isClose_left sheet.isClose_right
  have symmetric : f' ∈ Λ.eigenspace ν Z.χ :=
    Λ.mem_eigenspace_of_close (f := f) codeword (by linarith) (L.large_full.trans (by linarith)) sheet.smul
  obtain ⟨z, rfl⟩ := Z.range_eq.ge symmetric
  exact ⟨z, by linarith⟩

end LocalLists.IsSheet

end TestableCodes
