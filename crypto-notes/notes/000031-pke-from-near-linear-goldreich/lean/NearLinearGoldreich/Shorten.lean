import NearLinearGoldreich.Identity.ManyFactors
import NearLinearGoldreich.Identity.Merging
import ThreeXors.Pads.Splitting.MovingWindows

/-! # Shortening the address (Proposition 9.1, proved in Section 13)

This is the paper's identity. It assumes nothing. Its three ideas are in the folder `Identity`:
* `Product` multiplies a few factors, by writing the referee's message over the bits that a factor ignores;
* `Digest` adds, with one digest that is hardly longer than one of the lists that it replaces;
* `Sharing` multiplies many factors, by a protocol with three steps.

`ManyFactors` combines them into a digest for one product, and `Merging` joins the digests of all the products. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Filter Finset Pke Pke.Keys Pke.NormalForm Shortening

/-- The B stages of merging give back at most two of the three parts Δ = d/B² that `many_factors` saves. -/
theorem Shortening.Large.merged_length {L : Layout} {B d : ℕ} (P : Large L B d) :
    d - 3 * (d / B ^ 2) + B * growthOfLists L B d ≤ d - d / B ^ 2 := by
  have rate : B * (d / B ^ 3) ≤ d / B ^ 2 := by rw [pow_succ B 2, ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le ..
  have := (absorb_pow P.large 13 38).trans P.pow_le
  have := (absorb P.large 20 38 (L.f * L.f')).trans P.saving
  have := (absorb P.large 0 2 (d / B ^ 2)).trans (Nat.mul_div_le ..)
  rw [pow_zero, one_mul] at this
  rw [show B * growthOfLists L B d = B * (d / B ^ 3) + B ^ 13 + B ^ 20 * (L.f * L.f') by rw [growthOfLists]; ring]
  omega

/-- **Proposition 9.1.** Take a sum of 2^B products of B factors. Each product w reads its own string `x w` of about d
bits, and its factors ignore disjoint sets of d/B of these bits. Then the sum is one lookup at a digest ζ of d - d/B²
bits, plus a simple function. The digest does not depend on the factors. The strings `x w` may be unrelated; in the
rounds, they are different ways of writing one address. -/
theorem shorten : ∃ c, ∀ A, ∀ᶠ B : ℕ in atTop, ∀ (L : Layout) (d : ℕ) (I K W : Type) [Fintype I] [Fintype K] [Fintype W]
    (E : K → Finset I), L.T = B ^ c → L.T' = B ^ c * L.f → 0 < L.f → 0 < L.f' → B ^ c * L.f * L.f' ≤ d → d ≤ B ^ A →
    Fintype.card I ≤ d + B → Fintype.card K ≤ B → Fintype.card W ≤ 2 ^ B →
    (Pairwise fun l l' => Disjoint (E l) (E l')) → (∀ l, d ≤ B * #(E l)) →
    ∃ ζ : (W → I → F2) → L.Row → V (d - d / B ^ 2), (∀ y, HasCirc (ζ · y) (2 ^ (5 * d))) ∧
      ∀ h : W → K → L.Row → Table I, (∀ w l y, h w l y ∈ Bl (E l)) →
        ∃ (lookup : V (d - d / B ^ 2) → L.Row → F2) (S : (W → I → F2) × L.Row → F2), IsSimple (B ^ c) S ∧
          ∀ x y, ∑ w, ∏ l, h w l y (x w) = lookup (ζ x y) y + S (x, y) := by
  refine ⟨40, fun A => (eventually_large A).mono fun B large L d I K W _ _ _ E hT hT' hf hf' long short hI hK hW disjoint ignored => ?_⟩
  have P := large L d hT hT' hf hf' long short
  have large := P.large
  have length := P.merged_length
  -- Each product has a digest,
  obtain ⟨digest, early, product⟩ := many_factors P hI hK disjoint ignored
  let own (w : W) (ω : (W → I → F2) × L.Row) : (I → F2) × L.Row := (ω.1 w, ω.2)
  have small (y : L.Row) : HasCirc (fun x => digest (x, y)) (2 ^ (3 * d)) := by
    classical
    have := ((absorb_pow large 1 38).trans P.pow_le).trans (Nat.div_le_self ..)
    rw [pow_one] at this
    exact hasCirc_of_short P (by simp) (by simp; omega) (Nat.sub_le ..) _
  -- and these digests are merged.
  obtain ⟨ζ, -, circuit, merged⟩ := merge P (p := fun w ω => digest (own w ω)) (t := 5 * B ^ 20) (t' := B ^ 36 * L.f)
    (fun w ω ω' h => early (upTo_eq.2 ⟨congrFun (upTo_eq.1 h).1 w, (upTo_eq.1 h).2⟩))
    (fun w y => (small y).comp_proj (f := fun x : W → I → F2 => x w) (by fun_prop)) B univ hW (by omega)
    (by have := absorb_pow large 20 40; have := absorb_pow large 13 40; rw [show B * (2 * B ^ 12) = 2 * B ^ 13 by ring]; omega)
    (by have := absorb large 36 40 L.f; have := absorb large 20 40 L.f; rw [show B * (B ^ 19 * L.f) = B ^ 20 * L.f by ring]; omega)
  obtain ⟨pad, proj, inj⟩ := exists_padding length
  refine ⟨fun x y => pad (ζ (x, y)), fun y => (proj.comp_circ (circuit y)).mono ?_, fun h blind => ?_⟩
  · have := ((absorb_pow large 1 38).trans P.pow_le).trans (Nat.div_le_self ..)
    rw [pow_one] at this
    rw [show 4 ^ B = 2 ^ (2 * B) from (pow_mul 2 2 B).symm, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  choose v hv c hc eq using fun w => product (h w) (blind w)
  have one (w : W) : (fun ω => v w (own w ω)) ∈ Via (fun ω => (ζ ω, ω.2)) ⊔ (Low _ L ((B ^ 3) ^ 4) ⊔ Lin _ L) := by
    obtain ⟨a, ha, r, hr, eq⟩ := Submodule.mem_sup.1 (hv w)
    rw [← eq]
    exact add_mem (merged w (mem_univ w) (show (fun ω => a (own w ω)) ∈ _ from fun ω ω' e => ha _ _ e))
      (Submodule.mem_sup_right (Submodule.mem_sup_right (lin_comp hr fun x : W → I → F2 => x w)))
  obtain ⟨a, ha, _, hrest, sum⟩ := Submodule.mem_sup.1 (Submodule.sum_mem _ fun w (_ : w ∈ univ) => one w)
  obtain ⟨low, hlow, R, hR, rfl⟩ := Submodule.mem_sup.1 hrest
  obtain ⟨lookup, hlookup⟩ := Via.exists_eq (v := fun ω => (pad (ζ ω), ω.2))
    (Via.le_via (v := fun ω => (ζ ω, ω.2)) (fun ω ω' e => Prod.ext (inj (Prod.mk.inj e).1) (Prod.mk.inj e).2) ha)
  obtain ⟨_, _, tools, -⟩ := P.tools
  have cylinders : (Cyl withoutShort).At (B ^ 31 + B) (∑ w, fun ω => c w (own w ω)) :=
    (Cyl _).sum hW fun w => Cyl.comp (hc w) (own w) fun i => ⟨i, fun ω ω' e => congrArg (own w) e⟩
  refine ⟨fun z y => lookup (z, y), (low + ∑ w, fun ω => c w (own w ω)) + R, ⟨_, ?_, R, hR, rfl⟩, fun x y => ?_⟩
  · have := absorb_pow large 14 31
    have := absorb_pow large 31 40
    have := Nat.le_self_pow (show 31 ≠ 0 by omega) B
    exact (Cyl _).mono ((Cyl _).add ((Cyl _).mono (tools.low hlow) (by omega)) cylinders) (by omega)
  · have each (w : W) : ∏ l, h w l y (x w) = v w (own w (x, y)) + c w (own w (x, y)) := by
      simpa only [Finset.prod_apply, Pi.add_apply] using congrFun (eq w) (x w, y)
    have all := congrFun sum (x, y)
    simp only [Pi.add_apply, Finset.sum_apply, hlookup] at all
    simp only [each, sum_add_distrib, Pi.add_apply, Finset.sum_apply, ← all]
    ring

end NearLinearGoldreich
