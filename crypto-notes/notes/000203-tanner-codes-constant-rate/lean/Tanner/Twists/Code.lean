import Tanner.LowDensity
import Tanner.Twists.NonzeroSum
import Tanner.Twists.Translates

/-!
# The code `𝒜` (Definition C.3 and Lemma C.4)

The code has one local code on each left coset of the three Heisenberg groups. Its constraints outnumber its symbols, so
the rate has to come from actual codewords: the translates of one function `Φ` made of minors.
-/

noncomputable section

namespace Tanner.Twists
open Fintype

variable {F : Type} [Field F] {m e r L : ℕ} [NeZero e] {J : ZMod e → ZMod 3}

theorem hammingNorm_eq_ncard {Ω : Type} [Fintype Ω] [DecidableEq F] (f : Ω → F) :
    hammingNorm f = {ω | f ω ≠ 0}.ncard := by
  rw [hammingNorm, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext (by simp))

variable (F m J) in
/-- The code `𝒜`: the functions on `G` that lie in `Λₖ` on every left coset of `Hₖ`. -/
def code : LinearCode F (group F m) :=
  tannerCode (fun (v : ZMod 3 × group F m) x => v.2 * heis m v.1 x) fun v => localCode F (Fin 3) J v.1

/-- Left translation preserves the code. -/
theorem translate_mem_code {f : group F m → F} (hf : f ∈ code F m J) (a : group F m) :
    (fun g => f (a * g)) ∈ code F m J := fun v => by
  simpa only [mul_assoc] using hf (v.1, a * v.2)

/-- Every left translate of `Φ` is a codeword. -/
theorem translate_Φ_mem_code (x : Periodic F m) : (fun g => Φ J (x * mat g)) ∈ code F m J := fun v => by
  simpa only [map_mul, mat_heis, mul_assoc] using Φ_mem_localCode J (x * mat v.2) v.1

/-- On a left coset of `Uₖ₊₁`, which is a line in a coset of `Hₖ`, a codeword lies in `Λₖ`. -/
theorem comp_line_mem_localCode (g : group F m) (k : ZMod 3) :
    ∀ f ∈ code F m J, f ∘ (fun x : Unit → F => g * u m (k + 1) (x ())) ∈ localCode F Unit J k := fun f hf => by
  simp only [u_add_one]
  refine comp_mem_localCode (φ := fun x : Unit → F => ![x (), 0, 0]) (fun i => ?_) _ (hf (k, g))
  fin_cases i
  exacts [hasDegreeLE_apply (), .const 0, .const 0]

variable [Fintype F]

variable (F J) in
/-- The weight of the parity checks does not grow with the group. -/
theorem exists_isLowDensity_code : ∃ w, ∀ m, IsLowDensity (code F m J) w :=
  ⟨_, fun m => isLowDensity_tannerCode (fun (v : ZMod 3 × group F m) x => v.2 * heis m v.1 x)
    (fun v => localCode F (Fin 3) J v.1) fun k x => mul_left_injective (heis m k x)⟩

variable (hF : card F = 2 ^ e)
include hF

omit [NeZero e] in
/-- `G` is a `2`-group, because the entries above the diagonal are coordinates on the larger group `Ĝ`. -/
theorem isPGroup_group : IsPGroup 2 (group F m) := by
  refine IsPGroup.to_le (.of_card (n := e * card (Variable m)) ?_) group_le_level
  rw [Nat.card_eq_of_bijective _ coordinates_bijective, Nat.card_eq_fintype_card, card_fun, hF, pow_mul]

/-- **Lemma C.4.** Some codeword has linearly independent translates by `P`. It is a translate of `Φ` whose sum over `P`
is nonzero. -/
theorem exists_independent_translates :
    ∃ f ∈ code F m J, LinearIndependent F fun (p : deep F m) (g : group F m) => f (p.1 * g) := by
  have := charP_of_card_eq_prime_pow hF
  obtain ⟨x, sum⟩ := exists_sum_Φ_ne_zero (m := m) hF J
  exact ⟨_, translate_Φ_mem_code x,
    linearIndependent_translates_of_subgroup (f := fun g => Φ J (x * mat g)) ((isPGroup_group hF).to_subgroup _) sum⟩

/-- The rate of `𝒜` is at least `q⁻¹²`, because `P` has index at most `q¹²`. -/
theorem le_rate_code : 1 / (card F : ℝ) ^ 12 ≤ (code F m J).rate := by
  obtain ⟨f, hf, independent⟩ := exists_independent_translates (m := m) (J := J) hF
  have dimension : card (deep F m) ≤ (code F m J).dim := by
    rw [← finrank_span_eq_card independent]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => translate_mem_code hf p.1))
  rw [LinearCode.rate, div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 card_pos) _) (Nat.cast_pos.2 card_pos), one_mul,
    mul_comm]
  exact_mod_cast card_group_le.trans (Nat.mul_le_mul_left _ dimension)

/-- **The support of a product of twisted codewords is saturated**, by the distance of the local products. -/
theorem saturated_support (hJ : SharesRuns J r L) {s : Fin r → ℕ} {f : group F m → F}
    (hf : f ∈ ∏ p, frobeniusTwist (code F m J) (s p)) : Saturated (12 * r / 2 ^ L) {g | f g ≠ 0} := by
  classical
  intro g hg i
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by simp⟩
  have onLine := comp_mem_prod _ (fun p => comp_mem_frobeniusTwist _ (comp_line_mem_localCode g k) (s p)) f hf
  have heavy := relDistance_product_localCode hF hJ k s _ onLine fun zero => hg (by simpa using congrFun zero 0)
  refine le_of_eq_of_le (by simp) (heavy.trans_eq (congrArg Nat.cast ?_))
  rw [Set.ncard_eq_toFinset_card']
  exact Finset.card_equiv (Equiv.funUnique Unit F) (by simp)

end Tanner.Twists
