import NearLinearGoldreich.Identity.Digest.Code
import ThreeXors.Pads.TwoPartDecomposition.FunctionsOfView

/-! # One step: words that meet share their variables (Lemma 16.2)

A variable is a position in a word, and `val` gives its value at each point. In place of following single terms we give
the words weights, and consider the span of all terms of bounded weight. The variables of the two words of a pair are
rewritten one by one, so that there is no need to tell single positions from double ones. -/
noncomputable section
namespace NearLinearGoldreich.Digest
open Finset Function Pke Pke.NormalForm

variable {Ω W Pos I Z : Type} {f : ℕ} {val : W × Pos → Ω → F2} {y : Ω → I → V f} {wt wt' : W → ℝ} {b b' : ℝ} {g g' : Ω → F2}

/-- The span of the terms of weight at most b. A term is a function of the blocks y times a product of variables. -/
def Light (val : W × Pos → Ω → F2) (y : Ω → I → V f) (wt : W → ℝ) (b : ℝ) : Submodule F2 (Ω → F2) :=
  Submodule.span F2 {g | ∃ F ∈ Via y, ∃ S : Finset (W × Pos), ∑ v ∈ S, wt v.1 ≤ b ∧ g = F * ∏ v ∈ S, val v}

namespace Light

theorem mono (h : g ∈ Light val y wt b) (le : b ≤ b') : g ∈ Light val y wt b' := by
  refine Submodule.span_mono ?_ h
  rintro _ ⟨F, hF, S, light, eq⟩
  exact ⟨F, hF, S, light.trans le, eq⟩

theorem of_blocks (h : g ∈ Via y) : g ∈ Light val y wt 0 := Submodule.subset_span ⟨g, h, ∅, by simp, by simp⟩

theorem var (v : W × Pos) : val v ∈ Light val y wt (wt v.1) :=
  Submodule.subset_span ⟨1, fun _ _ _ => rfl, {v}, by simp, by simp⟩

theorem mul (pos : ∀ u, 0 ≤ wt u) (h : g ∈ Light val y wt b) (h' : g' ∈ Light val y wt b') : g * g' ∈ Light val y wt (b + b') := by
  classical
  have mem := Submodule.mul_mem_mul h h'
  rw [Light, Light, Submodule.span_mul_span] at mem
  refine Submodule.span_mono ?_ mem
  rintro _ ⟨_, ⟨F, hF, S, light, rfl⟩, _, ⟨F', hF', S', light', rfl⟩, rfl⟩
  refine ⟨F * F', Via.mul_mem hF hF', S ∪ S', ?_, funext fun ω => ?_⟩
  · rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
    exact add_le_add light ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => pos _).trans light')
  · simp only [Pi.mul_apply, Finset.prod_apply, F2.prod_union]
    ring

theorem prod {ι : Type} (pos : ∀ u, 0 ≤ wt u) (s : Finset ι) {g : ι → Ω → F2} {b : ι → ℝ} (h : ∀ i, g i ∈ Light val y wt (b i)) :
    ∏ i ∈ s, g i ∈ Light val y wt (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty]; exact of_blocks fun _ _ _ => rfl
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi]; exact mul pos (h i) ih

end Light

/-- The indicator of the value γ of block i. -/
def blockIs (y : Ω → I → V f) (i : I) (γ : V f) : Ω → F2 := fun ω => if y ω i = γ then 1 else 0

theorem blockIs_mem (i : I) (γ : V f) : blockIs y i γ ∈ Via y := fun _ _ e => by simp only [blockIs, e]

/-- The variable g is a combination of two bits `w 0` and `w 1` that the player of block i sees. Once that block has the
value γ, the bit `w d` has weight lo if d is the code bit `c γ`, and weight hi otherwise. -/
def Exchangeable (val : W × Pos → Ω → F2) (y : Ω → I → V f) (wt : W → ℝ) (i : I) (see : Ω → Z) (c : V f → F2) (lo hi : ℝ)
    (g : Ω → F2) : Prop :=
  ∃ w a : F2 → Ω → F2, (∀ d, w d ∈ Via see) ∧ (∀ d, a d ∈ Via y) ∧ g = a 0 * w 0 + a 1 * w 1 ∧
    ∀ d γ, blockIs y i γ * w d ∈ Light val y wt (if c γ = d then lo else hi)

variable {i : I} {see : Ω → Z}

theorem blockIs_mul (pos : ∀ u, 0 ≤ wt u) (γ : V f) (h : g ∈ Light val y wt b) : blockIs y i γ * g ∈ Light val y wt b :=
  zero_add b ▸ Light.mul pos (Light.of_blocks (blockIs_mem i γ)) h

/-- A variable of a word that is not active stays as it is. -/
theorem exchangeable_of_idle {c : V f → F2} (pos : ∀ u, 0 ≤ wt u) (seen : g ∈ Via see) (h : g ∈ Light val y wt b) :
    Exchangeable val y wt i see c b b g :=
  ⟨fun _ => g, fun d _ => d, fun _ => seen, fun _ _ _ _ => rfl, funext fun ω => by simp,
    fun d γ => by rw [ite_self]; exact blockIs_mul pos γ h⟩

/-- Let x and z be the bits of a list and of the digest at a position where they meet. Then the player sees x and
z + c x, and one of the bits z + c x and z + c x + x is z. -/
theorem exchangeable_of_meeting {c : V f → F2} {x z : Ω → F2} (pos : ∀ u, 0 ≤ wt u) (seen : x ∈ Via see)
    (seen' : (fun ω => z ω + c (y ω i) * x ω) ∈ Via see) (hz : z ∈ Light val y wt b) (hx : x ∈ Light val y wt b') (le : b ≤ b') :
    Exchangeable val y wt i see c b b' x ∧ Exchangeable val y wt i see c b b' z := by
  let w (d : F2) (ω : Ω) : F2 := z ω + c (y ω i) * x ω + d * x ω
  have known (d) : w d ∈ Via see := add_mem seen' (Submodule.smul_mem _ d seen)
  have weight (d γ) : blockIs y i γ * w d ∈ Light val y wt (if c γ = d then b else b') := by
    have eq : blockIs y i γ * w d = blockIs y i γ * (z + (c γ + d) • x) := funext fun ω => by
      by_cases e : y ω i = γ <;> simp [blockIs, w, e, add_mul, add_assoc]
    rw [eq]
    refine blockIs_mul pos γ ?_
    split_ifs with e
    · rwa [e, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    · exact add_mem (Light.mono hz le) (Submodule.smul_mem _ _ hx)
  exact ⟨⟨w, fun _ _ => 1, known, fun _ _ _ _ => rfl, funext fun ω =>
      (by decide : ∀ x z c : F2, x = 1 * (z + c * x + 0 * x) + 1 * (z + c * x + 1 * x)) _ _ _, weight⟩,
    w, fun d ω => c (y ω i) + d + 1, known, fun _ _ _ e => by simp only [e], funext fun ω =>
      (by decide : ∀ x z c : F2, z = (c + 0 + 1) * (z + c * x + 0 * x) + (c + 1 + 1) * (z + c * x + 1 * x)) _ _ _, weight⟩

variable [Fintype W] [Fintype Pos]

open Classical in
/-- The positions of the word u that are among the variables S. -/
def positions (S : Finset (W × Pos)) (u : W) : Finset Pos := {ι | (u, ι) ∈ S}

theorem sum_positions (S : Finset (W × Pos)) (φ : W × Pos → ℝ) : ∑ v ∈ S, φ v = ∑ u, ∑ ι ∈ positions S u, φ (u, ι) := by
  classical
  simp only [positions, sum_filter]
  rw [← Fintype.sum_prod_type fun v => if v ∈ S then φ v else 0, sum_ite_mem, univ_inter]

/-- Where a codeword is balanced, about half of the variables get the lower weight. -/
theorem weight_le {t r : ℕ} {lo hi : W → ℝ} (le : ∀ u, lo u ≤ hi u) (mean : ∀ u, lo u + (1 / 2 + 1 / t) * (hi u - lo u) ≤ wt u)
    {S : Finset (W × Pos)} {w : Pos → F2} (balanced : ∀ u, Balanced t r (positions S u) w) (d : F2) :
    ∑ v ∈ S, (if w v.2 = d then lo v.1 else hi v.1) ≤ ∑ v ∈ S, wt v.1 + r * ∑ u, (hi u - lo u) := by
  rw [sum_positions, sum_positions, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have eq (ι) : (if w ι = d then lo u else hi u) = lo u + (hi u - lo u) * (if w ι = d then 0 else 1) := by split_ifs <;> ring
  simp only [eq]
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (balanced u d) (sub_nonneg.2 (le u)),
    mul_le_mul_of_nonneg_left (mean u) (Nat.cast_nonneg #(positions S u) : (0 : ℝ) ≤ _)]

variable [DecidableEq I]

/-- **Exceptional values of the block.** Let the player see E. Up to a term of degree κ in the block, a function of the
blocks times E can be made to vanish at any 2^κ values of the block. -/
theorem mem_sup_of_few_exceptions {U : Submodule F2 (Ω → F2)} {E : Ω → F2} {Γ : Finset (V f)} {κ : ℕ} (few : #Γ ≤ 2 ^ κ)
    (others : ∀ ω ω', see ω = see ω' → update (y ω) i 0 = update (y ω') i 0) (seen : E ∈ Via see) (hg : g ∈ Via y)
    (regular : ∀ γ ∉ Γ, ∀ F ∈ Via y, F * (blockIs y i γ * E) ∈ U) : g * E ∈ U ⊔ NormalForm.Poly κ (bitsOf (y · i)) * Via see := by
  obtain ⟨Φ, hΦ⟩ := Via.exists_eq hg
  choose h low agrees using fun y' : I → V f => exists_interpolant Γ κ few fun γ => Φ (update y' i γ)
  let G (ω : Ω) : F2 := h (update (y ω) i 0) (y ω i)
  have split : g * E = ∑ γ, (g - G) * (blockIs y i γ * E) + G * E := funext fun ω => by
    simp [blockIs, Finset.sum_apply, sub_mul]
  rw [split]
  refine Submodule.add_mem_sup (sum_mem fun γ _ => ?_) ?_
  · by_cases exceptional : γ ∈ Γ
    · rw [show (g - G) * (blockIs y i γ * E) = 0 from funext fun ω => ?_]
      · exact zero_mem _
      by_cases e : y ω i = γ
      · simp [G, agrees _ _ (e ▸ exceptional), hΦ]
      · simp [blockIs, e]
    · exact regular γ exceptional _ (sub_mem hg fun ω ω' e => by simp only [G, e])
  · have mem := Submodule.mul_mem_mul (family_mem_mul low (fun ω => update (y ω) i 0) (y · i)) seen
    rw [mul_comm (Via _), mul_assoc] at mem
    exact mul_le_mul_right (Via.mul_le (Via.le_via others) le_rfl) _ mem

open Classical in
/-- **Lemma 16.2.** Suppose that the weight of each word is at least a little more than the mean of the two weights
that its variables can get. Then the step hardly increases the weight of a term, up to terms of low degree in the block. -/
theorem exchange {t r L κ : ℕ} {c : V f → Pos → F2} {lo hi : W → ℝ} (code : ∀ S, #{γ | ¬Balanced t r S (c γ)} ≤ L)
    (few : 2 * Fintype.card W * L ≤ 2 ^ κ) (others : ∀ ω ω', see ω = see ω' → update (y ω) i 0 = update (y ω') i 0)
    (pos : ∀ u, 0 ≤ wt' u) (le : ∀ u, lo u ≤ hi u) (mean : ∀ u, lo u + (1 / 2 + 1 / t) * (hi u - lo u) ≤ wt u)
    (step : ∀ v, Exchangeable val y wt' i see (c · v.2) (lo v.1) (hi v.1) (val v)) :
    Light val y wt b ≤ Light val y wt' (b + 2 * r * ∑ u, (hi u - lo u)) ⊔ NormalForm.Poly κ (bitsOf (y · i)) * Via see := by
  choose w a seen blocks eq weight using step
  refine Submodule.span_le.2 ?_
  rintro _ ⟨F, hF, S, light, rfl⟩
  have prod_mem {Y : Type} {v : Ω → Y} {φ : W × Pos → Ω → F2} (h : ∀ j, φ j ∈ Via v) (s) : ∏ j ∈ s, φ j ∈ Via v :=
    prod_induction φ (· ∈ Via v) (fun _ _ => Via.mul_mem) (fun _ _ _ => rfl) fun j _ => h j
  -- Remove the block from the variables. Those in T become `w v 0`, and the others `w v 1`.
  rw [SetLike.mem_coe, prod_congr rfl fun v _ => eq v, prod_add, mul_sum _ _ F]
  refine Submodule.sum_mem _ fun T hT => ?_
  rw [prod_mul_distrib, prod_mul_distrib, mul_mul_mul_comm, ← mul_assoc F]
  let bad (T : Finset (W × Pos)) : Finset (V f) := univ.biUnion fun u => {γ | ¬Balanced t r (positions T u) (c γ)}
  have count (T) : #(bad T) ≤ Fintype.card W * L := card_biUnion_le.trans (sum_le_card_nsmul _ _ L fun u _ => code _)
  have regular (T d γ) (good : γ ∉ bad T) :
      ∏ v ∈ T, blockIs y i γ * w v d ∈ Light val y wt' (∑ v ∈ T, wt v.1 + r * ∑ u, (hi u - lo u)) :=
    Light.mono (Light.prod pos T fun v => weight v d γ) (weight_le le mean (by simpa [bad] using good) d)
  refine mem_sup_of_few_exceptions (Γ := bad T ∪ bad (S \ T)) ((card_union_le ..).trans (by linarith [count T, count (S \ T)])) others
    (Via.mul_mem (prod_mem (seen · 0) _) (prod_mem (seen · 1) _))
    (Via.mul_mem hF (Via.mul_mem (prod_mem (blocks · 0) _) (prod_mem (blocks · 1) _))) fun γ good G hG => ?_
  rw [mem_union, not_or] at good
  have mem := Light.mul pos (Light.of_blocks hG) (blockIs_mul (i := i) pos γ (Light.mul pos (regular T 0 γ good.1) (regular (S \ T) 1 γ good.2)))
  rw [show blockIs y i γ * ((∏ v ∈ T, blockIs y i γ * w v 0) * ∏ v ∈ S \ T, blockIs y i γ * w v 1) =
    blockIs y i γ * ((∏ v ∈ T, w v 0) * ∏ v ∈ S \ T, w v 1) from funext fun ω => by
      by_cases e : y ω i = γ <;> simp [blockIs, Finset.prod_apply, e]] at mem
  exact Light.mono mem (by linarith [sum_sdiff (f := fun v : W × Pos => wt v.1) (mem_powerset.1 hT)])

end NearLinearGoldreich.Digest
