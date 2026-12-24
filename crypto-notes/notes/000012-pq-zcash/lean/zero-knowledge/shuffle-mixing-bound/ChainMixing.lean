import Mathlib
namespace ShuffleMix
open Finset
/-! ## chain_mixing_bound from the mixing hypothesis -/
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
noncomputable def avg (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G
noncomputable def conv (f g : G → ℝ) (s : G) : ℝ := avg fun x => f (s * x⁻¹) * g x
noncomputable def cen (f : G → ℝ) (s : G) : ℝ := f s - avg f
noncomputable def n2 (f : G → ℝ) : ℝ := avg fun x => f x ^ 2
/-- follows from: every nontrivial irreducible representation has dimension at least D -/
def Mix (G : Type*) [Group G] [Fintype G] (D : ℝ) : Prop :=
  ∀ f g : G → ℝ, avg f = 0 → n2 (conv f g) ≤ n2 f * n2 g / D

omit [DecidableEq G] in
lemma cpos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos

omit [DecidableEq G] [Group G] in
lemma avg_equiv (f : G → ℝ) (e : G ≃ G) : avg (fun x => f (e x)) = avg f := by
  simp only [avg]; rw [Equiv.sum_comp e f]

omit [DecidableEq G] in
lemma avg_l (f : G → ℝ) (s : G) : avg (fun x => f (s * x⁻¹)) = avg f :=
  avg_equiv f ((Equiv.inv G).trans (Equiv.mulLeft s))

omit [DecidableEq G] in
lemma avg_conv (f g : G → ℝ) : avg (conv f g) = avg f * avg g := by
  have c := (cpos (G := G)).ne'
  have h : ∀ x : G, ∑ s, f (s * x⁻¹) * g x = (∑ y, f y) * g x := by
    intro x
    rw [← Finset.sum_mul, Equiv.sum_comp (Equiv.mulRight x⁻¹) f |>.symm]
    simp
  simp only [conv, avg]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [h]
  rw [← Finset.mul_sum]; field_simp

omit [DecidableEq G] in
lemma avg_cen (f : G → ℝ) : avg (cen f) = 0 := by
  have c := (cpos (G := G)).ne'
  simp only [cen, avg, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

omit [DecidableEq G] in
lemma cen_conv (f g : G → ℝ) : cen (conv f g) = conv (cen f) (cen g) := by
  have c := (cpos (G := G)).ne'
  funext s
  have l := avg_l f s
  rw [cen, avg_conv]
  simp only [conv, cen]
  generalize ha : avg f = a at l ⊢
  generalize hb : avg g = b
  simp only [avg] at l hb ⊢
  have e : ∀ x : G, (f (s * x⁻¹) - a) * (g x - b)
      = f (s * x⁻¹) * g x - b * f (s * x⁻¹) - a * g x + a * b := fun x => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    card_univ, nsmul_eq_mul]
  rw [div_eq_iff c] at l hb
  rw [l, hb]; field_simp; ring

omit [DecidableEq G] in
lemma n2_nonneg (f : G → ℝ) : 0 ≤ n2 f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (cpos (G := G)).le

omit [DecidableEq G] in
lemma var_le (f : G → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : n2 (cen f) ≤ 1/4 := by
  have c := cpos (G := G)
  have z := avg_cen f
  simp only [n2, avg] at z ⊢
  rw [div_eq_iff c.ne', zero_mul] at z
  rw [div_le_iff₀ c]
  have : ∀ x, cen f x ^ 2 ≤ 1/4 + (1 - 2 * avg f) * cen f x := by
    intro x
    have := h x
    simp only [cen]
    nlinarith [sq_nonneg (avg f - 1/2), mul_nonneg this.1 (sub_nonneg.2 this.2)]
  calc ∑ x, cen f x ^ 2 ≤ ∑ x, (1/4 + (1 - 2 * avg f) * cen f x) := Finset.sum_le_sum fun x _ => this x
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, z]; simp; ring

/-- stages after the first; e is any fixed relabelling between stages (translation, conjugation) -/
noncomputable def chain (f1 : G → ℝ) : List ((G → ℝ) × (G ≃ G)) → G → ℝ
  | [] => f1
  | p :: ps => conv p.1 fun x => chain f1 ps (p.2 x)

omit [DecidableEq G] in
lemma var_chain (D : ℝ) (hD : 0 < D) (H : Mix G D) (f1 : G → ℝ) (h1 : ∀ x, 0 ≤ f1 x ∧ f1 x ≤ 1)
    (ps : List ((G → ℝ) × (G ≃ G))) (hp : ∀ p ∈ ps, ∀ x, 0 ≤ p.1 x ∧ p.1 x ≤ 1) :
    n2 (cen (chain f1 ps)) ≤ 1/4 * (1/(4*D)) ^ ps.length := by
  induction ps with
  | nil => simpa [chain] using var_le f1 h1
  | cons p ps ih =>
    have ih := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have v := var_le p.1 (hp p List.mem_cons_self)
    have e : n2 (cen fun x => chain f1 ps (p.2 x)) = n2 (cen (chain f1 ps)) := by
      simp only [n2, cen]
      rw [avg_equiv (chain f1 ps) p.2]
      exact avg_equiv (fun x => (chain f1 ps x - avg (chain f1 ps)) ^ 2) p.2
    rw [chain, cen_conv]
    refine (H _ _ (avg_cen _)).trans ?_
    rw [e, List.length_cons, pow_succ]
    have : n2 (cen p.1) * n2 (cen (chain f1 ps)) ≤ 1/4 * (1/4 * (1/(4*D)) ^ ps.length) :=
      mul_le_mul v ih (n2_nonneg _) (by norm_num)
    rw [div_le_iff₀ hD]
    refine this.trans (le_of_eq ?_)
    field_simp

omit [DecidableEq G] in
/-- B = length + 1 stages: TV^2 <= 4^(-B-1) D^(-(B-1)), TV = E|F - EF|/2 -/
theorem chain_mixing_bound (D : ℝ) (hD : 0 < D) (H : Mix G D) (f1 : G → ℝ) (h1 : ∀ x, 0 ≤ f1 x ∧ f1 x ≤ 1)
    (ps : List ((G → ℝ) × (G ≃ G))) (hp : ∀ p ∈ ps, ∀ x, 0 ≤ p.1 x ∧ p.1 x ≤ 1) :
    (avg (fun s => |chain f1 ps s - avg (chain f1 ps)|) / 2) ^ 2
      ≤ 1 / (4 ^ (ps.length + 2) * D ^ ps.length) := by
  have c := cpos (G := G)
  have v := var_chain D hD H f1 h1 ps hp
  have cs : avg (fun s => |chain f1 ps s - avg (chain f1 ps)|) ^ 2 ≤ n2 (cen (chain f1 ps)) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset G)) (f := fun s => |cen (chain f1 ps) s|)
    simp only [sq_abs, card_univ] at this
    change ((∑ s, |cen (chain f1 ps) s|) / Fintype.card G) ^ 2 ≤ (∑ s, cen (chain f1 ps) s ^ 2) / Fintype.card G
    rw [div_pow, div_le_div_iff₀ (by positivity) c]
    nlinarith
  have e : (1:ℝ) / (4 ^ (ps.length + 2) * D ^ ps.length) = (1/4 * (1/(4*D)) ^ ps.length) / 4 := by
    rw [div_pow, mul_pow, pow_add, one_pow]; field_simp
  rw [e, div_pow]; linarith
end ShuffleMix

namespace ShuffleMix
open Finset
variable {G : Type*} [Group G] [Fintype G]
/-- every nonzero right-invariant space of mean-zero real functions has dimension at least D -/
def Quasi (G : Type*) [Group G] [Fintype G] (D : ℝ) : Prop :=
  ∀ W : Submodule ℝ (EuclideanSpace ℝ G), W ≠ ⊥ → (∀ g ∈ W, ∑ x, g x = 0) →
    (∀ g ∈ W, ∀ a, WithLp.toLp 2 (fun x => g (x * a)) ∈ W) → D ≤ Module.finrank ℝ W

def NN (g : G → ℝ) : ℝ := ∑ x, g x ^ 2
def AA (f g : G → ℝ) : ℝ := ∑ s, (∑ x, f (s * x⁻¹) * g x) ^ 2

lemma exists_max (f : G → ℝ) : ∃ (l : ℝ) (g0 : EuclideanSpace ℝ G), g0 ≠ 0 ∧ AA f g0 = l * NN g0 ∧
    ∀ g : G → ℝ, AA f g ≤ l * NN g := by
  have hN : ∀ g : EuclideanSpace ℝ G, NN g = ‖g‖ ^ 2 := fun g => by
    rw [EuclideanSpace.norm_sq_eq]; simp [NN]
  have ne : (Metric.sphere (0 : EuclideanSpace ℝ G) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have ct : Continuous fun g : EuclideanSpace ℝ G => AA f g := by
    unfold AA; fun_prop
  obtain ⟨g0, h0, hm⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ G) 1).exists_isMaxOn ne ct.continuousOn
  have n0 : ‖g0‖ = 1 := by simpa using h0
  refine ⟨AA f g0, g0, by rintro rfl; simp at n0, by rw [hN, n0]; ring, fun g => ?_⟩
  let g' : EuclideanSpace ℝ G := WithLp.toLp 2 g
  change AA f g' ≤ AA f g0 * NN g'
  by_cases z : g' = 0
  · rw [z]; simp [AA, NN]
  · have p : ‖g'‖ ≠ 0 := norm_ne_zero_iff.2 z
    have m : (‖g'‖⁻¹ • g') ∈ Metric.sphere (0 : EuclideanSpace ℝ G) 1 := by
      simp [norm_smul, p]
    have := hm m
    have e : AA f g' = ‖g'‖ ^ 2 * AA f (‖g'‖⁻¹ • g' : EuclideanSpace ℝ G) := by
      simp only [AA, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp
    rw [e, hN, mul_comm]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

theorem mix_of_quasi (D : ℝ) (hD : 0 < D) (H : Quasi G D) : Mix G D := by
  intro f g hf
  have c := cpos (G := G)
  have f0 : ∑ x, f x = 0 := by
    simpa [avg, c.ne'] using hf
  have fl : ∀ (φ : G → ℝ) (s : G), ∑ x, φ (s * x⁻¹) = ∑ x, φ x := fun φ s =>
    Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft s)) φ
  obtain ⟨l, g0, g0ne, g0eq, hl⟩ := exists_max f
  have key : D * l ≤ Fintype.card G * NN f := by
    have p : 0 ≤ Fintype.card G * NN f := mul_nonneg c.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_cases l0 : l ≤ 0
    · nlinarith
    have l0 : 0 < l := not_le.1 l0
    let W : Submodule ℝ (EuclideanSpace ℝ G) :=
      { carrier := {g | AA f g = l * NN g}
        zero_mem' := by simp [AA, NN]
        add_mem' := by
          intro a b ha hb
          have ha : AA f a = l * NN a := ha
          have hb : AA f b = l * NN b := hb
          have h1 := hl (fun x => a x + b x)
          have h2 := hl (fun x => a x - b x)
          have pa : AA f (fun x => a x + b x) + AA f (fun x => a x - b x) = 2 * AA f a + 2 * AA f b := by
            simp only [AA, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ => by ring
          have pn : NN (fun x => a x + b x) + NN (fun x => a x - b x) = 2 * NN a + 2 * NN b := by
            simp only [NN]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ => by ring
          change AA f (fun x => a x + b x) = l * NN (fun x => a x + b x)
          have : l * NN (fun x => a x + b x) + l * NN (fun x => a x - b x) = 2 * (l * NN a) + 2 * (l * NN b) := by
            rw [← mul_add, pn]; ring
          linarith
        smul_mem' := by
          intro t a ha
          have ha : AA f a = l * NN a := ha
          change AA f (fun x => t * a x) = l * NN (fun x => t * a x)
          have e1 : AA f (fun x => t * a x) = t ^ 2 * AA f a := by
            simp only [AA, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← mul_pow, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun x _ => by ring
          have e2 : NN (fun x => t * a x) = t ^ 2 * NN a := by
            simp only [NN, Finset.mul_sum, mul_pow]
          rw [e1, e2, ha]; ring }
    have mem : ∀ a : EuclideanSpace ℝ G, a ∈ W ↔ AA f a = l * NN a := fun a => Iff.rfl
    have dim : D ≤ Module.finrank ℝ W := by
      refine H W ((Submodule.ne_bot_iff _).2 ⟨g0, g0eq, g0ne⟩) ?_ ?_
      · intro a ha
        rw [mem] at ha
        obtain ⟨m, hm⟩ : ∃ m : ℝ, ∑ x, a x = Fintype.card G * m := ⟨(∑ x, a x) / Fintype.card G, by field_simp⟩
        have h1 := hl (fun x => a x - m)
        have e1 : AA f (fun x => a x - m) = AA f a := by
          simp only [AA, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, fl f, f0, zero_mul, sub_zero]
        have e2 : NN (fun x => a x - m) = NN a - Fintype.card G * m ^ 2 := by
          simp only [NN, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, hm, Finset.sum_const, card_univ, nsmul_eq_mul]
          ring
        rw [e1, e2, ha] at h1
        have h2 : l * Fintype.card G * m ^ 2 ≤ 0 := by nlinarith
        have h3 : m ^ 2 ≤ 0 := by
          by_contra hc
          have := mul_pos (mul_pos l0 c) (not_le.1 hc)
          linarith
        have : m = 0 := by nlinarith
        rw [hm, this, mul_zero]
      · intro a ha t
        rw [mem] at ha ⊢
        change AA f (fun x => a (x * t)) = l * NN (fun x => a (x * t))
        have e2 : NN (fun x => a (x * t)) = NN a := Equiv.sum_comp (Equiv.mulRight t) fun x => a x ^ 2
        have e1 : AA f (fun x => a (x * t)) = AA f a := by
          simp only [AA]
          rw [← Equiv.sum_comp (Equiv.mulRight t) fun s => (∑ x, f (s * x⁻¹) * a x) ^ 2]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Equiv.sum_comp (Equiv.mulRight t) fun x => f (Equiv.mulRight t s * x⁻¹) * a x]
          simp [mul_assoc]
        rw [e1, e2, ha]
    let b := stdOrthonormalBasis ℝ W
    have ob : Orthonormal ℝ fun i => (b i : EuclideanSpace ℝ G) :=
      (W.subtypeₗᵢ.orthonormal_comp_iff (v := b)).2 b.orthonormal
    have s1 : ∀ i, AA f (b i : EuclideanSpace ℝ G) = l := by
      intro i
      have n1 : NN (b i : EuclideanSpace ℝ G) = 1 := by
        have := ob.1 i
        have h : ‖(b i : EuclideanSpace ℝ G)‖ ^ 2 = 1 := by rw [this]; ring
        rw [EuclideanSpace.norm_sq_eq] at h
        simpa [NN] using h
      rw [(mem _).1 (b i).2, n1, mul_one]
    have s2 : ∀ s : G, ∑ i, (∑ x, f (s * x⁻¹) * (b i : EuclideanSpace ℝ G) x) ^ 2 ≤ NN f := by
      intro s
      have := ob.sum_inner_products_le (s := univ) (WithLp.toLp 2 fun x => f (s * x⁻¹))
      rw [EuclideanSpace.norm_sq_eq] at this
      rw [NN, ← fl (fun x => f x ^ 2) s]
      simpa [PiLp.inner_apply] using this
    have s3 : (Module.finrank ℝ W : ℝ) * l ≤ Fintype.card G * NN f := by
      calc (Module.finrank ℝ W : ℝ) * l = ∑ i, AA f (b i : EuclideanSpace ℝ G) := by simp [s1]
        _ = ∑ s : G, ∑ i, (∑ x, f (s * x⁻¹) * (b i : EuclideanSpace ℝ G) x) ^ 2 := Finset.sum_comm
        _ ≤ ∑ _s : G, NN f := Finset.sum_le_sum fun s _ => s2 s
        _ = _ := by simp
    nlinarith
  have ng : 0 ≤ NN g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fin : D * AA f g ≤ Fintype.card G * NN f * NN g := by
    have := hl g
    nlinarith
  have e1 : n2 (conv f g) = AA f g / Fintype.card G ^ 3 := by
    simp only [n2, conv, avg, AA, div_pow, ← Finset.sum_div]; field_simp
  have e2 : n2 f * n2 g / D = Fintype.card G * NN f * NN g / D / Fintype.card G ^ 3 := by
    simp only [n2, avg, NN]; field_simp
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ hD]; linarith
end ShuffleMix
namespace ShuffleMix
/-- chain_mixing_bound under the dimension hypothesis alone -/
theorem chain_mixing_bound_of_quasi {G : Type*} [Group G] [Fintype G] (D : ℝ) (hD : 0 < D) (H : Quasi G D) (f1 : G → ℝ)
    (h1 : ∀ x, 0 ≤ f1 x ∧ f1 x ≤ 1) (ps : List ((G → ℝ) × (G ≃ G))) (hp : ∀ p ∈ ps, ∀ x, 0 ≤ p.1 x ∧ p.1 x ≤ 1) :
    (avg (fun s => |chain f1 ps s - avg (chain f1 ps)|) / 2) ^ 2
      ≤ 1 / (4 ^ (ps.length + 2) * D ^ ps.length) :=
  chain_mixing_bound D hD (mix_of_quasi D hD H) f1 h1 ps hp
end ShuffleMix
#print axioms ShuffleMix.mix_of_quasi
#print axioms ShuffleMix.chain_mixing_bound_of_quasi

namespace ShuffleMix
open Finset
variable {G : Type*} [Group G] [Fintype G]
/-- p(1-p) for the mean p of a test -/
noncomputable def pv (f : G → ℝ) : ℝ := avg f * (1 - avg f)

lemma var_le_p (f : G → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : n2 (cen f) ≤ pv f := by
  have c := cpos (G := G)
  have z := avg_cen f
  simp only [n2]
  simp only [avg] at z
  rw [div_eq_iff c.ne', zero_mul] at z
  have : ∀ x, cen f x ^ 2 ≤ pv f + (1 - 2 * avg f) * cen f x := by
    intro x
    have := h x
    simp only [cen, pv]
    nlinarith [mul_nonneg this.1 (sub_nonneg.2 this.2)]
  have s : ∑ x, cen f x ^ 2 ≤ pv f * Fintype.card G :=
    calc ∑ x, cen f x ^ 2 ≤ ∑ x, (pv f + (1 - 2 * avg f) * cen f x) := Finset.sum_le_sum fun x _ => this x
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, z]; simp; ring
  show (∑ x, cen f x ^ 2) / Fintype.card G ≤ pv f
  rw [div_le_iff₀ c]; exact s

lemma var_chain_p (D : ℝ) (hD : 0 < D) (H : Mix G D) (f1 : G → ℝ) (h1 : ∀ x, 0 ≤ f1 x ∧ f1 x ≤ 1)
    (ps : List ((G → ℝ) × (G ≃ G))) (hp : ∀ p ∈ ps, ∀ x, 0 ≤ p.1 x ∧ p.1 x ≤ 1) :
    n2 (cen (chain f1 ps)) ≤ pv f1 * (ps.map fun p => pv p.1).prod / D ^ ps.length := by
  induction ps with
  | nil => simpa [chain] using var_le_p f1 h1
  | cons p ps ih =>
    have ih := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have v := var_le_p p.1 (hp p List.mem_cons_self)
    have e : n2 (cen fun x => chain f1 ps (p.2 x)) = n2 (cen (chain f1 ps)) := by
      simp only [n2, cen]
      rw [avg_equiv (chain f1 ps) p.2]
      exact avg_equiv (fun x => (chain f1 ps x - avg (chain f1 ps)) ^ 2) p.2
    rw [chain, cen_conv]
    refine (H _ _ (avg_cen _)).trans ?_
    rw [e, List.length_cons, pow_succ, List.map_cons, List.prod_cons]
    have : n2 (cen p.1) * n2 (cen (chain f1 ps)) ≤ pv p.1 * (pv f1 * (ps.map fun p => pv p.1).prod / D ^ ps.length) :=
      mul_le_mul v ih (n2_nonneg _) ((n2_nonneg _).trans v)
    rw [div_le_iff₀ hD]
    refine this.trans (le_of_eq ?_)
    field_simp

/-- the bound in the means: TV^2 <= (1/4) D^(-(B-1)) prod p_t (1 - p_t), TV = E|F - prod p_t|/2 -/
theorem chain_mean_product_bound (D : ℝ) (hD : 0 < D) (H : Quasi G D) (f1 : G → ℝ) (h1 : ∀ x, 0 ≤ f1 x ∧ f1 x ≤ 1)
    (ps : List ((G → ℝ) × (G ≃ G))) (hp : ∀ p ∈ ps, ∀ x, 0 ≤ p.1 x ∧ p.1 x ≤ 1) :
    (avg (fun s => |chain f1 ps s - avg f1 * (ps.map fun p => avg p.1).prod|) / 2) ^ 2
      ≤ pv f1 * (ps.map fun p => pv p.1).prod / D ^ ps.length / 4 := by
  have c := cpos (G := G)
  have m : ∀ qs : List ((G → ℝ) × (G ≃ G)), avg (chain f1 qs) = avg f1 * (qs.map fun p => avg p.1).prod := by
    intro qs
    induction qs with
    | nil => simp [chain]
    | cons p qs ih => rw [chain, avg_conv, avg_equiv (chain f1 qs) p.2, ih, List.map_cons, List.prod_cons]; ring
  rw [← m ps]
  have v := var_chain_p D hD (mix_of_quasi D hD H) f1 h1 ps hp
  have cs : avg (fun s => |chain f1 ps s - avg (chain f1 ps)|) ^ 2 ≤ n2 (cen (chain f1 ps)) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset G)) (f := fun s => |cen (chain f1 ps) s|)
    simp only [sq_abs, card_univ] at this
    change ((∑ s, |cen (chain f1 ps) s|) / Fintype.card G) ^ 2 ≤ (∑ s, cen (chain f1 ps) s ^ 2) / Fintype.card G
    rw [div_pow, div_le_div_iff₀ (by positivity) c]
    nlinarith
  rw [div_pow]; linarith
end ShuffleMix
#print axioms ShuffleMix.chain_mean_product_bound
