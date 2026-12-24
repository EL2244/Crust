import CollisionNP.Attackers.Imitation
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Concentration.Hoeffding

/-!
# Sam imitates a collision sampler

Let every value `A(C, ξ)` be an independent sample of `Sam(C)`. Over a uniform `ξ`, the law of `A(C, ξ)` is then the
empirical law of `2 ^ (8 s + 8)` samples from a much smaller set of pairs, so it is very probably close to `Sam(C)`. The
paper bounds the expected distance; we apply Hoeffding's inequality to the frequency of each pair.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-- The empirical law of many samples from a law with at most `K` outcomes is probably close to that law. -/
theorem pr_empirical_far_le {X ι : Type} [Fintype ι] [Nonempty ι] (μ : Law X) {K η : ℝ} (few : #μ.support ≤ K)
    (pos : 0 < η) : ((μ.iid ι).pr fun f => ¬statDist (law f) μ ≤ K * η) ≤ K * (1 / (Fintype.card ι * η ^ 2)) := by
  classical
  have many : (0 : ℝ) < Fintype.card ι * η ^ 2 := mul_pos (Nat.cast_pos.2 Fintype.card_pos) (by positivity)
  have each (x : X) : ((μ.iid ι).pr fun f => η ≤ |(law f).mass x - μ.mass x|) ≤ 1 / (Fintype.card ι * η ^ 2) := by
    simp only [Law.mass_def, pr_law, pr_unif]
    refine (μ.hoeffding_frequency ι (· = x) pos.le).trans ?_
    rw [mul_assoc]
    generalize (Fintype.card ι : ℝ) * η ^ 2 = y at many
    calc 2 * Real.exp (-(2 * y)) ≤ 2 * (1 + 2 * y)⁻¹ := by linarith [Real.exp_neg_le_inv_one_add (x := 2 * y) (by linarith)]
      _ ≤ 1 / y := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) many]
        linarith
  refine le_trans (Law.pr_mono_support _ fun f possible far => ?_) <|
    (Law.pr_exists_mem_le_card_mul _ μ.support fun x _ => each x).trans
      (mul_le_mul_of_nonneg_right few (one_div_pos.2 many).le)
  contrapose! far
  have within : (law f).support ⊆ μ.support := fun x hx =>
    let ⟨i, eq⟩ := mem_support_law.1 hx
    eq ▸ Law.mem_support_pi.1 possible i
  calc statDist (law f) μ ≤ ∑ x ∈ μ.support, |(law f).mass x - μ.mass x| :=
        (statDist_eq_half_sum_of_subset within (Subset.refl _)).trans_le (half_le_self (sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ #μ.support * η := by simpa using sum_le_sum fun x hx => (far x hx).le
    _ ≤ K * η := mul_le_mul_of_nonneg_right few pos.le

/-! ## Sampling any law from `8 s + 8` or more bits -/

/-- The table `f` holds outcomes of `μ`, and a uniform entry has the law `μ` to within `2 ^ -s`. -/
def Tabulates {A : Type} {r : ℕ} (μ : Law A) (s : ℕ) (f : Str r → A) : Prop :=
  (∀ ξ, f ξ ∈ μ.support) ∧ statDist (law f) μ ≤ 1 / 2 ^ s

/-- A table of independent samples very probably does. -/
theorem pr_not_tabulates_le {A : Type} {μ : Law A} {s r : ℕ} (few : #μ.support ≤ 2 ^ s) (enough : 8 * s + 8 ≤ r) :
    (μ.iid (Str r)).pr (¬Tabulates μ s ·) ≤ 1 / 2 ^ (2 * s + 5) := calc
  _ ≤ (μ.iid (Str r)).pr fun f => ¬statDist (law f) μ ≤ 2 ^ s * (1 / 2 ^ (2 * s)) :=
    Law.pr_mono_support _ fun f possible => mt fun close =>
      ⟨Law.mem_support_pi.1 possible, close.trans_eq (by field_simp; ring)⟩
  _ ≤ _ := pr_empirical_far_le _ (by exact_mod_cast few) (by positivity)
  _ = 1 / 2 ^ (r - 5 * s) := by
    obtain ⟨u, rfl⟩ : ∃ u, r = u + 5 * s := ⟨r - 5 * s, by omega⟩
    rw [card_strings, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

/-- If Sam can draw from `μ k` for each key `k`, then it can imitate a function that tabulates all these laws. -/
theorem imitable_tabulates {K A : Type} [Coded K] [Coded A] {μ : K → Law A} (hμ : Drawable enc μ) (s r : K → ℕ)
    (long : ∀ k, codeLength k ≤ s k) (few : ∀ k, #(μ k).support ≤ 2 ^ s k) (enough : ∀ k, 8 * s k + 8 ≤ r k) :
    Imitable fun O : (Σ k, Str (r k)) → A => ∀ k, Tabulates (μ k) (s k) fun ξ => O ⟨k, ξ⟩ := by
  classical
  choose table _ good using fun k => Law.exists_not_of_pr_lt_one _ <|
    (pr_not_tabulates_le (few k) (enough k)).trans_lt ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
  refine ⟨fun q => μ q.1, fun q => table q.1 q.2, hμ.pull _ PTree.self.fst, fun S₀ => ?_⟩
  let keys : Finset K := S₀.image Sigma.fst
  refine ⟨keys.sigma fun _ => univ, fun q hq => mem_sigma.2 ⟨mem_image_of_mem _ hq, mem_univ _⟩, ?_⟩
  refine le_trans (Law.pr_mono_support _ fun O possible fails => ?_)
    (pr_exists_le_of_codeLength (S := keys) (bad := fun k O => ¬Tabulates (μ k) (s k) fun ξ => O ⟨k, ξ⟩) fun k hk => ?_)
  · obtain ⟨k, bad⟩ := not_forall.1 fails
    refine ⟨k, not_not.1 fun out => good k ?_, bad⟩
    have same (ξ) : O ⟨k, ξ⟩ = table k ξ := eq_of_mem_support_randomOn possible fun h => out (mem_sigma.1 h).1
    simpa only [same] using bad
  · rw [← Law.pr_map _ (fun (O : (Σ k, Str (r k)) → A) ξ => O ⟨k, ξ⟩) (¬Tabulates (μ k) (s k) ·),
      randomOn_map_comp sigma_mk_injective fun ξ => mem_sigma.2 ⟨hk, mem_univ _⟩]
    exact (pr_not_tabulates_le (few k) (enough k)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by have := long k; omega)))

/-! ## Random collisions -/

variable {n m s : ℕ} {f : Str n → Str m}

/-- Sam's answer for one circuit is a random collision. -/
theorem sam_one_circuit (C : Netlist (Fin n) (Fin m)) : Sam ⟨n, m, 1, fun _ => C⟩ = randomCollision C.run :=
  (unif (Str n)).bind_congr fun x =>
    congrArg (Law.map · fun x' => answer [x, x']) (Law.pi_map_apply (fun _ : Fin 1 => sibling C.run x) 0)

theorem exists_pair {a : Answer} (h : a ∈ (randomCollision f).support) : ∃ x x' : Str n, a = answer [x, x'] :=
  let ⟨x, _, h⟩ := Law.mem_support_bind.1 h
  let ⟨x', _, eq⟩ := Law.mem_support_map.1 h
  ⟨x, x', eq.symm⟩

theorem card_support_randomCollision_le (f : Str n → Str m) (le : 2 * n ≤ s) : #(randomCollision f).support ≤ 2 ^ s := calc
  _ ≤ #(univ.image fun p : Str n × Str n => answer [p.1, p.2]) := card_le_card fun a h =>
    let ⟨x, x', eq⟩ := exists_pair h
    mem_image.2 ⟨(x, x'), mem_univ _, eq.symm⟩
  _ ≤ 2 ^ (n + n) := card_image_le.trans (by simp [pow_add])
  _ ≤ 2 ^ s := Nat.pow_le_pow_right Nat.two_pos (by omega)

theorem Tabulates.samplesCollisions {r : ℕ} {sample : Str r → Answer} (h : Tabulates (randomCollision f) s sample) {t : ℕ}
    (le : t ≤ s) : SamplesCollisions f (1 / 2 ^ t) sample :=
  ⟨fun ξ => exists_pair (h.1 ξ), h.2.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two le))⟩

/-- The description of a circuit spends two bits on each input. -/
theorem Circ.two_mul_inputs_le (C : Circ) : 2 * C.1 ≤ codeLength C := by
  have size : codeLength C = (enc C.1).size + (enc C.2).size + 1 := codeLength_eq C
  rw [size, size_enc_nat]
  omega

theorem drawable_randomCollision : Drawable enc fun C : Circ => randomCollision C.2.2.run :=
  (drawable_sam (q := fun C : Circ => ⟨C.1, C.2.1, 1, fun _ => C.2.2⟩) (by polytime)).congr fun _ => (sam_one_circuit _).symm

theorem imitable_collisionSampler : Imitable IsCollisionSampler :=
  (imitable_tabulates drawable_randomCollision codeLength _ (fun _ => le_rfl)
    (fun C => card_support_randomCollision_le _ (Circ.two_mul_inputs_le C)) fun _ => le_rfl).mono
      fun _ h C => (h C).samplesCollisions le_rfl

theorem Family.drawable_randomCollision {K : Type} [Coded K] (H : Family K) :
    Drawable enc fun k => randomCollision (H.hash k) :=
  let ⟨_, hC, computes⟩ := H.exists_circuit
  (CollisionNP.drawable_randomCollision.pull _ hC).congr fun k => congrArg randomCollision (computes k).symm

/-- For a family, `s` is padded so that it covers the key, a pair of inputs and the accuracy. -/
theorem Family.imitable_sampler {K : Type} [Coded K] (H : Family K) {t r : K → ℕ}
    (enough : ∀ k, 8 * (codeLength k + 2 * H.inputs k + t k) + 8 ≤ r k) :
    Imitable fun O : (Σ k, Str (r k)) → Answer => ∀ k, SamplesCollisions (H.hash k) (1 / 2 ^ t k) fun ξ => O ⟨k, ξ⟩ :=
  (imitable_tabulates H.drawable_randomCollision (fun k => codeLength k + 2 * H.inputs k + t k) r (fun _ => by omega)
    (fun _ => card_support_randomCollision_le _ (by omega)) enough).mono
      fun _ h k => (h k).samplesCollisions (Nat.le_add_left ..)

end CollisionNP
