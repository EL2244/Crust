import DecodingToLWE.LongLists.Hybrids
import Shared.Probability.Birthday
import Shared.Probability.Triangular

/-! # Lists that are uniform apart from one solution (the end of Lemma 9.6)

Suppose that one entry from each list, chosen by `b`, sums to zero and that the entries are otherwise uniform. Add a uniform
target to the first list and shuffle every list. The result is exactly the real case of sparse subset sum.

The paper shows that the entries are otherwise uniform by computing all linear relations among them. Here it is seen
directly: apart from one of them, the entries are a triangular function of the free values of the masks. -/

noncomputable section
namespace DecodingToLWE.Garbling
open Classical
local prefix:max "#" => Fintype.card
variable {G I J X : Type}

/-- Permute list `i` by `σ i`. -/
def shuffle (σ : I → Equiv.Perm J) (a : I × J → G) : I × J → G := fun r => a (r.1, (σ r.1).symm r.2)

variable [AddCommGroup G] (i₀ : I)

/-- The vector `y` in every place of list `i₀`, and zero elsewhere. -/
def inList (y : G) : I × J → G := fun r => if r.1 = i₀ then y else 0

variable [Fintype I]

theorem sum_add_inList (b : I → J) (y : G) (a : I × J → G) :
    ∑ i, (a + inList i₀ y : I × J → G) (i, b i) = ∑ i, a (i, b i) + y := by
  simp [inList, Finset.sum_add_distrib]

/-- Correct the chosen entry of list `i₀` so that the entries chosen by `b` sum to zero. -/
def plant (b : I → J) (a : I × J → G) : I × J → G := a - Pi.single (i₀, b i₀) (∑ i, a (i, b i))

theorem sum_plant (b : I → J) (a : I × J → G) : ∑ i, plant i₀ b a (i, b i) = 0 := by
  have once (i) : (i, b i) = (i₀, b i₀) ↔ i = i₀ := ⟨congrArg Prod.fst, fun h => h ▸ rfl⟩
  simp only [plant, Pi.sub_apply, Pi.single_apply, once, Finset.sum_sub_distrib]
  simp

/-- The other entries determine the corrected one. -/
theorem plant_eq {b : I → J} {a a' : I × J → G} (zero : ∑ i, a' (i, b i) = 0) (agree : ∀ r, r ≠ (i₀, b i₀) → a r = a' r) :
    plant i₀ b a = a' := funext fun r => by
  by_cases corrected : r = (i₀, b i₀)
  · have difference : ∑ i, (a (i, b i) - a' (i, b i)) = a (i₀, b i₀) - a' (i₀, b i₀) :=
      Fintype.sum_eq_single i₀ fun i ne => sub_eq_zero.2 (agree _ (ne_of_apply_ne Prod.fst ne))
    rw [Finset.sum_sub_distrib, zero, sub_zero] at difference
    simp [plant, corrected, difference]
  · simp [plant, corrected, agree r corrected]

variable [Finite G] [Fintype J]

/-- The last step of the reduction: add a uniform target to the first list, and shuffle each list. -/
def publish (a : I × J → G) : Law ((I × J → G) × G) := do
  let y ← unif G
  let σ ← unif (I → Equiv.Perm J)
  pure (shuffle σ (a + inList i₀ y), y)

theorem publish_efficient [Layout G] {B : Prims} {K : ℕ} (adds : Adds G B (K ^ 2)) (two : 2 ≤ K) (hI : #I ≤ K) (hJ : #J ≤ K) :
    Prog B (publish i₀ : (I × J → G) → _) (K ^ 20) := by
  have := adds.size
  refine Prog.congr (f := fun a => do
    let y ← unif G
    let σ ← (fun σ (r : I × J) => (σ r.1).symm r.2) <$> unif (I → Equiv.Perm J)
    let lists ← pure fun i j => a (i, j) + if i = i₀ then y else 0
    pure (fun r => lists r.1 (σ r), y)) ?_ fun _ => rfl
  wire [adds.add]
  sized

theorem ex_shuffle (σ : I → Equiv.Perm J) (F : (I × J → G) → ℝ) : ((unif _).ex fun a => F (shuffle σ a)) = (unif _).ex F :=
  ex_unif_equiv ((Equiv.prodCongrRight σ).arrowCongr (.refl G)) F

/-- Uniform lists give the uniform case. -/
theorem publish_uniform : unif (I × J → G) >>= publish i₀ = unif _ := ext_ex fun F => by
  simp only [publish, ex_bind, ex_pure]
  rw [ex_unif_pair]
  refine (ex_comm _ _ _).trans (Eq.trans (ex_congr fun y => ?_) (ex_comm _ _ _))
  refine (ex_comm _ _ _).trans (Eq.trans (ex_congr fun σ => ?_) (ex_const _ _))
  exact (ex_unif_add _ fun a => F (shuffle σ a, y)).trans (ex_shuffle σ fun a => F (a, y))

variable [Nonempty J]

/-- Lists that are uniform apart from one zero sum give the real case. -/
theorem publish_planted (b : I → J) :
    plant i₀ b <$> unif (I × J → G) >>= publish i₀ = (subsetSumIn G I J).real := ext_ex fun F => by
  -- With the target added the lists are uniform, and the target is the sum of the chosen entries.
  have uniform := ex_unif_onto (fun q : (I × J → G) × G => plant i₀ b q.1 + inList i₀ q.2)
    (fun p q => funext fun r => by
      simp only [inList, plant, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Finset.sum_add_distrib]
      split_ifs <;> abel)
    (fun a => ⟨(a + inList i₀ (- ∑ i, a (i, b i)), ∑ i, a (i, b i)), by
      dsimp only
      rw [plant_eq i₀ (by rw [sum_add_inList, add_neg_cancel]) fun _ _ => rfl]
      funext r
      by_cases h : r.1 = i₀ <;> simp [inList, h]⟩)
    fun a => (unif (I → Equiv.Perm J)).ex fun σ => F (shuffle σ a, ∑ i, a (i, b i))
  simp only [ex_unif_pair, sum_add_inList, sum_plant, zero_add] at uniform
  simp only [publish, subsetSumIn, knapsack, vsUniform, oneFromEach, ex_bind, ex_pure, ex_map, sum_pick_smul]
  refine uniform.trans ((ex_comm _ _ _).trans (Eq.trans ?_ (ex_comm _ _ _)))
  -- The shuffle moves the solution to uniform places.
  refine Eq.trans (ex_congr fun σ => ?_) (ex_unif_comp (law_pi_unif fun i => law_perm_apply (b i)) _)
  refine Eq.trans (ex_congr fun a => ?_) (ex_shuffle σ _)
  simp [shuffle]

omit [Fintype I] in
/-- Uniform free values stay uniform if something is added to each that depends only on later ones and on `first`. -/
theorem law_add_later [Fintype X] {first : X} {order : X → ℕ} {rest : (X → G) → X → G}
    (later : ∀ y, DependsOn (rest · y) {z | z = first ∨ order y < order z}) :
    (law fun p : X → G => p + fun y => if y = first then 0 else rest p y) = unif _ := by
  refine law_triangular_add (fun z => if z = first then 0 else ∑ y, order y + 1 - order z) fun y p q agree => ?_
  have bound (z) : order z ≤ ∑ y, order y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  split
  · rfl
  refine later y fun z h => agree z ?_
  have := bound y
  rw [ite_eq_right ‹¬ y = first›]
  split
  exacts [by omega, by have := h.resolve_left ‹_›; omega]

/-- **The planted solution.** Let each active place `r` hold its own free value `p (part r)` plus something that depends only on
later ones, and let the other places be uniform. Suppose that the entries chosen by `b` always sum to zero. Unless one of them has
non-zero noise, the output is then the real case of subset sum. -/
theorem planted_solution [Fintype X] (ν : Law G) {active : I × J → Prop} {part : I × J → X} {rest : (X → G) → X → G} (b : I → J)
    (order : X → ℕ) (distinct : ∀ r r', active r → active r' → part r = part r' → r = r') (chosen : ∀ i, active (i, b i))
    (later : ∀ y, DependsOn (rest · y) {z | z = part (i₀, b i₀) ∨ order y < order z})
    (zero : ∀ p : X → G, ∑ i, (p (part (i, b i)) + rest p (part (i, b i))) = 0) (clean : #I * ν.pr (· ≠ 0) ≤ 1 / 2) :
    DenseIn (1 / 2) (subsetSumIn G I J).real
      ((unif (X → G) >>= fun p => withNoise ν (¬ active ·) fun r => p (part r) + rest p (part r)) >>= publish i₀) := by
  rw [← publish_planted i₀ b, ← mul_one (1 / 2 : ℝ)]
  refine DenseIn.bind ?_ _
  -- Draw the noise first. It does no harm to add further uniform values `u` in the other places.
  have noiseFirst : (unif (X → G) >>= fun p => withNoise ν (¬ active ·) fun r => p (part r) + rest p (part r)) = (do
      let e ← withNoise ν (¬ active ·) 0
      let p ← unif (X → G)
      let u ← unif (I × J → G)
      pure ((fun r => if active r then p (part r) + rest p (part r) else u r) + e)) := ext_ex fun F => by
    simp only [ex_bind, ex_pure]
    refine Eq.trans (ex_congr fun p => (ex_const (unif (I × J → G)) _).symm.trans ?_) (ex_comm _ _ _)
    refine Eq.trans (ex_congr fun u => ?_) (ex_comm _ _ _)
    rw [withNoise_congr (y' := fun r => if active r then p (part r) + rest p (part r) else u r) (fun _ => .rfl)
      fun r h => (ite_eq_left (not_not.1 h)).symm]
    simp only [withNoise, ex_map, zero_add]
  rw [noiseFirst]
  refine DenseIn.of_likely (good := fun e => ¬ ∃ i, e (i, b i) ≠ 0) ?likely zero_le_one fun e quiet y => le_of_eq ?_
  case likely =>
    have each (i) : ((withNoise ν (¬ active ·) 0).pr fun e => e (i, b i) ≠ 0) ≤ ν.pr (· ≠ 0) := by
      rw [withNoise_eq_pi]
      refine (Law.pr_pi_apply (A := fun _ => G) _ (i, b i) (· ≠ 0)).trans_le ?_
      simp only [ite_eq_right (not_not.2 (chosen i)), pr_map, Pi.zero_apply, zero_add, le_refl]
    rw [pr_not]
    linarith only [Law.pr_exists_le_card_mul_const _ each, clean]
  replace quiet (i) : e (i, b i) = 0 := not_not.1 fun ne => quiet ⟨i, ne⟩
  refine (one_mul _).trans (congrArg (Law.mass · y) (ext_ex fun F => ?_))
  have route := ex_merge_same distinct (ψ := unif G) (fun _ _ => rfl) fun a => F (plant i₀ b (a + e))
  simp only [iid, pi_unif] at route
  simp only [ex_bind, ex_map, ex_pure]
  rw [← ex_unif_add e, ← route, ← ex_unif_comp (law_add_later later)]
  refine ex_congr fun p => ex_congr fun u => congrArg F (plant_eq i₀ (by simpa [chosen, quiet] using zero p) fun r ne => ?_)
  by_cases h : active r
  · simp [h, mt (distinct _ _ h (chosen i₀)) ne]
  · simp [h]

end DecodingToLWE.Garbling
