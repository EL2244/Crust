import OilAndVinegar.Corollary.PolarForms
import OilAndVinegar.Corollary.Values
import Shared.Algebra.Counting.RandomMatrix
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# Whoever knows the oil space can invert the public map (Section 8)

On a coset `x + O` the public map is affine. If `x ∉ O`, its matrix there is uniform, and so it is invertible with
probability above 1/4. Then every value has a preimage in the coset, which Gaussian elimination finds. The paper draws
`x` at random. Here the best `x` is fixed as advice.
-/

noncomputable section
namespace OilAndVinegar.Corollary
open Complexity Matrix Module Submodule
open Fintype (card)

variable {F : Type} [Field F] {o n : ℕ} {type : FormType} {O : Submodule F (Fin n → F)} {P : PublicKey F o n}
  {x : Fin n → F} {B : Fin o → Fin n → F}

/-! ## Solving a linear system on one coset -/

/-- The linear part of the public map on the coset of `x`, in terms of the polar forms `M`. -/
def linearPart (M : Fin o → Matrix (Fin n) (Fin n) F) (x y : Fin n → F) : Fin o → F := fun u => x ⬝ᵥ M u *ᵥ y

/-- **The public map is affine on each coset of the oil space.** -/
theorem publicMap_add {y : Fin n → F} (oil : publicMap P y = 0) :
    publicMap P (x + y) = publicMap P x + linearPart (polarForms P) x y := by
  funext u
  have zero : (P u).form y = 0 := congrFun oil u
  simp [publicMap, linearPart, polarForms, Quadratic.dotProduct_polar_mulVec, zero]

/-- In a basis `B` of the oil space, the linear part has the matrix `values M x B`. -/
theorem linearPart_sum (M : Fin o → Matrix (Fin n) (Fin n) F) (c : Fin o → F) :
    linearPart M x (∑ j, c j • B j) = values M x B *ᵥ c := by
  funext u
  simp only [linearPart, values, dotProduct_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_comm (c _)]
  rfl

/-- The linear part maps the oil space onto `F ^ o`. -/
def GoodCoset (x : Fin n → F) (O : Submodule F (Fin n → F)) (M : Fin o → Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ target, ∃ y ∈ O, linearPart M x y = target

/-- The signer's algorithm: solve for a preimage of `target` in `x + span B`. The library's `genInverse` is Gaussian
elimination. -/
def preimage (x : Fin n → F) (P : PublicKey F o n) (B : Fin o → Fin n → F) (target : Fin o → F) : Fin n → F :=
  x + ∑ j, (genInverse (values (polarForms P) x B) *ᵥ (target - publicMap P x)) j • B j

/-- On a good coset, and with a basis of the oil space, the algorithm hits every target. -/
theorem publicMap_preimage (vanishes : ∀ y ∈ span F (Set.range B), publicMap P y = 0)
    (good : GoodCoset x (span F (Set.range B)) (polarForms P)) (target : Fin o → F) :
    publicMap P (preimage x P B target) = target := by
  obtain ⟨y, oil, solves⟩ := good (target - publicMap P x)
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun F).1 oil
  rw [linearPart_sum] at solves
  rw [preimage, publicMap_add (vanishes _ ((mem_span_range_iff_exists_fun F).2 ⟨_, rfl⟩)), linearPart_sum,
    mulVec_genInverse _ ⟨c, solves⟩, add_sub_cancel]

/-! ## Many cosets are good -/

variable [Fintype F]

/-- Off the oil space the matrix of the linear part is uniform, so it is invertible with probability above 1/4. -/
theorem quarter_le_pr_goodCoset (dimension : finrank F O = o) (outside : x ∉ O) :
    1 / 4 ≤ (unifIn (vanishingForms type o O)).pr (GoodCoset x O) := by
  obtain ⟨B, independent, rfl⟩ := O.exists_linearIndependent_span_eq dimension
  have uniform : ((unifIn (vanishingForms type o (span F (Set.range B)))).map fun M => values M x B) = unif _ := by
    rw [← law_apply (K := fun _ : Fin 1 => Matrix (Fin o) (Fin o) F) 0, ← unif_map,
      ← map_values (type := type) le_rfl (independentModulo_of_notMem outside) independent fun j => subset_span ⟨j, rfl⟩,
      Law.map_map]
  refine (quarter_lt_pr_isUnit (K := F) (n := Fin o)).le.trans ?_
  rw [← uniform, Law.pr_map]
  refine Law.pr_mono _ fun M invertible target => ?_
  obtain ⟨c, solves⟩ := rank_eq_card_height_iff_surjective.1 (rank_of_isUnit _ invertible) target
  exact ⟨_, (mem_span_range_iff_exists_fun F).2 ⟨c, rfl⟩, (linearPart_sum M c).trans solves⟩

/-- One vector `x` gives a good coset for a constant fraction of the keys. -/
theorem exists_goodCoset (room : o + 2 ≤ n) :
    ∃ x, 3 / 16 ≤ (randomKey F o n).pr fun key => GoodCoset x key.1 (polarForms key.2) := by
  classical
  -- It is enough to show this on average over `x`, for each oil space.
  obtain ⟨x, best⟩ := (unif (Fin n → F)).exists_ex_le fun x =>
    (randomKey F o n).pr fun key => GoodCoset x key.1 (polarForms key.2)
  refine ⟨x, le_trans ?_ best⟩
  simp only [pr_polarForms (GoodCoset _)]
  rw [Law.ex_comm]
  refine Law.const_le_ex_support _ fun O possible => ?_
  have dimension := (mem_support_randomSubspace (by omega)).1 possible
  have rarely_inside : (unif (Fin n → F)).pr (· ∈ O) ≤ 1 / 4 := by
    have four : 2 ^ 2 ≤ card F ^ (n - o) :=
      (Nat.pow_le_pow_left Fintype.one_lt_card 2).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
    rw [pr_mem_subspace, dimension]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast four)
  calc
    _ ≤ (unif (Fin n → F)).ex fun x => if x ∈ O then 0 else 1 / 4 := by
      rw [Law.ex_ite]
      linarith
    _ ≤ _ := Law.ex_mono _ fun x => by
      split_ifs with inside
      exacts [Law.pr_nonneg .., quarter_le_pr_goodCoset dimension inside]

/-! ## The reduction -/

/-- Given a public key and a target, look for the oil space and then solve for a preimage on the coset of `x`. -/
def inverter (x : Fin n → F) (finder : PublicKey F o n → Fin o → Fin n → F) : PublicKey F o n × (Fin o → F) → Fin n → F
  | (P, target) => preimage x P (finder P) target

/-- **The oil space inverts the public map.** The inverter succeeds whenever the finder does and the coset is good,
however the target is drawn. -/
theorem finder_inverts (room : o + 2 ≤ n) (finder : PublicKey F o n → Fin o → Fin n → F)
    (target : PublicKey F o n → Law (Fin o → F)) :
    ∃ x, findRate finder - 13 / 16 ≤ (randomPublicKey F o n).ex fun P =>
      (target P).pr fun y => publicMap P (inverter x finder (P, y)) = y := by
  classical
  obtain ⟨x, often_good⟩ := exists_goodCoset (F := F) room
  have both : findRate finder - 13 / 16 ≤ (randomKey F o n).pr fun key =>
      span F (Set.range (finder key.2)) = key.1 ∧ GoodCoset x key.1 (polarForms key.2) := by
    refine le_trans ?_ (Law.le_pr_and ..)
    rw [findRate]
    linarith
  refine ⟨x, both.trans ?_⟩
  rw [Law.pr_eq, randomPublicKey, Law.ex_map]
  refine Law.ex_mono_support _ fun ⟨O, P⟩ possible => ?_
  split_ifs with lucky
  · obtain ⟨(rfl : span F (Set.range (finder P)) = O), good⟩ := lucky
    have vanishes := (of_mem_support_randomKey (by omega) possible).2
    exact (Law.pr_eq_one _ fun y => publicMap_preimage vanishes good y).ge
  · exact Law.pr_nonneg ..

end OilAndVinegar.Corollary
