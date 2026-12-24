import Shared.Probability.Entropy.Families
import Shared.Probability.Entropy.Mixtures
import SuperlinearShares.Basic.Advantage
import SuperlinearShares.Dependence.Boosting
import SuperlinearShares.Dependence.Sampling

/-!
# A model of the chosen shares

The parties are divided into blocks `t : T`, and `X t x` is the share of the party with the name `x : U` in block `t`.
One party is chosen at random from each block. We compare the true law of the secret, the names and the shares with a
model in which the blocks are independent. These are Steps 2 and 4 of Lemma 10.8.
-/

noncomputable section

namespace SuperlinearShares

open Finset Real
open scoped BigOperators

variable {Ω T U V : Type} [Fintype T]

/-! ## Dependence is the distance from independence -/

/-- The total correlation of Definition 9.1, in bits. -/
def totalCorrelation (μ : Law Ω) (X : T → Ω → V) : ℝ :=
  ∑ t, (μ.map (X t)).entropy - (μ.map fun ω t => X t ω).entropy

theorem totalCorrelation_nonneg (μ : Law Ω) (X : T → Ω → V) : 0 ≤ totalCorrelation μ X :=
  sub_nonneg.2 (μ.entropy_family_le_sum X)

/-- One more bit adds at most one to the distance from independence. Relative entropy is in nats and total correlation
in bits, so the bound gives away a factor of `ln 2`. -/
theorem klAtMost_marginals (ρ : Law (Bool × (T → V))) :
    KLAtMost ρ ((unif Bool).prod (.pi fun t => ρ.map fun o => o.2 t)) (totalCorrelation ρ (fun t o => o.2 t) + 1) := by
  have marginal {o} (ho : o ∈ ρ.support) (t : T) : o.2 t ∈ (ρ.map fun o => o.2 t).support :=
    Law.mem_support_map.2 ⟨o, ho, rfl⟩
  have sub : ρ.support ⊆ ((unif Bool).prod (.pi fun t => ρ.map fun o => o.2 t)).support := fun o ho =>
    Law.mem_support_prod.2 ⟨mem_support_unif _, Law.mem_support_pi.2 (marginal ho)⟩
  have cross : (ρ.ex fun o => log (((unif Bool).prod (.pi fun t => ρ.map fun o => o.2 t)).mass o)) =
      -log 2 - (∑ t, (ρ.map fun o => o.2 t).entropy) * log 2 := by
    simp only [sum_mul, Law.entropy_mul_log_two, Law.ex_map]
    rw [← Law.ex_sum, ← ρ.ex_const (-log 2), ← Law.ex_sub]
    refine ρ.ex_congr_support fun o ho => ?_
    have pos (t : T) := Law.mass_pos (marginal ho t)
    rw [Law.mass_prod, Law.mass_pi, mass_unif, log_mul (by simp) (prod_pos fun t _ => pos t).ne',
      log_prod fun t _ => (pos t).ne']
    simp
  have joint := ρ.entropy_mul_log_two
  rw [Law.ex_neg] at joint
  have forget : (ρ.map fun o t => o.2 t).entropy ≤ ρ.entropy := ρ.entropy_map_le _
  have nonneg := totalCorrelation_nonneg ρ fun t o => o.2 t
  have log_two : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (two_pos (α := ℝ))]
  refine ⟨sub, le_trans ?_ (mul_le_of_le_one_right (by linarith) log_two)⟩
  rw [klDiv_eq_sub sub, cross, totalCorrelation]
  linarith [mul_le_mul_of_nonneg_right forget (log_nonneg one_le_two)]

variable [DecidableEq T] [Fintype U] [Nonempty U] (μ : Law Ω) (S : Ω → Bool) (X : T → U → Ω → V)

/-- The average dependence of the chosen shares. -/
def dependence : ℝ := 𝔼 i : T → U, totalCorrelation μ fun t => X t (i t)

theorem dependence_nonneg : 0 ≤ dependence μ X := expect_nonneg fun _ _ => totalCorrelation_nonneg _ _

/-- The secret, and the name and the share of the party chosen in each block. -/
abbrev Outcome (T U V : Type) := Bool × (T → U × V)

/-- The true law of the outcome. -/
def truth : Law (Outcome T U V) := (unif (T → U)).bind fun i => μ.map fun ω => (S ω, fun t => (i t, X t (i t) ω))

/-- The name and the share of a random party of block `t`. -/
def oneBlock (t : T) : Law (U × V) := (unif U).bind fun x => (μ.map (X t x)).map fun v => (x, v)

/-- In the first model, each block has its correct law, but is independent of the others and of the secret. -/
def firstModel : Law (Outcome T U V) := (unif Bool).prod (.pi (oneBlock μ X))

/-- Weakly dependent shares are close to the first model. -/
theorem truth_close_firstModel : KLAtMost (truth μ S X) (firstModel μ X) (dependence μ X + 1) := by
  have block (t : T) : ((truth μ S X).map fun o => o.2 t) = oneBlock μ X t := by
    rw [oneBlock, ← Law.pi_map_apply (fun _ : T => unif U) t, truth, unif_fun]
    rfl
  have all : ((truth μ S X).map fun o t => o.2 t).entropy =
      (unif (T → U)).entropy + 𝔼 i : T → U, (μ.map fun ω t => X t (i t) ω).entropy := by
    rw [expect_eq_ex_unif, ← Law.entropy_bind_pair, ← Law.entropy_map_of_injective _
      (f := fun o : T → U × V => (fun t => (o t).1, fun t => (o t).2))
      fun _ _ h => funext fun t => Prod.ext (congrFun (congrArg Prod.fst h) t) (congrFun (congrArg Prod.snd h) t)]
    rfl
  have same : totalCorrelation (truth μ S X) (fun t o => o.2 t) = dependence μ X := by
    simp only [dependence, totalCorrelation, block, all, oneBlock, Law.entropy_bind_pair, expect_eq_ex_unif,
      Law.ex_sub]
    rw [unif_fun, Law.entropy_pi, Law.ex_pi_sum (fun _ : T => unif U) univ fun t x => (μ.map (X t x)).entropy,
      sum_add_distrib]
    ring
  simpa only [same, block, firstModel] using klAtMost_marginals (truth μ S X)

/-! ## What a model predicts about a coalition -/

variable {J : Finset T}

/-- The shares of the coalition that has the party `i t` from each block `t` in `J`. -/
def chosenShares (i : J → U) (ω : Ω) : J → V := fun t => X t (i t) ω

/-- A test on `J` sees the secret, and the names and shares in the blocks of `J`. -/
def Outcome.seenBy (J : Finset T) (o : Outcome T U V) : Outcome J U V := (o.1, fun t => o.2 t)

/-- The names `i` and the shares `x` inside `J`, and the names and shares `w` outside it. -/
def fill (i : J → U) (x : J → V) (w : T → U × V) : T → U × V :=
  fun t => if h : t ∈ J then (i ⟨t, h⟩, x ⟨t, h⟩) else w t

/-- An independent sample of the share of every party in the blocks of `J`. -/
def everyShare (J : Finset T) : Law (J → U → V) := .pi fun t => .pi fun x => μ.map (X t x)

/-- The first model can be sampled before the names inside `J` are chosen. -/
theorem ex_pi_oneBlock (J : Finset T) (F : (T → U × V) → ℝ) :
    (Law.pi (oneBlock μ X)).ex F = 𝔼 i : J → U, (everyShare μ X J).ex fun z =>
      (Law.pi (oneBlock μ X)).ex fun w => F (fill i (fun t => z t (i t)) w) := by
  have inside : ((Law.pi (oneBlock μ X)).map fun o (t : J) => o t) =
      (unif (J → U)).bind fun i => (everyShare μ X J).map fun z t => (i t, z t (i t)) := by
    rw [Law.pi_map_comp _ Subtype.val_injective, unif_fun]
    refine (Law.pi_bind _ _).trans (Law.bind_congr _ fun i => ?_)
    rw [everyShare, ← Law.pi_map _ fun t (z : U → V) => (i t, z (i t))]
    congr 1
    funext t
    rw [← Law.pi_map_apply (fun x => μ.map (X t x)) (i t)]
    rfl
  conv_lhs => rw [← Law.pi_resample (oneBlock μ X) (· ∈ J)]
  simp only [Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm, expect_eq_ex_unif]
  exact congrArg (Law.ex · fun o => (Law.pi (oneBlock μ X)).ex fun w =>
    F (fill (fun t => (o t).1) (fun t => (o t).2) w)) inside

/-- How much more weight the corrections `f` give to one value of the secret than to the other. -/
def imbalance (f : Outcome T U V → ℝ) (o : T → U × V) : ℝ := 𝔼 s : Bool, sign s * exp (f (s, o))

/-- The advantage of the coalition `i` in the corrected model, apart from the normalizing factor. -/
def prediction (f : Outcome T U V → ℝ) (i : J → U) : ℝ :=
  (everyShare μ X J).ex fun z => |(Law.pi (oneBlock μ X)).ex fun w => imbalance f (fill i (fun t => z t (i t)) w)|

/-- A model that passes every test on `J` predicts the advantage of most coalitions in `J`. -/
theorem advantage_near_prediction {η : ℝ} (f : Outcome T U V → ℝ)
    (passes : Close η ((truth μ S X).map (Outcome.seenBy J)) ((reweight (firstModel μ X) f).map (Outcome.seenBy J))) :
    𝔼 i : J → U, |advantage μ S (chosenShares X i) -
      ((firstModel μ X).ex fun o => exp (f o))⁻¹ * prediction μ X f i| ≤ 2 * η := by
  set c := ((firstModel μ X).ex fun o => exp (f o))⁻¹ with hc
  have pos : 0 < c := inv_pos.2 (Law.ex_pos _ fun _ => exp_pos _)
  choose g better using fun i : J → U => exists_guess_of_advantage_sub μ S (chosenShares X i)
    ((everyShare μ X J).map fun z t => z t (i t))
    fun x => c * (Law.pi (oneBlock μ X)).ex fun w => imbalance f (fill i x w)
  simp only [Law.ex_map, abs_mul, abs_of_pos pos, Law.ex_const_mul] at better
  -- The test asks whether the coalition's guess is right.
  let test (o : Outcome J U V) : ℝ := sign (g (fun t => (o.2 t).1) fun t => (o.2 t).2) * sign o.1
  have bounded (o) : -1 ≤ test o ∧ test o ≤ 1 := abs_le.1 (by simp [test, abs_mul])
  have passed := (le_abs_self _).trans (passes.abs_ex_sub_le_mul (fun o => (bounded o).1) fun o => (bounded o).2)
  have inTruth : ((truth μ S X).map (Outcome.seenBy J)).ex test =
      𝔼 i : J → U, μ.ex fun ω => sign (g i (chosenShares X i ω)) * sign (S ω) := by
    rw [expect_eq_ex_unif, unif_fun J, Law.iid, ← Law.pi_map_comp (fun _ : T => unif U) Subtype.val_injective, truth,
      unif_fun]
    rfl
  have inModel : ((reweight (firstModel μ X) f).map (Outcome.seenBy J)).ex test =
      𝔼 i : J → U, (everyShare μ X J).ex fun z => sign (g i fun t => z t (i t)) *
        (c * (Law.pi (oneBlock μ X)).ex fun w => imbalance f (fill i (fun t => z t (i t)) w)) := by
    rw [Law.ex_map, ex_reweight, ← hc, firstModel, Law.ex_prod', ex_pi_oneBlock μ X J]
    simp only [imbalance, expect_eq_ex_unif, ← Law.ex_const_mul]
    refine Law.ex_congr _ fun i => Law.ex_congr _ fun z => Law.ex_congr _ fun w => Law.ex_congr _ fun s => ?_
    have : test (Outcome.seenBy J (s, fill i (fun t => z t (i t)) w)) = sign (g i fun t => z t (i t)) * sign s := by
      simp [test, Outcome.seenBy, fill]
    rw [this]
    ring
  refine (expect_le_expect fun i _ => better i).trans ?_
  rw [expect_sub_distrib, ← inTruth, ← inModel]
  linarith

end SuperlinearShares
