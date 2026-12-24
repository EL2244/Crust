import TwoWeak.Background.Negligible
import TwoWeak.Models.UniformTests
import TwoWeak.Product.Stability
import TwoWeak.Uniform.Estimable

/-!
# Advantages multiply against uniform distinguishers

This is the uniform half of Proposition 8.10. `Stability` shows that advantages multiply if the family fools two particular tests.
Both tests are built from the given distinguisher by averages over keys and by arithmetic, so a uniform algorithm can estimate
them, and a pseudorandom family fools whatever a uniform algorithm can estimate.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Filter Programs Shared Stability

namespace Uniform

/-! ## Random words -/

section Words
variable {K G : Type} [Finite K] [Nonempty K] [Group G]

/-- A list of uniform keys, whose length is uniform between `0` and `L`. -/
def keyList (K : Type) [Finite K] [Nonempty K] (L : ℕ) : Law (List K) :=
  (unif (Fin (L + 1))).bind fun i => ((unif K).iid (Fin i)).map List.ofFn

/-- The product of the members with these keys. -/
def randomWord (member : K → G) (L : ℕ) : Law G := (keyList K L).map fun keys => (keys.map member).prod

theorem ex_power_le_randomWord (member : K → G) {i L : ℕ} (le : i ≤ L) (f : G → ℝ) (nonneg : ∀ g, 0 ≤ f g) :
    (power (law member) i).ex f ≤ (L + 1 : ℕ) * (randomWord member L).ex f := by
  have lengths : (randomWord member L).ex f = (unif (Fin (L + 1))).ex fun i => (power (law member) i).ex f :=
    Law.ex_congr (unif (Fin (L + 1))) fun i => by simp [← law_prod_ofFn, ← unif_fun, List.map_ofFn, Function.comp_def]
  rw [lengths, ex_unif, Fintype.card_fin, mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f := fun i : Fin (L + 1) => (power (law member) i).ex f) (fun _ _ => Law.ex_nonneg _ _ nonneg)
    (Finset.mem_univ ⟨i, Nat.lt_succ_of_le le⟩)

end Words

variable {α Name : Type} [Coded Name] {G : ℕ → Type} [∀ κ, Group (G κ)] {A : ∀ κ, Access Name (G κ)} {F : Family G}
  {p : ∀ κ, G κ → ℝ}

/-! ## The two tests are estimable -/

/-- The reduction knows the security parameter `κ`. It can draw keys, simulate members, and multiply what it can simulate. -/
structure Equipped (e : α → Tree) (E : α → Env Name) (F : Family G) (A : ∀ κ, Access Name (G κ)) (κ : α → ℕ) : Prop where
  known : PTime e κ
  keys : Samplable fun κ => unif (F.Key κ)
  members : ∃ δ, SimulatesMembers F A δ ∧ ∀ a, |δ (κ a)| ≤ (E a).error
  products : SimulatesProducts A

namespace Equipped
variable {e : α → Tree} {E : α → Env Name} {κ k k' L : α → ℕ} {g g' : ∀ a, G (κ a)} (R : Equipped e E F A κ)
include R

protected theorem ext (X : α → Type) [∀ a, Coded (X a)] : Equipped (ext e X) (fun x => E x.1) F A fun x => κ x.1 :=
  ⟨R.known.weaken, R.keys, R.members.imp fun _ h => ⟨h.1, fun x => h.2 x.1⟩, R.products⟩

theorem member {K : ∀ a, F.Key (κ a)} (hK : PTime e K) : Simulates e E (fun a => A (κ a)) fun a => F.member (κ a) (K a) :=
  let ⟨_, members, tolerated⟩ := R.members
  members R.known hK tolerated

theorem word {keys : ∀ a, List (F.Key (κ a))} (h : PTime e keys) :
    Simulates e E (fun a => A (κ a)) fun a => ((keys a).map (F.member (κ a))).prod :=
  R.products (fun a => F.member (κ a)) R.known h ((R.ext fun a => F.Key (κ a)).member .var)

protected theorem mul (h : Simulates e E (fun a => A (κ a)) g) (h' : Simulates e E (fun a => A (κ a)) g') :
    Simulates e E (fun a => A (κ a)) fun a => g a * g' a :=
  (R.products (X := fun _ => Bool) (fun a first => if first then g a else g' a) R.known (.const [true, false])
    (.ite (by ptime) (h.pull Sigma.fst ptree_ext) (h'.pull Sigma.fst ptree_ext))).congr fun a => by simp

theorem draws (lengths : PSample e fun a => unif (Fin (L a + 1))) : PSample e fun a => keyList (F.Key (κ a)) (L a) := by
  have := R.known
  unfold keyList
  ptime [R.keys.call]

variable [Finite Name] (test : IsEfficientTest A .uniform p) (lengths : PSample e fun a => unif (Fin (L a + 1))) (hk : PTime e k)
include test

/-- The reduction can estimate how differently the distinguisher treats two elements. -/
theorem estimable_gap (h : Simulates e E (fun a => A (κ a)) g) (h' : Simulates e E (fun a => A (κ a)) g') :
    Estimable e E fun a => |p (κ a) (g a) - p (κ a) (g' a)| :=
  (test.accepts R.known h).estimable.abs_sub (test.accepts R.known h').estimable

include lengths hk

/-- The first test can be estimated, on any element that the reduction can simulate. -/
theorem estimable_stable (hg : Simulates e E (fun a => A (κ a)) g) :
    Estimable e E fun a => stable (randomWord (F.member (κ a)) (L a)) (p (κ a)) (k a) (g a) := by
  have R₁ := R.ext fun a => List (F.Key (κ a))
  have R₂ := R₁.ext fun x => List (F.Key (κ x.1))
  have element := hg.pull (e' := ext (ext e fun a => List (F.Key (κ a))) fun x => List (F.Key (κ x.1))) (·.1.1) ptree_ext.fst
  have moved := R₂.estimable_gap test (R₂.mul (R₂.mul (R₂.word PTime.var.weaken) element) (R₂.word .var)) element
  have unstable := (moved.ex (E := fun x => E x.1) (R₁.draws (lengths.pull Sigma.fst ptree_ext))).ex (R.draws lengths)
  exact unstable.one_sub.pow hk

/-- So can the second test, which runs the first on members. -/
theorem estimable_quiet (hk' : PTime e k') (hg : Simulates e E (fun a => A (κ a)) g) : Estimable e E fun a =>
    quiet (law (F.member (κ a))) (p (κ a)) (stable (randomWord (F.member (κ a)) (L a)) (p (κ a)) (k a)) (k' a) (g a) := by
  have R₁ := R.ext fun a => F.Key (κ a)
  have member := R₁.member .var
  have passes := R₁.estimable_stable test (lengths.pull Sigma.fst ptree_ext) hk.weaken member
  have moved := R₁.estimable_gap test (R₁.mul member (hg.pull Sigma.fst ptree_ext)) member
  exact ((passes.mul moved).ex (R.keys.call R.known)).one_sub.pow hk'

end Equipped

/-! ## The reduction -/

variable [∀ κ, TopologicalSpace (G κ)] {ε δ : ℕ → ℝ} (lawful : ∀ κ, (A κ).IsLawful) (uniform : IsUniformAccess A)
  (weak : F.IsPseudorandom A .uniform ε)
include lawful uniform weak

/-- **A pseudorandom family fools every estimable function.** -/
theorem fools_estimable (f : ∀ κ, G κ → ℝ) (continuous : ∀ κ, Continuous (f κ)) (small : Negligible δ)
    (h : Estimable (view G) (oracles uniform δ) fun game => f game.1 game.2) : F.advantage A f ≲ ε := by
  refine atMostUpToNegligible_iff.2 fun k poly pos => ?_
  have poly' : PolyBounded fun κ => 5 * k κ := by fun_prop
  have pos' κ : 0 < 5 * k κ := Nat.mul_pos (by decide) (pos κ)
  obtain ⟨verdict, runs, near⟩ := h.estimate _ ((pbound_of_polyBounded poly').pull Sigma.fst PTree.self)
  obtain ⟨p, s, test, few, near'⟩ := Accepts.exists_test ⟨verdict, runs, fun _ => rfl⟩
  obtain ⟨_, -, circuit⟩ := test.nonUniform
  filter_upwards [atMostUpToNegligible_iff.1 (weak.secure p test) _ poly' pos',
    negligible_iff_forall_polyBounded.1 (small.poly_mul few) _ poly' pos'] with κ secure error
  have close (g : G κ) : |f κ g - p κ g| ≤ 2 * (1 / (5 * k κ : ℕ)) := by
    have estimated := (le_div_iff₀' (Nat.cast_pos.2 (pos' κ))).2 (near ⟨κ, g⟩)
    rw [abs_mul, Nat.abs_cast] at error
    linarith [near' κ g, abs_sub_le (p κ g) (chance (verdict ⟨κ, g⟩)) (f κ g), abs_sub_comm (p κ g) (f κ g)]
  have members := abs_le.1 ((law (F.member κ)).abs_ex_sub_le_const close)
  have ideal := abs_le.1 ((lawful κ).mean.abs_sub_le (continuous κ) ((circuit κ).continuous (lawful κ)) close)
  have fifths : 1 / (k κ : ℝ) = 5 * (1 / (5 * k κ : ℕ)) := by push_cast; field_simp
  have fooled := abs_le.1 secure
  exact abs_le.2 ⟨by linarith [members.1, ideal.2, fooled.1], by linarith [members.2, ideal.1, fooled.2]⟩

/-- So it fools both tests, with any polynomial numbers `k` and `k'` of trials. -/
theorem fools_both_tests [∀ κ, ContinuousMul (G κ)] {L : ℕ → ℕ} (products : SimulatesProducts A)
    (test : IsEfficientTest A .uniform p) (lengths : PSample enc fun κ => unif (Fin (L κ + 1))) (k k' : ℕ → ℕ)
    (hk : PTime enc k) (hk' : PTime enc k') :
    let first κ := stable (randomWord (F.member κ) (L κ)) (p κ) (k κ)
    let second κ := quiet (law (F.member κ)) (p κ) (first κ) (k' κ)
    F.advantage A first ≲ ε ∧ F.advantage A second ≲ ε := by
  intro first second
  have := uniform.finite
  obtain ⟨_, -, circuit⟩ := test.nonUniform
  have continuous κ := (circuit κ).continuous (lawful κ)
  obtain ⟨keys, δ, small, members⟩ := (isEfficient_iff uniform).1 weak.efficient
  have R : Equipped (view G) (oracles uniform δ) F A Sigma.fst := ⟨ptime_view, keys, ⟨δ, members, fun _ => le_rfl⟩, products⟩
  replace lengths := lengths.pull _ R.known
  have oracle := simulates_oracles uniform δ
  exact ⟨fools_estimable lawful uniform weak first (fun κ => continuous_stable (continuous κ) _) small
      (R.estimable_stable test lengths (hk.pull _ R.known) oracle),
    fools_estimable lawful uniform weak second (fun κ => continuous_quiet (continuous κ) _) small
      (R.estimable_quiet test lengths (hk.pull _ R.known) (hk'.pull _ R.known) oracle)⟩

end Uniform

open Uniform in
/-- **Proposition 8.10,** in the uniform setting. -/
theorem advantage_power_uniform {Name : Type} [Coded Name] {G : ℕ → Type} [∀ κ, Group (G κ)] [∀ κ, TopologicalSpace (G κ)]
    [∀ κ, ContinuousMul (G κ)] {A : ∀ κ, Access Name (G κ)} {F : Family G} {n m : ℕ → ℕ} {ε : ℕ → ℝ} {p : ∀ κ, G κ → ℝ}
    (lawful : ∀ κ, (A κ).IsLawful) (uniform : IsUniformAccess A) (products : SimulatesProducts A) (params : Parameters n m ε)
    (weak : F.IsPseudorandom A .uniform ε) (test : IsEfficientTest A .uniform p)
    (concentrated : Negligible fun κ => (A κ).deviation (p κ)) :
    (fun κ => (A κ).advantage (power (law (F.member κ)) (m κ)) (p κ)) ≲ fun κ => ε κ ^ m κ := by
  refine atMostUpToNegligible_iff.2 fun goal poly pos => ?_
  -- To come within `1 / goal`, work with the accuracy `1 / k` for `k ≥ 4 m goal`, and with words of length up to `L ≥ m`.
  have hm := params.m_polyTime.ptime.pbound
  obtain ⟨k, hk, accurate⟩ := ((hm.mul (.const 4)).mul (pbound_of_polyBounded poly)).exists_ptime
  obtain ⟨L, hL, long, lengths⟩ := exists_psample_range hm
  have k_poly := polyBounded_of_pbound hk.pbound
  have L_poly := polyBounded_of_pbound hL.pbound
  have k_pos κ : 0 < k κ := (Nat.mul_pos (Nat.mul_pos (params.m_pos κ) (by decide)) (pos κ)).trans_le (accurate κ)
  -- For large `κ`, both tests are fooled to that accuracy, and the deviation is far smaller.
  obtain ⟨first, second⟩ := fools_both_tests lawful uniform weak products test lengths
    (fun κ => (L κ + 1) ^ 2 * k κ ^ 3) (fun κ => k κ ^ 2) (by ptime) (by ptime)
  filter_upwards [atMostUpToNegligible_iff.1 first k k_poly k_pos, atMostUpToNegligible_iff.1 second k k_poly k_pos,
    negligible_iff_forall_polyBounded.1 (concentrated.add concentrated) (fun κ => 2 * (L κ + 1) ^ 2 * k κ ^ 4) (by fun_prop)
      fun κ => by have := k_pos κ; positivity] with κ first second deviation
  obtain ⟨_, -, circuit⟩ := test.nonUniform
  have continuous := (circuit κ).continuous (lawful κ)
  refine (advantage_power_le ((circuit κ).mem_Icc (lawful κ).unitary) (lawful κ).mean continuous
    ⟨params.ε_nonneg κ, params.ε_le_one κ⟩ (k_pos κ) (params.m_pos κ) (L κ).succ_pos
    (fun i le => ex_power_le_randomWord _ (le.trans (long κ))) ?_ first second).trans (add_le_add le_rfl ?_)
  · rw [(lawful κ).mean.abs_sub_mean continuous, two_mul]
    exact (le_abs_self _).trans deviation
  · rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (k_pos κ)) (Nat.cast_pos.2 (pos κ)), one_mul]
    exact mod_cast accurate κ

end TwoWeak
