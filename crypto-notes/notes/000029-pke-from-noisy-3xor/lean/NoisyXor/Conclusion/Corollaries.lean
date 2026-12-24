import NoisyXor.Conclusion.AgainstGates
import NoisyXor.Conclusion.Numbers

/-! # Every assumption of Corollary 5.2 makes some predicate hard

Drop all but `n ^ (1 + 1 / d)` samples, and raise the noise to its largest rate. For a function without noise, an attacker
that recovers the key also inverts. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

variable {V : Attackers} {hardness : Hardness} {model : Positions} {k i c d : ℕ}

/-- The point at which the route starts: against gates for which the construction works, some nonconstant predicate is
hard. -/
def SomePredicateIsHard (V : Attackers) (hardness : Hardness) : Prop :=
  ∃ (G : GateSet) (model : Positions) (k d : ℕ) (P : Predicate k),
    ConstructionWorks G V ∧ 0 < d ∧ (∃ z z', P z ≠ P z') ∧ hardness.Allows (HardPredicate G model P d)

/-- It is enough that all the predicates `P u` turn into one predicate `P'` when noise is added. -/
theorem PredicateIsHard.some_of_noisier {P : ℕ → Predicate k} {P' : Predicate k} {m : ℕ → ℕ}
    (hard : PredicateIsHard V hardness model P m (inversePower i)) (hd : 0 < d) (enough : ∀ u, stretch d u ≤ m u)
    (few : ∀ u, m u ≤ 2 ^ (c * u)) (varies : ∃ z z', P' z ≠ P' z')
    (noisier : ∀ u, ∃ channel : F2 → Law F2, ∀ z, (P u z).bind channel = P' z)
    (even : (∀ z, P' (z + 1) = P' z) → ∀ u z, P u (z + 1) = P u z) : SomePredicateIsHard V hardness := by
  obtain ⟨G, works, hard⟩ := hard.exists_gates few
  refine ⟨G, model, k, d, P', works, hd, varies, hard.step (.of_same_length 6 ?_)⟩
  filter_upwards [eventually_ge_atTop 1, tiny_le_inversePower k (i + 1) hd] with u pos rarer L hard
  obtain ⟨channel, eq⟩ := noisier u
  obtain rfl := funext eq
  exact hard.weaken channel (enough u)
    ((add_le_two_pow le_rfl (mul_le_two_pow (stretch_le d u) (show 6 ≤ 2 ^ 3 by decide))).trans (two_pow_le (by omega)))
    rarer (even · u)

theorem PredicateIsHard.some {P : Predicate k} {m : ℕ → ℕ}
    (hard : PredicateIsHard V hardness model (fun _ => P) m (inversePower i))
    (hd : 0 < d) (enough : ∀ u, stretch d u ≤ m u) (few : ∀ u, m u ≤ 2 ^ (c * u)) (varies : ∃ z z', P z ≠ P z') :
    SomePredicateIsHard V hardness :=
  hard.some_of_noisier hd enough few varies (fun _ => ⟨Law.pure, fun _ => rfl⟩) fun even _ => even

theorem PredicateIsHard.some_of_noise {P : Str k → F2} {s μ : ℝ} {rate : ℕ → ℝ}
    (hard : PredicateIsHard V hardness model (fun u => withNoise (rate u) P) (power s) (inversePower i))
    (varies : ∃ z z', P z ≠ P z') (hs : 1 < s) (hμ : μ < 1 / 2) (rates : ∀ u, 0 ≤ rate u ∧ rate u ≤ μ) :
    SomePredicateIsHard V hardness := by
  obtain ⟨d, hd, enough⟩ := exists_stretch_le_power hs
  have visible := withNoise_eq_iff (Q := P) ((rates 0).1.trans (rates 0).2) hμ
  exact hard.some_of_noisier (P' := withNoise μ P) hd enough (power_le s) (by simpa only [ne_eq, visible] using varies)
    (fun u => exists_more_noise (rates u).1 (rates u).2 hμ)
    fun even u z => (withNoise_eq_iff (rates u).1 ((rates u).2.trans_lt hμ) _ _).2 ((visible _ _).1 (even z))

/-! ## One-wayness -/

section
variable {P : Str k → F2} {n m S : ℕ} [NeZero n] {p : ℝ}

omit [NeZero n] in
theorem ex_plantedLocal_pure (tuples : Law (Tuples n m k)) (φ : (Tuples n m k × Str m) × Str n → ℝ) :
    (plantedLocal tuples fun z => .pure (P z)).ex φ =
      tuples.ex fun a => (unif (Str n)).ex fun x => φ ((a, localFunction P a x), x) := by
  simp only [plantedLocal, Law.pi_pure]
  rfl

theorem Attackers.OneWay.keyHidden (h : V.OneWay model P n m S p) : V.KeyHidden model (fun z => .pure (P z)) n m S p := by
  refine fun A hA => le_trans ?_ (h A hA)
  rw [ex_plantedLocal_pure, ex_plantedLocal_pure]
  refine Law.ex_mono _ fun a => Law.ex_mono _ fun x => Law.pr_mono _ ?_
  rintro x' (rfl | ⟨even, rfl⟩)
  exacts [rfl, funext fun i => pure_injective (even fun j => x (a i j))]

/-- Every key inverts a constant function. -/
theorem Attackers.OneWay.varies (h : V.OneWay model P n m S p) (size : 2 * n ≤ S) (fails : p < 1) : ∃ z z', P z ≠ P z' := by
  by_contra! constant
  have inverts := h (fun _ => .pure 0) ((Attackers.computes_const (0 : Str n)).mono (by simpa [len_fun]))
  rw [ex_plantedLocal_pure] at inverts
  exact fails.not_ge ((Law.const_le_ex _ fun a => Law.const_le_ex _ fun x =>
    (Law.pr_eq_one _ fun x' => funext fun i => constant _ _).ge).trans inverts)

theorem GoldreichIsOneWay.some (h : GoldreichIsOneWay V hardness model P) : SomePredicateIsHard V hardness := by
  obtain ⟨s, hs, i, oneWay⟩ := h
  obtain ⟨d, hd, enough⟩ := exists_stretch_le_power hs
  replace oneWay := oneWay.allows fun _ _ _ _ le h A hA => h A (hA.mono le)
  obtain ⟨-, z, z', differ⟩ : ∃ _ : ℕ, ∃ z z', P z ≠ P z' := by
    refine (oneWay.step (B := fun _ _ => ∃ z z', P z ≠ P z') (.of_same_length 2 ?_)).eventually.exists
    filter_upwards [eventually_ge_atTop 1] with u pos L oneWay
    exact oneWay.varies ((pow_succ' ..).ge.trans (two_pow_le (by omega)))
      (sub_lt_self _ (by unfold inversePower; positivity))
  exact PredicateIsHard.some (model := model) (P := fun z => .pure (P z)) (i := i)
    (.inl (Hardness.Allows.holds (oneWay.imp fun _ _ h => h.keyHidden))) hd enough (power_le s)
      ⟨z, z', mt pure_injective differ⟩

end

end NoisyXor
