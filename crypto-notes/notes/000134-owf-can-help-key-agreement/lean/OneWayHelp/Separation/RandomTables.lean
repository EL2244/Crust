import OneWayHelp.Separation.BorelCantelli
import OneWayHelp.World.Security
import OneWayHelp.World.Valid

/-!
# The helper together with a random table of stable answers

Proposition 10.1, for an adversary that is randomized and is defined at every security parameter. The table is infinite,
and each of its entries has a size. We draw a finite part of it.

The layers of the helper and the entries of the table are discrete, and the oracles have the product topology. So two
oracles are close if they agree on a large finite part.
-/

noncomputable section
namespace OneWayHelp
open Cryptography Shared Filter Topology

variable {I α : Type} {R : I → Type} {allowed : I → Prop} {q : ℕ} {f : World → (∀ i, R i) → α}

/-- The adversary makes polynomially many queries, to the helper and to entries of polynomial size. -/
def Frugal (size : I → ℕ) (A : World → (∀ i, R i) → ∀ n, Law (Attack (.ceil n))) : Prop :=
  ∃ q, PolyBounded q ∧ ∀ n, ∃ (coins : ℕ) (B : World → (∀ i, R i) → Str coins → Attack (.ceil n)),
    (∀ Z t, A Z t n = law (B Z t)) ∧
    (∀ r c, Reads (size · ≤ q n) (q n) fun Z t => (B Z t r).passwords c) ∧
    ∀ r c, Reads (size · ≤ q n) (q n) fun Z t => (B Z t r).key c

/-- The probability that the adversary wins the helper's game for `n`, when the oracles are `ω`. -/
def winning (A : World → (∀ i, R i) → ∀ n, Law (Attack (.ceil n))) (n : ℕ) (ω : World × ∀ i, R i) : ℝ :=
  (A ω.1 ω.2 n).ex (ω.1 (.ceil n)).toHelper.wins

variable {size : I → ℕ} {A : World → (∀ i, R i) → ∀ n, Law (Attack (.ceil n))}

theorem winning_nonneg (n : ℕ) (ω : World × ∀ i, R i) : 0 ≤ winning A n ω :=
  Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

/-! ## Few queries do not tell close oracles apart -/

instance (κ : Param) : TopologicalSpace (Layer κ) := ⊥

instance (κ : Param) : DiscreteTopology (Layer κ) := ⟨rfl⟩

section Discrete
variable [∀ i, TopologicalSpace (R i)]

theorem eventually_same_layer (ω : World × ∀ i, R i) (κ : Param) : ∀ᶠ ω' in 𝓝 ω, ω'.1 κ = ω.1 κ :=
  ((IsLocallyConstant.iff_continuous _).2 (continuous_apply κ).fst').eventually_eq ω

variable [∀ i, DiscreteTopology (R i)]

theorem eventually_same_entry (ω : World × ∀ i, R i) (i : I) : ∀ᶠ ω' in 𝓝 ω, ω'.2 i = ω.2 i :=
  ((IsLocallyConstant.iff_continuous _).2 (continuous_apply i).snd').eventually_eq ω

theorem Reads.eventually_eq (h : Reads allowed q f) (ω : World × ∀ i, R i) :
    ∀ᶠ ω' in 𝓝 ω, f ω'.1 ω'.2 = f ω.1 ω.2 := by
  induction h with
  | const a => exact .of_forall fun _ => rfl
  | askHelper x f _ ih =>
    filter_upwards [eventually_same_layer ω x.1, ih (ask ω.1.toHelper x)] with ω' same rest
    have : ask (World.toHelper ω'.1) x = ask ω.1.toHelper x :=
      congrArg (fun L : Layer x.1 => (⟨x.1, ask L.toHelper x.2⟩ : Σ κ, Answer (Helper κ))) same
    rw [this, rest]
  | askTable i f _ _ ih =>
    filter_upwards [eventually_same_entry ω i, ih (ω.2 i)] with ω' same rest
    rw [same, rest]

theorem Frugal.isLocallyConstant (h : Frugal size A) (n : ℕ) : IsLocallyConstant (winning A n) := by
  obtain ⟨q, -, h⟩ := h
  obtain ⟨coins, B, draws, first, second⟩ := h n
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun ω => ?_
  filter_upwards [eventually_same_layer ω (.ceil n),
    eventually_all.2 fun r => eventually_all.2 fun c => (first r c).eventually_eq ω,
    eventually_all.2 fun r => eventually_all.2 fun c => (second r c).eventually_eq ω] with ω' layer passwords key
  have : B ω'.1 ω'.2 = B ω.1 ω.2 := funext fun r => congrArg₂ Attack.mk (funext (passwords r)) (funext (key r))
  rw [winning, winning, draws, draws, this, layer]

end Discrete

/-! ## Drawing a finite part -/

variable [∀ i, Nonempty (R i)]

open Classical in
/-- The table with the given entries in `S`, and fixed ones elsewhere. -/
def fillIn (S : Finset I) (t : ∀ i : S, R i) : ∀ i, R i := Function.updateFinset (fun _ => Classical.arbitrary _) S t

theorem fillIn_of_mem {S : Finset I} (t : ∀ i : S, R i) {i : I} (h : i ∈ S) : fillIn S t i = t ⟨i, h⟩ := dite_eq_left h

theorem fillIn_of_notMem {S : Finset I} (t : ∀ i : S, R i) {i : I} (h : i ∉ S) : fillIn S t i = Classical.arbitrary _ :=
  dite_eq_right h

theorem Reads.fillIn (h : Reads allowed q f) (S : Finset I) :
    Reads (R := fun i : S => R i) (fun i => allowed i) q fun Z t => f Z (fillIn S t) := by
  induction h with
  | const a => exact .const a
  | askHelper x f _ ih => exact .askHelper x _ ih
  | askTable i f hi _ ih =>
    by_cases mem : i ∈ S
    · exact (Reads.askTable (R := fun i : S => R i) ⟨i, mem⟩ _ hi ih).congr fun Z t => by
        simp only [fillIn_of_mem t mem]
    · exact ((ih (Classical.arbitrary _)).mono (Nat.le_succ _)).congr fun Z t => by simp only [fillIn_of_notMem t mem]

/-- The layers up to `part.1` are uniform. Given these, the entries in `part.2` are independent, with the laws `ν`. -/
def randomOracles (ν : ∀ i, World → Law (R i)) (part : ℕ × Finset I) : Law (World × ∀ i, R i) :=
  (randomWorld part.1).bind fun Z => (Law.pi fun i : part.2 => ν i Z).map fun t => (Z, fillIn part.2 t)

/-- The part that is drawn grows to include every layer. -/
theorem eventually_layer (N : ℕ) : ∀ᶠ part : ℕ × Finset I in atTop, N ≤ part.1 :=
  (eventually_ge_atTop (N, ∅)).mono fun _ h => h.1

/-- It also grows to include every entry. -/
theorem eventually_entry (i : I) : ∀ᶠ part : ℕ × Finset I in atTop, i ∈ part.2 :=
  (eventually_ge_atTop (0, {i})).mono fun _ h => Finset.singleton_subset_iff.1 h.2

variable [∀ i, TopologicalSpace (R i)]

/-- Lemma 9.2: most worlds are implementations. -/
theorem mostly_accurate (ν : ∀ i, World → Law (R i)) :
    HoldsExcept (randomOracles ν) (1 / 4) fun ω => ∀ κ, (ω.1 κ).Accurate := by
  refine .of_family Subtype.val (fun n => ⟨_, Param.card_upTo_le n, fun κ h => Param.mem_upTo.2 h.le⟩)
    (fun κ => (isClosed_discrete {L : Layer κ | L.Accurate}).preimage (continuous_apply κ).fst')
    fun κ : Param => (eventually_layer κ.val).mono fun part drawn => ?_
  have large := κ.large
  have sizes : 2 * (4 * (κ.val + 2) ^ 3) ≤ 2 ^ (κ.val / 2) :=
    calc _ ≤ 2 * (4 * (16 * 2 ^ (κ.val / 8)) ^ 3) := by gcongr; have := @Nat.lt_two_pow_self (κ.val / 8); omega
      _ = 2 ^ (15 + κ.val / 8 * 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  calc _ = (randomWorld part.1).pr fun Z => ¬(Z κ).Accurate := by
        classical
        rw [Law.pr_eq, Law.pr_eq]
        exact (randomWorld part.1).ex_congr fun Z => Law.ex_const _ (if ¬(Z κ).Accurate then 1 else 0)
    _ ≤ 2 / 2 ^ (κ.val / 2) := (randomWorld_uniformAt drawn).pr_le fun Z => by
        simpa only [Function.update_self] using Layer.pr_not_accurate κ
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast sizes

/-- If the entries are stable, then for most oracles none of countably many frugal adversaries breaks the helper. -/
theorem mostly_unbroken [∀ i, DiscreteTopology (R i)] {ν : ∀ i, World → Law (R i)} {b : ℕ → ℕ} (poly : PolyBounded b)
    (mono : Monotone b) (stable : ∀ (κ : Param) i, StableAt κ (b (size i) / 2 ^ κ.val) (ν i)) {ι : Type} [Countable ι]
    {A : ι → World → (∀ i, R i) → ∀ n, Law (Attack (.ceil n))} (frugal : ∀ k, Frugal size (A k)) :
    HoldsExcept (randomOracles ν) (1 / 4) fun ω => ∀ k d, ¬helper.Breaks (World.toHelper ω.1) (A k ω.1 ω.2) d := by
  refine .negligible (fun k => winning (A k)) (fun _ => winning_nonneg)
    (fun k n => ((frugal k).isLocallyConstant n).continuous) fun k => ?_
  obtain ⟨q, few, h⟩ := frugal k
  have rounding : PolyBounded fun n => (Param.ceil n).val := PolyBounded.const_pow 2 10 fun n => by
    have := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two n).le
    omega
  refine ⟨fun n => 2 * q n * b (q n) + (6 * q n + (Param.ceil n).val ^ 8 + 2),
    by fun_prop, fun n => (eventually_layer (Param.ceil n).val).mono fun ⟨N, S⟩ drawn => ?_⟩
  obtain ⟨coins, B, draws, first, second⟩ := h n
  have read (i : S) (small : size i ≤ q n) : StableAt (.ceil n) (b (q n) / 2 ^ (Param.ceil n).val) (ν i) :=
    (stable _ i).mono (div_le_div_of_nonneg_right (mod_cast mono small) (by positivity))
  rw [show winning (A k) n = fun ω => (unif (Str coins)).ex fun r => (ω.1 (.ceil n)).toHelper.wins (B ω.1 ω.2 r) from
    funext fun ω => by rw [winning, draws, ex_law], Law.ex_comm]
  refine Law.ex_le_const _ fun r => (helper_secure (randomWorld_uniformAt drawn) (fun i : S => ν i) (by positivity)
    (fun Z t => B Z (fillIn S t) r) (fun c => ((first r c).fillIn S).mono_allowed read)
    fun c => ((second r c).fillIn S).mono_allowed read).trans ?_
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div₀ (by positivity) (by push_cast; linarith) (by positivity) (pow_le_pow_right₀ one_le_two
    ((Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos (le_max_right ..))))

end OneWayHelp
