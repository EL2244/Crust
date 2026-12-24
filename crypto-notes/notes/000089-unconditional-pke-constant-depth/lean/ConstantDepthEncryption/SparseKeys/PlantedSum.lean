import ConstantDepthEncryption.Background.Distinguishers
import ConstantDepthEncryption.SparseKeys.PlantedSum.MiddleGate
import ConstantDepthEncryption.SparseKeys.PlantedSum.Parameters
import ConstantDepthEncryption.SparseKeys.PlantedSum.Switches

/-!
# A shallow circuit cannot tell what the planted symbols sum to (Theorem 12.4)

A string has a block of `M` positions for each element of `V`, and its symbols are in a finite abelian group `A`. One symbol is
planted in each block, so that the planted symbols have a given sum. To AC⁰, the string looks uniform. This one fact is behind all
the security proofs of Part III.

We give the planted symbols switches that, turned off, replace them by random ones. The proof has three steps.

1. A circuit that learns anything about the sum is affected by all the switches (`advantage_le_fullySensitive`).
2. Then some gate is affected by at least half of the switches, but not by all (`exists_middle_gate`).
3. That gate cannot have found its symbols by their sum (`some_switch_off`). To it, they are random symbols at random positions,
   and it is unlikely to stumble on so many of them (`seldom_fullySensitive`).

A polynomial number of gates is too few for this to happen at any of them (`output_gate_unlikely`).
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Filter Finset

variable {V P A Y : Type} [Fintype V] [Fintype P] [Nonempty P] [AddCommGroup A] [Fintype A] [Bits Y] {B : GateSet}
  {inputs s m d D t : ℕ} {ε : ℝ}

variable (V P A) in
/-- No circuit over the alphabet `A` tells a planted string from a uniform one with an advantage above `ε`, whatever the sum `δ`.
The circuit has the input gates `φ`, at most `inputs` of them, and then `s` gates of the kind `B` in `d` layers. -/
def HidesSum (B : GateSet) (inputs s d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Bits Y] ⦃φ : (V × P → A) → Y⦄, Symbolwise φ → len Y ≤ inputs →
    ∀ δ, LookAlike B s d ε ((planted V P δ).map φ) (law φ)

section
variable [DecidableEq V] [DecidableEq P] {φ : (V × P → A) → Y} {S W : Finset V}

omit [Fintype V] [Fintype P] [Nonempty P] [AddCommGroup A] [Fintype A] in
/-- An input gate is affected at most by the switch of the block that it reads. -/
theorem input_gate_sensitivity (hφ : Symbolwise φ) (ω : (V × P → Bool → A) × (V → P)) (j : Idx Y) :
    #(sensitiveSet W fun T => toBits (φ (hybrid ω T)) j) ≤ 1 := by
  obtain ⟨i, reads⟩ := hφ j
  refine (card_le_card fun v affects => mem_singleton.2 ?_).trans (card_singleton i.1).le
  obtain ⟨-, T, -, ne⟩ := mem_sensitiveSet.1 affects
  by_contra other
  exact ne (congrArg (fun b => decide (b = 1)) (reads (by simp [hybrid_apply, Ne.symm other])))

/-- The planted coordinates of `k` blocks are a given set with probability at most `1 / M ^ k`. -/
theorem plantedIn_spread (S : Finset V) (K : Finset (V × P)) : (law (plantedIn · S)).mass K ≤ (1 / Fintype.card P) ^ #S := by
  by_cases possible : K ∈ (law (plantedIn · S)).support
  · obtain ⟨π₀, rfl⟩ := mem_support_law.1 possible
    calc _ ≤ (unif (V → P)).pr fun π => ∀ v ∈ S, π v = π₀ v := Law.pr_mono (unif _) fun π eq v mem => by
          simpa [plantedIn, mem] using Finset.ext_iff.1 eq (v, π₀ v)
      _ = _ := by rw [unif_fun, Law.pr_pi_forall_mem _ S (fun v p => p = π₀ v)]; simp [pr_unif_eq]
  · rw [Law.mass_eq_zero possible]
    positivity

/-- **A gate is seldom affected by many switches but not by all.** It cannot notice the condition on the sum, so its switches are
at random coordinates of a uniform string. This is Steps 3 to 5 of Section 12.4. -/
theorem middle_gate_unlikely {F : (Idx Y → Bool) → Bool} (hφ : Symbolwise φ) (hF : InSizeDepth .andOr F s d) (pos : 1 ≤ D)
    (proper : S ⊂ W) (δ : A) :
    ((switchCoins P W δ).pr fun ω => FullySensitive (fun T => F (toBits (φ (hybrid ω T)))) S) ≤
      (10 * D) ^ (d * #S) * (s / 2 ^ (D + 1) + (2 ^ #S * D / Fintype.card P) ^ #S) := by
  have inj (π : V → P) : Function.Injective fun v => (v, π v) := fun _ _ eq => congrArg Prod.fst eq
  have size (K) (mem : K ∈ (law fun π : V → P => plantedIn π S).support) : #K = #S := by
    obtain ⟨π, rfl⟩ := mem_support_law.1 mem
    exact card_image_of_injective S (inj π)
  rw [some_switch_off proper δ fun ω ω' same h => h.congr fun T sub => by rw [same T sub], ← unif_prod_unif, Law.pr_prod',
    div_eq_mul_one_div _ (Fintype.card P : ℝ), mul_pow _ (1 / _)]
  refine le_trans (Law.ex_mono (unif (V → P)) fun π => ?_) (seldom_fullySensitive hφ hF pos _ size (plantedIn_spread S))
  exact Law.pr_mono _ fun Z => FullySensitive.image (f := fun T => F (toBits (φ (switchOn Z T)))) (inj π)

/-- **The output is seldom affected by all of `2 t - 1` switches.** If it were, there would be a middle gate. We take a union
bound over the links of the chains and over the sets of switches. -/
theorem output_gate_unlikely {F : (Idx Y → Bool) → Bool} (hφ : Symbolwise φ) (hF : InSizeDepth (.fanIn .andOr m) F s d)
    (pos : 1 ≤ D) (two : 2 ≤ t) (switches : #W = 2 * t - 1) (δ : A) :
    ((switchCoins P W δ).pr fun ω => FullySensitive (fun T => F (toBits (φ (hybrid ω T)))) W) ≤
      s * m * 2 ^ #W * maxGateBound (Fintype.card P) s d D t := by
  classical
  set Δ := maxGateBound (Fintype.card P) s d D t
  have Δ_nonneg : 0 ≤ Δ := maxGateBound_nonneg
  obtain ⟨links, few_links, shallow, middle⟩ := exists_middle_gate V hF
  let Sensitive (F : (Idx Y → Bool) → Bool) (S : Finset V) (ω : (V × P → Bool → A) × (V → P)) : Prop :=
    FullySensitive (fun T => F (toBits (φ (hybrid ω T)))) S
  let sets := {S ∈ W.powerset | S ⊂ W ∧ t ≤ #S}
  have few : #(links ×ˢ sets) ≤ s * m * 2 ^ #W :=
    (card_product ..).trans_le (Nat.mul_le_mul few_links ((card_filter_le ..).trans_eq (card_powerset W)))
  have unlikely (p) (mem : p ∈ links ×ˢ sets) : (switchCoins P W δ).pr (Sensitive p.1 p.2) ≤ Δ := by
    obtain ⟨link, set⟩ := mem_product.1 mem
    obtain ⟨-, proper, many⟩ := mem_filter.1 set
    -- A link has one gate more than the circuit, and the switching lemma leaves a factor 2 for it.
    have gates : (s + 1 : ℕ) / (2 : ℝ) ^ (D + 1) ≤ s / 2 ^ D := by
      have : 1 ≤ s := Nat.pos_of_mul_pos_right ((card_pos.2 ⟨_, link⟩).trans_le few_links)
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (2 : ℝ), ← mul_assoc]
      gcongr
      norm_cast
      omega
    refine (middle_gate_unlikely hφ (shallow _ link) pos proper δ).trans
      (le_trans ?_ (gateBound_le_max many (by have := card_lt_card proper; omega)))
    unfold gateBound
    gcongr
  calc _ ≤ (switchCoins P W δ).pr fun ω => ∃ p ∈ links ×ˢ sets, Sensitive p.1 p.2 ω := Law.pr_mono _ fun ω output => by
        obtain ⟨link, mem, S, proper, many, sensitive⟩ :=
          middle t W (fun T => toBits (φ (hybrid ω T))) two switches (input_gate_sensitivity hφ ω) output
        exact ⟨(link, S), mem_product.2 ⟨mem, mem_filter.2 ⟨mem_powerset.2 proper.subset, proper, many⟩⟩, sensitive⟩
    _ ≤ #(links ×ˢ sets) * Δ := Law.pr_exists_mem_le_card_mul _ _ unlikely
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)

end

/-- **Theorem 12.4: the planted string looks uniform.** Circuits over an alphabet, of size `s`, fan-in `m` and depth `d`, tell it
from a uniform string with an advantage of at most `ε = 16 ^ t s m Δ`. The paper counts the input gates toward `s`. Here they are
free. -/
theorem planted_sum_hidden (pos : 1 ≤ D) (two : 2 ≤ t) (enough : 2 * t - 1 ≤ Fintype.card V) :
    HidesSum V P A (.fanIn .andOr m) inputs s d (plantedError (Fintype.card P) s m d D t) := by
  classical
  intro Y _ φ hφ _ δ eve circuit
  have Δ_nonneg := maxGateBound_nonneg (M := Fintype.card P) (s := s) (d := d) (D := D) (t := t)
  obtain ⟨F, hF, computes⟩ := hasCircuit_bool_iff.1 circuit
  -- Give switches to `2 t - 1` of the blocks.
  obtain ⟨W, -, switches⟩ := exists_subset_card_eq (s := univ (α := V)) enough
  have settings : (2 : ℝ) ^ #W ≤ 4 ^ t := (pow_le_pow_right₀ one_le_two (by omega : #W ≤ 2 * t)).trans_eq (by norm_num [pow_mul])
  calc _ ≤ 2 ^ #W * (switchCoins P W δ).pr fun ω => FullySensitive (fun T => F (toBits (φ (hybrid ω T)))) W := by
        simpa only [computes, Law.pr_map, pr_law] using advantage_le_fullySensitive (fun X => eve (φ X)) W δ
    _ ≤ 2 ^ #W * (s * m * 2 ^ #W * maxGateBound (Fintype.card P) s d D t) :=
        mul_le_mul_of_nonneg_left (output_gate_unlikely hφ hF pos two switches δ) (pow_nonneg zero_le_two _)
    _ ≤ 4 ^ t * (s * m * 4 ^ t * maxGateBound (Fintype.card P) s d D t) := by
        generalize #W = k at settings
        gcongr ?_ * (s * m * ?_ * _)
    _ = _ := by rw [plantedError, show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]; ring

/-- **Guessing the sum.** A uniform bit `b` decides whether the sum `δ₀` or `δ₀ + δ` is planted. Whatever these are, `g` guesses
`b` with a probability of at most `1/2 + ε`. -/
def GuessingAdvantageAtMost (g : (V × P → A) → Bool) (ε : ℝ) : Prop :=
  ∀ δ₀ δ : A, ((unif Bool).ex fun b => (planted V P (if b then δ₀ + δ else δ₀)).pr (g · = b)) ≤ 1 / 2 + ε

/-- **The planted sum is hard to guess.** Both planted strings look uniform, so they look like each other. -/
theorem planted_xor {φ : (V × P → A) → Y} {g : Y → Bool} (hφ : Symbolwise φ) (circuit : HasCircuit (.fanIn .andOr m) g s d)
    (pos : 1 ≤ D) (two : 2 ≤ t) (enough : 2 * t - 1 ≤ Fintype.card V) :
    GuessingAdvantageAtMost (fun X => g (φ X)) (plantedError (Fintype.card P) s m d D t) := by
  intro δ₀ δ
  have uniform (δ : A) := abs_le.1 (planted_sum_hidden pos two enough hφ le_rfl δ g circuit)
  simp only [Law.pr_map] at uniform
  simp only [ex_unif_bool, ite_true, Bool.false_eq_true, ite_false, ← Bool.not_eq_true, Law.pr_not]
  linarith [(uniform δ₀).1, (uniform (δ₀ + δ)).2]

/-- A bound on the fan-in is no restriction. -/
theorem HidesSum.of_fanIn (h : HidesSum V P A (.fanIn .andOr (2 * (inputs + 2 + s))) inputs s d ε) :
    HidesSum V P A .andOr inputs s d ε := by
  intro Y _ φ hφ few δ eve circuit
  obtain ⟨F, hF, computes⟩ := hasCircuit_bool_iff.1 circuit
  exact h hφ few δ eve (hasCircuit_bool_iff.2 ⟨F, inSizeDepth_fanIn hF (by rw [card_idx]; omega), computes⟩)

/-- **The planted sum is hidden from AC⁰.** With at least `(log M) / 4` blocks of `M` positions, circuits of polynomial size have
a negligible advantage. -/
theorem planted_sum_negligible (d c : ℕ) : ∀ᶠ M : ℕ in atTop,
    ∀ (V P A : Type) [Fintype V] [Fintype P] [Nonempty P] [AddCommGroup A] [Fintype A],
      Nat.log 2 M / 4 ≤ Fintype.card V → Fintype.card P = M → HidesSum V P A .andOr (M ^ c) (M ^ c) d (1 / M ^ c) := by
  have wide : ∀ᶠ M : ℕ in atTop, 2 * (M ^ c + 2 + M ^ c) ≤ M ^ (c + 1) := by growth
  filter_upwards [plantedError_negligible d (c + 1), wide, eventually_gt_atTop 0] with M parameters wide pos
  rintro V P A _ _ _ _ _ blocks rfl
  obtain ⟨two, enough, small⟩ := parameters _ rfl
  refine .of_fanIn fun _ _ _ hφ few δ =>
    (planted_sum_hidden (Nat.succ_le_of_lt (by positivity)) two (by omega) hφ few δ).weaken
      ((small _ (by omega) _ wide).trans ?_)
  gcongr
  exacts [by exact_mod_cast pos, c.le_succ]

/-- Beside a uniform string, the sum of one random symbol from each block looks like an independent uniform symbol. -/
theorem HidesSum.sum_looks_uniform [Nonempty V] (h : HidesSum V P A B inputs s d ε) {φ : (V × P → A) → A → Y}
    (hφ : ∀ δ, Symbolwise (φ · δ)) (few : len Y ≤ inputs) :
    LookAlike B s d ε (law fun z => φ z.1 (plantedSum z)) (law fun z : _ × A => φ z.1 z.2) := by
  rw [law_with_plantedSum, law_prod']
  exact .bind _ fun δ _ => h (hφ δ) few δ

/-! ## In the applications, the symbols are the columns of a matrix -/

/-- The matrix with the given columns. -/
def ofColumns {C ι : Type} (X : ι → C → F2) : Matrix C ι F2 := (Matrix.of X).transpose

theorem law_ofColumns {C ι : Type} [Finite C] [Finite ι] : law ofColumns = unif (Matrix C ι F2) :=
  law_bijective ((Equiv.piComm _).trans Matrix.of).bijective

end ConstantDepthEncryption
