import ConstantDepthEncryption.Definitions
import ConstantDepthEncryption.SparseKeys.PlantedSum.Sensitivity
import Shared.Complexity.Boolean.Switching

/-!
# A shallow function is seldom affected by all of a random set of symbols

This is Step 4 of Section 12.4. Every coordinate of a string has two uniform symbols, and a switch that chooses between them. Fix
most of the switches at random. By the switching lemma, a function of constant depth becomes a shallow decision tree in the other
switches, and such a tree is fully sensitive on few sets. So it is unlikely to be fully sensitive on a set that is chosen
independently of it.

The switches are bits, so Håstad's switching lemma (Lemma 12.7) applies as it is.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

variable {ι J A Y : Type} [Bits Y] {s d D : ℕ}

/-- Each bit of `φ` is a test of a single symbol. A *circuit over the alphabet `A`* is an ordinary circuit that reads such bits,
which are called its *input gates*. -/
def Symbolwise (φ : (ι → A) → Y) : Prop := ∀ j, ∃ i, DependsOn (fun X => bit j (φ X)) {i}

/-- The string that has the second of the two symbols `Z i` at the coordinates in `T`, and the first elsewhere. -/
def switchOn [DecidableEq ι] (Z : ι → Bool → A) (T : Finset ι) : ι → A := fun i => Z i (i ∈ T)

/-- Functions of single bits may be substituted for the inputs. The gates absorb all negations, except one at the output. -/
theorem inSizeDepth_subst_unary {F : (J → Bool) → Bool} (hF : InSizeDepth .andOr F s d) (source : J → ι) (u : J → Bool → Bool) :
    ∃ negated, InSizeDepth .andOr (fun σ => negated ^^ F fun j => u j (σ (source j))) s d := by
  classical
  obtain ⟨gates, size, network⟩ := inSizeDepth_iff_network.1 hF
  let subst (g : (J → Bool) → Bool) (σ : ι → Bool) : Bool := g fun j => u j (σ (source j))
  suffices ∃ negated, InNetwork .andOr ↑(gates.image subst) d fun σ => negated ^^ subst F σ from
    this.imp fun _ h => inSizeDepth_iff_network.2 ⟨_, card_image_le.trans size, h⟩
  clear hF
  induction network with
  | input d j =>
    refine ⟨u j false, ?_⟩
    obtain eq | eq := (by decide : ∀ u : Bool → Bool, (∀ b, (u false ^^ u b) = b) ∨ ∀ b, (u false ^^ u b) = false) (u j)
    · simpa only [subst, eq] using InNetwork.input d (source j)
    · simpa only [subst, eq] using InNetwork.const d false
  | const d b => exact ⟨false, .const d (false ^^ b)⟩
  | @gate d g h kinds _ mem ih =>
    choose negated inputs using ih
    have eq : (fun σ => (g.negate negated false).fn fun a => negated a ^^ subst (h a) σ) = subst fun x => g.fn (h · x) := by
      simp [Gate.negate, subst]
    refine ⟨false, ?_⟩
    simp only [Bool.false_xor, ← eq]
    exact .gate (g := g.negate negated false) (GateSet.withNegations.negate kinds _ _) inputs (eq ▸ mem_image_of_mem subst mem)

variable [Fintype ι]

/-- **Corollary 12.8**, with `s / 2 ^ (D + 1)` for `s / 2 ^ D`. The outputs may be any of the gates, or all of them. -/
theorem depth_reduction {F : (ι → Bool) → J → Bool} (hF : MapInSizeDepth .andOr F s d) (pos : 1 ≤ D) :
    ((randomRestriction ι (1 / (10 * D) ^ d)).pr fun ρ => ∃ j, ¬HasDecisionTree (fun x => F (ρ.fill x) j) D) ≤
      s / 2 ^ (D + 1) := by
  have one : (1 : ℝ) ≤ D := by exact_mod_cast pos
  have := hF.switching_levels (p := fun _ => 1 / (10 * D)) (w := fun _ => D) (ε := 1 / 2 ^ (D + 1)) (fun _ => by positivity)
    (fun _ => (div_le_one (by linarith)).2 (by linarith)) (fun _ => pos) (fun _ => le_rfl) fun _ => by
      rw [show 5 * (1 / (10 * D)) * (D : ℝ) = 1 / 2 by field_simp; norm_num, one_div_pow]
  rwa [prod_const, card_range, one_div_pow, mul_one_div] at this

variable [Finite A] [Nonempty A] {φ : (ι → A) → Y} {F : (Idx Y → Bool) → Bool}

/-- **Depth reduction over an alphabet.** Leave a few switches free at random, and turn the others off. Then a circuit over an
alphabet usually becomes a decision tree of depth `D`. The switching lemma would fix the other switches at random, but that makes
no difference, since the two symbols of a coordinate may be exchanged. -/
theorem collapses_to_tree (hφ : Symbolwise φ) (hF : InSizeDepth .andOr F s d) (pos : 1 ≤ D) :
    (((randomRestriction ι (1 / (10 * D) ^ d)).prod (unif (ι → Bool → A))).pr fun (ρ, Z) =>
      ¬HasDecisionTree (fun σ => F (toBits (φ fun i => Z i ((ρ i).isNone && σ i)))) D) ≤ s / 2 ^ (D + 1) := by
  choose source reads using hφ
  let deep (ρ : Restriction ι) (Z : ι → Bool → A) : Prop :=
    ¬HasDecisionTree (fun σ => F (toBits (φ fun i => Z i (ρ.fill σ i)))) D
  -- For fixed symbols we have an ordinary circuit in the switches, to which the switching lemma applies.
  have switching (Z : ι → Bool → A) : (randomRestriction ι (1 / (10 * D) ^ d)).pr (deep · Z) ≤ s / 2 ^ (D + 1) := by
    obtain ⟨negated, circuit⟩ := inSizeDepth_subst_unary hF source fun j b => toBits (φ (Z · b)) j
    refine le_trans (Law.pr_mono _ fun ρ isDeep => ⟨(), fun tree => isDeep ?_⟩) (depth_reduction circuit pos)
    refine (tree.map (negated ^^ ·)).congr fun σ => ?_
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    exact congrArg F (funext fun j => congrArg (fun b => decide (b = 1)) (reads j (by simp)))
  -- Where the restriction turns a switch on, exchange the two symbols instead.
  have exchange (ρ : Restriction ι) : ((unif (ι → Bool → A)).pr fun Z =>
      ¬HasDecisionTree (fun σ => F (toBits (φ fun i => Z i ((ρ i).isNone && σ i)))) D) = (unif _).pr (deep ρ) := by
    have swap : Function.Involutive fun (Z : ι → Bool → A) i b => Z i (b ^^ (ρ i).getD false) := fun Z => by simp
    have off (σ : ι → Bool) (i : ι) : (ρ.fill σ i ^^ (ρ i).getD false) = ((ρ i).isNone && σ i) := by
      unfold Restriction.fill
      cases ρ i <;> simp
    simpa only [deep, off] using pr_unif_comp (law_bijective swap.bijective) (deep ρ)
  rw [Law.pr_prod]
  exact ((Law.ex_congr _ exchange).trans (Law.ex_comm ..)).trans_le (Law.ex_le_const _ switching)

/-- **A circuit over an alphabet is seldom fully sensitive on a random set** of `k` coordinates, if no single set is likely. All
of the set survives the restriction with probability `q ^ k`, and then it must be one of the few sets of a decision tree. -/
theorem seldom_fullySensitive [DecidableEq ι] {k : ℕ} {θ : ℝ} (hφ : Symbolwise φ) (hF : InSizeDepth .andOr F s d)
    (pos : 1 ≤ D) (sets : Law (Finset ι)) (size : ∀ S ∈ sets.support, #S = k) (spread : ∀ S, sets.mass S ≤ θ) :
    (sets.ex fun S => (unif (ι → Bool → A)).pr fun Z => FullySensitive (fun T => F (toBits (φ (switchOn Z T)))) S) ≤
      (10 * D) ^ (d * k) * (s / 2 ^ (D + 1) + (2 ^ k * D) ^ k * θ) := by
  have large : (1 : ℝ) ≤ (10 * D) ^ d := by exact_mod_cast Nat.pow_pos (by omega)
  have θ_nonneg : 0 ≤ θ := (sets.mass_nonneg ∅).trans (spread ∅)
  have collapse := collapses_to_tree hφ hF pos
  rw [pow_mul, ← inv_mul_le_iff₀ (by positivity), ← inv_pow, inv_eq_one_div]
  have q_le : (1 / (10 * D) ^ d : ℝ) ≤ 1 := div_le_one_of_le₀ large (by positivity)
  have q_nonneg : (0 : ℝ) ≤ 1 / (10 * D) ^ d := by positivity
  generalize (1 / (10 * D) ^ d : ℝ) = q at q_le q_nonneg collapse
  let coins := (randomRestriction ι q).prod (unif (ι → Bool → A))
  let Free (ρ : Restriction ι) (S : Finset ι) : Prop := ∀ i ∈ S, ρ i = none
  let Sensitive (Z : ι → Bool → A) := FullySensitive fun T => F (toBits (φ (switchOn Z T)))
  have survives (S : Finset ι) : (randomRestriction ι q).pr (Free · S) = q ^ #S := by
    refine (Law.pr_pi_forall_mem _ S fun _ (cell : Option Bool) => cell = none).trans ?_
    simp [Law.pr_eq, ex_restrictionCell q_nonneg q_le]
  -- Once the circuit is a tree in the free switches, few sets of free switches are fully sensitive, and none of them is likely.
  have counting (ρ : Restriction ι) (Z : ι → Bool → A)
      (tree : HasDecisionTree (fun σ => F (toBits (φ fun i => Z i ((ρ i).isNone && σ i)))) D) :
      (sets.pr fun S => Free ρ S ∧ Sensitive Z S) ≤ (2 ^ k * D) ^ k * θ := by
    obtain ⟨found, few, all⟩ := few_fullySensitive tree k
    calc _ ≤ sets.pr (· ∈ found) := Law.pr_mono_support _ fun S mem ⟨free, sensitive⟩ =>
          all S (size S mem) (FullySensitive.congr sensitive fun T sub => congrArg (fun X => F (toBits (φ X))) (funext fun i => by
            by_cases on : i ∈ T
            · simp [switchOn, free i (sub on)]
            · simp [switchOn, on]))
      _ ≤ #found * θ := by simpa [Law.pr_mem] using sum_le_sum fun S (_ : S ∈ found) => spread S
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) θ_nonneg
  -- Whether the set is free is independent of whether it is fully sensitive, and the tree is independent of the set.
  calc q ^ k * (sets.ex fun S => (unif _).pr (Sensitive · S))
      = sets.ex fun S => coins.pr fun ω => Free ω.1 S ∧ Sensitive ω.2 S := by
        rw [← Law.ex_const_mul]
        exact Law.ex_congr_support _ fun S mem => by rw [← size S mem, ← survives, ← Law.pr_prod_and]
    _ = coins.ex fun ω => sets.pr fun S => Free ω.1 S ∧ Sensitive ω.2 S := Law.ex_comm ..
    _ ≤ (2 ^ k * D) ^ k * θ + s / 2 ^ (D + 1) :=
        (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun ω tree => counting ω.1 ω.2 (not_not.1 tree)).trans
          (add_le_add le_rfl collapse)
    _ = _ := add_comm ..

end ConstantDepthEncryption
