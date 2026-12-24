import OneInstance.Sanity.CheapSolvers
import Shared.Probability.RandomLinear
/-!
# What an LWE instance reveals about its secret

A few of its bits reveal next to nothing. All of them together usually determine the secret.
-/
noncomputable section
namespace EitherKEM.Sanity
open Classical OneInstance Complexity Matrix
variable (P : Parameters)

theorem pr_planted (E : System Zq (Fin P.r₀) (Fin P.n₀) × (Fin P.n₀ → Zq) → Prop) : P.lwe.planted.pr E =
    P.lwe.secret.ex fun s => P.lwe.error.ex fun e => (unif _).pr fun A => E ((A, A *ᵥ s + e), s) :=
  (Law.ex_comm P.lwe.matrix P.lwe.secret _).trans (Law.ex_congr _ fun _ => Law.ex_comm P.lwe.matrix P.lwe.error _)

/-- A guess for one entry of the secret that ignores three columns of the matrix is blind, unless the secret vanishes on
all three. -/
theorem few_bits_reveal_little (size : P.η = 2 ∨ P.η = 3) {guess : System Zq (Fin P.r₀) (Fin P.n₀) → Zq} {read}
    (depends : DependsOnBits guess read) (few : read.card + 3 ≤ P.n₀) (entry : Fin P.n₀) :
    (P.lwe.planted.pr fun p => p.2 entry = guess p.1) < 1 / 2 := by
  let column : Idx (System Zq (Fin P.r₀) (Fin P.n₀)) → Fin P.n₀ := Sum.elim (·.2.1) fun _ => entry
  let ignored := (read.image column)ᶜ
  let blind : Law (System Zq (Fin P.r₀) (Fin P.n₀)) := (unif _).prod (unif _)
  have many : 3 ≤ ignored.card := by
    have : (read.image column).card ≤ read.card := Finset.card_image_le
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have each (s e) : ((unif (Matrix (Fin P.r₀) (Fin P.n₀) Zq)).pr fun A => s entry = guess (A, A *ᵥ s + e)) ≤
      (blind.pr fun x => s entry = guess x) + if ∀ j ∈ ignored, s j = 0 then 1 else 0 := by
    split_ifs with vanishes
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
    obtain ⟨j, unseen, nonzero⟩ : ∃ j ∈ ignored, s j ≠ 0 := by simpa only [not_forall, exists_prop] using vanishes
    rw [add_zero, ← pr_of_ignored_column (fun x => s entry = guess x) (fun A A' b agree => ?_) nonzero e]
    refine Eq.congr_right (depends (A, b) (A', b) ?_)
    rintro (⟨i, k, digit⟩ | _) mem
    · exact congrArg (bit digit) <| agree i k fun same =>
        Finset.mem_compl.1 unseen (Finset.mem_image.2 ⟨_, mem, same⟩)
    · rfl
  have lucky : (P.lwe.secret.ex fun s => blind.pr fun x => s entry = guess x) ≤ 3 / 8 :=
    (Law.ex_comm _ blind _).trans_le <| blind.ex_le_const fun x =>
      (Law.pr_pi_apply (fun _ => centredBinomial P.η) entry (· = guess x)).trans_le (centredBinomial_mass_le size _)
  have vanishes : (P.lwe.secret.pr fun s => ∀ j ∈ ignored, s j = 0) ≤ (3 / 8) ^ 3 :=
    calc _ = (centredBinomial P.η).mass 0 ^ ignored.card :=
          (Law.pr_pi_forall_mem (fun _ => centredBinomial P.η) ignored fun _ => (· = 0)).trans (Finset.prod_const _)
      _ ≤ (centredBinomial P.η).mass 0 ^ 3 := pow_le_pow_of_le_one (Law.mass_nonneg _ _) (Law.mass_le_one _ _) many
      _ ≤ _ := pow_le_pow_left₀ (Law.mass_nonneg _ _) (centredBinomial_mass_le size 0) 3
  refine (pr_planted P _).trans_lt ((Law.ex_mono _ fun s => Law.ex_le_const _ (each s)).trans_lt ?_)
  rw [Law.ex_add, ← Law.pr_eq]
  linarith

theorem card_small_vectors (η n : ℕ) : ((centredBinomial η).iid (Fin n)).support.card ≤ (2 * η + 1) ^ n := by
  calc _ ≤ (Finset.univ.image fun (heads : Fin n → Fin (2 * η + 1)) i => ((heads i : ℕ) : Zq) - η).card :=
        Finset.card_le_card fun v mem => ?_
    _ ≤ _ := Finset.card_image_le.trans (by simp)
  choose heads possible same using fun i => Law.mem_support_map.1 (Law.mem_support_pi.1 mem i)
  exact Finset.mem_image.2
    ⟨fun i => ⟨heads i, Nat.lt_succ_of_le (le_of_mem_support_binomial (possible i))⟩, Finset.mem_univ _, funext same⟩

/-- Exhaustive search finds the secret, since a second small solution is unlikely. -/
theorem search_finds_secret (size : P.η ≤ 3) (rows : P.n₀ < P.r₀) :
    ∃ search : _ → _, 1 / 2 ≤ P.lwe.planted.pr fun p => search p.1 = p.2 := by
  let small := P.lwe.secret.support ×ˢ P.lwe.error.support
  let Solves (x : System Zq (Fin P.r₀) (Fin P.n₀)) (p : (Fin P.n₀ → Zq) × _) := p ∈ small ∧ x.1 *ᵥ p.1 + p.2 = x.2
  have few : small.card ≤ 49 ^ P.r₀ := by
    rw [Finset.card_product, show 49 = 7 * 7 from rfl, mul_pow]
    exact Nat.mul_le_mul ((card_small_vectors ..).trans (by gcongr <;> omega))
      ((card_small_vectors ..).trans (by gcongr; omega))
  refine ⟨fun x => (epsilon (Solves x)).1, ?_⟩
  rw [pr_planted]
  refine Law.const_le_ex_support _ fun s hs => Law.const_le_ex_support _ fun e he => ?_
  let μ := unif (Matrix (Fin P.r₀) (Fin P.n₀) Zq)
  have second (p : (Fin P.n₀ → Zq) × _) : (μ.pr fun A => p.1 ≠ s ∧ A *ᵥ p.1 + p.2 = A *ᵥ s + e) ≤ 1 / 8191 ^ P.r₀ := by
    by_cases same : p.1 = s
    · simp [same]
    calc _ ≤ μ.pr fun A => A *ᵥ (p.1 - s) = e - p.2 :=
          μ.pr_mono fun A h => by rw [mulVec_sub]; linear_combination h.2
      _ = _ := (pr_unif_comp (law_mulVec (sub_ne_zero.2 same)) (· = e - p.2)).trans ((mass_unif _).trans (by simp))
  have rarely := calc (μ.pr fun A => ¬ (epsilon (Solves (A, A *ᵥ s + e))).1 = s)
      _ ≤ μ.pr fun A => ∃ p ∈ small, p.1 ≠ s ∧ A *ᵥ p.1 + p.2 = A *ᵥ s + e := μ.pr_mono fun A wrong =>
        have found := epsilon_spec (p := Solves (A, A *ᵥ s + e)) ⟨(s, e), Finset.mem_product.2 ⟨hs, he⟩, rfl⟩
        ⟨_, found.1, wrong, found.2⟩
      _ ≤ small.card * (1 / 8191 ^ P.r₀) := μ.pr_exists_mem_le_card_mul _ fun p _ => second p
      _ ≤ (49 / 8191) ^ P.r₀ := by rw [mul_one_div, div_pow]; gcongr; exact_mod_cast few
      _ ≤ 49 / 8191 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [Law.pr_not] at rarely
  exact le_trans (by norm_num) (sub_le_comm.1 rarely)

end EitherKEM.Sanity
