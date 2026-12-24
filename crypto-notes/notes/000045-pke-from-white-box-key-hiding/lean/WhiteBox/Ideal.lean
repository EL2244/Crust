import WhiteBox.Background.FixedOracle
import WhiteBox.Background.Indistinguishable
import WhiteBox.Ideal.Bad
import WhiteBox.Ideal.Bound
import WhiteBox.Ideal.Compiler
import WhiteBox.Ideal.Good
import WhiteBox.Universal

/-!
# Ideal programs hide the key (Section 7)

The program closes the round permutations into a ring (`Ideal/Ring`). Without any one of its members, the ring is just
independent random permutations, which are unrelated to the key. So the adversary learns almost nothing until it follows
one state all the way around (`Ideal/Good`). To do that it has to walk half of the ring in order (`Ideal/Chains`), and be
lucky at every table on the way (`Ideal/Bad`). The H-coefficient technique puts these together.

The paper goes on to a model in which anyone can have a key compiled (`Ideal/Compiler`). We make that model into one fixed
oracle, so that the main theorem applies to it as it stands.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Generator Ideal Shared

/-! ## The ring hides the tables -/

namespace Ideal
variable {p : Params} {q : ℕ}

/-- The H-coefficient technique, with Lemma 7.2: the real world helps the adversary only through bad transcripts. -/
theorem pr_real_le {α : Type} (A : QueryAlg (RingQuery p) (Block p) α)
    (few : ∀ O ∈ (idealWorld p).support, (A.trace O).length ≤ q) (T : Tables p) (wins : α → Prop) :
    ((realWorld T).pr fun O => wins (A.run O)) ≤ ((idealWorld p).pr fun O => wins (A.run O)) +
      (2 * (q ^ 2 / 2 ^ p.n) + (idealWorld p).pr fun O => IsBad T (A.trace O)) := by
  classical
  have close := (A.map fun x => decide (wins x)).h_coefficient (realWorld T) (idealWorld p) (IsBad T)
    (ε := 2 * (q ^ 2 / 2 ^ p.n)) (by positivity) (by
      rintro O hO _ rfl
      rw [QueryAlg.trace_map]
      exact good_transcripts_are_likely ⟨O, hO, A.agrees_trace O⟩ (few O hO))
  simp only [QueryAlg.advantage, QueryAlg.run_map, QueryAlg.trace_map, decide_eq_true_eq] at close
  linarith [(abs_le.1 close).2]

/-- With Lemma 7.3, the real ring hides the tables almost as well as the ideal one, where they can only be guessed. -/
theorem ring_hides_tables (two : 2 ≤ p.L) (room : 5 * q ≤ 2 ^ p.n) (c : Addresses p) (s : Entries p)
    (A : QueryAlg (RingQuery p) (Block p) (Tables p)) (few : A.AtMost q) :
    ((tablesGiven c s).ex fun T => (realWorld T).pr fun O => A.run O = T) ≤ bound p q := by
  obtain ⟨B, same, fresh⟩ := exists_fresh_adversary few room
  have runs (T : Tables p) : ((realWorld T).pr fun O => A.run O = T) = (realWorld T).pr fun O => B.run O = T :=
    Law.pr_congr (unif _) fun φ => Eq.congr_left (same (closedRing T φ))
  have guess : ((tablesGiven c s).ex fun T => (idealWorld p).pr fun O => B.run O = T) ≤ _ :=
    (Law.ex_comm ..).trans_le ((idealWorld p).ex_le_const fun O => pr_guess_tables_le c s (B.run O))
  refine (Law.ex_mono _ fun T => (runs T).trans_le
    (pr_real_le B (fun O hO => fresh.length_le _ (Law.mem_support_map.2 ⟨O, hO, rfl⟩)) T (· = T))).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_const]
  exact (add_le_add guess (add_le_add le_rfl (bad_transcripts_are_rare c s fresh two))).trans (sum_le_bound p q)

end Ideal

/-- **Theorem 7.1.** -/
theorem ideal_programs_hide_the_key : IdealProgramsHideTheKey := by
  intro p q A positive few
  by_cases vacuous : p.L < 2 ∨ 2 ^ p.n < 5 * q
  · exact (Law.pr_le_one ..).trans (one_le_bound positive vacuous)
  · exact idealSuccess_le_of_ring few (ring_hides_tables (by omega) (by omega))

/-! ## Many tables and a long block -/

namespace Ideal
variable {p : Params} {t q : ℕ}

/-- Theorem 7.1, for any number of queries. -/
theorem idealSuccess_le {A : Addresses p → Entries p → QueryAlg _ _ (Key p)} (few : ∀ c s, (A c s).AtMost q) :
    idealSuccess A ≤ bound p (q + 1) :=
  ideal_programs_hide_the_key p _ A q.succ_pos fun c s => (few c s).mono q.le_succ

/-- The access pattern is statistically uniform, by Lemma 4.5. -/
theorem statDist_idealAccess_le (long : (p.a + p.b) * p.L + 2 * t ≤ p.n) :
    statDist (idealAccess p) (unif _) ≤ 1 / 2 ^ t := by
  have close := isUniversal_permutations.statDist_access_le (fun (x : Permutations p × Key p) ℓ y => x.1 ℓ y) (·.2.1) long
  rw [law_fst fun (P : Permutations p) ℓ y => P ℓ y, statDist_self, zero_add] at close
  exact le_trans (congrArg₂ statDist (law_equiv (Equiv.prodAssoc ..) _) (law_bijective (Equiv.prodAssoc ..).bijective)).ge
    ((statDist_map_le _ _ (Equiv.prodAssoc ..)).trans close)

end Ideal

/-- **The ideal program is secure** in the sense of Definition 4.3. -/
theorem ideal_programs_are_secure : IdealProgramsAreSecure := fun _ many long =>
  ⟨Negligible.inv_two_pow.of_le <| .of_forall fun t =>
      (abs_of_nonneg (statDist_nonneg ..)).trans_le (statDist_idealAccess_le (long t)),
    fun d _ few => (negligible_bound many long ((PolyBounded.id.pow d).add (.const d)).succ).of_le <| .of_forall fun t =>
      (abs_of_nonneg (Law.pr_nonneg ..)).trans_le (idealSuccess_le (few t))⟩

/-! ## One oracle with a secure compiler -/

/-- On average the ideal compiler has a uniform access pattern, by Lemma 4.5, and is unbreakable, by Theorem 7.1. So one
choice of the permutations and the handles, for each security parameter, is good against all machines at once. -/
theorem Ideal.exists_good_worlds {p : ℕ → Params} (hp : PParams enc p)
    (many : Tendsto (fun t : ℕ => (p t).L / Real.log t) atTop atTop)
    (long : ∀ t, ((p t).a + (p t).b) * (p t).L + 2 * t ≤ (p t).n) (B : Oracle) :
    ∃ ω : ∀ t, World (p t), (Negligible fun t => accessBias ((ω t).1 ·)) ∧
      ∀ A, PPTWith ((oracleOf fun t => (ω t).answer).join B) A →
        Negligible fun t => success (X := Handle (p t) × _) (A t) (ω t).compiler.leakage := by
  refine exists_hard_outcomes (Ω := fun t => World (p t)) (X := fun t => Handle (p t) × Addresses (p t) × Entries (p t))
    (answer := fun _ w => w.answer) (game := fun _ w => w.compiler.leakage) (defect := fun _ w => accessBias (w.1 ·))
    B (by ptime) ?_ fun q polynomial => ?_
  · refine Negligible.inv_two_pow.of_le (.of_forall fun t => ?_)
    simp only [abs_of_nonneg (accessBias_nonneg _), ex_unif_pair (Ξ := Permutations (p t)), Law.ex_const]
    exact (abs_of_nonneg (Law.ex_nonneg _ _ fun _ => accessBias_nonneg _)).trans_le
      (isUniversal_permutations.ex_accessBias_le (long t))
  · have tables := polyBounded_of_pbound hp.L.pbound
    refine ⟨_, (negligible_bound many long (polynomial.mul tables.succ).succ).poly_mul polynomial.succ, fun t A few => ?_⟩
    rw [Nat.cast_succ]
    exact ex_breaks_compiler_le A few fun _ => idealSuccess_le

/-- **The ideal compiler meets the hypothesis of the main theorem.** -/
theorem ideal_compilers_exist : IdealCompilersExist := by
  intro p efficient many long B
  have hp := Params.isEfficient_iff.1 efficient
  obtain ⟨ω, unbiased, hard⟩ := exists_good_worlds hp many long B
  let O := oracleOf fun t => (ω t).answer
  let G (t : ℕ) := (ω t).compiler
  have ask := time_oracleOf fun t => (ω t).answer
  have correct : IsCorrect G := by simpa only [G, IsCorrect, World.error_eq_zero] using Negligible.zero
  have uniform : HasUniformAccess G := unbiased.of_le <| .of_forall fun t => (abs_of_nonneg (statDist_nonneg ..)).trans_le <|
    (statDist_le_ex_accessBias (fun (_ : (G t).Coins) => ((ω t).1 ·)) (·.2.1.1)).trans_eq (Law.ex_const (unif _) _)
  have unbreakable : UnbreakableUnderLeakage (.oracles O B) G fun t => 1 / t ^ 1 := fun A hA => by
    filter_upwards [(hard A hA).abs_le_inv_pow 1, eventually_ge_atTop 2] with t small large
    have half : 1 / (t : ℝ) ^ 1 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by rw [pow_one]; exact_mod_cast large)
    exact (le_of_abs_le small).trans (by linarith)
  exact ⟨O, G, isEfficient_iff.2 (pgenerator_compiler hp ask),
    ⟨correct, Setting.indistinguishable_of_statDist uniform, 1, unbreakable⟩, uniform,
    fun t => ⟨(ω t).isCompiler, (ω t).error_eq_zero⟩,
    fun t => (ω t).decrypt, efficientWith_iff.2 (time_decrypt hp ask), fun t => (ω t).decrypt_program⟩

end WhiteBox
