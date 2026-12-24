import LossyFunctions.Statements
import LossyFunctions.Search.Keeping
import LossyFunctions.Search.TwoToOne
import LossyFunctions.Search.Claws
import LossyFunctions.Cycle.Compile
import LossyFunctions.Setting.Classical
import Shared.Cryptography.OneWay.Generator

/-!
# Hard search problems make the three programs collision resistant

A circuit that looks for collisions of an obfuscated program is a finder. So what was shown for finders becomes the
collision resistance of the three programs.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime Search

variable {O : PerfectObfuscator} {P : PermutableFamily}

theorem Hidden.pr [Regime] [Attackers] {s : Scale} {X : Index → Type} [∀ i, Bits (X i)] [∀ i, Data (X i)]
    {μ ν : ∀ i, Law (X i)} (h : Hidden s μ ν) (E : ∀ i, X i → Prop) (hE : Small ⊤ E) :
    (fun i => (μ i).pr (E i)) ~[s] fun i => (ν i).pr (E i) :=
  h.ex (.indicator (dec := fun _ _ => Classical.propDecidable _) hE)

/-- An attacker on obfuscated programs is a finder. -/
theorem PerfectObfuscator.Hides.finder [Regime] [Attackers] {s size : Scale} {a b : Index → ℕ} (hO : O.Hides)
    (fits : s ≪ size) {D : ∀ i, Str (O.length (size i)) → Str (a i) × Str (a i)} (hD : Small ⊤ D) :
    Finder s fun i (g : Str (a i) → Str (b i)) => (O.obfuscate (size i) g).map (D i) := by
  refine ⟨fun g hg => ?_⟩
  obtain ⟨B, hB, same⟩ := hO.exists_feasible fits hg
  exact ⟨_, hB.map (f := fun i _ => D i) (by small), fun k E hE => (same k).pr (fun i key => E i (D i key)) (by small)⟩

/-- However the program is written as a circuit, its obfuscation with a random key is collision resistant. -/
def PerfectObfuscator.HidesCollisions (O : PerfectObfuscator) (size : ℕ) {K : Type} [Finite K] [Nonempty K] {a b : ℕ}
    (g : K → Str a → Str b) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ C : K → Gates (Fin size) (Fin size) size, (∀ k, (C k).run = widen size (g k)) →
    CollisionResistant ((unif K).bind fun k => (O.scheme size).obf (C k)) (O.run size a b) S ε

open Circuits

/-- If no finder succeeds on a random table, then no circuit finds a collision of its obfuscation. -/
theorem Circuits.hidesCollisions [Regime] {s size : Scale} {K : Index → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)]
    {a b : Index → ℕ} (hO : O.Hides) (fits : s ≪ size) (g : ∀ i, K i → Str (a i) → Str (b i))
    (h : ∀ A, Finder s A → Vanishes fun i => (unif (K i)).ex fun k => success (A i) (g i k))
    (ha : Poly s a) (hb : Poly s b) : ∀* i, O.HidesCollisions (size i) (g i) (T i) (1 / T i) := by
  refine (uniformly (X := fun i =>
      (K i → Gates (Fin (size i)) (Fin (size i)) (size i)) × (Str (O.length (size i)) → Str (a i) × Str (a i)))
    (P := fun i p => (∀ k, (p.1 k).run = widen (size i) (g i k)) ∧ HasCirc p.2 (T i))
    (Q := fun i p => (((unif (K i)).bind fun k => (O.scheme (size i)).obf (p.1 k)).pr fun key =>
      Collides (O.run (size i) (a i) (b i) key) (p.2 key)) ≤ 1 / T i) fun p hp => ?_).mono
    fun i all C runs D hD => all (C, D) ⟨runs, hD⟩
  have hD : Small ⊤ fun i => (p i).2 := ⟨.tuple (.of_ptime O.ptime_length (fun i => size i) (by small)) .const,
    by small, _, .scale le_rfl, hp.mono fun _ h => h.2⟩
  have rare : Vanishes fun i => (unif (K i)).ex fun k => ((O.scheme (size i)).obf ((p i).1 k)).pr fun key =>
      Collides (O.run (size i) (a i) (b i) key) ((p i).2 key) := by
    refine (h _ (hO.finder fits hD)).of_near (.ex _ fun k => .trans (.of_eventuallyEq ?_)
      ((hO.obfuscate fits (hp.mono fun i h => h.1 (k i))).pr _ ?_).symm)
    · filter_upwards [hp, ha.le fits, hb.le fits] with i hp ha hb
      refine (O.obfuscate (size i) (g i (k i))).pr_congr_support fun key mem => ?_
      rw [O.run_of_mem_support
        (Classical.epsilon_spec (p := fun C : Gates _ _ _ => C.run = widen _ (g i (k i))) ⟨_, hp.1 (k i)⟩) ha hb mem]
    · exact Small.comp (h := fun i (q : Str (O.length (size i)) × Str (a i) × Str (a i)) =>
        Collides (O.run (size i) (a i) (b i) q.1) q.2) (by small [O.small_run size (ha.mono le_top) (hb.mono le_top)])
        ((Small.id hD.dom).pair hD)
  filter_upwards [Alike.bound rare T (.scale le_rfl), two_le_T] with i rare two
  rwa [sub_zero, ← Law.pr_bind, abs_of_nonneg (Law.pr_nonneg _ _), mul_comm,
    ← le_div_iff₀ (Nat.cast_pos.2 (by omega))] at rare

/-- What holds in every setting holds for all large enough sizes. -/
theorem resistsCollisions_of_settings {a b : ℕ → ℕ} {program : Program a b}
    (h : ∀ [Regime] (u r n k size : Scale), Setting u r n k size →
      ∀* i, O.HidesCollisions (size i) (program (n i) (k i)) (T i) (1 / T i)) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ C : Compiled S program, ResistsCollisions O C := by
  filter_upwards [polynomially_of_settings (fun _ n k size => O.HidesCollisions size (program n k))
    (fun _ _ _ _ _ _ _ _ h hS hε C runs => (h C runs).mono hS hε) h] with d secure S exceeds C
  exact (secure S exceeds (fun n => n) ⟨1, by simp⟩).imp
    (.of_forall fun n _ _ h => h _ fun K => funext (C.computes n K))

theorem eventually_kept_le_half {ε : ℚ} (lt : ε < 1) : ∀ᶠ n in atTop, 2 * kept ε n ≤ n := by
  have pos : (0 : ℝ) < 1 - ε := sub_pos.2 (by exact_mod_cast lt)
  filter_upwards [((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with n (two : 2 ≤ (n : ℝ) ^ (1 - ε : ℝ)) one
  have := mul_le_mul two (kept_le ε n) (Nat.cast_nonneg _) (zero_le_two.trans two)
  rw [← Real.rpow_add (Nat.cast_pos.2 one), sub_add_cancel, Real.rpow_one] at this
  exact_mod_cast this

variable (oneWay : OneWayFunctionExists Subexponentially) (hO : O.Secure) (hP : P.Secure)
include oneWay hO hP

/-- Line (a): a lossy key. -/
theorem keeping_resistsCollisions (hard : RegularCollisionsHard) : ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d →
    ∀ ε : ℚ, 0 < ε → ε < 1 → ∀ C : Compiled S (keeping P (kept ε)), ResistsCollisions O C := by
  have secure := polynomially_of_settings
    (fun r n k size S ε => 2 * r ≤ n → O.HidesCollisions size (keeping P (fun _ => r) n k) S ε)
    (fun _ _ _ _ _ _ _ _ h hS hε half C runs => (h half C runs).mono hS hε)
    fun u r n k size ⟨polynomial, ur, _, nk, fits⟩ => by
      have := hasGenerator oneWay.generatorExists
      refine (large.em fun i => 2 * r i ≤ n i).elim (fun half => ?_) fun more => more.mono fun _ h => h.elim
      exact (hidesCollisions (obfuscator_hides hO) fits _ (fun _ => keeping_vanishes ur half nk (permutations_hide hP)
        (noAttackerSolves hard polynomial)) (by small) (by small)).mono fun _ h _ => h
  filter_upwards [secure] with d secure S exceeds ε pos lt C
  exact (secure S exceeds _ (mayKeep_kept pos lt).isRoot).imp
    ((eventually_kept_le_half lt).mono fun n half _ _ h => h half _ fun K => funext (C.computes n K))

/-- Line (b): one permutation, with its last bit deleted. -/
theorem droppingLastBit_resistsCollisions (hard : CollisionsHard fun f => Regular 2 f.run ∧ f.1 = f.2.1 + 1) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ C : Compiled S (droppingLastBit P), ResistsCollisions O C :=
  resistsCollisions_of_settings fun _ _ _ _ _ ⟨polynomial, ur, rn, nk, fits⟩ =>
    have := hasGenerator oneWay.generatorExists
    hidesCollisions (obfuscator_hides hO) fits _ (fun _ => droppingLastBit_vanishes (ur.trans_le rn) nk
      (permutations_hide hP) (noAttackerSolves hard polynomial)) (by small) (by small)

/-- Line (c): a pair of permutations. -/
theorem pairOfPermutations_resistsCollisions (hard : ClawsHard) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ C : Compiled S (pairOfPermutations P), ResistsCollisions O C :=
  resistsCollisions_of_settings fun _ _ _ _ _ ⟨polynomial, ur, rn, nk, fits⟩ =>
    have := hasGenerator oneWay.generatorExists
    hidesCollisions (obfuscator_hides hO) fits _ (fun _ => pairOfPermutations_vanishes (ur.trans_le rn) nk
      (permutations_hide hP) (noAttackerSolves (clawsHard_iff.1 hard) polynomial)) (by small) (by small)

end LossyFunctions
