import LossyFunctions.Main
import LossyFunctions.Hashing.LossyKeys
import LossyFunctions.Search.Main
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Circuit.Universal
import Shared.Cryptography.Sanity

/-!
# Tests of the definitions

Worst-case hardness is about the size of circuits and nothing else: a large enough circuit solves any problem, a small
one solves any problem in P, and some problem is hard. For SZK it is the hardness of Statistical Difference, as the
paper says. A correct obfuscator can be efficient, and it can be secure; the assumption is that it can be both. The
search problems always have solutions. Broken lossy functions and permutable families fail, and so does the construction
with the identity for its permutations. The objects that the main theorems range over exist together.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Shared

variable {α : Type} [Coded α]

theorem solved_by_large_circuit (A : PromiseProblem α) (s : ℕ) : ∃ (D : Str s → Bool) (size : ℕ), HasCirc D size ∧
    ∀ a, codeLength a ≤ s → (a ∈ A.yes → D (input s a) = true) ∧ (a ∈ A.no → D (input s a) = false) := by
  classical
  exact ⟨fun z => decide (∃ a ∈ A.yes, codeLength a ≤ s ∧ input s a = z), _, HasCirc.table _, fun a short =>
    ⟨fun yes => decide_eq_true ⟨a, yes, short, rfl⟩,
      fun no => decide_eq_false fun ⟨b, yes, short', e⟩ => A.disjoint b yes (input_inj short' short e ▸ no)⟩⟩

theorem not_hard_of_inP {A : PromiseProblem α} (easy : A.InP) : ¬ HardInWorstCase A := by
  intro hard
  obtain ⟨f, hf, yes, no⟩ := easy
  -- The problem reduces to reading a bit, which is the first bit of its own code.
  have hard : HardInWorstCase (.ofSet {true}) :=
    hard.of_reducesTo ⟨f, hf, yes, fun a h e => Bool.false_ne_true ((no a h).symm.trans e)⟩
  obtain ⟨s, hard, pos⟩ := ((hard 0).and (eventually_gt_atTop 0)).exists
  obtain ⟨b, -, wrong⟩ := hard (fun z => F2.toBool (z ⟨0, pos⟩)) (IsProj.toBool (IsProj.apply _)).hasCirc
  have read : F2.toBool (input s b ⟨0, pos⟩) = b := by cases b <;> rfl
  exact wrong ⟨fun h => read.trans h, fun h => read.trans (Bool.eq_false_iff.2 h)⟩

/-- There are more functions than small circuits. -/
theorem exists_hard_function (c : ℕ) : ∀ᶠ n in atTop, ∃ f : (Fin n → Bool) → Bool, ¬ HasCirc f (n ^ c) := by
  obtain ⟨d, bound⟩ := polyBounded_iff_eventually.1
    (polyBounded_of_pbound (by ptime : PBound enc fun n : ℕ => 4 * (n + 2 + n ^ c) * (2 * n ^ c + 1) + 1))
  filter_upwards [bound, eventually_pow_le_two_pow d] with n bound small
  simp only [hasCirc_iff_inSize]
  refine exists_not_inSize ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_lt ?_)
  rw [← pow_mul, Fintype.card_fin]
  exact Nat.pow_lt_pow_right (by decide) (bound.trans small)

theorem exists_hard_problem : ∃ A : PromiseProblem (Σ n, Fin n → Bool), HardInWorstCase A := by
  classical
  have hardest (n) : ∃ f : (Fin n → Bool) → Bool, ∀ S, HasCirc f S → ∀ g : (Fin n → Bool) → Bool, HasCirc g S := by
    have some (f : (Fin n → Bool) → Bool) : ∃ S, HasCirc f S := ⟨_, HasCirc.table f⟩
    obtain ⟨f, max⟩ := Finite.exists_max fun f => Nat.find (some f)
    exact ⟨f, fun S h g => (Nat.find_spec (some g)).mono ((max g).trans (Nat.find_min' _ h))⟩
  choose f hf using hardest
  obtain ⟨s, hs, short⟩ : ∃ s : ℕ → ℕ, PTime enc s ∧ ∀ n x, codeLength (⟨n, x⟩ : Σ n, Fin n → Bool) ≤ s n := by
    obtain ⟨B, ⟨c, hc⟩, short⟩ : Bounded enc fun n : ℕ => Fin n → Bool := by ptime
    refine ⟨fun n => codeLength n + (codeLength n + 1) ^ c + 1, by ptime, fun n x => ?_⟩
    simp only [codeLength_eq]
    exact Nat.succ_le_succ (Nat.add_le_add_left ((short n x).trans (hc n)) _)
  obtain ⟨t, ht, write⟩ : PolySize fun n x => input (s n) (⟨n, x⟩ : Σ n, Fin n → Bool) := Efficient.polySize (by efficient)
  refine ⟨.ofSet {p | f p.1 p.2 = true}, .of_sizes (polyBounded_of_pbound hs.pbound) fun c => ?_⟩
  obtain ⟨d, total⟩ := polyBounded_iff_eventually.1 ((PolyBounded.id.pow c).add ht)
  filter_upwards [exists_hard_function d, total] with n ⟨g, hard⟩ total D hD
  by_contra solves
  refine hard (hf n _ (((hD.comp (write n)).mono total).congr fun x => ?_) g)
  obtain ⟨yes, no⟩ := not_not.1 fun wrong => solves ⟨⟨n, x⟩, short n x, wrong⟩
  by_cases h : f n x = true
  exacts [h.trans (yes h).symm, (Bool.eq_false_iff.2 h).trans (no h).symm]

theorem SZKHard_iff : SZKHard ↔ HardInWorstCase (statisticalDifference (2 / 3) (1 / 3)) := by
  have : Nonempty CircuitPair := ⟨0, 0, fun _ => ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩
  refine ⟨fun ⟨_, inSZK, hard⟩ => hard.of_reducesTo inSZK.reducesTo_statisticalDifference,
    fun hard => .intro statisticalDifference_inSZK hard ?_⟩
  exact Recognized.of_codes (β := fun _ => Σ n m, F2 → Netlist (Fin n) (Fin m)) (by ptime)
    (fun _ C => ⟨C.inputs, C.outputs, C.circuit⟩) (fun _ _ => rfl) fun _ C => ⟨⟨C.1, C.2.1, C.2.2⟩, rfl⟩

/-- Publishing the circuit itself is efficient and correct. -/
theorem exists_efficient_obfuscator : Nonempty PerfectObfuscator := by
  obtain ⟨B, hB, short⟩ : Bounded enc fun s : ℕ => Gates (Fin s) (Fin s) s := by ptime
  obtain ⟨length, write, read, hlength, hwrite, hread, reads⟩ :=
    Recognized.exists_fixed_length (e := enc) (β := fun s : ℕ => Gates (Fin s) (Fin s) s) (by ptime) hB
  have hwrite : Efficient write := efficient_iff.2 hwrite
  have hread : Efficient read := efficient_iff.2 hread
  refine ⟨length, fun s => ⟨fun C => .pure (write s C), fun code x => ((read s code).map (·.run x)).getD x⟩,
    ⟨?_, ?_⟩, fun s C => ?_⟩
  · show PPT fun s C => Law.pure (write s C)
    efficient [hwrite.call]
  · show Efficient fun s => Function.uncurry fun code (x : Str s) => ((read s code).map (·.run x)).getD x
    efficient [hread.call]
  · simp [Law.pr_eq, reads s C ((codeLength_eq C).trans_le (short s C))]

/-- Publishing the truth table is correct and perfectly secure. -/
theorem exists_secure_obfuscator (s : ℕ) : ∃ O : Obfuscator s s s (Str s → Str s), O.Correct 0 ∧ ∀ S, O.Hides S 0 :=
  ⟨⟨fun C => .pure C.run, id⟩, fun _ => by simp [Law.pr_eq], fun _ _ _ same _ _ => by simp [same]⟩

/-! ## Search problems -/

/-- A large enough circuit solves a search problem whose instances all have solutions. -/
theorem found_by_large_circuit {Answer : Type} [Bits Answer] [Nonempty Answer] {s : ℕ} {right : α → Answer → Prop}
    (solvable : ∀ a, codeLength a ≤ s → ∃ y, right a y) :
    ∃ (D : Str s → Answer) (size : ℕ), HasCirc D size ∧ ∀ a, codeLength a ≤ s → right a (D (input s a)) := by
  refine ⟨fun z => Classical.epsilon fun y => ∀ a, codeLength a ≤ s → input s a = z → right a y, _, HasCirc.table _,
    fun a short => Classical.epsilon_spec (p := fun y => ∀ b, codeLength b ≤ s → input s b = input s a → right b y)
      ?_ a short rfl⟩
  exact (solvable a short).imp fun y h b short' e => input_inj short' short e ▸ h

/-- Every regular circuit that is not one-to-one has a collision that can be written as an answer. -/
theorem regular_has_collision {s : ℕ} {f : AnyCircuit} (short : codeLength f ≤ s) (h : ∃ d ≥ 2, Regular d f.run) :
    ∃ x : Str s × Str s, fit f.1 x.1 ≠ fit f.1 x.2 ∧ f.run (fit f.1 x.1) = f.run (fit f.1 x.2) := by
  obtain ⟨d, two, regular⟩ := h
  have room := (Search.arities_le short).1
  obtain ⟨x, x', same, ne⟩ := Function.not_injective_iff.1 fun one =>
    absurd ((regular_one_iff.2 one 0).symm.trans (regular 0)) (by omega)
  exact ⟨(fit s x, fit s x'), by simpa only [fit_fit (.inl room), fit_self] using And.intro ne same⟩

/-- Every two permutations have a claw that can be written as an answer. -/
theorem permutations_have_claw {s : ℕ} {f : Search.TwoCircuits} (short : codeLength f ≤ s)
    (h : Function.Bijective f.2.2.run) : ∃ x : Str s × Str s, f.2.1.run (fit f.1 x.1) = f.2.2.run (fit f.1 x.2) := by
  have room : f.1 ≤ s := by have := Search.add_le_codeLength f; omega
  obtain ⟨x, hx⟩ := h.2 (f.2.1.run (fit f.1 (0 : Str s)))
  exact ⟨(0, fit s x), by simpa only [fit_fit (.inl room), fit_self] using hx.symm⟩

/-- Collisions of constant circuits are easy to find. -/
theorem not_collisionsHard_constant : ¬ CollisionsHard fun f => 0 < f.1 ∧ ∀ x x', f.run x = f.run x' := by
  intro hard
  obtain ⟨s, hard⟩ := (hard 0).exists
  obtain ⟨f, short, wrong⟩ := hard (fun _ => (0, 1)) (IsProj.const _).hasCirc
  have room := (Search.arities_le short).1
  refine wrong fun ⟨pos, constant⟩ => ⟨fun e => ?_, constant _ _⟩
  simpa [fit, pos.trans_le room] using congrFun e ⟨0, pos⟩

/-! ## Lossy and claw-free functions -/

/-- The identity, with an empty key in both modes. -/
def identity (n : ℕ) : TwoModes n := ⟨0, n, .pure 0, .pure 0, fun _ x => x⟩

/-- The identity is a lossy trapdoor function that loses nothing. -/
theorem identity_loses_nothing : IsLossyTrapdoorFunction identity fun n => n := by
  refine ⟨⟨?_, ?_, ?_, negligible_of_never fun _ _ _ => not_not.2 Function.injective_id,
    negligible_of_never fun n _ _ => not_lt.2 ?_, .refl _⟩,
    fun _ => 0, fun _ => .pure (0, 0), fun _ p => p.2, ?_, ?_, fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩
  · show Samplable fun _ : ℕ => Law.pure (0 : Str 0)
    efficient
  · show Samplable fun _ : ℕ => Law.pure (0 : Str 0)
    efficient
  · show Efficient fun n (p : Str 0 × Str n) => p.2
    efficient
  · show (Nat.card (Set.range fun x : Str n => x) : ℝ) ≤ 2 ^ (n : ℝ)
    simp
  · show Samplable fun _ : ℕ => Law.pure ((0, 0) : Str 0 × Str 0)
    efficient
  · show Efficient fun n (p : Str 0 × Str n) => p.2
    efficient

/-- It does not pass for a function that loses a bit. -/
theorem identity_not_lossy : ¬ IsLossyFunction identity fun n => n - 1 := by
  intro h
  refine not_negligible_inv_pow 0 (h.few_values.congr fun n => ?_)
  refine (Law.pr_eq_one _ fun _ => ?_).trans (by simp)
  show (2 : ℝ) ^ ((n : ℝ) - 1) < Nat.card (Set.range fun x : Str n => x)
  simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_one_lt (n : ℝ))

/-- A function whose key begins with its mode is not a lossy function, whatever it computes. -/
theorem not_lossy_of_marked {F : ∀ n, TwoModes n} {r : ℕ → ℝ} (mark : ∀ n, Fin (F n).keyLength)
    (injective : ∀ n, ∀ key ∈ (F n).injective.support, key (mark n) = 1)
    (lossy : ∀ n, ∀ key ∈ (F n).lossy.support, key (mark n) = 0) : ¬ IsLossyFunction F r := by
  intro h
  refine not_negligible_inv_pow 0 ((indistinguishable_iff_negligible.1 h.hidden (fun n key => key (mark n))
    (.of_isProj fun n => IsProj.apply _)).congr fun n => ?_)
  rw [Law.pr_eq_one_iff.2 (injective n), Law.pr_eq_zero_iff.2 fun key mem => by simp [lossy n key mem]]
  simp

/-- The lossy mode of a claw-free function has claws, and they are hard to find. -/
theorem IsDualModeClawFree.claws_hard {F : ∀ n, TwoModePair n} (h : IsDualModeClawFree F) :
    Polynomially fun n S ε => ∀ A : Str (F n).keyLength → Str n × Str n, HasCirc A S →
      ((F n).lossy.pr fun p => (F n).eval p.1 false (A p.1).1 = (F n).eval p.1 true (A p.1).2) ≤ ε := by
  have lossy : PSample enc fun n => (F n).lossy.map Prod.fst := by ptime [h.lossy_samplable.call]
  have length := lossy.length
  obtain ⟨t, gates, check⟩ : PolySize fun n (p : Str (F n).keyLength × Str n × Str n) =>
      if (F n).eval p.1 false p.2.1 = (F n).eval p.1 true p.2.2 then (1 : F2) else 0 :=
    Efficient.polySize (by efficient [(h.eval_efficient false).call₂, (h.eval_efficient true).call₂])
  refine polynomially_of_reduction h.hidden gates Negligible.zero (.of_forall fun n S ε hidden A hA => ?_)
    (hQ := fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε)
  have close := hidden _ (((check n).comp ((IsProj.id.hasCirc (s := 0)).prodMk hA)).mono (by omega))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.pr_map] at close
  rw [Law.pr_eq_zero_iff.2 fun p mem => h.disjoint_images n p mem _ _] at close
  linarith [(abs_le.1 close).2]

/-! ## Permutable families, and the objects of the main theorems -/

/-- The identity, whose permuted key names the two strings that it swaps. -/
def PermutableFamily.identity : PermutableFamily where
  perm _ _ _ := 1
  length _ m := m + m
  permute _ _ c p := if c then Fin.append p.2.1 p.2.2 else 0
  eval _ _ p := if p.2 = left p.1 then right p.1 else if p.2 = right p.1 then left p.1 else p.2
  evalInverse _ _ p := if p.2 = left p.1 then right p.1 else if p.2 = right p.1 then left p.1 else p.2
  correct k m _ c K y y' x _ := by
    cases c
    · have : (left (0 : Str (m + m)) : Str m) = 0 ∧ (right (0 : Str (m + m)) : Str m) = 0 := ⟨rfl, rfl⟩
      by_cases h : x = 0 <;> simp [this, h]
    · simp only [ite_true, left_append, right_append, ← Equiv.swap_apply_def]
      simp
  perm_efficient := show Efficient fun (a : ℕ × ℕ) (p : Str a.1 × Str a.2) => p.2 by efficient
  inverse_efficient := show Efficient fun (a : ℕ × ℕ) (p : Str a.1 × Str a.2) => p.2 by efficient
  permute_efficient c := by cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> efficient
  eval_efficient := by efficient
  evalInverse_efficient := by efficient

/-- A family is not secure if everyone knows where its permutations of one bit send zero. -/
theorem PermutableFamily.not_secure_of_fixed {P : PermutableFamily} (fixed : ∀ k K, P.perm k 1 K 0 = 0) : ¬ P.Secure := by
  intro h
  have next : number (1 : Str 1) = number (0 : Str 1) + 1 := by decide
  have hidden : Indistinguishable (fun k => law fun K => P.permute k 1 false (K, 0, 1))
      fun k => law fun K => P.permute k 1 true (K, 0, 1) :=
    (h.polynomially fun _ _ _ _ _ h hS hε m le y y' e => (h m le y y' e).mono hS hε).imp
      ((eventually_ge_atTop 1).mono fun k one _ _ h => h 1 one 0 1 next)
  have length : PTime enc fun k : ℕ => P.length k 1 :=
    P.ptime_length.pull _ (by ptime : PTime enc fun k : ℕ => (k, 1))
  have eval : PTime (ext enc fun k => Str (P.length k 1)) fun p => P.eval p.1 1 (p.2, 0) :=
    P.eval_efficient.call (n := fun p : Σ k, Str (P.length k 1) => (p.1, 1)) (by ptime) (by ptime)
  have test : PolySize fun k (key : Str (P.length k 1)) => P.eval k 1 (key, 0) 0 :=
    (PolySize.of_isProj fun _ => IsProj.apply (δ := fun _ : Fin 1 => F2) 0).comp (Efficient.polySize (efficient_iff.2 eval))
  refine not_negligible_inv_pow 0 ((indistinguishable_iff_negligible.1 hidden.symm _ test).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k one
  have value (c K) := (P.correct k 1 one c K 0 1 0 next).1
  simp [value, fixed]

/-- So the identity has the syntax of a permutable family and is not secure. -/
theorem PermutableFamily.identity_not_secure : ¬ PermutableFamily.identity.Secure := not_secure_of_fixed fun _ _ => rfl

/-- With the identity for its permutations the construction is not lossy, whatever the obfuscator: two inputs that
differ in the last bit collide under every lossy key. -/
theorem construction_identity_not_lossy (O : PerfectObfuscator) {S : Sizes} {r : ℕ → ℕ} {leakage : ℕ → ℝ}
    (fits : ∀ n, 2 * n ≤ S.size n) (hr : MayKeep r) (all : Compiled S (keeping .identity fun n => n))
    (few : Compiled S (keeping .identity r)) : ¬ IsLossyFunction (construction O all few) leakage := by
  intro h
  obtain ⟨_, _, _, bounds⟩ := hr
  obtain ⟨n, resists, ⟨-, loses⟩, two⟩ := ((h.collisionResistant 1).and (bounds.and (eventually_ge_atTop 2))).exists
  let last : Str n := Pi.single ⟨n - 1, by omega⟩ 1
  have found := resists (fun _ => (0, last)) (IsProj.const _).hasCirc
  rw [Law.pr_eq_one_iff.2 fun key mem => ?_] at found
  · have : (2 : ℝ) ≤ n := by exact_mod_cast two
    rw [le_div_iff₀ (by simp; linarith)] at found
    simp at found
    omega
  · obtain ⟨K, same⟩ := O.run_publish few (by have := fits n; omega) (fits n) mem
    refine ⟨fun e => by simpa [last] using congrFun e ⟨n - 1, by omega⟩, ?_⟩
    show O.run _ _ (2 * n) key _ = O.run _ _ (2 * n) key _
    have cut : fit (r n) last = fit (r n) (0 : Str n) := funext fun j => by
      have := j.2
      simp [fit, last, Pi.single_apply, Fin.ext_iff]
      omega
    simp [same, keeping, PermutableFamily.identity, cut]

/-- For every family there are sizes, as large as one likes, at which all the programs can be compiled. So `main` and
`search_problems` speak of something, whatever exponent they need. -/
theorem exists_compiled (P : PermutableFamily) (d : ℕ) : ∃ S : Sizes, S.Exceed d ∧
    (∀ r : ℕ → ℕ, PolyTime r → Nonempty (Compiled S (keeping P r))) ∧
    Nonempty (Compiled S (droppingLastBit P)) ∧ Nonempty (Compiled S (pairOfPermutations P)) :=
  let ⟨d', compiled⟩ := parameters_exist.2.2 P
  let ⟨S, exceeds⟩ := parameters_exist.2.1 (max d d')
  ⟨S, exceeds.mono (le_max_left _ _), compiled S (exceeds.mono (le_max_right _ _))⟩

/-- The hypothesis of Theorem 4.1 is no stronger than hardness of SZK. -/
theorem regularCollisionsHard_of_SZKHard (assumption : Assumption) (hard : SZKHard) : RegularCollisionsHard := by
  obtain ⟨O, P, hO, hP⟩ := assumption.ingredients
  obtain ⟨d, secure⟩ := main assumption.2 O P hO hP
  obtain ⟨d', search⟩ := search_problems assumption.2 O P hO hP
  obtain ⟨S, exceeds, compiled, -⟩ := exists_compiled P (d + d')
  have allowed := parameters_exist.1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨all⟩ := compiled (fun n => n) (by efficient)
  obtain ⟨few⟩ := compiled _ allowed.1
  exact ((search S (exceeds.mono (by omega))).1 _ (by norm_num) (by norm_num) few).1
    ((secure S (exceeds.mono (by omega)) _ allowed all few).1.2 hard).collisionResistant

/-- The lengths in the asymptotic notation of the proofs can be had. -/
theorem exists_setting : ∃ (_ : Regime) (u r n k size : Scale), Setting u r n k size := by
  by_contra none
  obtain ⟨d, h⟩ := (polynomially_of_settings (fun _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ h _ _ => h)
    fun u r n k size setting => absurd ⟨_, u, r, n, k, size, setting⟩ none).exists
  obtain ⟨S, exceeds⟩ := Sizes.exists_exceed d
  exact (h S exceeds (fun n => n) ⟨1, by simp⟩ 0).exists.elim fun _ h => h

end LossyFunctions
