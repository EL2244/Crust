import GoldreichFromLpn.Checks.Conjunctions
import GoldreichFromLpn.Checks.Hardness
import Shared.Complexity.Boolean.FourierTail
import Shared.Complexity.PolyTime

/-! # Objects that meet the definitions, and objects that fail them -/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset Function Matrix Shared

variable {d k m n : ℕ} {η : ℝ}

theorem pr_accept {X : Type} (μ : Law X) (E : X → Prop) [DecidablePred E] :
    (μ.pr fun w => (if E w then 1 else 0 : F2) = 1) = μ.pr E := by simp

/-! ## More outputs than key bits -/

/-- A uniform string is rarely an output of a local generator. -/
theorem pr_output_le (tuples : Law (Tuples n m d)) (Q : Str d → F2) :
    ((tuples.prod (unif (Str m))).pr fun w => ∃ x, localFunction Q w.1 x = w.2) ≤ 2 ^ n / 2 ^ m := by
  rw [Law.pr_prod]
  refine Law.ex_le_const _ fun G => (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ m) fun x => ?_).trans_eq ?_
  · simp [eq_comm (a := localFunction Q G x), pr_unif_eq]
  · simp [div_eq_mul_inv]

theorem pr_output_eq_one (tuples : Law (Tuples n m d)) (Q : Str d → F2) :
    ((tuples.bind fun G => law fun seed : Str n => (G, localFunction Q G seed)).pr
      fun w => ∃ x, localFunction Q w.1 x = w.2) = 1 :=
  Law.pr_eq_one_iff.2 fun w mem => by
    obtain ⟨G, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨x, rfl⟩ := mem_support_law.1 mem
    exact ⟨x, rfl⟩

/-- **A generator that stretches is far from uniform,** whatever its hypergraph and its predicate. So the conclusions of
the theorems can hold only because the circuits are small. -/
theorem far_from_uniform (tuples : Law (Tuples n m d)) (Q : Str d → F2) :
    1 - 2 ^ n / 2 ^ m ≤ statDist (tuples.bind fun G => law fun seed : Str n => (G, localFunction Q G seed))
      (tuples.prod (unif (Str m))) := by
  exact le_trans (by linarith [pr_output_le tuples Q, pr_output_eq_one tuples Q])
    ((le_abs_self _).trans (close_statDist _ _ fun w => ∃ x, localFunction Q w.1 x = w.2))

/-! ## Gaussian elimination -/

open Classical in
/-- Whether the equations have a solution. -/
def solvable (w : Samples n m k) : F2 := if ∃ x, localFunction (parity k) w.1 x = w.2 then 1 else 0

theorem polySize_solvable (k : ℕ) : PolySize fun n (w : Samples n (2 * n) k) => solvable w := by
  have linear {n m : ℕ} (G : Tuples n m k) (x : Str n) : localFunction (parity k) G x = incidence G *ᵥ x :=
    (incidence_mulVec G x).symm
  simp only [solvable, linear, incidence]
  exact Efficient.polySize (efficient_iff.2 (by polytime))

/-- A local generator with a linear predicate is broken, whatever its hypergraph. -/
theorem parity_not_indistinguishable (hypergraph : ∀ n, Law (Tuples n (2 * n) d)) :
    ¬Indistinguishable
      (fun n => (hypergraph n).bind fun G => law fun seed : Str n => (G, localFunction (parity d) G seed))
      fun n => (hypergraph n).prod (unif (Str (2 * n))) := fun h => by
  obtain ⟨s, polynomial, circuit⟩ := polySize_solvable d
  obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 polynomial
  have large : ∀ᶠ n : ℕ in atTop,
      n ^ c ≤ n ^ (c + 1) ∧ (1 / (n ^ (c + 1) : ℕ) + 2 ^ n / 2 ^ (2 * n) : ℝ) < 1 := by growth
  obtain ⟨n, looks, small, larger, large⟩ := ((h (c + 1)).and (small.and large)).exists
  have bound := looks _ ((circuit n).mono (small.trans larger))
  simp only [solvable, pr_accept, pr_output_eq_one] at bound
  linarith [(abs_le.1 bound).2, pr_output_le (hypergraph n) (parity d)]

theorem rare_noise_is_easy : RareNoiseIsEasy := fun k σ hσ δ hδ ε hε hard => by
  obtain ⟨s, polynomial, circuit⟩ := polySize_solvable k
  obtain ⟨gap, pos, rfl⟩ : ∃ gap > 0, ε = 1 - gap := ⟨1 - ε, by linarith, by ring⟩
  have rare : 1 < δ := hδ
  have large : ∀ᶠ n : ℕ in atTop, 2 * n ≤ ⌈(n : ℝ) ^ σ⌉₊ ∧ (n : ℝ) ^ (-δ) ≤ 1 ∧
      2 * n * (n : ℝ) ^ (-δ) + 2 ^ n / 2 ^ (2 * n) < gap := by growth
  obtain ⟨n, looks, ⟨many, one, large⟩, ne⟩ :=
    ((hard.at_size polynomial).and (large.and (eventually_ne_atTop 0))).exists
  have : NeZero n := ⟨ne⟩
  have nonneg : 0 ≤ (n : ℝ) ^ (-δ) := by positivity
  generalize (n : ℝ) ^ (-δ) = η at *
  have bound := fewer_samples many looks _ (circuit n)
  simp only [solvable, pr_accept] at bound
  have correct : 1 - 2 * n * η ≤ ((unif (Str n)).bind (lpnSamples k (2 * n) η)).pr
      fun w => ∃ x, localFunction (parity k) w.1 x = w.2 := by
    have clean : 1 - 2 * n * η ≤ (bernoulliBits (Fin (2 * n)) η).pr fun e => ∀ i, e i = 0 := by
      rw [bernoulliBits, Law.pr_iid_forall _ (· = 0), Fintype.card_fin, ← Law.mass, mass_bernoulliBit nonneg one]
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -η) (by linarith) (2 * n)
    simp only [lpnSamples, Law.bind_eq, Law.pure_eq, Law.pr_bind]
    refine Law.const_le_ex _ fun x => Law.const_le_ex _ fun G => clean.trans ?_
    refine Law.pr_mono (E' := fun e => ∃ y, localFunction (parity k) G y = localFunction (parity k) G x + e) _
      fun e zero => ⟨x, ?_⟩
    rw [funext zero]
    exact (add_zero _).symm
  rw [uniformSamples] at bound
  linarith [(abs_le.1 bound).2, pr_output_le (distinctTuples n (2 * n) k) (parity k)]

/-! ## A repeated tuple -/

/-- Whether two samples have the same tuple and different labels. -/
def clash (w : Samples n 2 k) : F2 := if w.1 0 = w.1 1 ∧ w.2 0 ≠ w.2 1 then 1 else 0

theorem polySize_clash (k : ℕ) : PolySize fun n (w : Samples n 2 k) => clash w := by
  unfold clash
  exact Efficient.polySize (efficient_iff.2 (by polytime))

theorem le_pr_repeat [NeZero n] (le : k ≤ n) : 1 / (n : ℝ) ^ k ≤ (distinctTuples n 2 k).pr fun G => G 0 = G 1 := by
  have le' : Fintype.card (Fin k) ≤ n := by simpa using le
  rw [distinctTuples_eq, Law.pr_pi_update _ 0]
  refine Law.const_le_ex_support _ fun G mem => ?_
  have mass := mass_distinct le' ((mem_support_distinct le').1 (Law.mem_support_pi.1 mem 1))
  simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne]
  refine le_trans (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.descFactorial_pos.2 le)) ?_)
    (by simpa [Law.mass_def] using mass.ge)
  exact_mod_cast Nat.descFactorial_le_pow ..

/-- Two noise bits differ with the probability `2 η (1 - η)`. -/
theorem pr_clash [NeZero n] (nonneg : 0 ≤ η) (one : η ≤ 1) (x : Str n) : (lpnSamples k 2 η x).pr (clash · = 1) =
    ((distinctTuples n 2 k).pr fun G => G 0 = G 1) * (2 * η * (1 - η)) := by
  have differ : ((bernoulliBits (Fin 2) η).pr fun e => e 0 ≠ e 1) = 2 * η * (1 - η) := by
    rw [bernoulliBits, Law.pr_pi_update _ 0]
    simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne]
    rw [Law.ex_pi_apply (fun _ : Fin 2 => bernoulliBit η) 1 fun b => (bernoulliBit η).pr fun a => ¬a = b]
    simp [Law.pr_eq, ex_bernoulliBit nonneg one]
    ring
  simp only [clash, pr_accept]
  rw [Law.pr_eq (distinctTuples n 2 k), ← Law.ex_mul_const]
  refine Law.ex_congr (distinctTuples n 2 k) fun G => ?_
  by_cases same : G 0 = G 1
  · rw [ite_eq_left same, one_mul, ← differ]
    exact congrArg (bernoulliBits (Fin 2) η).pr (funext fun e => by simp [same, localFunction])
  · rw [ite_eq_right same, zero_mul]
    exact Law.pr_eq_zero (bernoulliBits (Fin 2) η) fun e h => same h.1

theorem advantage_is_not_negligible : AdvantageIsNotNegligible := fun k m ε two => by
  obtain ⟨s, polynomial, circuit⟩ := polySize_clash k
  have uniform (n : ℕ) [NeZero n] : (uniformSamples n 2 k).pr (clash · = 1) =
      ((distinctTuples n 2 k).pr fun G => G 0 = G 1) / 2 := by
    rw [← lpnSamples_half 0, pr_clash (by norm_num) (by norm_num)]
    ring
  refine ⟨fun η range hard => ?_, fun P secure => ?_⟩
  · filter_upwards [hard.at_size polynomial, two, eventually_ge_atTop k, eventually_ne_atTop 0]
      with n looks two long ne
    have : NeZero n := ⟨ne⟩
    have bound := fewer_samples two looks _ (circuit n)
    rw [Law.pr_bind, Law.ex_congr _ (pr_clash (range n).1 (range n).2), Law.ex_const, uniform] at bound
    have := mul_le_mul_of_nonneg_right (le_pr_repeat long) (sq_nonneg (1 - 2 * η n))
    rw [show (1 - 2 * η n) ^ 2 / (2 * (n : ℝ) ^ k) = 1 / n ^ k * (1 - 2 * η n) ^ 2 / 2 by ring]
    nlinarith [(abs_le.1 bound).1]
  · filter_upwards [secure.at_size polynomial, two, eventually_ge_atTop k, eventually_ne_atTop 0]
      with n looks two long ne
    have : NeZero n := ⟨ne⟩
    have bound := fewer_outputs two looks _ (circuit n)
    have never : ((unif (Str n)).bind (goldreichSamples P 2)).pr (clash · = 1) = 0 := by
      simp only [clash, pr_accept]
      refine Law.pr_eq_zero_iff.2 fun w mem ⟨same, differ⟩ => differ ?_
      obtain ⟨x, -, mem⟩ := Law.mem_support_bind.1 mem
      obtain ⟨G, -, rfl⟩ := Law.mem_support_map.1 mem
      exact congrArg (fun a : Fin k → Fin n => P fun j => x (a j)) same
    rw [never, uniform] at bound
    rw [show 1 / (2 * (n : ℝ) ^ k) = 1 / n ^ k / 2 by ring]
    linarith [(abs_le.1 bound).1, le_pr_repeat long]

/-! ## Notions that can hold -/

/-- A single output of a balanced predicate is a fair coin. -/
theorem Balanced.pseudorandom_one {P : Str k → F2} (h : Balanced P) : GoldreichPseudorandom P (fun _ => 1) fun _ => 0 :=
  fun _ => (eventually_ge_atTop k).mono fun n long _ => .of_eq <| by
    have fair : law P = unif F2 := by rw [law, Law.map_eq_bernoulliBit, h, bernoulliBit_half]
    refine (Law.bind_comm (unif (Str n)) (distinctTuples n 1 k) fun x G => .pure (G, localFunction P G x)).trans
      (Law.bind_congr_support _ fun G mem => ?_)
    have bits := law_coordinates (Ω := F2) ((mem_support_distinctTuples long).1 mem 0)
    have label : (law fun x : Str n => P fun j => x (G 0 j)) = unif F2 := (law_comp bits P).trans fair
    have labels : (law fun x : Str n => localFunction P G x) = unif (Str 1) := by
      refine .trans (law_congr fun x => funext fun i => ?_)
        ((law_comp label _).trans (law_bijective (Equiv.funUnique (Fin 1) F2).symm.bijective))
      rw [Subsingleton.elim i 0]
      rfl
    exact law_comp labels (Prod.mk G)

/-- Without stretch, the identity is a local generator. -/
theorem localGeneratorExists_id : LocalGeneratorExists fun n => n :=
  ⟨1, fun z => z 0, fun _ => .pure fun i _ => i, samplable_iff.2 (.pure (by polytime)), .of_eq fun _ => rfl⟩

/-- The stretch of a collection is at most polynomial, since the machine writes down a tuple for each output. -/
theorem LocalGeneratorExists.polyBounded {m : ℕ → ℕ} (h : LocalGeneratorExists m) : PolyBounded m := by
  obtain ⟨d, -, hypergraph, ⟨coins, draw, short, efficient, -⟩, -⟩ := h
  have := short.ptime
  have tuples : PTime enc fun n => draw n 0 := efficient.call .self (by polytime)
  exact polyBounded_of_pbound (PTime.of_listed_fin tuples.listed).pbound

/-- At the noise rate 1/2 the key is hidden. -/
theorem searchHard_half (k : ℕ) (m : ℕ → ℕ) : SparseLpnSearchHard k m fun _ => 1 / 2 :=
  fun _ => (eventually_ge_atTop 2).mono fun n two _ A _ => by
    simp only [lpnSamples_half, Law.pr_eq]
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun w => ?_
    rw [← Law.pr_eq]
    have first : ((unif (Str n)).pr fun x => A w = x) = 1 / 2 ^ n := by simp [eq_comm (a := A w), pr_unif_eq]
    have second : ((unif (Str n)).pr fun x => A w = x + 1) = 1 / 2 ^ n := by
      simp [← sub_eq_iff_eq_add, eq_comm (a := A w - 1), pr_unif_eq]
    have small : (1 / 2 ^ n : ℝ) ≤ 1 / 2 ^ 2 := by gcongr; norm_num
    linarith [(unif (Str n)).pr_or_le (fun x => A w = x) fun x => Even k ∧ A w = x + 1,
      (unif (Str n)).pr_mono (E := fun x => Even k ∧ A w = x + 1) (E' := fun x => A w = x + 1) fun _ => And.right]

/-! ## Depth 3 -/

theorem andOr_of_and_or {g : Gate} (h : ∃ k, g = .and k ∨ g = .or k) : GateSet.andOr g := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact GateSet.withNegations.of ⟨k, rfl⟩
  · exact GateSet.andOr_iff.2 ⟨fun _ => false, true, fun x : Fin k → Bool =>
      show decide (∃ i, x i = true) = (true ^^ decide (∀ i, x i = false)) from Bool.eq_iff_iff.2 (by simp)⟩

/-- The class of Corollary 3.5 is as weak as it should be: it does not contain the parity of all variables. -/
theorem parity_notMem_depthThree : ∀ᶠ n in atTop, parity n ∉ depthThree n := by
  have large : ∀ᶠ n : ℕ in atTop, 4 * (10 * (2 * (Nat.log 2 n + 1))) ^ (3 + 1) ≤ n := by growth
  filter_upwards [large] with n large ⟨C, gates, depth, size, _, eval⟩
  have literals : MapInSizeDepth .andOr (fun x (l : Fin n × F2) => decide (F2.ofBool (x l.1) = l.2)) _ 1 :=
    .pi fun l => ((inSizeDepth_forall (fun _ : Unit => F2.toBool l.2) false).rename fun _ => l.1).congr fun x => by
      simpa using (by decide : ∀ (a : Bool) (b : F2), F2.ofBool a = b ↔ a = F2.toBool b) _ _
  have above : InSizeDepth .andOr (C.eval · ()) (n ^ 2) 3 := ⟨C, fun j => andOr_of_and_or (gates j), size, depth, rfl⟩
  have computes : InSizeDepth .andOr (parityOf (ι := Fin n)) _ (3 + 1) := (above.comp literals).congr fun x => by
    rw [Bool.eq_iff_iff, ← eval fun i => F2.ofBool (x i)]
    simp [parity, parityOf, F2.ofBool, ZMod.natCast_eq_one_iff_odd]
  have := computes.parity_size (t := 2 * (Nat.log 2 n + 1)) (by omega) (by simpa using large)
  rw [pow_mul', Fintype.card_prod, Fintype.card_fin, ZMod.card] at this
  have : (n + 1) ^ 2 ≤ _ := (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) 2).trans this
  linarith

/-- Its functions have circuits of polynomial size with gates of two arguments. -/
theorem hasCirc_of_mem_depthThree {f : Str n → F2} (mem : f ∈ depthThree n) :
    HasCirc (fun z (_ : Unit) => f z) (n ^ 2 * (n ^ 2 * 2 + 1) + n * 2) := by
  obtain ⟨C, gates, -, size, wires, eval⟩ := mem
  have reads (w : Source (Fin n × F2) C.size) :
      IsProj fun p : (Fin n × F2 → Bool) × (Fin C.size → Bool) => w.value p.1 p.2 := by
    cases w with
    | input i => exact (IsProj.apply i).comp IsProj.id.fst
    | const b => exact IsProj.const b
    | gate j => exact (IsProj.apply j).comp IsProj.id.snd
  have values : HasCirc C.value (Fintype.card (Fin C.size) * (n ^ 2 * 2 + 1)) := by
    refine HasCirc.rank Fin.val (step := fun j p => (C.gate j).fn fun a => (C.arg j a).value p.1 p.2) (fun j => ?_)
      (fun j x w w' same => congrArg _ (funext fun a => ?_)) C.value_eq
    · obtain ⟨s, t, eq⟩ := GateSet.andOr_iff.1 (andOr_of_and_or (gates j))
      have fanIn : (C.gate j).arity ≤ n ^ 2 :=
        (single_le_sum (f := fun j => (C.gate j).arity) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
          (C.wires_eq_sum.ge.trans wires)
      have all := HasCirc.decideForall fun a => ((reads (C.arg j a)).hasCirc (s := 0)).boolOp (fun b _ => b == s a)
        ((IsProj.const true).hasCirc (s := 0))
      refine ((all.boolOp (fun b _ => t ^^ b) ((IsProj.const true).hasCirc (s := 0))).congr fun _ => ?_).mono ?_
      · simp [eq]
      · simpa using fanIn
    · cases h : C.arg j a with
      | gate i => exact same i (C.acyclic j a i h)
      | _ => rfl
  have literals := HasCirc.pi_const fun l : Fin n × F2 => hasCirc_decide.2
    (IsProj.op (fun a _ => if a = l.2 then 1 else 0) (IsProj.apply (δ := fun _ => F2) l.1) (IsProj.const 0))
  have outer := ((values.share ((reads (C.out ())).hasCirc (s := 0))).comp literals).ofBool
  refine (HasCirc.pi_const (ι := Unit) fun _ => outer.congr fun z => ?_).mono ?_
  · refine (by decide : ∀ (a : F2) (b : Bool), (a = 1 ↔ b) → a = F2.ofBool b) _ _ ?_
    rw [eval, C.eval_eq]
  · simpa using size

/-- **Without a bound on the time, the class can be learned** from `n ^ 7` examples. So the conclusion of Corollary 3.5
can hold only because the learner is efficient. -/
theorem depthThree_learnable_slowly : ∃ learner : ∀ n, (Fin (n ^ 7) → Str n × F2) → Netlist (Fin n) Unit,
    ∀ᶠ n in atTop, ∀ f ∈ depthThree n, 3 / 4 ≤ (examples (n ^ 7) f).pr fun E =>
      3 / 4 ≤ (unif (Str n)).pr fun z => (learner n E).run z () = f z := by
  classical
  let Wire (n : ℕ) := Fin n ⊕ F2 ⊕ Fin (n ^ 5)
  let Code (n : ℕ) := (Fin (n ^ 5) → F2 → F2 → F2) × (Fin (n ^ 5) → Wire n) × (Fin (n ^ 5) → Wire n) × (Unit → Wire n)
  let circuit {n : ℕ} (c : Code n) : Netlist (Fin n) Unit := ⟨_, ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩⟩
  let Fits {n : ℕ} (E : Fin (n ^ 7) → Str n × F2) (c : Code n) := ∀ i, (circuit c).run (E i).1 () = (E i).2
  have (n : ℕ) : Nonempty (Code n) := ⟨0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩
  refine ⟨fun n E => circuit (Classical.epsilon (Fits E)), ?_⟩
  have few : ∀ᶠ n : ℕ in atTop, n ^ 2 * (n ^ 2 * 2 + 1) + n * 2 ≤ n ^ 5 ∧ n + (2 + n ^ 5) ≤ 2 ^ n ∧
      (16 ^ n ^ 5 * (2 ^ n) ^ (2 * n ^ 5 + 1) * (3 / 4) ^ n ^ 7 : ℝ) ≤ 1 / 4 := by growth
  filter_upwards [few] with n ⟨size, wires, few⟩ f mem
  obtain ⟨C, runs⟩ := hasCirc_iff_run.1 ((hasCirc_of_mem_depthThree mem).mono size)
  have count : (Fintype.card (Code n) : ℝ) ≤ 16 ^ n ^ 5 * (2 ^ n) ^ (2 * n ^ 5 + 1) := by
    have : Fintype.card (Code n) = 16 ^ n ^ 5 * (n + (2 + n ^ 5)) ^ (2 * n ^ 5 + 1) := by
      simp [Code, Wire, two_mul, pow_add, mul_assoc]
    rw [this]
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wires _)
  have rare := (pr_misleading_le (fun (c : Code n) z => (circuit c).run z ()) f (n ^ 7)).trans
    ((mul_le_mul_of_nonneg_right count (by positivity)).trans few)
  rw [← sub_le_sub_iff_left 1, ← Law.pr_not] at rare
  refine le_trans (by linarith) (rare.trans (Law.pr_mono (unif (Fin (n ^ 7) → Str n)) fun z fine => ?_))
  refine not_lt.1 fun inaccurate => fine ⟨_, inaccurate, Classical.epsilon_spec (p := Fits fun i => (z i, f (z i))) ?_⟩
  exact ⟨(C.op, C.left, C.right, C.out), fun i => congrFun (congrFun runs (z i)) ()⟩

end GoldreichFromLpn
