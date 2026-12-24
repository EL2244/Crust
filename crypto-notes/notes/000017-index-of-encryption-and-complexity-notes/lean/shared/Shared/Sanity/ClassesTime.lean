import Shared.Complexity.Circuit.CookLevin
import Shared.Complexity.Circuit.PPoly
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Classes.Randomized
import Shared.Complexity.Machines.Composition
import Shared.Complexity.Machines.Hierarchy
import Shared.Complexity.Machines.SpaceCounting
import Shared.Complexity.PolyTime

/-!
# Classes of time and space

Tests of `poly`, `DTIME`, `DSPACE`, `NTIME` and the classes defined from them. Parity is inside linear time and outside
sublinear time, no bound on deterministic time or space acts as advice, and `NTIME` gives `NP` at polynomial bounds. For some
bounds that cannot be computed, `NTIME` is not the usual class.
-/

noncomputable section

namespace Complexity.Sanity.ClassesTime

open TuringMachine PromiseProblem ProofSystems Filter
open scoped Complexity.PolyBd

/-! ## Polynomials -/

/-- Every polynomial is below some `poly c`. -/
theorem exists_le_poly (p : Polynomial ℕ) : ∃ c, ∀ n, p.eval n ≤ poly c n := (polyBd_eval p).le_canon

/-- `poly c n` is positive, so there is always a coin, and a division by it is never a division by zero. -/
theorem poly_pos (c n : ℕ) : 0 < poly c n := by
  cases c with
  | zero => simp [poly]
  | succ c => unfold poly; omega

/-- Polynomials are eventually below `2 ^ n`. -/
theorem eventually_poly_lt (c : ℕ) : ∀ᶠ n in atTop, poly c n + 1 < 2 ^ n := by
  have small := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (c + 1) one_lt_two).bound (c := 1 / 3) (by norm_num)
  filter_upwards [small, eventually_ge_atTop (c + 1)] with n small large
  have third : 3 * n ^ (c + 1) ≤ 2 ^ n := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at small
    exact_mod_cast (show (3 : ℝ) * n ^ (c + 1) ≤ 2 ^ n by linarith)
  have := Nat.pow_le_pow_right (show 0 < n by omega) c.le_succ
  have := Nat.le_self_pow c.succ_ne_zero n
  simp only [poly, Nat.succ_eq_add_one] at *
  omega

/-! ## Time and space are counted as usual -/

/-- A truth value as one of two states. -/
def bitState (b : Bool) : Fin 2 := if b then 1 else 0

/-- A finite automaton with two states, as a machine without work tapes. It prints its state at the end of the input. -/
def automaton (δ : Bool → Bool → Bool) : TuringMachine where
  states := 2
  tapes := 0
  start := bitState false
  action q cell _ :=
    match cell with
    | some b => ⟨some (bitState (δ (decide (q = 1)) b)), .right, Fin.elim0, Fin.elim0, none⟩
    | none => ⟨none, .stay, Fin.elim0, Fin.elim0, some (decide (q = 1))⟩

/-- A run worked out by hand: three bits take four steps. -/
theorem automaton_example :
    (automaton xor).Outputs [true, false, false] [true] 4 ∧ ¬(automaton xor).Outputs [true, false, false] [true] 3 := by
  unfold Outputs
  decide

/-- The automaton reads one bit in each step. -/
theorem automaton_run (δ : Bool → Bool → Bool) (x : List Bool) {t : ℕ} (le : t ≤ x.length) :
    ((automaton δ).run x t).state = some (bitState ((x.take t).foldl δ false)) ∧
      ((automaton δ).run x t).inputHead = t + 1 ∧ ((automaton δ).run x t).output = [] := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨state, head, output⟩ := ih (by omega)
    have bit (b : Bool) : decide (bitState b = 1) = b := by cases b <;> rfl
    have act : (automaton δ).act x ((automaton δ).run x t) (bitState ((x.take t).foldl δ false)) =
        ⟨some (bitState (δ ((x.take t).foldl δ false) x[t])), .right, Fin.elim0, Fin.elim0, none⟩ := by
      unfold TuringMachine.act
      rw [head, inputCell, List.getElem?_eq_getElem (by omega)]
      simp only [automaton, bit]
    rw [run_succ, step_of_running state, act, head, output, List.take_succ_eq_append_getElem (by omega), List.foldl_append]
    exact ⟨rfl, by simp only [Move.offset]; omega, rfl⟩

/-- The automaton takes exactly one step more than the length of its input. -/
theorem automaton_outputs {δ : Bool → Bool → Bool} {x y : List Bool} {t : ℕ} :
    (automaton δ).Outputs x y t ↔ x.length < t ∧ y = [x.foldl δ false] := by
  have done : (automaton δ).Outputs x [x.foldl δ false] (x.length + 1) := by
    obtain ⟨state, head, output⟩ := automaton_run δ x le_rfl
    have bit (b : Bool) : decide (bitState b = 1) = b := by cases b <;> rfl
    have act : (automaton δ).act x ((automaton δ).run x x.length) (bitState ((x.take x.length).foldl δ false)) =
        ⟨none, .stay, Fin.elim0, Fin.elim0, some (x.foldl δ false)⟩ := by
      unfold TuringMachine.act
      rw [head, inputCell, List.getElem?_eq_none le_rfl, List.take_length]
      simp only [automaton, bit]
    rw [Outputs, run_succ, step_of_running state, act, output]
    exact ⟨rfl, rfl⟩
  refine ⟨fun h => ⟨lt_of_not_ge fun le => ?_, h.unique done⟩, fun h => h.2 ▸ done.mono h.1⟩
  exact absurd ((automaton_run δ x le).1.symm.trans h.1) nofun

/-- The strings with an odd number of ones. -/
def oddWeight : Lang := {x | x.foldl xor false = true}

/-- Parity takes linear time. -/
theorem oddWeight_mem_DTIME : oddWeight ∈ DTIME fun n => n :=
  ⟨automaton xor, 1, fun x => automaton_outputs.2 ⟨by simp, by cases h : x.foldl xor false <;> simp [oddWeight, h]⟩⟩

/-- Parity takes constant work space: it is in `DSPACE S` for every `S`. -/
theorem oddWeight_mem_DSPACE (S : ℕ → ℕ) : oddWeight ∈ DSPACE S :=
  ⟨automaton xor, 0, fun x => ⟨⟨_, automaton_outputs.2
    ⟨Nat.lt_succ_self _, by cases h : x.foldl xor false <;> simp [oddWeight, h]⟩⟩, fun _ k => k.elim0⟩⟩

/-- In `t` steps a machine sees only the first `t` bits of its input. -/
theorem run_eq_of_take_eq (M : TuringMachine) {x y : List Bool} {t : ℕ} (hx : t ≤ x.length) (hy : t ≤ y.length)
    (same : x.take t = y.take t) : M.run x t = M.run y t := by
  have all (u : ℕ) (le : u ≤ t) : M.run x u = M.run y u ∧ (M.run x u).inputHead ≤ u + 1 := by
    induction u with
    | zero => exact ⟨rfl, le_rfl⟩
    | succ u ih =>
      obtain ⟨eq, head⟩ := ih (by omega)
      rw [run_succ, run_succ, ← eq]
      generalize M.run x u = c at head
      cases state : c.state with
      | none => rw [step_of_halted state, step_of_halted state]; exact ⟨rfl, by omega⟩
      | some q =>
        have cell : inputCell x c.inputHead = inputCell y c.inputHead := by
          cases h : c.inputHead with
          | zero => rfl
          | succ i =>
            have := congrArg (·[i]?) same
            simpa [inputCell, List.getElem?_take, show i < t by omega] using this
        have act : M.act x c q = M.act y c q := by rw [TuringMachine.act, TuringMachine.act, cell]
        have move := (M.act y c q).inputMove.natAbs_offset_le
        rw [step_of_running state, step_of_running state, act]
        exact ⟨by congr 1; omega, by dsimp only; omega⟩
  exact (all t le_rfl).1

/-- Parity cannot be decided without reading the whole input. -/
theorem oddWeight_notMem_DTIME {T : ℕ → ℕ} (small : ∀ c, ∃ n, c * T (n + 1) + c ≤ n) : oddWeight ∉ DTIME T := by
  rintro ⟨M, c, h⟩
  obtain ⟨n, le⟩ := small c
  let z := List.replicate n false
  have length (b : Bool) : (z ++ [b]).length = n + 1 := by simp [z]
  have no := h (z ++ [false])
  have yes := h (z ++ [true])
  rw [length, Outputs] at no yes
  rw [run_eq_of_take_eq M (y := z ++ [true]) (by rw [length]; omega) (by rw [length]; omega)
    (by rw [List.take_append_of_le_length (by simpa [z]), List.take_append_of_le_length (by simpa [z])])] at no
  have := no.2.symm.trans yes.2
  cases weight : z.foldl xor false <;> simp [oddWeight, weight] at this

/-- Space is at most time. -/
theorem DTIME_subset_DSPACE (T : ℕ → ℕ) : DTIME T ⊆ DSPACE T :=
  fun _ ⟨M, c, h⟩ => ⟨M, c, fun x => ⟨⟨_, h x⟩, (h x).usesSpace⟩⟩

/-! ## No class holds hidden advice -/

/-- There are countably many machines. -/
instance : Countable TuringMachine :=
  Function.Surjective.countable (f := ofString) fun M => let ⟨d, h⟩ := M.exists_description; ⟨d ++ [], h []⟩

open Classical in
/-- The languages that some machine decides, in any amount of time. -/
def recursive : Set Lang := {L | ∃ M : TuringMachine, ∀ x, ∃ t, M.Outputs x [decide (x ∈ L)] t}

/-- There are countably many decidable languages. -/
theorem countable_recursive : recursive.Countable := by
  refine (Set.countable_range fun M : TuringMachine => {x | ∃ t, M.Outputs x [true] t}).mono ?_
  rintro L ⟨M, h⟩
  refine ⟨M, Set.ext fun x => ?_⟩
  obtain ⟨t, out⟩ := h x
  exact ⟨fun ⟨_, accepts⟩ => by simpa using out.unique accepts, fun mem => ⟨t, by simpa [mem] using out⟩⟩

/-- A bound on time gives no advice, whatever function it is. -/
theorem DTIME_subset_recursive (T : ℕ → ℕ) : DTIME T ⊆ recursive := fun _ ⟨M, _, h⟩ => ⟨M, fun x => ⟨_, h x⟩⟩

/-- A bound on space gives no advice either. -/
theorem DSPACE_subset_recursive (S : ℕ → ℕ) : DSPACE S ⊆ recursive := fun _ ⟨M, _, h⟩ => ⟨M, fun x => (h x).1⟩

/-- The uniform classes up to exponential time consist of decidable languages. -/
theorem subset_recursive : ∀ C ∈ [LOGSPACE, P, NP, coNP, PH, BPP, MA, AM, PWith NP, PSPACE, E, EXP], C ⊆ recursive := by
  have space : PSPACE ⊆ recursive := fun _ ⟨_, h⟩ => DSPACE_subset_recursive _ h
  have time : EXP ⊆ recursive := fun _ ⟨_, h⟩ => DTIME_subset_recursive _ h
  simp only [List.forall_mem_cons]
  exact ⟨DSPACE_subset_recursive _, P_subset_PSPACE.trans space, NP_subset_PSPACE.trans space,
    ((co_mono NP_subset_PSPACE).trans co_PSPACE.subset).trans space, PH_subset_PSPACE.trans space,
    BPP_subset_PSPACE.trans space, MA_subset_PSPACE.trans space, AM_subset_PSPACE.trans space,
    (PWith_subset_PSPACE NP_subset_PSPACE).trans space, space, E_subset_EXP.trans time, time, nofun⟩

/-- The strings whose length is in `S`. -/
def ofLengths (S : Set ℕ) : Lang := {x | x.length ∈ S}

/-- A countable class misses one of the languages `ofLengths S`. -/
theorem exists_ofLengths_notMem {C : Set Lang} (countable : C.Countable) : ∃ S, ofLengths S ∉ C := by
  by_contra! all
  have := countable.to_subtype
  have : Countable (Set ℕ) := Function.Injective.countable (f := fun S => (⟨ofLengths S, all S⟩ : C)) fun S S' h =>
    Set.ext fun n => by simpa [ofLengths] using Set.ext_iff.1 (Subtype.mk.inj h) (List.replicate n false)
  obtain ⟨f, onto⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f onto

/-- Linear exponential time is less than exponential time. -/
theorem E_ne_EXP : E ≠ EXP := fun eq => by
  have mem : selfRejecting (fun n => 2 ^ n ^ 2) ∈ EXP := mem_EXP_iff.2 ⟨2, .eq (ptime_ofString_result .paddedBy_self
    .paddedBy_self (.paddedBy_bound fun x : List Bool => 2 ^ x.length ^ 2)) (.const _)⟩
  obtain ⟨k, h⟩ : _ ∈ E := eq ▸ mem
  refine selfRejecting_notMem_DTIME (fun c N => ⟨N + k + c + 1, by omega, ?_⟩) h
  generalize hn : N + k + c + 1 = n
  have constant : 2 * c ≤ 2 ^ n :=
    calc 2 * c ≤ 2 * 2 ^ c := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
      _ = 2 ^ (c + 1) := pow_succ' 2 c ▸ rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
  have pos : 0 < 2 ^ (k * n) := by positivity
  calc c * 2 ^ (k * n) + c ≤ 2 * c * 2 ^ (k * n) := by nlinarith
    _ ≤ 2 ^ n * 2 ^ (k * n) := Nat.mul_le_mul_right _ constant
    _ = 2 ^ ((k + 1) * n) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ n ^ 2 := Nat.pow_le_pow_right two_pos (by rw [sq]; exact Nat.mul_le_mul_right n (by omega))

/-- Some language is outside `EXP`. -/
theorem exists_notMem_EXP : ∃ L, L ∉ EXP := by
  refine ⟨selfRejecting fun n => n * 2 ^ n ^ n + n, fun ⟨k, h⟩ => selfRejecting_notMem_DTIME (fun c N => ?_) h⟩
  refine ⟨N + c + k + 1, by omega, Nat.add_le_add (Nat.mul_le_mul (by omega) ?_) (by omega)⟩
  exact Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_right (by omega) (by omega))

/-! ## Nondeterministic time -/

/-- One machine checks the witnesses of a language in NP, under any large enough bound. -/
theorem exists_checker {L : Lang} (h : L ∈ NP) : ∃ (M : TuringMachine) (d : ℕ), ∀ x B, poly d x.length ≤ B →
    (x ∈ L ↔ ∃ w : List Bool, w.length ≤ B ∧ M.Outputs (encode (x, w)) [true] B) := by
  classical
  obtain ⟨q, b, hq, hb, short, spec⟩ := PIn.verifier (C := P) (mem_iff_pIn.1 h)
  obtain ⟨M, c, out⟩ := PTime.exists_machine (x := fun p : Σ _ : List Bool, List Bool => encode (p.1, p.2))
    (y := fun p => [decide (q p.1 p.2)])
    ((PTime.cons (PTime.decide (pIn_P.1 hq)) .nil).pull (fun p => p) (.of_word PTree.self))
  obtain ⟨d, hd⟩ := PBound.le_poly_length (x := fun x => x) (n := fun x => (4 * x.length + 4 * b x + 5) ^ c + b x)
    (PTime.pbound (by ptime))
  refine ⟨M, d, fun x B le => (spec x).trans (exists_congr fun w => ⟨fun hw => ?_, fun accepts => ?_⟩)⟩
  · have bound := (hd x).trans le
    have length := short x w hw
    have size : (encode (x, w)).length = (enc x).size + (enc w).size + 1 := Tree.length_word _
    have size₁ : (enc x).size ≤ _ := Tree.size_ofBits_le x
    have size₂ : (enc w).size ≤ _ := Tree.size_ofBits_le w
    refine ⟨by omega, ?_⟩
    simpa [hw] using (out ⟨x, w⟩).mono
      ((Nat.pow_le_pow_left (by dsimp only; omega) c).trans ((Nat.le_add_right ..).trans bound))
  · simpa using (out ⟨x, w⟩).unique accepts.2

/-- A language in NP is in `NTIME T` for every `T` above some power. -/
theorem exists_mem_NTIME {L : Lang} (h : L ∈ NP) : ∃ d, ∀ T : ℕ → ℕ, (∀ n, n ^ d ≤ T n) → L ∈ NTIME T :=
  let ⟨M, d, checks⟩ := exists_checker h
  ⟨d, fun T le => ⟨M, d + 1, fun x => checks x _ (by have := le x.length; rw [poly]; nlinarith)⟩⟩

/-- `NP` is nondeterministic polynomial time. -/
theorem mem_NP_iff_NTIME {L : Lang} : L ∈ NP ↔ ∃ k, L ∈ NTIME fun n => n ^ k := by
  refine ⟨fun h => (exists_mem_NTIME h).imp fun _ h => h _ fun _ => le_rfl, fun ⟨k, M, c, h⟩ => ?_⟩
  exact mem_iff_pIn.2 ((PIn.exists_length_le (C := P) (b := fun x => c * x.length ^ k + c)
    (q := fun x w => M.Outputs (encode (x, w)) [true] (c * x.length ^ k + c)) (by ptime)
    (M.pdec_outputs (by ptime) (.const _) (by ptime)).pIn).congr h)

/-- `NP` lies in both nondeterministic exponential classes. -/
theorem NP_subset_NE_inter_NEXP : NP ⊆ NE ∩ NEXP := fun _ h =>
  let ⟨d, mem⟩ := exists_mem_NTIME h
  ⟨⟨d, mem _ fun n => pow_mul' 2 d n ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self.le d⟩,
    d, mem _ fun _ => Nat.lt_two_pow_self.le⟩

/-- For each bound there are countably many languages. -/
theorem countable_NTIME (T : ℕ → ℕ) : (NTIME T).Countable :=
  (Set.countable_range fun p : TuringMachine × ℕ => {x : List Bool | ∃ w : List Bool,
    w.length ≤ p.2 * T x.length + p.2 ∧ p.1.Outputs (encode (x, w)) [true] (p.2 * T x.length + p.2)}).mono <| by
      rintro _ ⟨M, c, h⟩
      exact ⟨(M, c), Set.ext fun x => (h x).symm⟩

/-- `NE` and `NEXP` are countable. -/
theorem countable_NE_union_NEXP : (NE ∪ NEXP).Countable :=
  ((Set.countable_iUnion fun c : ℕ => countable_NTIME fun n => 2 ^ (c * n)).mono fun _ => Set.mem_iUnion.2).union
    ((Set.countable_iUnion fun c : ℕ => countable_NTIME fun n => 2 ^ n ^ c).mono fun _ => Set.mem_iUnion.2)

section
variable {α : Type} {e : α → Tree} {T : ℕ → ℕ} {L : Lang}

/-- If there is time to write down the bound, then membership in a language of `NTIME T` is a predicate in NP. -/
theorem pIn_NP_of_mem_NTIME (h : L ∈ NTIME T) {x : α → List Bool} (hx : PTime e x) (hT : PTime e fun a => T (x a).length) :
    PIn e (fun a => x a ∈ L) NP := by
  obtain ⟨M, c, spec⟩ := h
  have bound : PTime e fun a => c * T (x a).length + c := ((PTime.const c).mulNat hT).addNat (.const c)
  exact (PIn.exists_length_le (C := P) (q := fun a w => M.Outputs (encode (x a, w)) [true] (c * T (x a).length + c)) bound
    (M.pdec_outputs (hx.weaken.pair PTime.var).encode (.const _) bound.weaken).pIn).congr fun a => spec (x a)

/-- The pair of two strings is at most about four times as long as the two together. -/
theorem length_encode_pair_le (x w : List Bool) : (encode (x, w)).length ≤ 4 * x.length + 4 * w.length + 3 := by
  have : (enc x).size ≤ 4 * x.length + 1 := Tree.size_ofBits_le x
  have : (enc w).size ≤ 4 * w.length + 1 := Tree.size_ofBits_le w
  have : (encode (x, w)).length = (enc x).size + (enc w).size + 1 := Tree.length_word _
  omega

/-- Deterministic time is contained in nondeterministic time, up to the polynomial that it takes to find the input in the pair. -/
theorem DTIME_subset_NTIME : ∃ d, ∀ T T' : ℕ → ℕ, (∀ n, T n ≤ T' n) → (∀ n, n ^ d ≤ T' n) → DTIME T ⊆ NTIME T' := by
  classical
  have first : PTime (fun p : List Bool × List Bool => enc (encode p)) fun p => p.1 :=
    (PTime.self.fst).pull (fun p => p) (.of_word PTree.self)
  obtain ⟨M, d, run⟩ := first.exists_machine
  obtain ⟨k, hk⟩ : ∃ k, ∀ n, (4 * n + 3 + 2) ^ d ≤ n ^ k + k := PolyBd.le_canon (by poly_bd)
  refine ⟨k, fun T T' le large L ⟨N, c, decides⟩ => ?_⟩
  obtain ⟨C, comp⟩ := exists_comp (M := M) (N := N)
  have out (x w : List Bool) := comp (run (x, w)) (decides x)
  refine ⟨C, c + 2 * k + 2, fun x => ⟨fun mem => ⟨[], Nat.zero_le _, ?_⟩, fun ⟨w, _, accepted⟩ => ?_⟩⟩
  · have time := Nat.pow_le_pow_left (show (encode (x, ([] : List Bool))).length + 2 ≤ 4 * x.length + 3 + 2 by
      have := length_encode_pair_le x []; simp only [List.length_nil] at this; omega) d
    have := hk x.length
    have := large x.length
    have := Nat.mul_le_mul_left c (le x.length)
    have out := out x []
    rw [decide_eq_true mem] at out
    exact out.mono (by nlinarith [Nat.zero_le (k * T' x.length)])
  · simpa using (out x w).unique accepted

/-- `E` is contained in `NE`. -/
theorem E_subset_NE : E ⊆ NE := fun _ ⟨c, h⟩ =>
  let ⟨d, sub⟩ := DTIME_subset_NTIME
  ⟨c + d, sub _ _ (fun n => Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right n (c.le_add_right d)))
    (fun n => (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d).trans (by
      rw [← pow_mul']; exact Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right n (d.le_add_left c)))) h⟩

/-- A language of `NE` is in NP when its inputs are padded to exponential length. -/
theorem pIn_NP_of_mem_NE (h : L ∈ NE) : PIn (paddedBy fun x : List Bool => 2 ^ x.length) (· ∈ L) NP :=
  let ⟨c, h⟩ := h
  pIn_NP_of_mem_NTIME h .paddedBy_self
    (((PTime.paddedBy_bound fun x : List Bool => 2 ^ x.length).powConst c).congr fun x => pow_mul' 2 c x.length)

/-- A language of `NEXP` is in NP when its inputs are padded to length `2 ^ n ^ c`. -/
theorem pIn_NP_of_mem_NEXP (h : L ∈ NEXP) : ∃ c, PIn (paddedBy fun x : List Bool => 2 ^ x.length ^ c) (· ∈ L) NP :=
  h.imp fun c h => pIn_NP_of_mem_NTIME h .paddedBy_self (.paddedBy_bound fun x : List Bool => 2 ^ x.length ^ c)

end

/-- A bound can act as advice, even if it is linear in size: any set of lengths
can be read off it. -/
theorem ofLengths_mem_NTIME (S : Set ℕ) : ∃ T : ℕ → ℕ, (∀ n, n ≤ T n ∧ T n ≤ 4 * n + 4) ∧ ofLengths S ∈ NTIME T := by
  classical
  have accepts (l : List Bool) : l.foldl (fun _ _ => true) true = true := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine ⟨fun n => if n ∈ S then 4 * n + 4 else n, fun n => by dsimp only; split <;> omega,
    automaton fun _ _ => true, 1, fun x => ?_⟩
  have size (w : List Bool) : (encode (x, w)).length = (enc x).size + (enc w).size + 1 := Tree.length_word _
  have upper : (enc x).size ≤ _ := Tree.size_ofBits_le x
  have lower := length_lt_size_enc x
  by_cases mem : x.length ∈ S
  · refine iff_of_true mem ⟨[], Nat.zero_le _, automaton_outputs.2 ⟨?_, congrArg (fun b => [b]) (accepts _).symm⟩⟩
    have : (enc ([] : List Bool)).size = 1 := rfl
    simp only [size, ite_eq_left mem]
    omega
  · refine iff_of_false mem fun ⟨w, _, out⟩ => ?_
    have := (automaton_outputs.1 out).1
    simp only [size, ite_eq_right mem] at this
    omega

/-- `NTIME` is meant for time-constructible bounds. For some bound of linear size it holds an undecidable language, and
it is not monotone in the bound. -/
theorem NTIME_needs_constructible : ∃ T : ℕ → ℕ, (∀ n, n ≤ T n ∧ T n ≤ 4 * n + 4) ∧
    ¬NTIME T ⊆ recursive ∧ ¬NTIME T ⊆ NTIME fun n => 4 * n + 4 :=
  let ⟨S, out⟩ := exists_ofLengths_notMem (countable_recursive.union (countable_NTIME fun n => 4 * n + 4))
  let ⟨T, bounds, mem⟩ := ofLengths_mem_NTIME S
  ⟨T, bounds, fun h => out (.inl (h mem)), fun h => out (.inr (h mem))⟩

end Complexity.Sanity.ClassesTime
