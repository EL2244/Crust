import RigidMatrices.Decomposition.Rigidity
import Shared.Complexity.Circuit.CookLevin
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Machines.PSPACE
import Shared.Complexity.Machines.Universal
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# The definitions mean what they should

Nothing here is used in the proofs. `Rigid` agrees with the usual rigidity function and with the picture of a sparse
matrix plus thin factors, and the identity has rigidity `n - r` at rank `r`. The oracle may be taken to be SAT, and an
algorithm cannot output an arbitrary family. Every circuit computes exactly one matrix, and its depth is the length of
its longest path. Circuits in the form of the fast Fourier transform have their usual size and depth. Every matrix has
a linear circuit of logarithmic depth, so the lower bound is about circuits that exist.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {F : Type} [Field F] {n : ℕ}

/-! ## Rigidity -/

/-- There is a least number `R` of changes that bring the rank down to `r`, and `Rigid M r t` says that `R > t`. -/
theorem rigid_iff_lt_rigidity (M : Square n F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ R : ℕ, IsLeast {c | ∃ L : Square n F, L.rank ≤ r ∧ changes M L = c} R ∧ ∀ t : ℝ, Rigid M r t ↔ t < R := by
  classical
  have some : ∃ c, ∃ L : Square n F, L.rank ≤ r ∧ changes M L = c := ⟨_, 0, by simpa, rfl⟩
  obtain ⟨L, rank, least⟩ := Nat.find_spec some
  refine ⟨Nat.find some, ⟨Nat.find_spec some, fun _ => Nat.find_min' some⟩, fun t => ⟨?_, ?_⟩⟩
  · exact fun rigid => least ▸ rigid L rank
  · exact fun lt L' rank' => lt.trans_le (by exact_mod_cast Nat.find_min' some ⟨L', rank', rfl⟩)

/-- A matrix is not rigid exactly if it is a sparse matrix plus a product of two thin ones. -/
theorem not_rigid_iff (M : Square n F) (r t : ℕ) :
    ¬Rigid M r t ↔ ∃ (S : Square n F) (A : Matrix (Fin n) (Fin r) F) (B : Matrix (Fin r) (Fin n) F),
      changes S 0 ≤ t ∧ M = S + A * B := by
  have translate (S L : Square n F) : changes (S + L) L = changes S 0 := by
    simp [changes, hammingDist_eq_hammingNorm, vec_add]
  simp only [Rigid, not_forall, not_lt, Nat.cast_le, rank_le_iff_exists_mul]
  constructor
  · rintro ⟨_, ⟨A, B, rfl⟩, few⟩
    exact ⟨M - A * B, A, B, by rwa [← translate _ (A * B), sub_add_cancel], (sub_add_cancel ..).symm⟩
  · rintro ⟨S, A, B, few, rfl⟩
    exact ⟨_, ⟨A, B, rfl⟩, by rwa [translate]⟩

/-- The identity has full rank, but `n - r` changes bring it down to `r`. -/
theorem identity_not_rigid {r : ℕ} (le : r ≤ n) : ¬Rigid (1 : Square n F) r (n - r) := fun rigid => by
  classical
  let L : Square n F := diagonal fun u => if u.val < r then 1 else 0
  have rank : L.rank = r := by
    rw [rank_diagonal, Fintype.card_subtype]
    simp [Fin.card_filter_val_lt, le]
  have rows : #{u : Fin n | ¬u.val < r} = n - r := by
    rw [filter_not, card_univ_sdiff]
    simp [Fin.card_filter_val_lt, le]
  have few : changes 1 L ≤ n - r := by
    rw [changes_eq_sum, ← rows, card_filter]
    refine sum_le_sum fun u _ => ?_
    split_ifs with h
    · simp [L, Matrix.one_apply, diagonal_apply, h]
    · exact card_le_one.2 fun v hv w hw => by
        simp only [L, mem_filter, Matrix.one_apply, diagonal_apply] at hv hw
        grind
  exact (rigid L (by rw [rank])).not_ge (by exact_mod_cast few)

/-- Each change lowers the rank by at most one, so fewer than `n - r` changes leave the identity with rank above `r`. -/
theorem identity_rigid {r t : ℝ} (few : r + t < n) : Rigid (1 : Square n F) r t := fun L rank => by
  classical
  let touched : Finset (Fin n) := {u | ∃ v, (1 : Square n F) u v ≠ L u v}
  have low : (1 - L).rank ≤ #touched := rank_le_card_of_row_eq_zero _ fun u hu => by
    ext v
    simpa [touched, sub_eq_zero] using not_exists.1 (fun h => hu (mem_filter.2 ⟨mem_univ _, h⟩)) v
  have counted : #touched ≤ changes 1 L := by
    rw [changes_eq_sum, card_filter]
    refine sum_le_sum fun u _ => ?_
    split_ifs with h
    · exact card_pos.2 (h.imp fun v ne => mem_filter.2 ⟨mem_univ _, ne⟩)
    · exact Nat.zero_le _
  have full := rank_add_le (1 - L) L
  rw [sub_add_cancel, rank_one, Fintype.card_fin] at full
  have : (n : ℝ) ≤ changes 1 L + L.rank := by exact_mod_cast full.trans (by omega)
  linarith

/-! ## Algorithms -/

section
open Classical Complexity

variable [Fintype F] [Coded F] {M : ∀ n, Square n F}

omit [Field F] in
/-- For both theorems, an oracle for satisfiability is enough. -/
theorem PolyTimeWithNP.with_sat {A : ℕ → Σ n, Square n F} (h : PolyTimeWithNP A) :
    PolyTimeWith (fun Φ => decide (Φ ∈ SAT)) A := by
  obtain ⟨O, inNP, algorithm⟩ := h
  obtain ⟨reduce, fast, same⟩ := hardFor_NP_SAT O inNP
  have : Nonempty (Σ n, Square n F) := ⟨A 0⟩
  have entries : Recognized (enc : Unit → Tree) fun _ => F := .of_listed (by ptime)
  exact OTime.polyTimeWith <| algorithm.oTime.trans <|
    (OTime.ask (fast.ptime.pull (fun x : Σ _ : ℕ, _ => x.2) PTime.var)).congr fun x => decide_eq_decide.2 (same x.2)

variable (F) in
/-- The identity matrices are constructible. -/
theorem identity_constructible : ConstructibleWithNP fun n => (1 : Square n F) := by
  have fast : PTime enc fun n : ℕ => (⟨n, .of fun u v => if u.val = v.val then 1 else 0⟩ : Σ n, Square n F) := by ptime
  have : Nonempty (Σ n, Square n F) := ⟨⟨0, 1⟩⟩
  have entries : Recognized (enc : Unit → Tree) fun _ => F := .of_listed (by ptime)
  refine ⟨_, completeFor_NP_SAT.1, OTime.polyTimeWith (fast.oTime.congr fun n => ?_)⟩
  congr 1
  ext u v
  simp [Matrix.one_apply, Fin.val_inj]

/-- The orders at which a constructible family vanishes form a language in `P ^ NP`. -/
theorem ConstructibleWithNP.zeros_mem (h : ConstructibleWithNP M) : {x : List Bool | M x.length = 0} ∈ PWith NP := by
  obtain ⟨O, inNP, algorithm⟩ := h
  have matrix := algorithm.oTime.pull (e' := enc) (fun x : List Bool => x.length)
    (show PTime enc fun x : List Bool => x.length by ptime)
  exact ⟨O, inNP, OTime.polyTimeWith <| (matrix.apply (fun _ A => decide (∀ u v, A.2 u v = 0)) (by ptime)).congr
    fun _ => decide_eq_decide.2 Matrix.ext_iff.symm⟩

variable (F) in
/-- The model does not allow arbitrary advice: by diagonalization, some family is not constructible. -/
theorem exists_not_constructible : ∃ M : ∀ n, Square n F, ¬ConstructibleWithNP M := by
  obtain ⟨number, injective⟩ := Countable.exists_injective_nat (List Bool)
  let Accepts (d : List Bool) := ∃ t, (TuringMachine.ofString d).Outputs (.replicate (number d + 1) true) [true] t
  refine ⟨fun n => if ∃ d, number d + 1 = n ∧ Accepts d then 1 else 0, fun h => ?_⟩
  obtain ⟨_, machine, _, decides⟩ := PWith_subset_PSPACE NP_subset_PSPACE h.zeros_mem
  obtain ⟨d, rfl⟩ : ∃ d, TuringMachine.ofString d = machine := machine.exists_description.elim fun _ h => ⟨_, h []⟩
  obtain ⟨t, outputs⟩ := (decides (.replicate (number d + 1) true)).1
  have one_ne {k} (pos : 0 < k) : (1 : Square k F) ≠ 0 := have := NeZero.of_pos pos; one_ne_zero
  by_cases accepts : Accepts d <;> simp [injective.eq_iff, accepts] at outputs
  · exact accepts.elim fun _ yes => absurd (yes.unique outputs) (by simp [one_ne])
  · exact accepts ⟨t, outputs⟩

end

/-! ## Circuits -/

namespace LinearCircuit

variable (C : LinearCircuit F n)

/-- The values of the gates are determined by the inputs. -/
theorem values_unique {x : Fin n → F} {y y' : Fin C.gates → F}
    (h : ∀ g, y g = ∑ j, C.coefficient g j * Sum.elim x y (C.source g j))
    (h' : ∀ g, y' g = ∑ j, C.coefficient g j * Sum.elim x y' (C.source g j)) : y = y' := by
  funext g
  induction g using WellFoundedLT.induction with | _ g ih
  rw [h, h']
  refine sum_congr rfl fun j _ => ?_
  cases e : C.source g j with
  | inl i => rfl
  | inr g' => exact congrArg _ (ih g' (C.acyclic g j g' e))

/-- The linear form that a gate computes. -/
def form (g : Fin C.gates) : Fin n → F :=
  ∑ j, C.coefficient g j • match _e : C.source g j with
    | .inl i => Pi.single i 1
    | .inr g' => form g'
termination_by g
decreasing_by exact C.acyclic g j g' _e

/-- Every circuit computes exactly one matrix. -/
theorem existsUnique_computes : ∃! M, C.Computes M := by
  let row (v : Fin n ⊕ Fin C.gates) : Fin n → F := Sum.elim (Pi.single · 1) C.form v
  have value (x : Fin n → F) (v) : Sum.elim x (fun g => C.form g ⬝ᵥ x) v = row v ⬝ᵥ x := by cases v <;> simp [row]
  have gate (g) : C.form g = ∑ j, C.coefficient g j • row (C.source g j) := by
    rw [form]
    refine sum_congr rfl fun j _ => congrArg _ ?_
    split <;> simp_all [row]
  have computes : C.Computes (.of fun u => row (C.output u)) := fun x =>
    ⟨fun g => C.form g ⬝ᵥ x, fun g => by simp only [value]; rw [gate, sum_dotProduct]; simp,
      funext fun u => value x _⟩
  refine ⟨_, computes, fun M other => ext_iff_mulVec.2 fun x => ?_⟩
  obtain ⟨y, gates, outputs⟩ := other x
  obtain ⟨y', gates', outputs'⟩ := computes x
  rw [← outputs, ← outputs', C.values_unique gates gates']

/-- A path with `k` wires ends at the node `v`. -/
inductive Path : ℕ → Fin n ⊕ Fin C.gates → Prop
  | start (v) : Path 0 v
  | wire {k} (g j) : Path k (C.source g j) → Path (k + 1) (.inr g)

omit [Field F] in
/-- The depth is at most `d` exactly if no path has more than `d` wires. -/
theorem depthAtMost_iff (d : ℝ) : C.DepthAtMost d ↔ ∀ k v, C.Path k v → k ≤ d := by
  classical
  constructor
  · rintro ⟨level, rises, shallow⟩ k v path
    have : k ≤ level v := by
      induction path with
      | start => exact Nat.zero_le _
      | wire g j _ ih => exact ih.trans_lt (rises g j)
    exact le_trans (by exact_mod_cast this) (shallow v)
  · intro short
    have bound {k v} (path : C.Path k v) : k ≤ ⌊d⌋₊ := Nat.le_floor (short k v path)
    have longest (v) : C.Path (Nat.findGreatest (C.Path · v) ⌊d⌋₊) v :=
      Nat.findGreatest_spec (P := (C.Path · v)) (Nat.zero_le _) (.start v)
    exact ⟨fun v => Nat.findGreatest (C.Path · v) ⌊d⌋₊,
      fun g j => Nat.le_findGreatest (bound (.wire g j (longest _))) (.wire g j (longest _)),
      fun v => short _ v (longest v)⟩

/-- A further layer of `n` gates, the new outputs. The gate `u` reads the old outputs `column u 0` and `column u 1`. -/
abbrev layer (column : Fin n → Fin 2 → Fin n) (a : Fin n → Fin 2 → F) : LinearCircuit F n where
  gates := C.gates + n
  source g j := (Fin.append C.source (fun u j => C.output (column u j)) g j).map id (Fin.castAdd n)
  coefficient := Fin.append C.coefficient a
  output u := .inr (.natAdd _ u)
  acyclic g j g' h := by
    obtain ⟨g'', source, rfl⟩ : ∃ g'', Fin.append C.source (fun u j => C.output (column u j)) g j = .inr g'' ∧
        g''.castAdd n = g' := by
      revert h
      cases Fin.append C.source (fun u j => C.output (column u j)) g j <;> simp
    induction g using Fin.addCases with
    | left g => exact C.acyclic g j g'' (by simpa using source)
    | right u => exact Nat.lt_add_right _ g''.is_lt

/-- Multiplying by a matrix with at most two nonzero entries in each row costs one more layer. -/
theorem exists_mul {M L : Square n F} {d : ℕ} (computes : C.Computes M) (depth : C.DepthAtMost d)
    (sparse : ∀ u, ∃ v w, Function.support (L u) ⊆ {v, w}) :
    ∃ C' : LinearCircuit F n, C'.Computes (L * M) ∧ C'.DepthAtMost (d + 1 : ℕ) ∧ C'.size = C.size + 2 * n := by
  classical
  choose v w support using sparse
  let a (u : Fin n) : Fin 2 → F := ![L u (v u), if w u = v u then 0 else L u (w u)]
  have row (u) (z : Fin n → F) : (L *ᵥ z) u = a u 0 * z (v u) + a u 1 * z (w u) := by
    have zero (x) (out : x ∉ ({v u, w u} : Finset _)) : L u x = 0 :=
      Function.notMem_support.1 fun h => out (by simpa using support u h)
    rw [show (L *ᵥ z) u = ∑ x, L u x * z x from rfl,
      ← sum_subset (subset_univ {v u, w u}) fun x _ out => by rw [zero x out, zero_mul]]
    by_cases same : w u = v u
    · simp [a, same]
    · simp [a, same, sum_pair (Ne.symm same)]
  refine ⟨C.layer (fun u => ![v u, w u]) a, fun x => ?_, ?_, by simp [size, mul_add]⟩
  · obtain ⟨y, gates, outputs⟩ := computes x
    have old (z) (s) : Sum.elim x (Fin.append y z) (Sum.map id (Fin.castAdd n) s) = Sum.elim x y s := by
      cases s <;> simp
    refine ⟨Fin.append y (L *ᵥ (M *ᵥ x)), fun g => ?_, funext fun u => by simp⟩
    induction g using Fin.addCases with
    | left g => simpa [old] using gates g
    | right u => simp [old, row, ← outputs]
  · obtain ⟨level, rises, shallow⟩ := depth
    have below (s) : level s ≤ d := by exact_mod_cast shallow s
    let level' : Fin n ⊕ Fin (C.gates + n) → ℕ := Sum.elim (level ∘ .inl) (Fin.append (level ∘ .inr) fun _ => d + 1)
    have old (s) : level' (Sum.map id (Fin.castAdd n) s) = level s := by cases s <;> simp [level']
    refine ⟨level', fun g j => ?_, fun s => Nat.cast_le.2 ?_⟩
    · induction g using Fin.addCases with
      | left g => simpa [old, level'] using rises g j
      | right u => simpa [old, level', Nat.lt_succ_iff] using below _
    · rcases s with i | g
      · exact (below _).trans d.le_succ
      · induction g using Fin.addCases with
        | left g => simpa [level'] using (below _).trans d.le_succ
        | right u => simp [level']

end LinearCircuit

/-- Gates can be shared. A product of `d` matrices with at most two nonzero entries in each row, the form of the fast
Fourier transform, has a circuit of depth `d` and size `2 n d`. -/
theorem exists_circuit_prod (factors : List (Square n F))
    (sparse : ∀ L ∈ factors, ∀ u, ∃ v w, Function.support (L u) ⊆ {v, w}) :
    ∃ C : LinearCircuit F n, C.Computes factors.prod ∧ C.DepthAtMost factors.length ∧
      C.size = 2 * n * factors.length := by
  induction factors with
  | nil =>
    exact ⟨⟨0, Fin.elim0, (·.elim0), Fin.elim0, .inl⟩, fun x => ⟨Fin.elim0, (·.elim0), by simp⟩,
      ⟨0, (·.elim0), by simp⟩, rfl⟩
  | cons L factors ih =>
    obtain ⟨C, computes, depth, size⟩ := ih fun L h => sparse L (List.mem_cons_of_mem _ h)
    obtain ⟨C', computes', depth', size'⟩ := C.exists_mul computes depth (sparse L List.mem_cons_self)
    exact ⟨C', computes', depth', by rw [size', size, List.length_cons, mul_add_one]⟩

namespace RowTrees

variable (M : Square n F) {d : ℕ}

/-- The gate `(t, u, i)` is on the level `t + 1`, in the tree for the row `u`. The gates are numbered level by level. -/
def number : Fin (d + 1) × Fin n × Fin n ≃ Fin ((d + 1) * (n * n)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The coefficient and the source of a wire. A leaf multiplies an input by an entry, and the other gates add. -/
def wire (g : Fin (d + 1) × Fin n × Fin n) (j : Fin 2) : F × (Fin n ⊕ Fin ((d + 1) * (n * n))) :=
  g.1.cases (if j = 0 then M g.2.1 g.2.2 else 0, .inl g.2.2) fun t =>
    if h : 2 * g.2.2.val + j < n then (1, .inr (number (t.castSucc, g.2.1, ⟨_, h⟩))) else (0, .inl g.2.2)

theorem level_of_wire {g g' : Fin (d + 1) × Fin n × Fin n} {j} (h : (wire M g j).2 = .inr (number g')) :
    g'.1.val + 1 = g.1 := by
  obtain ⟨t, u, i⟩ := g
  cases t using Fin.cases <;> simp only [wire, Fin.cases_zero, Fin.cases_succ] at h
  · cases h
  · split_ifs at h
    cases number.injective (Sum.inr.inj h)
    rfl

/-- The circuit with a binary tree of depth `d` for each row. -/
abbrev circuit (d : ℕ) : LinearCircuit F n where
  gates := (d + 1) * (n * n)
  source g j := (wire M (number.symm g) j).2
  coefficient g j := (wire M (number.symm g) j).1
  output u := .inr (number (.last d, u, ⟨0, u.pos⟩))
  acyclic g j g' h := by
    obtain ⟨g, rfl⟩ := number.surjective g
    obtain ⟨g', rfl⟩ := number.surjective g'
    rw [number.symm_apply_apply] at h
    show finProdFinEquiv g'.2 + n * n * g'.1 < finProdFinEquiv g.2 + n * n * g.1
    rw [← level_of_wire M h, Nat.mul_succ]
    omega

theorem depthAtMost : (circuit M d).DepthAtMost (d + 1) := by
  refine ⟨Sum.elim 0 fun g => (number.symm g).1 + 1, fun g j => ?_, ?_⟩
  · dsimp only
    cases h : (wire M (number.symm g) j).2 with
    | inl i => simp
    | inr g' => exact Nat.lt_succ_of_le (level_of_wire M (g' := number.symm g') (by simpa using h)).le
  · rintro (i | g)
    · exact Nat.cast_zero.trans_le (by positivity)
    · exact_mod_cast (number.symm g).1.2

theorem computes (le : n ≤ 2 ^ d) : (circuit M d).Computes M := fun x => by
  -- The gate `(t, u, i)` adds up the terms `v` of the row `u` with `v / 2 ^ t = i`.
  let value (t : ℕ) (u : Fin n) (i : ℕ) := ∑ v : Fin n, if v / 2 ^ t = i then M u v * x v else 0
  have halves t u i : value (t + 1) u i = ∑ j : Fin 2, value t u (2 * i + j) := by
    simp only [value, Fin.sum_univ_two, ← sum_add_distrib, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact sum_congr rfl fun v _ => by split_ifs <;> first | omega | simp
  refine ⟨fun g => value (number.symm g).1 (number.symm g).2.1 (number.symm g).2.2, fun g => ?_, funext fun u => ?_⟩
  · dsimp only
    obtain ⟨t, u, i⟩ := number.symm g
    cases t using Fin.cases with
    | zero => simp [wire, value, Fin.val_inj]
    | succ t =>
      refine (halves t u i).trans (sum_congr rfl fun j _ => ?_)
      simp only [wire, Fin.cases_succ]
      split_ifs with inside
      · simp
      · rw [zero_mul]
        exact sum_eq_zero fun v _ => ite_eq_right (by have := Nat.div_le_self v (2 ^ t.val); omega)
  · simp [value, mulVec, dotProduct, fun v : Fin n => Nat.div_eq_of_lt (v.2.trans_le le)]

end RowTrees

/-- Every matrix of order at most `2 ^ d` has a linear circuit of depth `d + 1`. -/
theorem exists_circuit (M : Square n F) {d : ℕ} (le : n ≤ 2 ^ d) :
    ∃ C : LinearCircuit F n, C.Computes M ∧ C.DepthAtMost (d + 1) :=
  ⟨RowTrees.circuit M d, RowTrees.computes M le, RowTrees.depthAtMost M⟩

/-- The lower bound does not hold for all matrices: the identity needs no gates. -/
theorem identity_needs_no_gates : ¬LogDepthNeedsSize (fun n => (1 : Square n F)) fun _ => 1 := fun needs => by
  obtain ⟨δ, pos, large⟩ := needs 0
  obtain ⟨n, bound⟩ := large.exists
  have := bound ⟨0, Fin.elim0, (·.elim0), Fin.elim0, .inl⟩ (fun x => ⟨Fin.elim0, (·.elim0), by simp⟩)
    ⟨0, (·.elim0), by simp⟩
  exact pos.not_ge (by simpa [LinearCircuit.size] using this)

end RigidMatrices
