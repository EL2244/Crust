import EKEM.Machine.Samples
import EKEM.Machine.Probability

/-! # From a subroutine to a program -/

noncomputable section
namespace EKEM
open Complexity Shared.Quantum Machine

variable {Line Array Qubit : Type}

def Machine.withTarget (target : Option Line) : Step Array Qubit → Instr Empty Line Array Qubit
  | .not c => .not c
  | .cnot a c => .cnot a c
  | .toffoli a b c => .toffoli a b c
  | .input r c => .input r c
  | .load a r c => .load a r c
  | .store a r c => .store a r c
  | .jump c _ => .jump c target
  | .coin c => .coin c
  | .gate g => .gate g
  | .measure q c => .measure q c
  | .hash x y => .hash x y
  | .superposedHash a b w => .superposedHash a b w
  | .ask k x y => .ask k x y

theorem Machine.operation_withTarget (target : Option Line) (o : Step Array Qubit) :
    (withTarget target o).operation = o.operation := by cases o <;> rfl

namespace Machine.Chart
variable [Fintype Qubit] [DecidableEq Qubit] (C : Chart Array Qubit Unit) (output : Array)

/-- A chart with one exit is a program. -/
abbrev program : Program Empty where
  Line := C.Line
  Array := Array
  Qubit := Qubit
  instr l := withTarget (C.next l true).getLeft? (C.step l)
  start := C.start.getLeft?
  next l := (C.next l false).getLeft?
  output := output

theorem after_program (l : C.Line) (M : Memory Array) :
    (C.program output).after l M = (C.next l ((C.step l).jumps M)).getLeft? := by
  rw [Program.after_eq]
  dsimp only
  cases C.step l with
  | jump c _ => simp only [withTarget, Instr.jumps]; cases M c <;> rfl
  | _ => rfl

/-- What is true of the program from each line on. -/
def truth (H : Hash) (input : ℕ → Bool) (E : (ℕ → Bool) → Prop) (l : C.Line ⊕ Unit) : Claim Array Qubit where
  halts M t := (C.program output).HaltsWithin solverSteps input l.getLeft? M t
  mono h := h.mono
  yields M ψ r := ∃ t, ∀ u ≥ t, (C.program output).probFrom H (fun kind => kind.elim) input E u l.getLeft? M () ψ = r

theorem follows_truth (H input E) (l : C.Line) :
    Follows (C.step l) H input (C.truth output H input E (.inl l)) fun b => C.truth output H input E (C.next l b) := by
  have same (target : Option C.Line) (o : Step Array Qubit) (y M b ψ) :
      (withTarget target o).effect input y M = o.effect input y M ∧
      (withTarget target o).outcome H M b = o.outcome H M b ∧ (withTarget target o).act H b ψ = o.act H b ψ ∧
      (withTarget target o).weight = o.weight := by cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have effect (target o y M) := (same target o y M true 0).1
  refine ⟨fun M t h => ?_, fun M ψ r h => ?_⟩
  · rw [price, ← operation_withTarget (C.next l true).getLeft?]
    exact Program.HaltsWithin.step (A := C.program output) fun y =>
      by rw [after_program]; dsimp only; rw [effect]; exact h y
  · choose t h using h
    refine ⟨t true + t false + 1, fun u le => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    refine (Program.probFrom_succ _
      (by generalize (C.program output).instr l = o; cases o <;> first | exact id | contradiction)).trans ?_
    rw [← h true u (by omega), ← h false u (by omega), after_program]
    simp only [Fintype.sum_bool, effect, fun target o b => (same target o (padded []) M b ψ).2.1,
      fun target o b => (same target o (padded []) M b ψ).2.2.1, fun target o =>
        (same target o (padded []) M true ψ).2.2.2]

end Machine.Chart

/-- The program `A` takes `t` steps, and the first `b` bits of its result have the law `f H input`. -/
structure Program.Produces (A : Program Empty) (c : Computer) {b : ℕ} (f : Hash → (ℕ → Bool) → Law (Fin b → Bool))
    (t : ℕ) : Prop where
  runs : c.Runs A
  fits : A.QueriesFit (2 * maxQuery)
  costs : A.CostsAtMost solverSteps t
  prob : ∀ H input (S : Set (List Bool)), (∀ x ∈ S, x.length ≤ b) →
    A.prob H input S = (f H (padded input)).pr fun y => ∃ x ∈ S, x <+: .ofFn y

theorem Samples.program_of_table {c : Computer} {b t : ℕ} {f : Hash × (ℕ → Bool) → Law (Fin b → Bool)}
    (h : Samples c Prod.fst (fun (_ : Unit) => Prod.snd) (fun _ => ()) f t) :
    ∃ A : Program Empty, A.Produces c (fun H input => f (H, input)) (t + 6 * (b + 1)) := by
  classical
  obtain ⟨Own, Mine, _, result, size, time, cost, classical, chart⟩ := h
  let L : Layout Unit Unit Own Mine (Own ⊕ Option ℕ) Mine := ⟨Empty.elim, fun _ => none, .inl, .refl _, nofun, nofun⟩
  obtain ⟨act, block, run⟩ := Computes.block (Qubit := Mine) (hash := Prod.fst) (table := fun k : Empty => k.elim)
    (u := fun p : Hash × (Fin b → Bool) => p.2) (.stored le_rfl) (Array := Own ⊕ Option ℕ) (.trans .some .inr)
    (fun j => (.inl (result j).1, (result j).2)) (fun j => (.inr none, j.1.val)) Empty.elim
    (by rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ eq; cases Fin.ext (a := i) (b := j) (congrArg Prod.snd eq); rfl) (by simp [cells])
      (by simp [cells]) nofun
  replace block := block.mono (t := 3 * (b + 1)) (by simp; omega) le_rfl
  obtain ⟨C, hsize, fits, spec⟩ := (chart _ _ L).seq (fun _ => none) block.chart
  replace spec (H input E) := spec H input _ (C.follows_truth (.inr none) H input E)
  refine ⟨C.program (.inr none), classical, fun l s a b => ?_, ⟨time + 3 * (b + 1), ?_, fun input => ?_⟩,
    fun H input S short => ?_⟩
  · exact operation_withTarget .. ▸ fits l s a b
  · simp only [price] at hsize
    simp only [operation_withTarget]
    exact (Nat.add_le_add_right hsize _).trans (by omega)
  · obtain ⟨V₁, first, second⟩ := spec default input default
    exact first.1 _ _ (fun _ _ => rfl) fun M _ => second.1 M 0 fun _ _ => .halt
  · obtain ⟨V₁, main, copy⟩ := spec H (padded input) fun result => ∃ x ∈ S, first x.length result = x
    obtain ⟨t, eq⟩ := main.2 (H, padded input) (fun _ => false) rfl (fun _ _ => rfl) ⟨nofun, fun _ => rfl⟩ ∅
      (fun y => if ∃ x ∈ S, x <+: .ofFn y then 1 else 0) (fun _ => id)
        (fun y M _ kept ψ _ => copy.2 _ _ _ ⟨0, fun u _ => by
        have out : List.ofFn y = first b fun i => act H (padded input) M (.inr none, i) := by
          rw [first_eq_ofFn]
          exact congrArg _ (funext fun i => ((run (H, y) _ M kept nofun ⟨i, ()⟩).trans (toBool_bit () _)).symm)
        refine (Program.probFrom_none _).trans ?_
        rw [ite_mul, one_mul, zero_mul]
        refine if_congr (exists_congr fun x => and_congr_right fun hx => ?_) rfl rfl
        rw [List.prefix_iff_eq_take, out, take_first, min_eq_left (short x hx), eq_comm]⟩)
      zeros fun z q _ one => (ket_apply _ z).trans (ite_eq_right fun eq => by simp [eq] at one)
    refine (Program.probIn_eq _ eq).trans ?_
    rw [zeros, normSq_ket, mul_one, Law.pr]

/-- A subroutine whose argument is the first `a` bits of the input gives a program. -/
theorem Samples.program {c : Computer} {a b t : ℕ} {f : Hash × (Fin a → Bool) → Law (Fin b → Bool)}
    (h : Samples c Prod.fst (fun k : Empty => k.elim) Prod.snd f t) (ha : a ≤ 2 ^ 64) :
    ∃ A : Program Empty, A.Produces c (fun H input => f (H, fun i => input i)) (t + 2 ^ 8 * (a + b + 1)) := by
  let Γ : Access (Hash × (ℕ → Bool)) := ⟨.classical, Prod.fst, Set.range fun (_ : Unit) => Prod.snd⟩
  have entry (v : Fin 64 → Bool) : Computes Γ (wires fun _ => ()) (fun p => p.2 (number (.ofFn v))) (0 + (64 + 1)) :=
    .bind (.const v) (.entry (T := Prod.snd) (q := fun _ => v) rfl (by omega) ⟨(), rfl⟩ Set.subset_union_right)
  have read : Computes Γ (wires fun _ => ()) (fun p (i : Fin a) => p.2 i) (a * 65) := .vector fun i =>
    (entry fun j => i.val.testBit j).congr fun p => by
      rw [← first_eq_ofFn (s := i.val.testBit), ← binary, number_binary (i.2.trans_le ha)]
  obtain ⟨A, runs, fits, ⟨time, le, halts⟩, prob⟩ := ((of_computes (c := c) read).bind
    (h.call (fun p : (Hash × (ℕ → Bool)) × (Fin a → Bool) => (p.1.1, p.2)) Sum.inr Empty.elim (fun _ _ => rfl)
      fun _ k => k.elim)).program_of_table
  exact ⟨A, runs, fits, ⟨time, le.trans (by simp; omega), halts⟩, prob⟩

/-- A deterministic computation with the hash function gives a classical program. -/
theorem Computes.program {a b t : ℕ} {v : Hash × (Fin a → Bool) → Fin b → Bool}
    (h : Computes ⟨.classical, Prod.fst, Set.range fun k : Empty => k.elim⟩ (wires Prod.snd) v t) (ha : a ≤ 2 ^ 64) :
    ∃ A : Program Empty, A.IsClassical ∧ A.CostsAtMost solverSteps (2 * t + 2 ^ 9 * (a + b + 1)) ∧
      ∀ H input x, x <+: .ofFn (v (H, fun i => padded input i)) → A.prob H input {x} = 1 := by
  obtain ⟨A, runs, -, ⟨time, le, halts⟩, prob⟩ := (Samples.of_computes (c := .classical) h).program ha
  refine ⟨A, runs rfl, ⟨time, le.trans (by simp; omega), halts⟩, fun H input x hx => ?_⟩
  rw [prob H input {x} fun _ eq => eq ▸ hx.length_le.trans_eq List.length_ofFn]
  exact ite_eq_left ⟨x, rfl, hx⟩

end EKEM
