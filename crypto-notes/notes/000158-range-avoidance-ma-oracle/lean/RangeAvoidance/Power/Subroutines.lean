import RangeAvoidance.Oracles.Verifiers
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Circuit.CookLevin

/-!
# One oracle as a subroutine for another (Lemma 6.4(c))

A function in `FP ^ prMA` has the same value with every consistent oracle, so it can itself be used as an oracle.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {Ω Q A X Y X' Y' : Type} [Coded Q] [Coded A] [Coded X] [Coded Y] [Coded X'] [Coded Y']

/-- One polynomial-time algorithm computes `g` with each of the oracles `O ω`. -/
def Simulates (O : Ω → Q → A) (g : X → Y) : Prop := OTime (fun p : X × Ω => enc p.1) (fun p => g p.1) fun p => O p.2

variable {O : Ω → Q → A} {g : X → Y} {f : X' → Y'}

theorem Simulates.call {α : Type} {e : α → Tree} {x : α → X} (h : Simulates O g) (hx : PTime e x) (ω : α → Ω) :
    OTime e (fun a => g (x a)) fun a => O (ω a) := OTime.pull h (fun a => (x a, ω a)) hx

/-- An algorithm can be run if its questions can be answered, and the answers are short. -/
theorem oTime_run {g : Ω → X → Y} {M : OracleAlgorithm X' X Y Y'} (hM : M.IsPolyTime)
    (hg : OTime (fun p : X × Ω => enc p.1) (fun p => g p.2 p.1) fun p => O p.2)
    (short : PSize (fun p : X' × Ω => enc p.1) fun p => M.answers (g p.2) p.1 (M.rounds p.1)) :
    OTime (fun p : X' × Ω => enc p.1) (fun p => M.run (g p.2) p.1) fun p => O p.2 := by
  have earlier (ω x) {i n : ℕ} (le : i ≤ n) : (M.answers (g ω) x i).Sublist (M.answers (g ω) x n) := by
    induction le with
    | refl => exact .refl _
    | step _ ih => exact ih.trans (List.sublist_append_left _ _)
  have query : PTime (ext (ext (fun p : X' × Ω => enc p.1) fun _ => ℕ) fun _ => List Y) fun p => M.query p.1.1.1 p.2 :=
    hM.query.ptime.pull (fun p : Σ _ : Σ _ : X' × Ω, ℕ, List Y => (p.1.1.1, p.2)) (PTree.self.fst.fst.node PTree.self.snd)
  have answers := OTime.recurrence_of_small (e := fun p : X' × Ω => enc p.1) (O := fun p => O p.2)
    (σ := fun p => M.answers (g p.2) p.1) (fun p _ l => l ++ [g p.2 (M.query p.1 l)]) (fun _ _ _ => rfl)
    (hM.rounds.ptime.pull Prod.fst .self) .nil
    ((hg.pull (fun p : Σ _ : Σ _ : X' × Ω, ℕ, List Y => (M.query p.1.1.1 p.2, p.1.1.2)) query).apply fun p y => p.2 ++ [y])
    short fun p _ le => size_enc_le_of_sublist (earlier p.2 p.1 le)
  exact answers.apply (fun p => M.output p.1) (hM.output.ptime.pull (fun p : Σ _ : X' × Ω, List Y => (p.1.1, p.2)) .self)

theorem Simulates.trans (hg : Simulates O g) (hf : PolyTimeWith g f) : Simulates O f := by
  obtain ⟨M, hM, rfl, c, short⟩ := hf
  exact oTime_run (g := fun _ => g) hM hg ⟨c, fun p => by simpa only [codeLength_eq] using short p.1⟩

/-- If the oracle's answers are short, so is the list of those that an algorithm gets. -/
theorem polyTimeWith_run {M : OracleAlgorithm X' X Y Y'} (hM : M.IsPolyTime) (hg : PSize enc g) :
    PolyTimeWith g (M.run g) := by
  obtain ⟨c, hc⟩ := hM.short
  obtain ⟨d, hd⟩ := hg
  have each (x k) (hk : k ≤ M.rounds x) : ∀ y ∈ M.answers g x k, (enc y).size ≤ (((enc x).size + 1) ^ c + 1) ^ d := by
    induction k with
    | zero => nofun
    | succ k ih =>
      refine List.forall_mem_append.2 ⟨ih (by omega), List.forall_mem_singleton.2 ((hd _).trans ?_)⟩
      have := hc x (M.answers g x k) (by rw [M.length_answers]; omega)
      rw [codeLength_eq, codeLength_eq] at this
      gcongr
  have bound : PSize enc fun x => M.answers g x (M.rounds x) :=
    ((hM.rounds.ptime.pbound.mul (((((PBound.size.add (.const 1)).pow c).add (.const 1)).pow d).add (.const 1))).add
      (.const 1)).of_le fun x => by simpa using size_enc_list_le (each x _ le_rfl)
  exact ⟨M, hM, rfl, bound.imp fun _ h x => by simpa only [codeLength_eq] using h x⟩

/-- Two oracles at once. -/
theorem Simulates.sumMap [Nonempty X] [Nonempty X'] (hg : Simulates O g) (hf : Simulates O f) : Simulates O (Sum.map g f) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨x'⟩ := ‹Nonempty X'›
  have input : PTime (fun p : (X ⊕ X') × Ω => enc p.1) fun p => p.1 := PTree.self
  refine (((hg.call (x := fun p => p.1.getLeft?.getD x) (input.getLeft?.optionGetD (.const x)) Prod.snd).pair
    (hf.call (x := fun p => p.1.getRight?.getD x') (input.getRight?.optionGetD (.const x')) Prod.snd)).apply
    fun p y => if p.1.getLeft? = none then (.inr y.2 : Y ⊕ Y') else .inl y.1).congr ?_
  rintro ⟨_ | _, _⟩ <;> simp

theorem simulates_of_polyTimeWith {O : Q → A} (h : PolyTimeWith O g) : Simulates (fun _ : Unit => O) g :=
  h.oTime.pull Prod.fst .self

theorem Simulates.polyTimeWith [Nonempty Q] [Nonempty Y] (h : Simulates O g) (ω : Ω)
    (hQ : Recognized (enc : Unit → Tree) fun _ => Q := by ptime) (hY : Recognized (enc : Unit → Tree) fun _ => Y := by ptime) :
    PolyTimeWith (O ω) g := (h.call .self fun _ => ω).polyTimeWith hQ hY

/-! ## Closure of `FP ^ prMA` -/

/-- The oracles that are consistent with the circuit problem. -/
def consistent (O : {O // circuitProblem.SolvedBy O}) : Verifier → Bool := O.1

theorem InFP.simulates (h : InFP prMA g) : Simulates consistent g :=
  let ⟨_, hM, run⟩ := inFP_iff_circuits.1 h
  (hM.oTime (x := Prod.fst) PTree.self).congr fun p => (congrFun (run _ p.2.2) _).symm

theorem Simulates.inFP [Nonempty Y] (h : Simulates consistent g) (hY : Recognized (enc : Unit → Tree) fun _ => Y := by ptime) :
    InFP prMA g :=
  let ⟨M, hM, run⟩ := OTime.exists_algorithm (x := Prod.fst) h (by ptime) hY
  inFP_iff_circuits.2 ⟨M, hM, fun O hO => funext fun x => run (x, ⟨O, hO⟩)⟩

/-- A circuit without coins satisfies the promise, so every consistent oracle decides satisfiability. -/
theorem simulates_sat : Simulates consistent CircuitSAT.boolIndicator := by
  obtain ⟨V, hV, run⟩ := PTime.exists_netlist (e := (enc : (Σ n, Netlist (Fin n) Unit) → Tree)) (ι := fun C => Fin C.1 ⊕ Fin 0)
    (κ := fun _ => Unit) (f := fun C z => C.2.run fun i => z (.inl i)) (by ptime)
  have asks : PTime enc fun C => (⟨_, _, V C⟩ : Verifier) := by ptime
  have accept (C τ) : Verifier.accept ⟨_, _, V C⟩ τ = if C.2.run τ () = 1 then 1 else 0 := by
    simp only [Verifier.accept, run, Sum.elim_inl, Law.pr_eq, Law.ex_const]
  refine (OTime.ask (asks.pull Prod.fst .self)).congr fun (C, O) => ?_
  by_cases sat : C ∈ CircuitSAT
  · have ⟨τ, h⟩ := sat
    exact (boolIndicator_eq_true.2 sat).trans (O.2.1 ⟨_, _, V C⟩ ⟨τ, le_trans (by rw [ite_eq_left h]; norm_num) (accept C τ).ge⟩).symm
  · exact (boolIndicator_eq_false.2 sat).trans (O.2.2 _ fun τ => by rw [accept, ite_eq_right fun h => sat ⟨τ, h⟩]; norm_num).symm

/-- `P ^ NP ⊆ P ^ prMA`. -/
theorem PNP_subset : PWith NP ⊆ PLoose prMA := fun _ ⟨_, hS, h⟩ =>
  ((simulates_sat.trans (hardFor_NP_circuitSAT.oTime (.of_mem hS .self)).polyTimeWith).trans h).inFP

end RangeAvoidance
