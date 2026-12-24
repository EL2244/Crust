import OneQuantumParty.Picture.Basic
import OneQuantumParty.Attack.Hybrid

/-!
# Eve's strategies in the hybrid execution

We build Eve backwards from the end of the protocol. `ξ.Wins game T ε ℓ` says that, starting from the picture `ξ`, she
can play the rest of the protocol with loss at most `ℓ`. This file shows how to put one more step in front of a
strategy.
-/

noncomputable section
namespace OneQuantumParty
open Finset Shared.Quantum Cryptography
variable {X Y B Q M K : Type}

/-- Eve with her coins fixed. `oracle H e` is her copy of the oracle `H` at the moment `e`, with the values that she has
recorded by then, and `guess` is the algorithm by which she computes the key from the transcript. -/
structure Strategy (X Y M K : Type) where
  oracle : (X → Y) → Moment M → X → Y
  guess : List M → QueryAlg X Y K

/-- A game gives Eve's loss, from the oracle at each moment, her guess for each transcript, and the parties' states. -/
abbrev Game (X Y B Q M K : Type) := (Moment M → X → Y) → (List M → K) → B → Ket Q → ℝ

namespace Strategy

/-- The loss of a strategy, from Bob's memory, the oracle and Alice's vector. -/
def play (s : Strategy X Y M K) (game : Game X Y B Q M K) (b : B) (H : X → Y) : Ket Q → ℝ :=
  game (s.oracle H) (fun t => (s.guess t).run H) b

/-- Read nothing more, and guess `k`. -/
def blind (k : K) : Strategy X Y M K := ⟨fun H _ => H, fun _ => .ret k⟩

/-- Wait for a query, and go on with `s`. -/
def afterQuery (s : Strategy X Y M K) : Strategy X Y M K where
  oracle H | [] => H | _ :: e => s.oracle H e
  guess := s.guess

/-- Wait for a message `m`, and go on with `s m`. -/
def afterMessage [Nonempty K] (s : M → Strategy X Y M K) : Strategy X Y M K where
  oracle H | some m :: e => (s m).oracle H e | _ => H
  guess | m :: t => (s m).guess t | [] => .ret Classical.ofNonempty

/-- Run `A` to get a new picture `ξ`, write its record into the oracle, and go on with `s ξ`. -/
def afterReading (A : QueryAlg X Y (Picture X Y B Q)) (s : Picture X Y B Q → Strategy X Y M K) : Strategy X Y M K where
  oracle H := (s (A.run H)).oracle (overwrite H (A.run H).record)
  guess t := A.bind fun ξ => ((s ξ).guess t).subst fun x => .ask x fun y => .ret ((ξ.record x).getD y)

section
variable (A : QueryAlg X Y (Picture X Y B Q)) (s : Picture X Y B Q → Strategy X Y M K) (H : X → Y)

theorem play_afterReading (game : Game X Y B Q M K) (b : B) :
    (afterReading A s).play game b H = (s (A.run H)).play game b (overwrite H (A.run H).record) := by
  simp only [play, afterReading, QueryAlg.run_bind, QueryAlg.run_subst]
  rfl

theorem length_asked_afterReading (t : List M) : (((afterReading A s).guess t).asked H).length =
    (A.asked H).length + (((s (A.run H)).guess t).asked (overwrite H (A.run H).record)).length := by
  simp [afterReading]
  rfl

end
end Strategy

/-- One can draw in advance from each of finitely many laws. -/
theorem exists_joint_law {Ω ι α : Type} [Finite Ω] [Nonempty Ω] (μ : ι → Law α) (f : Ω → ι) :
    ∃ joint : Law (ι → α), ∀ ω, (joint.map fun c => c (f ω)) = μ (f ω) :=
  ⟨(Law.pi fun ω => μ (f ω)).map fun c i => c (Function.invFun f i), fun ω => by
    rw [Law.map_map, Law.pi_map_apply, Function.invFun_eq (f := f) ⟨ω, rfl⟩]⟩

variable [Fintype X] {record : PartialTable X Y} {T : ℕ} {ε ε' ℓ ℓ' : ℝ}

/-- Starting from `record`, the randomized strategy `σ` stays within the budget `T`, and falsifies each point with
probability at most `ε`. -/
structure Admissible (record : PartialTable X Y) (T : ℕ) (ε : ℝ) (σ : Law (Strategy X Y M K)) : Prop where
  queries : ∀ s ∈ σ.support, ∀ t H, (domain record).card + ((s.guess t).asked H).length ≤ T
  sparse : ∀ H, overwrite H record = H → ∀ e x, (σ.pr fun s => s.oracle H e x ≠ H x) ≤ ε

namespace Admissible

theorem blind (k : K) (hT : (domain record).card ≤ T) (hε : 0 ≤ ε) :
    Admissible record T ε (.pure (.blind k : Strategy X Y M K)) where
  queries s hs t H := by
    obtain rfl : s = .blind k := by simpa using hs
    exact hT
  sparse H _ e x := (Law.pr_eq_zero_iff.2 (by simp [Strategy.blind])).trans_le hε

theorem afterQuery {σ : Law (Strategy X Y M K)} (h : Admissible record T ε σ) (hε : 0 ≤ ε) :
    Admissible record T ε (σ.map .afterQuery) where
  queries _ drawn := by
    obtain ⟨s, hs, rfl⟩ := Law.mem_support_map.1 drawn
    exact h.queries s hs
  sparse H hH
    | [], _ => by simpa [Strategy.afterQuery] using hε
    | _ :: e, x => h.sparse H hH e x

theorem afterMessage [Fintype M] [Nonempty K] {σ : M → Law (Strategy X Y M K)} (h : ∀ m, Admissible record T ε (σ m))
    (hT : (domain record).card ≤ T) (hε : 0 ≤ ε) : Admissible record T ε ((Law.pi σ).map .afterMessage) where
  queries _ drawn := by
    obtain ⟨s, hs, rfl⟩ := Law.mem_support_map.1 drawn
    rintro (_ | ⟨m, t⟩) H
    exacts [hT, (h m).queries (s m) (Law.mem_support_pi.1 hs m) t H]
  sparse H hH
    | [], _ | none :: _, _ => by simpa [Strategy.afterMessage] using hε
    | some m :: e, x => (Law.pr_pi_apply σ m fun s => s.oracle H e x ≠ H x).trans_le ((h m).sparse H hH e x)

end Admissible

namespace Picture
variable [DecidableEq X] [Fintype Y] [Nonempty Y] {ξ : Picture X Y B Q} {game : Game X Y B Q M K}

/-- Starting from the ideal state of `ξ`, some admissible strategy loses at most `ℓ`. -/
def Wins (ξ : Picture X Y B Q) (game : Game X Y B Q M K) (T : ℕ) (ε ℓ : ℝ) : Prop :=
  ∃ σ, Admissible ξ.record T ε σ ∧ (σ.ex fun s => ξ.ex (s.play game)) ≤ ℓ

theorem Wins.mono (h : ξ.Wins game T ε ℓ) (hε : ε ≤ ε') (hℓ : ℓ ≤ ℓ') : ξ.Wins game T ε' ℓ' :=
  let ⟨σ, admissible, loss⟩ := h
  ⟨σ, ⟨admissible.queries, fun H hH e x => (admissible.sparse H hH e x).trans hε⟩, loss.trans hℓ⟩

/-- Eve's coins are independent of the ideal state. -/
theorem ex_comm {α : Type} (ξ : Picture X Y B Q) (μ : Law α) (f : α → B → (X → Y) → Ket Q → ℝ) :
    (μ.ex fun a => ξ.ex (f a)) = ξ.ex fun b H ψ => μ.ex fun a => f a b H ψ := by
  simp only [ex, Law.ex_comm μ]

variable [Fintype Q] [Nonempty K]

/-- Eve can always give up. -/
theorem wins_mass (test : ∀ O g b, IsTest (game O g b)) (hT : ξ.spent ≤ T) (hε : 0 ≤ ε) :
    ξ.Wins game T ε (mass ξ.alice) :=
  ⟨_, .blind Classical.ofNonempty hT hε, Law.ex_le_const ξ.views fun _ => Law.ex_mono _ fun _ => (test ..).le_normSq _⟩

/-- If a reading leads to pictures that Eve wins, then she wins before it too, up to the error of the reading. -/
theorem Leads.wins {eve : Law (QueryAlg X Y (Picture X Y B Q))} {next : Law (Picture X Y B Q)} {error : ℝ}
    (leads : ξ.Leads eve next T ε' error) (test : ∀ O g b, IsTest (game O g b)) (hε : 0 ≤ ε)
    {ℓ : Picture X Y B Q → ℝ} (wins : ∀ ξ' ∈ next.support, ξ'.Wins game T ε (ℓ ξ')) :
    ξ.Wins game T (ε + ε') (next.ex ℓ + error) := by
  -- A strategy for each picture. Where the ideal process never comes, Eve gives up.
  have each (ξ' : Picture X Y B Q) : ∃ σ : Law (Strategy X Y M K), (ξ'.spent ≤ T → Admissible ξ'.record T ε σ) ∧
      (ξ' ∈ next.support → (σ.ex fun s => ξ'.ex (s.play game)) ≤ ℓ ξ') := by
    by_cases h : ξ' ∈ next.support
    · obtain ⟨σ, admissible, loss⟩ := wins ξ' h
      exact ⟨σ, fun _ => admissible, fun _ => loss⟩
    · exact ⟨_, fun hT => .blind Classical.ofNonempty hT hε, fun h' => (h h').elim⟩
  choose σ admissible loss using each
  choose joint marginal using fun A : QueryAlg X Y (Picture X Y B Q) => exists_joint_law σ fun H => A.run H
  refine ⟨eve.bind fun A => (joint A).map (.afterReading A),
    ⟨fun _ drawn t H => ?queries, fun H hH e x => ?sparse⟩, ?loss⟩
  case queries =>
    simp only [Law.mem_support_bind, Law.mem_support_map] at drawn
    obtain ⟨A, hA, s, hs, rfl⟩ := drawn
    obtain ⟨first, within⟩ := leads.queries A hA H
    have rest := (admissible _ within).queries (s (A.run H))
      (marginal A H ▸ Law.mem_support_map.2 ⟨s, hs, rfl⟩) t (overwrite H (A.run H).record)
    rw [Strategy.length_asked_afterReading]
    unfold spent at first
    omega
  case sparse =>
    classical
    have first := leads.sparse H x
    rw [hH, Law.pr_eq] at first
    refine le_trans ?_ (add_le_add (eve.ex_const ε).le first)
    rw [Law.pr_bind, ← Law.ex_add]
    refine eve.ex_mono_support fun A hA => ?_
    by_cases h : overwrite H (A.run H).record x = H x
    · have rest := (admissible _ (leads.queries A hA H).2).sparse _ (overwrite_overwrite H _) e x
      rw [← marginal A H, h] at rest
      simpa [h, Strategy.afterReading] using rest
    · rw [ite_eq_left h]
      exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left hε)
  case loss =>
    have close := leads.close (fun ξ' b H ψ => (σ ξ').ex fun s => s.play game b H ψ)
      fun ξ' b H => .ex _ fun s => test ..
    refine le_trans (le_of_eq ?_) (close.trans (add_le_add (next.ex_mono_support fun ξ' h => ?_) le_rfl))
    · refine eve.ex_congr fun A => ?_
      rw [Law.ex_map, ex_comm]
      simp only [Strategy.play_afterReading, ← marginal A, Law.ex_map]
    · exact (ξ'.ex_comm _ _).ge.trans (loss ξ' h)

end Picture
end OneQuantumParty
