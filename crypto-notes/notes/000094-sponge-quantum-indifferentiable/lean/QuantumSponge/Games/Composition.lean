import QuantumSponge.Statements
import QuantumSponge.Games.Adversaries
import QuantumSponge.Games.Merging

/-! # The composition theorem (Corollary 10.5)

The new adversary runs the old one, and answers its queries with the simulator. Drawing the boundaries differently, the challenger
and the old adversary are a distinguisher, and the two games are its two worlds. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Distinguisher
open scoped Kronecker

namespace TwoWorlds
variable {Φ K Q F F' Kind V : Type} {R : Kind → Type} [Fintype Q] [Fintype F] [Fintype F'] [∀ κ, Fintype (R κ)] [Fintype V]
  (E : TwoWorlds Φ K F R) (O : K → Op F')

/-- While they wait for a message, `B` stands for `A` together with the simulator, whatever the challenger goes on to do. -/
def WaitsLike (t : ℕ) (A : AdversaryAt Q F (Q × V)) (B : AdversaryAt Q F' (Q × V × E.simulator.Memory t)) : Prop :=
  ∀ (W : Type) [Fintype W] (game : Distinguisher Q R W), E.Realizes t ((A.cost 0 fun _ => 1) + game.cost 0 E.price)
    (fun φ ψ => game.playFrom (E.realHash φ) (E.primitive φ) V A ψ)
    fun k ψ => game.playFrom (E.idealHash k) (O k) _ B fun x => ψ ((x.1, x.2.1), x.2.2)

/-- The same while they run and the challenger waits. -/
def RunsLike (t : ℕ) (A : AdversaryAt Q F V) (B : AdversaryAt Q F' (V × E.simulator.Memory t)) : Prop :=
  ∀ (W : Type) [Fintype W] (game : Distinguisher Q R (Q × W)), E.Realizes t ((A.cost 0 fun _ => 1) + game.cost 0 E.price)
    (fun φ ψ => A.untilReply (E.primitive φ) (fun V _ A χ => game.playFrom (E.realHash φ) (E.primitive φ) V A (handOver χ)) ψ)
    fun k ψ => B.untilReply (O k) (fun V _ B χ => game.playFrom (E.idealHash k) (O k) V B (handOver χ))
      fun x => ψ ((x.1.1, x.2), x.1.2)

variable {E O}

/-- The challenger's steps. -/
theorem RunsLike.waits {t : ℕ} {A : AdversaryAt Q F (Q × V)} {B} (h : E.RunsLike O t A B) :
    ∃ B', (B'.cost 0 fun _ => 1) ≤ (B.cost 0 fun _ => 1) ∧ E.WaitsLike O t A B' := by
  obtain ⟨B', cheap, same⟩ := CanApply.rename (O := O) (Equiv.prodAssoc Q V (E.simulator.Memory t)).symm B
  refine ⟨B', by omega, fun W _ game => ?_⟩
  induction game with
  | @output W _ b =>
    exact (Realizes.output b).congr le_rfl (fun _ _ => rfl) fun _ ψ =>
      congrArg (if b then · else 0) (normSq_comp_equiv ψ (Equiv.prodAssoc W V _).symm)
  | measure M complete next ih =>
    exact Realizes.measure complete fun i => (ih i).congr
      (Nat.add_le_add_left (le_sup (f := fun i => (next i).cost 0 E.price) (mem_univ i)) _) (fun _ _ => rfl) fun _ _ => rfl
  | @call W _ next _ =>
    exact ((h W next).rename (handOverEquiv Q W V)).congr (by simp [cost]) (fun _ _ => rfl) fun k _ => same k _ _ _
  | hash κ next ih => exact (ih.hash κ).congr (Nat.add_left_comm _ _ _).le (fun _ _ => rfl) fun _ _ => rfl

/-- The adversary's steps. Each of its first `T` queries is replaced by a call of the simulator, with `n` queries to `O`. -/
theorem exists_runsLike {n T : ℕ}
    (simulate : ∀ t < T, ∀ (V : Type) [Fintype V], CanApply Q O (fun k => applyOuter (W := V) (E.simulator.call k t)) n)
    (A : AdversaryAt Q F V) : ∀ t, t + (A.cost 0 fun _ => 1) ≤ T →
      ∃ B, (B.cost 0 fun _ => 1) ≤ n * (A.cost 0 fun _ => 1) ∧ E.RunsLike O t A B := by
  induction A with
  | output b => exact fun t _ => ⟨.output b, Nat.zero_le _, fun W _ game => Realizes.output false⟩
  | measure M complete next ih =>
    intro t budget
    have le (i) := le_sup (f := fun i => (next i).cost 0 fun _ => 1) (mem_univ i)
    choose B cheap runs using fun i => ih i t ((Nat.add_le_add_left (le i) t).trans budget)
    refine ⟨.measure _ (sum_normSq_kronecker (T := E.simulator.Memory t) complete) B, ?_, fun W _ game => ?_⟩
    · rw [cost, cost]; exact Finset.sup_le fun i _ => (cheap i).trans (Nat.mul_le_mul_left n (le i))
    · refine (Realizes.measure complete fun i => (runs i W game).congr (Nat.add_le_add_right (le i) _) (fun _ _ => rfl)
        fun _ _ => rfl).congr le_rfl (fun _ _ => rfl) fun k ψ => sum_congr rfl fun i _ => ?_
      exact congrArg ((B i).untilReply (O k) _) (funext fun x => kronecker_one_mulVec (M i) _ x.1)
  | @call V _ next ih =>
    intro t budget
    obtain ⟨B, cheap, runs⟩ := ih t ((Nat.add_le_add_left (Nat.le_add_left _ 0) t).trans budget)
    obtain ⟨B', cheap', waits⟩ := runs.waits
    obtain ⟨B'', cheap'', same⟩ := CanApply.rename (O := O) (Equiv.prodAssoc Q V (E.simulator.Memory t)) (.call B')
    refine ⟨B'', by simp only [cost, zero_add] at cheap'' ⊢; omega, fun W _ game => ?_⟩
    exact ((waits _ game).rename (handOverEquiv Q V W)).congr (by simp [cost]) (fun _ _ => rfl) fun k _ => same k _ _ _
  | @hash V _ _ next ih =>
    intro t budget
    rw [cost] at budget
    obtain ⟨B, cheap, runs⟩ := ih (t + 1) (by omega)
    obtain ⟨B', cheap', same⟩ := simulate t (by omega) V B
    exact ⟨B', by rw [cost, mul_add]; omega, fun W _ game =>
      (runs W game).call.congr (Nat.add_assoc _ _ _).ge (fun _ _ => rfl) fun k _ => same k _ _ _⟩

end TwoWorlds

theorem composition : Composition := by
  intro Φ Z Msg Q _ _ _ _ _ _ _ b c n answer C ⟨S, hS⟩ A T few
  let requests := (range T).biUnion S.requests
  obtain ⟨B, cheap, runs⟩ := TwoWorlds.exists_runsLike (E := .of answer C S) (O := fun H => hashQuery C.length H requests)
    (fun t ht V _ => S.canApply (hS.1 t).1 (subset_biUnion_of_mem S.requests (mem_range.2 ht)) V) A 0
    ((zero_add _).trans_le few)
  obtain ⟨B', cheap', waits⟩ := runs.waits
  obtain ⟨B'', cheap'', same⟩ := exists_initializing (fun H => hashQuery C.length H requests) S.start B'
  refine ⟨requests, B'', cheap''.trans (cheap'.trans (cheap.trans (Nat.mul_le_mul_left n few))), Finset.sup_le fun u hu => ?_,
    fun q game cost => ?_⟩
  · obtain ⟨t, ht, hu⟩ := mem_biUnion.1 hu
    exact (le_sup hu).trans ((hS.1 t).2.trans (mem_range.1 ht))
  refine (congrArg (fun g : Hash Msg → ℝ => WithinBounds c (T + q) _ (∫ H, g H ∂randomOracle Msg)) (funext fun H => ?_)).mpr
    (((waits Unit game).congr (Nat.add_le_add few cost) (fun _ _ => rfl) fun _ _ => rfl).withinBounds hS ((), ()))
  exact (same H _ game _).trans (congrArg _ (funext fun x => by simp [ket_def]))

end QuantumSponge
