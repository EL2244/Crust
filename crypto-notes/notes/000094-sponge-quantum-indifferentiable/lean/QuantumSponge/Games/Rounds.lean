import QuantumSponge.Games.Merging

/-! # Adversaries that answer each message by a fixed script -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Distinguisher
open scoped Kronecker
variable {Φ K Q F Kind V W W' M M' N : Type} {R : Kind → Type}

/-- The number of queries made before message `n`. -/
def queriesBefore [Fintype V] [DecidableEq V] (P : ℕ → Script F V) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (P n).after (queriesBefore P n)

theorem queriesBefore_eq [Fintype V] [DecidableEq V] (P : ℕ → Script F V) (n : ℕ) : queriesBefore P n = ∑ i ∈ range n, (P i).queries := by
  induction n with
  | zero => rfl
  | succ n ih => rw [queriesBefore, Script.after_eq, ih, sum_range_succ]

variable [Fintype M] [Fintype N] [DecidableEq M']

/-- Writes the memories of the old adversary and of the simulator into the memory of the new adversary. -/
def packMemory (pack : M × N → M') (ψ : Ket ((W × M) × N)) : Ket (W × M') :=
  fun x => (basisMap pack *ᵥ fun y => ψ ((x.1, y.1), y.2)) x.2

theorem packMemory_eq [Fintype W] [DecidableEq W] (pack : M × N → M') (ψ : Ket ((W × M) × N)) :
    packMemory pack ψ = basisMap (fun x : (W × M) × N => (x.1.1, pack (x.1.2, x.2))) *ᵥ ψ := by
  funext ⟨w, z⟩
  simp only [packMemory, mulVec, dotProduct, Fintype.sum_prod_type, basisMap_apply]
  rw [Fintype.sum_eq_single w fun w' ne => by simp [ne.symm]]
  simp

/-- The challenger does not touch these memories. -/
theorem mulVec_packMemory [Fintype V] (pack : M × N → M') (A : Matrix W' V ℂ) (ψ : V → Ket (M × N)) (w : W') (z : M') :
    (A *ᵥ fun v => (basisMap pack *ᵥ ψ v) z) w = (basisMap pack *ᵥ fun y => (A *ᵥ fun v => ψ v y) w) z := by
  simp only [mulVec, dotProduct, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- If `U k n` does to the packed memories what the script for message `n` does with the simulator, then the games against the two
adversaries are one distinguisher in the two worlds. -/
theorem TwoWorlds.realizes_rounds [Fintype Q] [DecidableEq Q] [Fintype F] [∀ κ, Fintype (R κ)] [DecidableEq M] [Fintype M'] [Fintype W]
    (E : TwoWorlds Φ K F R) (P : ℕ → Script F (Q × M)) {T : ℕ} (few : ∀ n, queriesBefore P n ≤ T)
    (pack : ∀ t, M × E.simulator.Memory t → M') (inj : ∀ t ≤ T, (pack t).Injective) {A : Φ → ℕ → Op (Q × M)} {U : K → ℕ → Op (Q × M')}
    (old : ∀ φ n, A φ n = (P n).op (E.primitive φ))
    (new : ∀ k n, U k n * basisMap (fun x : (Q × M) × _ => (x.1.1, pack (queriesBefore P n) (x.1.2, x.2))) =
      basisMap (fun x : (Q × M) × _ => (x.1.1, pack ((P n).after (queriesBefore P n)) (x.1.2, x.2))) *
        (P n).run E.simulator k (queriesBefore P n))
    (start : M) (start' : M') (game : Distinguisher Q R W) :
    ∀ n, E.Realizes (W := W × M) (queriesBefore P n) (T - queriesBefore P n + game.cost 0 E.price)
      (fun φ ψ => game.probFrom (.fixed start A) φ (E.realHash φ) true n ψ)
      fun k ψ => game.probFrom (.fixed start' U) k (E.idealHash k) true n (packMemory (pack _) ψ) := by
  induction game with
  | @output W _ b =>
    classical
    refine fun n => (Realizes.output b).congr le_rfl (fun _ _ => rfl) fun _ ψ => congrArg (if b then · else 0) ?_
    rw [packMemory_eq]
    refine (isIsometry_basisMap fun x y e => ?_).normSq_mulVec ψ
    have same := inj _ (few n) (congrArg Prod.snd e)
    exact Prod.ext (Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 same).1) (Prod.ext_iff.1 same).2
  | measure B complete next ih =>
    refine fun n => (Realizes.measure complete fun i => (ih i n).congr
      (Nat.add_le_add_left (le_sup (f := fun i => (next i).cost 0 E.price) (mem_univ i)) _) (fun _ _ => rfl) fun _ _ => rfl).congr le_rfl
      (fun φ ψ => sum_congr rfl fun i _ => congrArg _ (funext (kronecker_one_mulVec _ ψ)))
      fun k ψ => sum_congr rfl fun i _ => congrArg _ (funext fun x => (kronecker_one_mulVec _ _ x).trans ?_)
    exact mulVec_packMemory (pack _) (B i) (fun w y => ψ ((w, y.1), y.2)) x.1 x.2
  | @call W _ next ih =>
    intro n
    let hand := handOverEquiv Q M W
    refine ((Realizes.script (t := queriesBefore P n) (P n) ((ih (n + 1)).rename hand)).rename hand.symm).congr ?_
      (fun φ ψ => congrArg (fun V : Op (Q × M) => next.probFrom (.fixed start A) φ (E.realHash φ) true (n + 1) (applyOuter V ψ)) (old φ n))
      fun k ψ => congrArg (next.probFrom (.fixed start' U) k (E.idealHash k) true (n + 1)) (funext fun x => ?_)
    · have := few (n + 1)
      simp only [queriesBefore, Script.after_eq, cost] at this ⊢
      omega
    · have step := congrArg (· *ᵥ fun y : (Q × M) × _ => ψ (((y.1.1, x.1.2), y.1.2), y.2)) (new k n)
      simp only [← mulVec_mulVec, ← packMemory_eq] at step
      exact congrFun step (x.1.1, x.2)
  | hash κ next ih =>
    refine fun n => ((ih n).hash κ).congr (Nat.add_left_comm _ _ _).le
      (fun φ ψ => congrArg (next.probFrom (.fixed start A) φ (E.realHash φ) true n) (funext fun x => kronecker_one_mulVec _ _ _))
      fun k ψ => congrArg (next.probFrom (.fixed start' U) k (E.idealHash k) true n) (funext fun x => (kronecker_one_mulVec _ _ _).trans ?_)
    exact mulVec_packMemory (pack _) (E.idealHash k κ) (fun w y => ψ (((w, x.1.2), y.1), y.2)) x.1.1 x.2

end QuantumSponge
