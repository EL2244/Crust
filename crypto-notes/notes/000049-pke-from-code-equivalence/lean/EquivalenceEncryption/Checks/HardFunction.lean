import EquivalenceEncryption.Checks.Attackers
import Shared.LinearAlgebra.GrowthTactic

/-! # Some function is beyond every model

There are countably many machines, and at one length a machine has far fewer strings of advice than there are functions. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Shared Shared.Quantum Filter
open scoped Classical

theorem countable_polyTime (α β : Type) [Coded α] [Coded β] : {f : α → β | PolyTime f}.Countable := by
  have : Finite Move := Finite.of_surjective (fun m : Option Bool => m.elim Move.stay (cond · .left .right))
    fun | .stay => ⟨none, rfl⟩ | .left => ⟨some true, rfl⟩ | .right => ⟨some false, rfl⟩
  have (s t : ℕ) : Finite (TuringMachine.Action s t) :=
    Finite.of_injective (fun a => (a.next, a.inputMove, a.write, a.move, a.print)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable TuringMachine := Function.Surjective.countable
    (f := fun M : Σ s t, Fin s × (Fin s → Option Bool → (Fin t → Option Bool) → TuringMachine.Action s t) =>
      ⟨M.1, M.2.1, M.2.2.1, M.2.2.2⟩) fun M => ⟨⟨_, _, M.start, M.action⟩, rfl⟩
  choose M c computes using fun f : {f : α → β // PolyTime f} => f.2
  exact Function.Injective.countable (f := M) fun f g same =>
    Subtype.ext <| funext fun a => encode_injective ((computes f a).unique (same ▸ computes g a))

/-- The more likely output. -/
def majority (μ : Law Bool) : Bool := decide (1 / 2 < μ.pr (· = true))

theorem majority_eq {μ : Law Bool} {b : Bool} (likely : 1 / 2 < μ.pr (· = b)) : majority μ = b := by
  cases b
  · have rest := μ.pr_not (· = false)
    simp only [Bool.not_eq_false] at rest
    exact decide_eq_false (by linarith)
  · exact decide_eq_true likely

/-- A quantum algorithm is given by three Turing machines. -/
theorem countable_qSamplable (α : Type) [Coded α] : {μ : α → Law Bool | QSamplable μ}.Countable := by
  have (α β : Type) [Coded α] [Coded β] := (countable_polyTime α β).to_subtype
  choose P fast law using fun μ : {μ : α → Law Bool // QSamplable μ} => μ.2
  refine Function.Injective.countable
    (β := {f : α → ℕ | PolyTime f} × {f : α → List ((ℕ ⊕ Empty) × List ℕ) | PolyTime f} × {f : α × List Bool → Bool | PolyTime f})
    (f := fun μ => (⟨_, (fast μ).qubits⟩, ⟨_, (fast μ).code⟩, ⟨_, (fast μ).output⟩)) fun μ ν same => ?_
  have programs : P μ = P ν := by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at same
    generalize P μ = P₁, P ν = P₂ at same
    cases P₁
    cases P₂
    simpa [funext_iff] using same
  exact Subtype.ext <| funext fun a => Law.ext_pr fun b => by rw [law, law, programs]

/-- There are more functions on `k` bits than strings of at most `m` bits. -/
theorem exists_ne_of_short {k m : ℕ} (few : 2 * m < 2 ^ k) (g : List Bool → Str k → Bool) :
    ∃ f, ∀ advice : List Bool, advice.length ≤ m → g advice ≠ f := by
  by_contra! every
  have onto : Function.Surjective fun a : Fin (m + 1) × (Fin m → Bool) => g ((List.ofFn a.2).take a.1) := fun f => by
    obtain ⟨advice, short, rfl⟩ := every f
    refine ⟨(⟨advice.length, by omega⟩, fun i => advice.getD i false), congrArg g (List.ext_getElem (by simp [short]) ?_)⟩
    intro i _ hi
    simp [hi]
  have count := Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card] at count
  have fewer : (m + 1) * 2 ^ m ≤ 2 ^ (2 * m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  exact few.not_ge ((Nat.pow_le_pow_iff_right one_lt_two).1 (count.trans fewer))

/-- The length `k = ⟨⟨i, c⟩, N⟩` is used against machine number `i` with advice of at most `kᶜ + c` bits. -/
theorem exists_hard_function : ∃ f : ∀ k, Str k → Bool, ∀ A, Model.HasAlgorithm ⟨.quantum, true⟩ A →
    ∃ᶠ k in atTop, ∃ x, (A k x).pr (· = f k x) ≤ 1 / 2 := by
  obtain ⟨machines, all⟩ : ∃ machines : ℕ → _, _ ⊆ Set.range machines :=
    Set.countable_iff_exists_subset_range.1 (countable_qSamplable (Σ k, List Bool × Str k))
  have avoid (k : ℕ) : ∃ f : Str k → Bool, 2 * (k ^ k.unpair.1.unpair.2 + k.unpair.1.unpair.2) < 2 ^ k →
      ∀ advice : List Bool, advice.length ≤ k ^ k.unpair.1.unpair.2 + k.unpair.1.unpair.2 →
        (fun x => majority (machines k.unpair.1.unpair.1 ⟨k, advice, x⟩)) ≠ f := by
    by_cases few : 2 * (k ^ k.unpair.1.unpair.2 + k.unpair.1.unpair.2) < 2 ^ k
    exacts [(exists_ne_of_short few _).imp fun _ h _ => h, ⟨fun _ => false, fun h => absurd h few⟩]
  choose f differs using avoid
  refine ⟨f, ?_⟩
  rintro A ⟨advice, machine, allowed, runs, eq⟩
  obtain ⟨i, rfl⟩ := all runs
  obtain ⟨c, short⟩ := allowed.polyBounded
  have few : ∀ᶠ k : ℕ in atTop, 2 * (k ^ c + c) < 2 ^ k := by growth
  obtain ⟨N₀, few⟩ := eventually_atTop.1 few
  refine frequently_atTop.2 fun N => ⟨(i.pair c).pair (max N N₀), (le_max_left ..).trans (Nat.right_le_pair ..), ?_⟩
  have differs := differs ((i.pair c).pair (max N N₀))
  simp only [Nat.unpair_pair] at differs
  by_contra! likely
  exact differs (few _ ((le_max_right ..).trans (Nat.right_le_pair ..))) _ (short _) (funext fun x => majority_eq (eq _ x ▸ likely x))

theorem some_function_is_hard : SomeFunctionIsHard :=
  exists_hard_function.imp fun _ hard _ A h => hard A h.quantum_advised

end EquivalenceEncryption
