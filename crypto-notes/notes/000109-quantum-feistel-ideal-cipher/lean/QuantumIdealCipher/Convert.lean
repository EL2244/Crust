import QuantumIdealCipher.Convert.Forget
import QuantumIdealCipher.Chains.Size
import QuantumIdealCipher.Programs.Growth

/-! # The map between the worlds

This is the paper's Ψ (Procedure 12.7 and Lemma 12.8). The real table and the ideal database have the same strong
closure, and each can be recovered from it. So Ψ builds the strong closure from the real table and forgets that table,
and then undoes the same two steps for the ideal database.

| File | What it shows |
|-|-|
| `Memory`, `Views` | The registers, and how a program names the entries in them. |
| `Fill`, `Seeds`, `Stage` | One stage finds a cycle of the strong closure and completes it. |
| `Progress`, `Close` | The stages together build the strong closure: `close_takes`. |
| `Tests`, `Undoing`, `Flags` | Uniformity tests find either database again: `recovers_real`, `recovers_ideal`. |
| `Marks`, `Forget` | So the database can be erased: `forget_takes`. |
| `RankTest` | The same tests on triples of cells give the rank of a table. | -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K : Submodule F2 V}

/-- Exchanges the real table with the simulator's. -/
def exchange : Routine net s Unit :=
  let labels (_ : Unit) (c : Control net s) : Control net s := (c.2.1, c.1, c.2.2)
  let words (_ : Unit) (_ : Control net s) (w : Reg net s) : Form (Reg net s) :=
    .reg (w.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun k => .inr (.inr k)))
  .control labels labels ;; .assign words words

/-- The map Ψ. -/
def convert (net : Network) (s : ℕ) : Routine net s Unit :=
  exchange ;; (close ;; forget .real) ;; (close ;; forget .ideal).inv

/-! ## What it does -/

theorem exchange_runs (m : Memory net s V) :
    exchange.Runs .absent K () m.state { m with real := m.rounds, rounds := m.real }.state := by
  refine .seq (m := ({ m with real := m.rounds, rounds := m.real }.state.1, m.state.2)) (.control rfl rfl rfl)
    (.assign rfl ?_ ?_)
  all_goals rintro (_ | _ | _) <;> rw [combine_reg] <;> rfl

theorem exchange_takes {A B R : Set (net.Round V)} {H : Set (net.Cipher V)} :
    (exchange : Routine net s Unit).Takes .absent K () (Stores A B H R) (Stores B A H R) := by
  constructor
  all_goals
    rintro _ ⟨T₁, T₂, T₃, T₄, h₁, h₂, h₃, h₄, rfl⟩
    exact ⟨_, ⟨T₂, T₁, T₃, T₄, h₂, h₁, h₃, h₄, rfl⟩, exchange_runs _⟩

/-- **Ψ turns the real table into the ideal database**, in every order. -/
theorem convert_takes (h : FitsIn F K s) :
    (convert net s).Takes .absent K () (Stores (F.held K) ∅ ∅ ∅) (Stores ∅ (ideal F K) (idealCiphers F K) ∅) := by
  obtain ⟨U, le, admissible⟩ := h.generic.exists_real h.fg
  obtain ⟨U', le', closed⟩ := h.generic.exists_ideal h.fg
  -- Both databases have the same strong closure.
  have left : strong F ⟨U, F.held K, ∅⟩ = generated F (F.held K) :=
    congrArg (generated F) (Set.union_eq_left.2 fun _ ⟨_, he, _⟩ => he.elim)
  have right : strong F ((idealDatabase F K).withSpace U') = generated F (F.held K) := h.generic.strong_closure h.fg
  have real : Fits F K ⟨U, F.held K, ∅⟩ s := ⟨admissible, .inr rfl, le, left ▸ h.rounds, left ▸ h.cycles⟩
  have ideal : Fits F K ((idealDatabase F K).withSpace U') s :=
    ⟨closed.toAdmissible, .inl closed, le', right ▸ h.rounds, right ▸ h.cycles⟩
  have fromReal := (close_takes real).seq (forget_takes real (recovers_real real))
  have fromIdeal := (close_takes ideal).seq (forget_takes ideal (recovers_ideal h.generic h.fg closed ideal))
  rw [left, ← right] at fromReal
  exact exchange_takes.seq (fromReal.seq fromIdeal.inv)

/-! ## What it costs -/

theorem price_explore (a b : ℕ) (c : TestKind → ℕ → ℕ) :
    (explore : Routine net s Unit).price a b c = (s + s) • (c .equality (Fintype.card (StageTest net s)) +
      2 • net.r • (c .equality (Fintype.card (Slot net s ⊕ Fin s)) + b)) := by
  refine (price_each_eq a b c (List.finRange (s + s)) fun j => ?_).trans (by rw [List.length_finRange])
  simp only [stage, logCycle, fill, price, price_xorInto, Slots.price_walk, zero_add, two_nsmul]

theorem weight_convert (r : ℕ) : Degree r 3 fun net s => (convert net s).weight s := by
  have closes : Degree r 3 fun net s => (close : Routine net s Unit).weight s := by
    simp only [weight, close, price, price_explore, TableAt.price_store, ↓reduceIte, smul_eq_mul, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin]
    degree
  have forgets (world) : Degree r 3 fun net s => (forget world : Routine net s Unit).weight s := by
    simp only [weight, forget, erase, compare, recover, mark, price, TableAt.price_store, ↓reduceIte, reduceCtorEq,
      smul_eq_mul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    degree
  refine ((closes.add (forgets .real)).add (closes.add (forgets .ideal))).of_le fun net s => ?_
  simp only [weight, convert, exchange, price, zero_add, le_refl]

/-- The constant depends only on the number of rounds. -/
theorem convert_cost (r : ℕ) : ∃ C : ℕ, ∀ (net : Network) (s : ℕ), net.r = r → 1 ≤ s →
    (convert net s).draws ≤ C * s ^ 2 ∧ (convert net s).cost .equality ≤ C * s ^ 3 ∧
    (convert net s).cost .uniformity ≤ C * s ^ 2 ∧ Fintype.card (Reg net s) ≤ C * s := by
  obtain ⟨C, weight⟩ := weight_convert r
  obtain ⟨D, words⟩ : Degree r 1 fun net s => Fintype.card (Reg net s) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    degree
  refine ⟨C + D, fun net s hr hs => ?_⟩
  have bound : (convert net s).weight s ≤ s * ((C + D) * s ^ 2) :=
    (weight net s hr hs).trans ((Nat.mul_le_mul_right _ (C.le_add_right D)).trans_eq (by ring))
  have real : ((convert net s).weight s : ℝ) ≤ s * ((C + D : ℕ) * s ^ 2) := by exact_mod_cast bound
  obtain ⟨-, draws, equality, uniformity⟩ := (convert net s).le_weight s
  refine ⟨Nat.le_of_mul_le_mul_left (draws.trans bound) hs, equality.trans (real.trans_eq (by ring)),
    le_of_mul_le_mul_left (uniformity.trans real) (by exact_mod_cast hs), (words net s hr hs).trans ?_⟩
  rw [pow_one]
  exact Nat.mul_le_mul_right _ (D.le_add_left C)

end QuantumIdealCipher.Convert
