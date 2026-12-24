import QuantumIdealCipher.Square.Answering
import QuantumIdealCipher.Square.Symmetric

/-! # The error of one query

The square closes in every universe, so it commutes on every accepted symbolic state, and the theorem on symbolic
execution bounds its error on quantum states. Here this is carried out for the two interfaces, with the costs of all the
circuits charged to one budget. -/

noncomputable section
namespace QuantumIdealCipher
open Joint
set_option synthInstance.maxSize 2048
variable {net : Network} {n H H' : ℕ} {P Z : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
  {ok ok' : Condition net}

theorem queryCost_nonneg (σ : Shape) (m : ℕ) (kind : TestKind) : 0 ≤ Query.cost σ m kind := by
  cases kind <;> simp only [Query.cost] <;> positivity

/-- The map `Ψ`, with a budget that covers it and all the other circuits that do not depend on the simulator. -/
structure Joint.Bridge (J : Joint net) extends Budget where
  Ψ : J.Circuit
  /-- How far `Ψ` may move the pool. -/
  draws : ℕ
  converts : Converts Ψ draws
  draws_le : draws ≤ J.pool
  cells_lt : J.cells < J.cipherCells
  map_cost : ∀ kind, Ψ.cost kind ≤ large kind
  cipher_cost : ∀ kind, Query.cost net.cipherShape (J.cells + 2) kind ≤ large kind
  real_cost : ∀ kind, 2 * net.r * Query.cost net.roundShape J.cells kind ≤ small kind
  check_cost : ∀ t kind, (J.check t).circuit.cost kind ≤ small kind

namespace Joint.Bridge

section
variable {J : Joint net} (B : J.Bridge) (g g' : Guard J.Control J.Register)

/-- A guard for a condition, within the budget. -/
structure Watches (ok : Condition net) : Prop extends Recognizes g ok where
  preserves : g.circuit.Preserves J.fewCiphers
  cost : ∀ kind, g.circuit.cost kind ≤ B.small kind

theorem watches_check (t : ℕ) : B.Watches (J.check t) (ProperAt t) :=
  ⟨recognizes_check, check_preserves, B.check_cost t⟩

/-- If the condition of the next guard does not mention the pool, the bound for `Ψ` is all that we need of it. -/
theorem advances {V : Type} [AddCommGroup V] [Module F2 V] {σ : Shape} {O : Oracle σ V} {F : Oracle net.roundShape V}
    {z K₁ K₂} (roomy : Roomy F (O.learn K₁ z) J.cells) (next : ok F K₂) :
    J.Advances ok F K₁ (O.learn K₁ z) K₂ B.draws H :=
  ⟨roomy, B.converts.heightAtMost (roomy.fits.mono Oracle.le_learn) B.draws_le, fun _ => next⟩

/-- One interface of the ideal world mirrors that of the real world, between the guards `g` and `g'`. -/
abbrev Connects (n : ℕ) (real ideal : Z → J.Call P) : Prop :=
  Mirrors (fun _ => J.symmetricStates n) (B.Ψ.op n) (g.op n) (g'.op n) (B.error n) (B.leak n) (callOp n real)
    (callOp n ideal)

variable {B g g'}

/-- From universes to amplitudes. -/
theorem connects (watches : B.Watches g ok) (watches' : B.Watches g' ok') {real ideal : Z → J.Call P}
    (real_cost : ∀ z kind, (real z).cost kind ≤ B.small kind)
    (ideal_cost : ∀ z, (ideal z).Costs J.fewCiphers .univ B.large)
    (closes : ∀ z {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K x} {X : J.Contents V},
      Generic F → K.FG → ok F (withWords K x) → X.IsReal (F.held (withWords K x)) →
        Closes ⟨B.Ψ, g, g', real z, ideal z⟩ F K x X) : B.Connects g g' n real ideal :=
  mirrors_of_commutes (fun z => Recognizes.commutes watches.toRecognizes (fun _ ready => ready.1) (closes z))
    (fun z => ⟨watches.preserves, B.converts.few_ciphers, watches.cost, watches'.cost, real_cost z, B.map_cost,
      ideal_cost z⟩)
    fun _ ready => ready.2

end

variable {S : Setting net} (B : S.joint.Bridge) {g g' : Guard S.joint.Control S.joint.Register}
  {request : Z → net.roundShape.Request} {sim : Z → S.Answer}

/-- The cipher's table has room for the simulator's queries, and the budget covers the searches that they cause. -/
structure Affords (sim : S.Answer) : Prop where
  cells : S.cells + sim.queries ≤ S.cipherCells
  cost : ∀ kind,
    sim.steps.cost kind + sim.queries * Query.cost net.cipherShape (S.cells + 2 * sim.queries) kind ≤ B.large kind

variable {B}

/-- **A query to a round function.** -/
theorem connects_round {m : ℕ} (watches : B.Watches g ok) (watches' : B.Watches g' ok')
    (simulates : ∀ z, S.storage.Simulates (sim z) (request z) m H H') (affords : ∀ z, B.Affords (sim z))
    (pool : H' + B.draws ≤ S.pool)
    (step : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {z K₁ K₂},
      Generic F → F.Changes z K₁ K₂ → ok F K₁ →
        IdealFits F (F.learn K₁ z) m ∧ S.joint.Advances ok' F K₁ (F.learn K₁ z) K₂ H H') :
    B.Connects g g' n (S.real request).round (S.ideal sim).round := by
  refine connects watches watches' (fun z kind => ?_) (fun z => ?_) fun z V _ _ F K x X generic fg fine real => ?_
  · have one_le : (1 : ℝ) ≤ 2 * net.r := by exact_mod_cast Nat.mul_pos two_pos (NeZero.pos net.r)
    refine (TestCircuit.cost_placeIf ..).trans ((realWorld_round_cost ..).trans ?_)
    exact (le_mul_of_one_le_left (queryCost_nonneg ..) one_le).trans (B.real_cost kind)
  · exact ((idealWorld_round_costs sim id z (m := S.cells) le_rfl).place _).mono (fun _ few => few) (Set.subset_univ _)
      (affords z).cost
  · have changes := F.changes_reply (request z) x fg
    obtain ⟨small, advances⟩ := step generic changes fine
    have before : Roomy F (withWords K x) S.cells := advances.roomy.mono Oracle.le_learn
    refine advances.closes (δ := B.draws) Oracle.le_learn changes.le B.converts watches'.toRecognizes ?_ ?_ ?_ pool real
    · exact S.real_round before rfl
    · exact S.real_round (advances.roomy.mono changes.le) (F.reply_twice (request z) x)
    · exact S.ideal_round (simulates z) before.fits fg small (affords z).cells (Nat.le_of_add_right_le pool)

/-- **A query to the cipher.** -/
theorem connects_cipher (watches : B.Watches g ok) (watches' : B.Watches g' ok') (pool : H + B.draws ≤ S.pool)
    (step : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {z K₁ K₂},
      Generic F → F.cipher.Changes z K₁ K₂ → ok F K₁ → S.joint.Advances ok' F K₁ (F.cipher.learn K₁ z) K₂ H H) :
    B.Connects g g' n (S.real request).cipher (S.ideal sim).cipher := by
  refine connects watches watches' (fun z kind => ?_) (fun z => ?_) fun z V _ _ F K x X generic fg fine real => ?_
  · exact (TestCircuit.cost_placeIf ..).trans ((realWorld_cipher_cost ..).trans (B.real_cost kind))
  · exact ((idealWorld_cipher_costs sim id z (m := S.cells) le_rfl).place _).mono (fun _ few => few)
      (Set.subset_univ _) B.cipher_cost
  · have changes := F.cipher.changes_reply z x fg
    have advances := step generic changes fine
    have before : Roomy F (withWords K x) S.cells := advances.roomy.mono Oracle.le_learn
    refine advances.closes (δ := B.draws) Oracle.le_learn changes.le B.converts watches'.toRecognizes ?_ ?_ ?_ pool real
    · exact S.real_cipher before rfl
    · exact S.real_cipher (advances.roomy.mono changes.le) (F.cipher.reply_twice z x)
    · exact S.ideal_cipher before.fits fg B.cells_lt (Nat.le_of_add_right_le pool)

end Joint.Bridge
end QuantumIdealCipher
