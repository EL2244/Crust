import CircuitBounds.Masking.Edges
import CircuitBounds.Seeded.Wires
/-!
# The gates of one edge

A refutation can read every gate, so it matters how the rows are computed. To shift a row we use a multiplexer for each
entry, where the paper has `m` layers of two-way multiplexers. Whatever the control bits are, each gate of a multiplexer
depends on the row only through the entry that is selected.
-/
namespace CircuitBounds.Masking
variable {X I T : Type} {n q m : ℕ} {D : Design X n} {A S : Set (Wire X n)}

/-- A row has `K = 2 ^ m` positions. -/
abbrev Pos (m : ℕ) := Fin m → Bool

theorem card_pos (m : ℕ) : Fintype.card (Pos m) = 2 ^ m := by simp

/-- A multiplexer: the OR over all `τ` of "`τ` is selected, and `u τ` is on". -/
theorem build_multiplexer [Fintype I] [Fintype T] (control : I → Wire X n) (u : T → Wire X n) (select : (I → Bool) → T)
    (controls : ∀ i, control i ∈ A) (entries : ∀ τ, u τ ∈ A)
    (allowed : D.AllowsFunctionsOf fun x α => (fun i => control i x α, u (select fun i => control i x α) x α)) :
    Builds D.Step A (Fintype.card T * (5 * 2 ^ Fintype.card I + 1) + (20 * Fintype.card T + 1))
      {fun x α => u (select fun i => control i x α) x α} := by
  classical
  let passed (τ : T) : Wire X n := fun x α =>
    decide (select (fun i => control i x α) = τ) && u (select fun i => control i x α) x α
  have each (τ : T) : Builds D.Step A (5 * 2 ^ Fintype.card I + 1) {passed τ} := by
    refine (Builds.function control controls (allowed.comp Prod.fst fun _ _ => rfl) fun c => decide (select c = τ)).bind
      fun S old new => ?_
    refine .gate .and (new rfl) (old (entries τ)) (allowed fun p => decide (select p.1 = τ) && p.2) fun x α => ?_
    by_cases selected : select (fun i => control i x α) = τ <;> simp [passed, selected]
  refine (Builds.range each).bind fun S _ new => .any passed (fun τ => new ⟨τ, rfl⟩) ?_ fun x α => by simp [passed]
  exact allowed.comp (fun p τ => decide (select p.1 = τ) && p.2) fun _ _ => rfl

/-- All that round `l` uses, besides the rows. -/
def Edge.usedIn (E : Edge q (Pos m)) (l : Fin q) := (E.sourceShare l, E.targetShare l, E.pad l)

variable (D A) (E : X → Input n → Edge q (Pos m)) (y : Wire X n)

/-- The wires that the edge reads are there. -/
structure HasEdgeInputs : Prop where
  start : ∀ lane σ, (fun x α => (E x α).start (y x α) lane σ) ∈ A
  sourceShare : ∀ l b, (fun x α => (E x α).sourceShare l b) ∈ A
  targetShare : ∀ l b, (fun x α => (E x α).targetShare l b) ∈ A
  pad : ∀ l lane σ, (fun x α => (E x α).pad l lane σ) ∈ A

/-- The three kinds of gates on an edge are allowed. -/
structure AllowsEdge : Prop where
  /-- A gate of round `l` depends on what that round uses, and on one entry of one row. -/
  round : ∀ lane (l : Fin q) σ, D.AllowsFunctionsOf fun x α =>
    ((E x α).usedIn l, (E x α).row (y x α) lane l (σ + (E x α).shift lane l))
  /-- The gates that add `Vⱼ` and `Wⱼ`. -/
  part : ∀ j σ, D.AllowsFunctionsOf fun x α => ((E x α).row (y x α) (j, false) q σ, (E x α).row (y x α) (j, true) q σ)
  /-- The gates of the final sum. -/
  result : ∀ σ, D.AllowsFunctionsOf fun x α j => (E x α).part (y x α) j σ

variable {D A E y}

/-- One entry of one row in one round. -/
theorem build_entry (few : q < 2 ^ m) (has : HasEdgeInputs A E y) (allows : AllowsEdge D E y) (more : A ⊆ S) (lane : Lane q)
    (l : Fin q) (before : ∀ τ, (fun x α => (E x α).row (y x α) lane l τ) ∈ S) (σ : Pos m) :
    Builds D.Step S (68 * (2 ^ m) ^ 3) {fun x α => (E x α).row (y x α) lane (l + 1) σ} := by
  have allowed := allows.round lane l σ
  have shifted := build_multiplexer (D := D) (A := S) (I := Fin m ⊕ Fin m)
    (fun b x α => Sum.elim ((E x α).sourceShare l) ((E x α).targetShare l) b) (fun τ x α => (E x α).row (y x α) lane l τ)
    (fun c => σ + ((if lane.2 then 0 else fun b => c (.inl b)) - fun b => c (.inr b)))
    (fun | .inl b => more (has.sourceShare l b) | .inr b => more (has.targetShare l b)) before
    (allowed.comp (fun p => (Sum.elim p.1.1 p.1.2.1, p.2)) fun _ _ => rfl)
  have mask : Builds D.Step S _ {fun x α => (E x α).mask lane l σ} :=
    (Builds.sum (fun (j : Edge.padsOf l lane.1) x α => (E x α).pad l (j.val, lane.2) σ) (fun _ => more (has.pad _ _ _))
      (allowed.comp (fun p j => p.1.2.2 (j.val, lane.2) σ) fun _ _ => rfl)).congr
      fun x α => (Finset.sum_coe_sort _ fun j => (E x α).pad l (j, lane.2) σ).symm
  refine (shifted.bind fun S₁ old₁ entry => (mask.weaken old₁).bind (b := 20) fun S₂ old₂ masks => ?_).le ?_
  · refine (Builds.binary (old₂ (entry rfl)) (masks rfl) ?_ (· + ·)).congr fun x α => rounds_succ _ _ _ l σ
    exact allowed.comp (fun p => (p.2, ∑ j ∈ Edge.padsOf l lane.1, p.1.2.2 (j, lane.2) σ)) fun _ _ => rfl
  · have pads : Fintype.card (Edge.padsOf l lane.1) ≤ q + 1 := by
      rw [Fintype.card_coe]
      simpa using Finset.card_le_univ (Edge.padsOf l lane.1)
    rw [card_pos, Fintype.card_sum, Fintype.card_fin, pow_add]
    generalize 2 ^ m = K at few
    have : K ≤ K ^ 3 := Nat.le_self_pow (by omega) K
    have : K * (5 * (K * K) + 1) = 5 * K ^ 3 + K := by ring
    omega

/-- The whole edge. Its size is far from the best possible, but the generators are larger still. -/
theorem build_edge (few : q < 2 ^ m) (has : HasEdgeInputs A E y) (allows : AllowsEdge D E y) :
    Builds D.Step A (177 * (2 ^ m) ^ 6) (Set.range fun σ x α => (E x α).result (y x α) σ) := by
  let rows (lane : Lane q) (t : ℕ) : Set (Wire X n) := Set.range fun σ x α => (E x α).row (y x α) lane t σ
  have oneLane (lane) : Builds D.Step A (q * (Fintype.card (Pos m) * (68 * (2 ^ m) ^ 3))) (rows lane q) :=
    .iterate (rows lane) q (Set.range_subset_iff.2 (has.start lane)) fun t lt S more before =>
      .range (build_entry few has allows more lane ⟨t, lt⟩ fun τ => before ⟨τ, rfl⟩)
  have add (S) (last : (⋃ lane, rows lane q) ⊆ S) (σ) :
      Builds D.Step S (Fintype.card (Option (Fin q)) * 20 + (20 * Fintype.card (Option (Fin q)) + 1))
        {fun x α => (E x α).result (y x α) σ} := by
    have entry (lane) : (fun x α => (E x α).row (y x α) lane q σ) ∈ S := last (Set.mem_iUnion.2 ⟨lane, σ, rfl⟩)
    have parts (j) : Builds D.Step S 20 {fun x α => (E x α).part (y x α) j σ} :=
      .binary (entry (j, false)) (entry (j, true)) (allows.part j σ) (· + ·)
    exact (Builds.range parts).bind fun _ _ new =>
      .sum (fun j x α => (E x α).part (y x α) j σ) (fun j => new ⟨j, rfl⟩) (allows.result σ)
  refine ((Builds.iUnion oneLane).bind fun S _ last => .range (add S last)).le ?_
  rw [card_pos, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize 2 ^ m = K at few
  calc (q + 1) * 2 * (q * (K * (68 * K ^ 3))) + K * ((q + 1) * 20 + (20 * (q + 1) + 1))
      ≤ K * 2 * (K * (K * (68 * K ^ 3))) + K * (K * 20 + (20 * K + K)) := by gcongr <;> omega
    _ = 136 * K ^ 6 + 41 * K ^ 2 := by ring
    _ ≤ 177 * K ^ 6 := by
      have : K ^ 2 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      omega

end CircuitBounds.Masking
