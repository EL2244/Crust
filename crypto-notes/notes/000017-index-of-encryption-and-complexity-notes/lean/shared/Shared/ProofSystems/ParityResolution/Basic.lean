import Shared.ProofSystems.ParityResolution
import Shared.ProofSystems.Resolution.Basic
/-!
# Resolution over parities is sound, and contains resolution
-/
namespace ProofSystems
variable {V : Type} {x y : V → Bool}

theorem parity_append (us vs : List V) : parity x (us ++ vs) = (parity x us ^^ parity x vs) := by
  induction us with
  | nil => simp [parity]
  | cons u us ih => simp [parity, ih]

theorem parity_xor (vs : List V) : parity (fun v => x v ^^ y v) vs = (parity x vs ^^ parity y vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [parity, ih]; cases x v <;> cases y v <;> simp

@[simp] theorem LinearClause.not_holds_nil : ¬LinearClause.Holds ([] : LinearClause V) x := by
  simp [LinearClause.Holds]

@[simp] theorem LinearClause.holds_cons {e : LinearEquation V} {C : LinearClause V} :
    LinearClause.Holds (e :: C) x ↔ parity x e.1 = e.2 ∨ C.Holds x := by
  simp only [LinearClause.Holds, List.mem_cons, exists_eq_or_imp]

@[simp] theorem Clause.holds_toLinear {C : Clause V} : C.toLinear.Holds x ↔ C.Holds x := by
  induction C with
  | nil => simp [toLinear]
  | cons l C ih => rw [Clause.holds_cons, ← ih]; simp [toLinear, parity]

namespace ParityResolution

theorem Infers.sound {Φ ps : List (LinearClause V)} {C : LinearClause V} (h : Infers Φ ps C)
    (hx : ∀ A ∈ Φ, A.Holds x) (hps : ∀ p ∈ ps, p.Holds x) : C.Holds x := by
  cases h with
  | clause h => exact hx _ h
  | implied h => exact h x (hps _ (.head _)) (hps _ (.tail _ (.head _)))

/-- **Soundness.** -/
theorem Refutation.sound {Φ lines : List (LinearClause V)} (h : Refutation Φ lines) : ¬∃ x, ∀ A ∈ Φ, A.Holds x :=
  fun ⟨x, hx⟩ => LinearClause.not_holds_nil
    (h.1.forall_mem (P := fun C => LinearClause.Holds C x) (fun _ _ hr => hr.sound hx) _ h.2)

end ParityResolution

/-- A resolution refutation gives a refutation over parities of the same size. -/
theorem Resolution.Refutation.toLinear {Φ R : CNF V} (h : Resolution.Refutation Φ R) :
    ∃ lines, ParityResolution.Refutation Φ.toLinear lines ∧ lines.length = R.length := by
  -- A line that contains a clause of `Φ` is replaced by that clause, and the other lines are kept.
  suffices ∃ lines, Derivation (ParityResolution.Infers Φ.toLinear) lines ∧ lines.length = R.length ∧
      ∀ C ∈ R, ∃ C' : Clause V, C' ⊆ C ∧ C'.toLinear ∈ lines by
    obtain ⟨lines, hd, hlen, hmem⟩ := this
    obtain ⟨C', hs, hC'⟩ := hmem _ h.2
    cases List.subset_nil.1 hs
    exact ⟨lines, ⟨hd, hC'⟩, hlen⟩
  replace h := h.1
  induction h with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | @cons R ps C _ hr hs ih =>
    obtain ⟨lines, hd, hlen, hmem⟩ := ih
    suffices ∃ C' : Clause V, C' ⊆ C ∧ Derivation (ParityResolution.Infers Φ.toLinear) (C'.toLinear :: lines) by
      obtain ⟨C', hC', hd⟩ := this
      exact ⟨_, hd, by simp [hlen], List.forall_mem_cons.2
        ⟨⟨C', hC', .head _⟩, fun A hA => (hmem A hA).imp fun _ h => ⟨h.1, .tail _ h.2⟩⟩⟩
    have implied {A B : Clause V} (hA : A ∈ R) (hB : B ∈ R) (h : ∀ x, A.Holds x → B.Holds x → Clause.Holds C x) :
        Derivation (ParityResolution.Infers Φ.toLinear) (Clause.toLinear C :: lines) := by
      obtain ⟨A', hA, hA'⟩ := hmem A hA
      obtain ⟨B', hB, hB'⟩ := hmem B hB
      refine hd.cons (.implied (A := A'.toLinear) (B := B'.toLinear) fun x a b => ?_) (by simp [hA', hB'])
      rw [Clause.holds_toLinear] at a b ⊢
      exact h x (a.mono hA) (b.mono hB)
    cases hr with
    | clause hA hAC => exact ⟨_, hAC, hd.cons (.clause (List.mem_map_of_mem hA)) (by simp)⟩
    | weaken h => exact ⟨C, List.Subset.refl _, implied (hs (.head _)) (hs (.head _)) fun _ a _ => a.mono h⟩
    | resolve v hA hB =>
      exact ⟨C, List.Subset.refl _, implied (hs (.head _)) (hs (.tail _ (.head _))) fun x a b =>
        (Infers.resolve (Φ := []) v hA hB).sound (by simp [CNF.Holds]) (by simp [a, b])⟩

/-- Resolution over parities refutes exactly the unsatisfiable CNFs. -/
theorem ParityResolution.refutable_iff {Φ : CNF V} : (∃ lines, Refutation Φ.toLinear lines) ↔ ¬Φ.Satisfiable := by
  constructor
  · rintro ⟨_, h⟩ ⟨x, hx⟩
    exact h.sound ⟨x, List.forall_mem_map.2 fun C hC => Clause.holds_toLinear.2 (hx C hC)⟩
  · intro h
    obtain ⟨_, h⟩ := Resolution.refutable_iff.2 h
    exact h.toLinear.imp fun _ h => h.1

end ProofSystems
