import ShannonKEM.Quantum.Watching.ProbingCost
/-!
# Ignoring flags

A program can ignore further flags, even in superposition, by letting them fall on qubits in the state
|+⟩. These are probes of strength 1.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Watching
variable {I : QuantumInterface} {In : Type} {r : Resources}

theorem Watching.exists_ignoring {Answer : I.Kind → Type} {n : ℕ} (ordinary : I.IsOrdinary)
    (e : ∀ k, Answer k ≃ I.Answer k ⊕ Fin n) (few : n ≤ 3) {E : QuantumProgram I In Unit}
    (hE : E.Within r) : ∃ E' : QuantumProgram (answering I Answer) In Unit, E'.Within r.watched ∧
      ∀ O F x, E'.accepts (fun k q => withFlags O F k q ∘ e k) x = E.accepts O x := by
  obtain ⟨ρ, full⟩ := Reflection.exists_z ⟨zero_le_one, le_rfl⟩
  obtain ⟨a₀⟩ := ordinary.answer
  have silent : ρ.fired = idle := by
    have : (ρ.s ^ 2 - ρ.c ^ 2) ^ 2 = 0 := by
      rw [Reflection.z] at full
      linear_combination (ρ.c ^ 2 + ρ.s ^ 2 + 1) * ρ.unit - (2 * ρ.c * ρ.s + 1) * full
    funext b
    rw [Reflection.fired, full, pow_eq_zero_iff two_ne_zero |>.1 this, idle]
    split_ifs <;> simp
  refine ⟨probedProgram ρ e a₀ [] E (oldWire ∘ E.output),
    probedProgram_within ρ e a₀ [] hE ordinary ⟨few, by simp⟩ _, fun O F x => ?_⟩
  have same := (probing ρ e a₀ []).mean_eq (O := O) (O' := fun k q => withFlags O F k q ∘ e k)
    (f := fun s => if s.wires ∘ E.output = fun _ => 1 then 1 else 0)
    (f' := fun s => if s.wires ∘ oldWire ∘ E.output = fun _ => 1 then 1 else 0)
    (fun _ => True) E.instructions [] (fun _ _ _ _ => trivial)
    (fun k query answer s _ _ _ => ⟨_, trivial, (run_flaggedAnswer e O F k query answer s).1, rfl⟩)
    (fun m registers _ s ψ rest _ => congrArg (mean _ _ rest s)
      ((reflect_query_reflect ρ (e I.hash) a₀ registers (O I.hash) (F · I.hash) s.wires ψ).trans (by
        simp only [probed, silent, ite_self]; exact attach_idle _)))
    (fun _ _ _ => rfl) (.start x) zeroState trivial
  rw [List.append_nil, beside_zeroState,
    show (probing (Q := E.Qubit) ρ e a₀ []).pull (.start x) = .start x from oldState_start (W := E.Wire) x] at same
  unfold QuantumProgram.accepts QuantumProgram.prob
  refine Eq.trans ?_ (same.trans ?_) <;> congr <;> funext s <;> congr

/-- A program without flags is a program with three flags that ignores them. -/
theorem exists_flagged (ordinary : I.IsOrdinary) {E : QuantumProgram I In Unit} (hE : E.Within r) :
    ∃ E' : QuantumProgram (I.flagged 3) In Unit, E'.Within r.watched ∧
      ∀ O F x, E.accepts O x = E'.accepts (withFlags O F) x := by
  obtain ⟨E', within, same⟩ := exists_ignoring ordinary (fun _ => Equiv.refl _) le_rfl hE
  exact ⟨E', within, fun O F x => (same O F x).symm⟩

/-- A program with two flags is a program with three flags that ignores one of them. -/
theorem exists_widened (ordinary : I.IsOrdinary) {E : QuantumProgram (I.flagged 2) In Unit}
    (hE : E.Within r) (ι : Fin 2 → Fin 3) (distinct : ι 0 ≠ ι 1) :
    ∃ E' : QuantumProgram (I.flagged 3) In Unit, E'.Within r.watched ∧
      ∀ O F x, E.accepts (withFlags O (F ∘ ι)) x = E'.accepts (withFlags O F) x := by
  obtain ⟨third, new, all⟩ := (by decide : ∀ a b : Fin 3, a ≠ b →
    ∃ c, (a ≠ c ∧ b ≠ c) ∧ ∀ i, i = a ∨ i = b ∨ i = c) _ _ distinct
  let e (k : I.Kind) : (I.Answer k ⊕ Fin 2) ⊕ Fin 1 ≃ I.Answer k ⊕ Fin 3 :=
    ⟨Sum.elim (Sum.map id ι) fun _ => inr third,
      Sum.elim (inl ∘ inl) fun i => if i = ι 0 then inl (inr 0) else if i = ι 1 then inl (inr 1) else inr 0,
      by rintro ((a | i) | i); rfl; all_goals fin_cases i <;> simp [distinct.symm, new.1.symm, new.2.symm],
      by rintro (a | i); rfl; rcases all i with rfl | rfl | rfl <;> simp [distinct.symm, new.1.symm, new.2.symm]⟩
  obtain ⟨E', within, same⟩ := exists_ignoring (I := I.flagged 2)
    ⟨ordinary.layers, ordinary.cost, ⟨inr 0⟩⟩ (fun k => (e k).symm) (by decide) hE
  refine ⟨E', within, fun O F x => (same _ (fun _ => F third) x).symm.trans ?_⟩
  congr 1; funext k q a
  obtain ⟨a, rfl⟩ := (e k).surjective a
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases a with (a | i) | i <;> rfl

end ShannonKEM.KEM
