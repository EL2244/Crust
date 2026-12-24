import OTCombiners.Sanity.Compiler
/-!
# The set of broken candidates is the paper's `J`

Definition 4.1 gives a reduction as a family of polynomial-size oracle circuits, and `broken` as a polynomial-time
algorithm with advice. `Interpreter.lean` turns the one into the other, and `Compiler.lean` turns it back.
-/
namespace OTCombiners
open Complexity Shared

variable {m : ℕ} {s : Shape} (hs : s.IsPolyTime) (candidates : Fin m → OT s) (Z : View → Bool)
include hs

/-- The answers of the candidates and of the adversary have polynomial length. -/
theorem short_answers : ∃ A, PolyBounded A ∧
    ∀ n q, codeLength q ≤ n → codeLength (Sum.elim (call candidates) (fun v => [Z v]) q) ≤ A n := by
  obtain ⟨L, _, mono, le⟩ := (polyBounded_of_polyTime hs.length).exists_monotone
  refine ⟨fun n => (L n + 1) * 4 + 1, by fun_prop, fun n q short => codeLength_bitstring_le ?_⟩
  obtain ⟨j, v | v⟩ | v := q
  · have inside := (codeLength_le_inl _).trans short
    rw [codeLength_pair] at inside
    have := v.κ_le_codeLength.trans (codeLength_le_inl (β := View) v)
    exact List.length_ofFn.trans_le (le_add_right ((le _).trans (mono (by omega))))
  all_goals exact Nat.le_add_left 1 _

/-- **A candidate is in `broken` if and only if a family of polynomial-size oracle circuits breaks it.** The circuit for
`κ` reads the code of the view, cut or padded with zeros to `size κ` bits. -/
theorem mem_broken_iff_circuits (j : Fin m) : j ∈ broken candidates Z ↔
    ∃ (p : Party) (size : ℕ → ℕ) (D : ∀ κ, Tape (size κ) → Bool), PolyBounded size ∧
      (∀ κ, InSize (.oracle (asGate (Sum.elim (call candidates) fun v => [Z v])) (size κ)) (D κ) (size κ)) ∧
      (candidates j).BrokenBy p fun v => D v.κ (fit (encode v)) := by
  simp only [broken, Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun p => ⟨fun ⟨R, breaks⟩ => ?_, fun ⟨size, D, small, circuits, breaks⟩ => ?_⟩
  · obtain ⟨A, hA, answers⟩ := short_answers hs candidates Z
    obtain ⟨size, small, circuits⟩ := exists_circuits_of_reduction R hs hA answers
    choose D circuits same using circuits
    refine ⟨size, D, small, circuits, ?_⟩
    have agree {κ v} (hv : s.Allows κ v) := same v.κ v (hv.parameter.symm ▸ hv)
    simpa only [OT.BrokenBy, OT.advantage, agree (OT.allows_view _ _ _)] using breaks
  · obtain ⟨R, same⟩ := exists_reduction_of_circuits _ small circuits
    exact ⟨R, by rwa [funext same]⟩

end OTCombiners
