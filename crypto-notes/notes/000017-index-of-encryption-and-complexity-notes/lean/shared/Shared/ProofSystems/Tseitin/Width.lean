import Shared.ProofSystems.Tseitin.Basic
import Shared.ProofSystems.Resolution.Width
import Shared.ProofSystems.Resolution.WidthFromExpansion
/-!
# Tseitin formulas on expanders need linear width

The constraints are the vertices. An edge that leaves a set of vertices can repair its one end inside the set, so edge
expansion is what the argument of Ben-Sasson and Wigderson asks for.
-/
namespace ProofSystems.Tseitin
open Finset Resolution
variable {V E : Type} [Fintype E] [DecidableEq E] {G : Multigraph V E} {charge : V → ZMod 2}

theorem holdsAt_update {u : V} {e : E} (he : e ∉ G.cut {u}) (x : E → Bool) (b : Bool) :
    HoldsAt G charge u (Function.update x e b) ↔ HoldsAt G charge u x := by
  rw [HoldsAt, HoldsAt, filter_congr (q := fun e => x e = true)]
  exact fun f hf => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hf he)]

theorem exists_holdsAt_update {u : V} {e : E} (he : e ∈ G.cut {u}) (x : E → Bool) :
    ∃ b, HoldsAt G charge u (Function.update x e b) := by
  have solve : ∀ s c : ZMod 2, ∃ b : Bool, (if b then 1 else 0) + s = c := by decide
  obtain ⟨b, hb⟩ := solve (∑ f ∈ (G.cut {u}).erase e, if x f then 1 else 0) (charge u)
  refine ⟨b, ?_⟩
  rw [HoldsAt, ← hb, ← sum_boole, ← add_sum_erase _ _ he, Function.update_self]
  congr 1
  exact sum_congr rfl fun f hf => by rw [Function.update_of_ne (ne_of_mem_erase hf)]

theorem repairs_of_mem_cut {R : Finset V} {e : E} (he : e ∈ G.cut R) : Repairs (HoldsAt G charge) R e := by
  obtain ⟨u, hu, only⟩ : ∃ u ∈ R, ∀ v ∈ R, e ∈ G.cut {v} ↔ v = u := by
    have he : G.tail e ∈ R ↔ G.head e ∉ R := by simpa [Multigraph.cut] using he
    simp only [mem_cut_singleton]
    by_cases h : G.tail e ∈ R
    · exact ⟨G.tail e, h, by grind⟩
    · exact ⟨G.head e, by grind, by grind⟩
  refine ⟨u, hu, fun x hx => (exists_holdsAt_update (charge := charge) ((only u hu).2 rfl) x).imp fun b hb v hv => ?_⟩
  by_cases h : v = u
  · exact h ▸ hb
  · exact (holdsAt_update (mt (only v hv).1 h) x b).2 (hx v hv h)

variable [Fintype V] {h : ℝ}

/-- On a graph with `n ≥ 2` vertices and edge expansion `h`, every resolution refutation has width more than `h n / 4`. -/
theorem exists_wide_line (hh : 0 < h) (hG : G.IsEdgeExpander h) (hV : 2 ≤ Fintype.card V) {lines : CNF E}
    (refutes : Refutation (formula G charge) lines) : ∃ C ∈ lines, h * Fintype.card V / 4 < C.length := by
  have hV : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  obtain ⟨C, hC, wide⟩ := exists_wide_line_of_constraints (HoldsAt G charge) univ (r := Fintype.card V / 2) (by linarith) hh
    (fun C hC => (mem_formula.1 hC).imp fun u hu => ⟨mem_univ u, fun x hx => holds_clausesAt.2 hx C hu⟩)
    (fun R _ hR => by
      have half : (2 * R.card : ℝ) ≤ Fintype.card V := by linarith
      exact ⟨G.cut R, hG R (by exact_mod_cast half), fun e => repairs_of_mem_cut⟩)
    refutes
  exact ⟨C, hC, by linarith⟩

theorem not_narrow (hh : 0 < h) (hG : G.IsEdgeExpander h) (hV : 2 ≤ Fintype.card V) {w : ℕ}
    (hw : w ≤ h * Fintype.card V / 4) : ¬∃ lines, Refutation (formula G charge) lines ∧ lines.WidthAtMost w := by
  rintro ⟨lines, refutes, narrow⟩
  obtain ⟨C, hC, wide⟩ := exists_wide_line hh hG hV refutes
  exact not_lt.2 ((Nat.cast_le.2 (narrow C hC)).trans hw) wide

/-- The contradiction can be hidden from anyone who remembers at most `h n / 4` edges. -/
theorem consistent (hh : 0 < h) (hG : G.IsEdgeExpander h) (hV : 2 ≤ Fintype.card V) {t : ℕ}
    (ht : t ≤ h * Fintype.card V / 4) : (formula G charge).Consistent t :=
  consistent_of_not_narrow (not_narrow hh hG hV ht)

end ProofSystems.Tseitin
