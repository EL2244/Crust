import ThreeXors.Background.Library
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.Compression.Encoding.NoiseSystemRequirements

/-! A function has a circuit of a given size in the sense of the working definitions exactly if it has one in the
sense of the library (`circ_iff`). The two notions of indistinguishability agree as well (`ind_iff`). -/

open scoped Classical

noncomputable section
namespace ThreeXors.Split
open ThreeXors ThreeXors.Bridge Filter Pke Pke.Keys

theorem snoc_cast {α : Type} {s : Nat} (g : Fin s → α) (v : α) (j : Fin s) : snoc g v j.castSucc = g j := dite_eq_left j.2
theorem snoc_last {α : Type} {s : Nat} (g : Fin s → α) (v : α) : snoc g v (Fin.last s) = v := dite_eq_right (Nat.lt_irrefl _)

/-- The string x followed by the constant 1, which turns an affine form into a linear one. -/
def snc {m : Nat} (x : V m) : V (m + 1) := snoc x 1
theorem snc_cast {m : Nat} (x : V m) (j : Fin m) : snc x j.castSucc = x j := snoc_cast ..
theorem snc_last {m : Nat} (x : V m) : snc x (Fin.last m) = 1 := snoc_last ..

/-- A working circuit is a library circuit of the same size with the same values at its gates. -/
theorem exists_library_circuit {ι : Type} {s : Nat} (C : Circuit ι s) :
    ∃ D : Notions.Circuit ι s, ∀ x, C.gates x = D.gates x := by
  induction C with
  | nil => exact ⟨.nil, fun _ => funext nofun⟩
  | gate C op a b ih =>
    obtain ⟨D, h⟩ := ih
    refine ⟨.gate D op a b, fun x => ?_⟩
    rw [Circuit.gates, snoc_eq, wire_val_eq, wire_val_eq, h]; rfl

/-- A map has the same circuit size in the working definitions and in the library. -/
theorem circ_iff {ι κ : Type} [_root_.Finite ι] [_root_.Finite κ] {f : (ι → F2) → κ → F2} {S : Nat} :
    ThreeXors.HasCircuit (ι := ι) (κ := κ) f S ↔ HasCirc f S := by
  refine ⟨fun ⟨s, hs, C, out, h⟩ => hasCircuit_iff.1 ?_, fun h => hasCircuit (hasCircuit_iff.2 h)⟩
  obtain ⟨D, e⟩ := exists_library_circuit C
  exact ⟨s, hs, D, out, fun x k => (h x k).trans ((wire_val_eq _ _ _).trans
    (congrArg (fun g => Notions.Wire.val x g (out k)) (e x)))⟩

/-- Indistinguishability at S in the working definitions, over full lists of coins, is indistinguishability with size S
and advantage 1/S. Only other papers use this. -/
theorem ind_iff {Ω Ω' κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] [_root_.Finite κ] {l : List Ω}
    {l' : List Ω'} (hl : Full l) (hl' : Full l') {X : Ω → κ → F2} {Y : Ω' → κ → F2} {S : Nat} :
    ThreeXors.Indistinguishable (κ := κ) l X l' Y S ↔ law X ≈[S, 1 / S] law Y := by
  rw [← indistinguishable_iff]
  have close (A : (κ → F2) → Unit → F2) : Close (prob l fun ω => @Eq (Fin 2) (A (X ω) ()) 1)
      (prob l' fun ω => @Eq (Fin 2) (A (Y ω) ()) 1) S ↔
      |Notions.prob (fun ω => A (X ω) = 1) - Notions.prob fun ω => A (Y ω) = 1| ≤ 1 / (S : ℚ) := by
    rw [close_iff, prob_eq hl, prob_eq hl']
    simp only [unit_iff]
  exact ⟨fun h A hA => (close A).1 (h A (hasCircuit hA)),
    fun h A hA => (close A).2 (h A (hasCircuit_iff.2 (circ_iff.1 hA)))⟩

/-- A sum of products of tables is evaluated point by point. -/
theorem table_apply {X I P : Type} [Fintype I] [Fintype P] (H : I → P → Keys.Table X) (x : X → F2) :
    (∑ ι, ∏ v, H ι v) x = ∑ ι, ∏ v, H ι v x := by simp only [Finset.sum_apply, Finset.prod_apply]

end ThreeXors.Split
