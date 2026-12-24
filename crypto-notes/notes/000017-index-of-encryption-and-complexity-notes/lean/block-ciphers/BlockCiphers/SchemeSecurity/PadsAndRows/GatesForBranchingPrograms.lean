import ThreeXors.IndependentFactors.ShallowCircuit.FamiliesOfAffineForms
import Foundations.Program.Closure

/-! Branching programs that read a parameter, a point and the hidden bits are evaluated at all points at once by a
circuit on tables (`Wiring`) without scalar gates (`exists_wiring_programs`). Each node and each edge gets one gate,
and the coefficients are affine in the parameter. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

open Wiring

variable {X V Car R : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Car] [Bits R] (win : Car → Finset X)

/-- Every node and every edge of a program gets a gate. An edge label is the sum of an affine function of the
parameter and the point, which serves as a coefficient, and an affine function of the hidden bits; the gate
of the edge multiplies the value at the first node of the edge by the latter. -/
theorem exists_wiring_programs {f : Car → (R × (X → F2)) × (V → F2) → F2} {B : ℕ} (hf : ∀ i, HasProg (f i) B) :
    ∃ (w : Wiring Car) (κ : R → w.Coef X V), (∀ γ, w.item γ ≠ none) ∧
      Fintype.card w.Gate ≤ Fintype.card Car * (B + 2) ^ 2 ∧ IsAffine κ ∧
      ∀ ρ c, ∃ val, Wiring.Runs win (κ ρ) c val fun i x => f i ((ρ, zeroOn (win i) x), c) := by
  classical
  choose A hA eq using fun i => hasProg_iff_pathSum.1 (hf i)
  choose A₁ A₂ h₁ h₂ split using fun i u v => (hA i u v).exists_add
  let w : Wiring Car :=
    { Gate := Car × (Fin (B + 1) ⊕ Fin (B + 1) × Fin (B + 1))
      rank γ := γ.2.elim (fun v => 2 * v.1) fun e => 2 * e.1.1 + 1
      item γ := some γ.1 }
  let node (s : R × (V → F2)) (i v) : Table X := fun x =>
    nodeSum (fun u v => A i u v ((s.1, zeroOn (win i) x), s.2)) v
  let val (s : R × (V → F2)) : w.Wire V → Table X := Sum.elim (fun p _ => s.2 p.1 * s.2 p.2) fun γ =>
    γ.2.elim (node s γ.1) fun e => node s γ.1 e.1 * fun _ => A₂ γ.1 e.1 e.2 s.2
  have formed_node (i) (v : Fin (B + 1)) : (fun s => node s i v) ∈ formed win Prod.fst val (some i) (2 * v : ℕ) := by
    by_cases hv : v = 0
    · convert one_mem_formed using 1
      funext s x
      simp [node, hv]
    have term (u) (hu : u ∈ Finset.Iio v) : (fun s => (fun x => A₁ i u v (s.1, zeroOn (win i) x)) * node s i u) +
        (fun s => node s i u * fun _ => A₂ i u v s.2) ∈ formed win Prod.fst val (some i) (2 * v : ℕ) :=
      have lt : u < v := Finset.mem_Iio.1 hu
      add_mem
        (mul_gate_mem_formed (w := w) (γ := (i, .inl u)) (g := fun ρ x => A₁ i u v (ρ, zeroOn (win i) x))
          (.pi fun _ => (h₁ i u v).comp (by fun_prop))
          (fun ρ => Bl.mono (Bl.comp_zeroOn (W := ∅) (f := fun y => A₁ i u v (ρ, y)) (by simp) _)
            Finset.subset_union_left)
          rfl (ENat.natCast_lt_natCast.2 (show 2 * u.1 < 2 * v.1 by omega)))
        (gate_mem_formed (w := w) (γ := (i, .inr (u, v))) rfl
          (ENat.natCast_lt_natCast.2 (show 2 * u.1 + 1 < 2 * v.1 by omega)))
    convert sum_mem term using 1
    funext s x
    simp only [node, nodeSum_of_ne _ hv, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [split, mul_add, mul_comm]
  obtain ⟨κ, hκ, runs⟩ := exists_coef (win := win) (π := Prod.fst) (val := val) (c := Prod.snd)
    (out := fun s i => node s i (Fin.last B)) (fun _ _ => rfl)
    (by
      rintro ⟨i, v | ⟨u, v⟩⟩
      · exact ⟨_, formed_node i v, _, one_mem_formed, fun s => (mul_one _).symm⟩
      · exact ⟨_, gate_mem_formed (w := w) (γ := (i, .inl u)) rfl (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self _)), _,
          affine_mem_formed (c := Prod.snd) (fun _ _ => rfl) ((h₂ i u v).comp (f := Prod.snd) (by fun_prop)),
          fun _ => rfl⟩)
    fun i => formed_mono le_top (formed_node i _)
  refine ⟨w, κ, fun _ => nofun, ?_, hκ, fun ρ c => ⟨val (ρ, c), by simp only [eq]; exact runs (ρ, c)⟩⟩
  have : Fintype.card w.Gate = Fintype.card Car * ((B + 1) + (B + 1) * (B + 1)) := by simp [w]
  exact this.trans_le (Nat.mul_le_mul_left _ (by nlinarith))

end Pke.Keys
