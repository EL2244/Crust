import BlockCiphers.SchemeSecurity.PadsAndRows.GatesForBranchingPrograms
import BlockCiphers.SchemeSecurity.PadsAndRows.MasksUnderLabelPairs
import BlockCiphers.SchemeSecurity.PadsAndRows.TableEncryptionStatements
import Foundations.Math.Sizes

/-! A pseudorandom function with a small branching program encrypts tables under pairs of labels so that a circuit
without scalar gates recovers the selected tables (`carryProgramsStatement`). Each table is the mask under two
labels (`pairPad`), made blind to its window, and the circuit evaluates the branching program of the selected mask.
-/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- For an item, the tables are the pads under the labels of its two bits, read on its window. The program is
the one for the live pad, and the idle labels do not affect the values of its wires. -/
theorem carryProgramsStatement : CarryProgramsStatement := by
  classical
  refine ⟨30, fun {X V Car R _ _ _ _ lam a B B' e y Z s s' ε φ G} win pair hφ hG secure hCar ha hy hZ hs => ?_⟩
  obtain ⟨ad, had, inj⟩ := exists_address Car (((F2 × F2) × F2) × (X → F2)) (a := a) hCar (by simp; omega)
  obtain ⟨w, κ, items, gates, affine, runs⟩ := exists_wiring_programs win (hasProg_pairPad hφ hG hy pair had)
  let window (T : Car → F2 × F2 → Table X) : Car → F2 × F2 → Table X := fun i b x => T i b (zeroOn (win i) x)
  refine ⟨w, items, gates, Unit, inferInstance, inferInstance, fun _ p => (κ p.1, window (pairPad G pair ad p.2)),
    fun _ => ?_, fun ρ c => ?_⟩
  · have coef := (affine.hasCirc.comp_proj (IsProj.id (α := R × (V → F2 → Pke.V lam))).fst)
    have pads : HasCirc (fun p : R × (V → F2 → Pke.V lam) => window (pairPad G pair ad p.2)) _ :=
      .pi_const fun i => .pi_const fun b => .pi_const fun x =>
        (hasCirc_pairPad hG (y := y) (by omega) pair i b _).comp_proj IsProj.id.snd
    refine (coef.prodMk pads).mono ?_
    have := Nat.two_pow_pos (Fintype.card X)
    have two : 2 ≤ Z := by omega
    have : 2 ^ Fintype.card X ≤ Z := by omega
    have : Fintype.card Car ≤ Z := by omega
    have : Fintype.card V ≤ Z := by omega
    have : len R ≤ Z := by omega
    have : y ≤ Z := by omega
    have : Fintype.card w.Gate ≤ Z ^ 11 := gates.trans (by monomial_bound two)
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, ZMod.card]
    monomial_bound two
  obtain ⟨val, run⟩ := runs ρ c
  refine ⟨fun _ => val, Unit, inferInstance, inferInstance, fun _ => κ ρ, fun _ => val, fun _ => _, fun _ => ⟨_, run⟩,
    fun _ => run, Indist.law_prod fun _ => ?_⟩
  -- the view is obtained from the pads by a projection
  have view := (pairPad_indist secure hs pair inj (φ (ρ, c)) c).map_proj (f := fun T => (val, κ ρ, window T))
    (by fun_prop)
  have idle := law_pi_congr fun i => law_pi_congr fun _ : F2 × F2 => law_comp_zeroOn (win i)
  rw [← law_comp_congr idle fun T => (val, κ ρ, plantPair pair c _ T)]
  refine view.trans (.of_eq (law_congr fun u => ?_)) |>.mono le_rfl (add_zero _).le
  refine congrArg (fun T => (val, κ ρ, T)) (funext₂ fun i b => ?_)
  by_cases h : b = (c (pair i).1, c (pair i).2) <;> simp [window, plantPair, h]

end Pke.Keys
