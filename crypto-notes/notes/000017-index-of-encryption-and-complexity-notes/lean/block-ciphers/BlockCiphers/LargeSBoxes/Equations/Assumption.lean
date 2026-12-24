import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Background.Translation.SumsProgramsAndCircuits

/-! The assumption on CBC-MAC, restated for the circuits and probabilities that the proofs use. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke ThreeXors.Bridge ThreeXors.Split Classical

theorem io_lt {Ω : Type} [Fintype Ω] [Nonempty Ω] {l : List Ω} (hl : ThreeXors.Full l) (E : Ω → Prop) (h : ThreeXors.prob l E < 1 / 2) :
    (unif Ω).pr E < 1 / 2 := by
  rw [← ThreeXors.Bridge.prob_eq hl] at h
  rw [← Pke.prob_eq]
  have c : (((1 : ℚ) / 2 : ℚ) : ℝ) = 1 / 2 := by push_cast; rfl
  rw [← c]
  exact lt_of_not_ge fun g => absurd ((Rat.cast_le (K := ℝ)).1 g) (not_le_of_gt h)

theorem io_ow {u R M s : ℕ}
    (H : ∀ A : ThreeXors.Bits (Fin M × Option (Fin R) × Fin u) → ThreeXors.Bits (Word u × Fin u), ThreeXors.HasCircuit A s → ∃ S, IsPermutation S ∧
      ThreeXors.prob (ThreeXors.tuples (ThreeXors.tuples (ThreeXors.bits u) R) M) (fun x =>
        let T : Word u → Word u := fun a t => A (fun (i, r, t) => r.elim (cbcTag S (x i)) (x i) t) (a, t)
        IsPermutation T ∧ ∀ i, cbcTag T (x i) = cbcTag S (x i)) < 1 / 2) : HardToFit u R M s := fun C hC => by
  let uu (z : Fin M × Option (Fin R) × Fin u → F2) : (Fin M → Fin R → V u) × (Fin M → V u) :=
    (fun i r t => z (i, some r, t), fun i t => z (i, none, t))
  have hun : IsProj uu := by unfold uu; fun_prop
  have pj : IsProj fun (x : SBox u) (q : V u × Fin u) => x q.1 q.2 := by fun_prop
  obtain ⟨S, p, w⟩ := H (fun z q => C (uu z) q.1 q.2) ((circ_iff (κ := V u × Fin u)).2 (pj.comp_circ (hC.comp_proj hun)))
  refine ⟨S, fun a b e => p a b e, ?_⟩
  have b := io_lt (Ω := Fin M → Fin R → V u) (((ThreeXors.full_bits u).tuples R).tuples M) _ w
  exact lt_of_le_of_lt (Law.pr_mono _ fun x h => ⟨fun a b e => h.1 e, h.2⟩) b

theorem assumptionStep : AssumptionStep := fun R ρ L ⟨N, H⟩ => ⟨N, fun u hu j hj => io_ow (H u hu j hj)⟩

end BlockCiphers.LargeSBoxes
