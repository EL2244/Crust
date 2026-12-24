import WorstCaseLpn.Background.Noise
import WorstCaseLpn.Labels.Instances

/-! # Noisy labels encrypt clean ones (Section 3.2, and Step 3 of Section 8.3)

Suppose that the key computes its active labels only up to noise. Draw new, uniform labels, and encrypt each of their bits many
times under the corresponding noisy label. The key decrypts the active ones by majority, and the inactive ones are hidden
perfectly. -/

noncomputable section
namespace WorstCaseLpn.Labels
open Complexity Cryptography

variable {R V Slot Λ K : Type} [Fintype V] [Fintype Slot] [Fintype Λ] [Fintype K] {S s : ℕ} {p δ : ℝ}

/-- Draw a public string, a key and its noisy active labels, and complete them with uniform inactive labels. -/
def noisyPlanted (draw : Law (R × (V → F2) × (V × Slot → F2))) : Law ((R × (V × Slot → F2 → F2)) × (V → F2)) :=
  draw.bind fun q => (unif (V × Slot → F2)).map fun inactive => ((q.1, labels (fun ι => q.2.1 ι.1) q.2.2 inactive), q.2.1)

variable (φ : R × (V → F2) → V × Λ × K → F2) (draw : Law (R × (V → F2) × (V × Λ × K → F2)))

/-- For each bit `Λ` of each clean label, `φ` gets most of its `K` noisy bits right. -/
def MostlyRight (q : R × (V → F2) × (V × Λ × K → F2)) : Prop :=
  ∀ v l, Minority fun t => q.2.2 (v, l, t) + φ (q.1, q.2.1) (v, l, t)

/-- The new public string includes the ciphertexts. Those of the inactive labels are simply uniform. -/
def withCiphertexts : Law ((R × (V × Λ × K → F2 → F2)) × (V → F2)) :=
  draw.bind fun q => (unif (V → Λ → F2)).bind fun active => (unif (V × Λ × K → F2)).map fun others =>
    ((q.1, labels (fun ι => q.2.1 ι.1) (fun ι => active ι.1 ι.2.1 + q.2.2 ι) others), q.2.1)

/-- The new active labels. -/
def decrypt (q : (R × (V × Λ × K → F2 → F2)) × (V → F2)) (v : V) (l : Λ) : F2 :=
  majority fun t => q.1.2 (v, l, t) (q.2 v) + φ (q.1.1, q.2) (v, l, t)

/-- What a reduction does with a noisy instance, given the clean labels `Y`. -/
def encrypt (Y : V → F2 → Λ → F2) (noisy : R × (V × Λ × K → F2 → F2)) : (R × (V × Λ × K → F2 → F2)) × (V → F2 → Λ → F2) :=
  ((noisy.1, (fun ι b => Y ι.1 b ι.2.1) + noisy.2), Y)

/-- Unless a majority is wrong, this gives exactly an instance of the new problem. -/
theorem planted_close : Close (draw.pr (¬MostlyRight φ ·)) (planted (decrypt φ) (withCiphertexts draw))
    ((unif _).bind fun Y => (noisyPlanted draw).map fun q => (encrypt Y q.1, q.2)) := by
  simp only [planted, withCiphertexts, noisyPlanted, Law.bind_bind, Law.bind_map, Law.bind_comm _ draw]
  refine Close.of_bad draw fun ⟨ρ, c, noisy⟩ right => Law.ext' fun F => ?_
  have order : unif (V → F2 → Λ → F2) = (unif _).bind fun active => (unif _).map (labels c active) := by
    rw [unif_fun V, unif_fun V, unif_fun F2, labels_iid]
  simp only [order, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun active => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun inactive => ?_)
  rw [← ex_unif_comp (law_add_left fun ι : V × Λ × K => inactive ι.1 ι.2.1)]
  refine Law.ex_congr _ fun others => congrArg₂ (fun ct Y => F (((ρ, ct), labels c Y inactive), c)) ?_ ?_
  · funext ι b
    by_cases selected : b = c ι.1 <;> simp [labels, selected]
  · funext v l
    simpa only [decrypt, labels, ite_true, add_assoc] using (not_not.1 right v l).majority_eq (active v l)

variable [Bits R] {φ draw}

theorem clean_labels_hide_key (hard : Unpredictable (noisyPlanted draw) (S + len (V × Λ × K → F2 → F2)) p)
    (right : draw.pr (¬MostlyRight φ ·) ≤ δ) : Unpredictable (planted (decrypt φ) (withCiphertexts draw)) S (p + δ) := by
  have small (Y : V → F2 → Λ → F2) : HasCirc (encrypt (R := R) (K := K) Y) _ :=
    ((IsProj.id.fst.hasCirc (s := 0)).prodMk (((IsProj.const _).hasCirc (s := 0)).add (IsProj.id.snd.hasCirc (s := 0)))).prodMk
      ((IsProj.const Y).hasCirc (s := 0))
  have encrypted := unpredictable_bind (unif (V → F2 → Λ → F2)) fun Y _ =>
    unpredictable_map (S := S) (g := fun c => c) hard (small Y) (IsProj.id.hasCirc (s := 0)) (fun _ => rfl) (by omega)
  exact fun A hA => ((planted_close φ draw).pr_le _).trans (add_le_add (encrypted A hA) right)

theorem hasCirc_decrypt {m : ℕ} (small : HasCirc φ s) (hK : Fintype.card K ≤ m) :
    HasCirc (decrypt φ) (Fintype.card V * (Fintype.card Λ * (m * (s + 7) + (m + 2) ^ 3))) :=
  .pi_const fun v => .pi_const fun l => hasCirc_majority_of (fun t =>
    ((HasCirc.lookup (s := 0) (t := 0) (T := fun q : (R × (V × Λ × K → F2 → F2)) × (V → F2) => q.1.2 (v, l, t))
      (a := fun q => q.2 v) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))).op (· + ·)
        ((IsProj.apply (v, l, t)).comp_circ (small.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)))).mono
          (by simp only [ZMod.card, len_F2]; omega)) hK

end WorstCaseLpn.Labels
