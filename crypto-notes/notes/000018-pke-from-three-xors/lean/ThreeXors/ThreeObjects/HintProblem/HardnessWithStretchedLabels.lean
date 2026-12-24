import ThreeXors.Background.Circuits.IteratingOneBitStretch
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters

/-! # Lengthening the labels

Lemma 16.5. The labels of the hint problem are as long as the string of hidden bits, and those made from Goldreich's
function are shorter. So every label is run through a generator with a public index. The selected label is still a known
function of the hidden bits, and the other one still looks uniform. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace Pke.LookupMatrices
open Pke.Keys

/-! ## A generator with many outputs -/

open LongLabels in
/-- **Lemma 16.5(a).** A generator that doubles l bits gives one with N outputs, at N times the size and advantage. Keep
l + 1 of its outputs, emit one of them, and use the others as the next seed. -/
theorem long_generator_of_doubling {l N T s s' : ℕ} {ε : ℝ} (pos : 0 < l) (h : LongLabels.Gen l (2 * l) T s ε)
    (hs : s' + N * T ≤ s) : LongLabels.Gen l N (N * T) s' (N * ε) := by
  obtain ⟨W, _, _, _, G, short, hG, secure⟩ := h
  have oneBit := Pseudorandom.map_proj secure (f := fun q : W × V (2 * l) => (q.1, stateAndBit pos q.2))
    (.prodMk IsProj.id.fst ((isProj_stateAndBit pos).comp IsProj.id.snd))
    (law_pair_unif law_id fun _ => law_stateAndBit pos)
  exact gen_of_one_bit_stretch short ((isProj_stateAndBit pos).comp_circ hG) oneBit N hs

/-! ## Running the labels through the generator -/

/-- Lemma 12.43(d) in terms of `Solved`: a solver for the hint problem solves every generalized hint problem that fits
into it. -/
theorem solved_of_hint_solver {R : Type} [Bits R] {v N T s Z : ℕ} {φ : R × V v → Fin v → V N}
    (solved : Notions.HintSolved N s Z) (hφ : HasCirc φ T) (hv : v ≤ N) (hs : T + len R ≤ s) (i₀ : Fin v) :
    Solved φ i₀ Z (1 / Z) := by
  obtain ⟨Ω, _, _, A, hA, errs⟩ :=
    Kdm.Coord.Finds.of_hintSolved solved (g := fun ρ c => φ (ρ, c)) hφ (by simpa using hv) hs i₀
  simp only [ne_eq, Law.pr_not, Kdm.Coord.plant_two] at errs
  exact ⟨Ω, inferInstance, inferInstance, A, hA, fun ρ c => by linarith [errs ρ c]⟩

section Stretch
variable {W : Type} {r v l N S T s s' Z : ℕ} {ε η : ℝ}

/-- The selected labels of f, each run through the generator G. Its public index becomes a part of the parameter. -/
def stretchedLabels (G : W × V l → V N) (f : V r × V v → Fin v → V l) : (W × V r) × V v → Fin v → V N
  | ((ω, ρ), c), a => G (ω, f (ρ, c) a)

/-- The reduction for the public index ω. It runs both labels of every hidden bit through the generator. -/
def stretchedInstance (G : W × V l → V N) (ω : W) : V r × (Fin v → F2 → V l) → (W × V r) × (Fin v → F2 → V N)
  | (ρ, Y) => ((ω, ρ), fun a b => G (ω, Y a b))

variable [Bits W] {G : W × V l → V N} {f : V r × V v → Fin v → V l}

/-- The long labels take one evaluation of the generator for each hidden bit. -/
theorem hasCirc_stretchedLabels (hG : HasCirc G T) (hf : HasCirc f S) : HasCirc (stretchedLabels G f) (S + v * T) := by
  have short : HasCirc (fun p : (W × V r) × V v => f (p.1.2, p.2)) S := hf.comp_proj (by fun_prop)
  have long (a : Fin v) : HasCirc (fun q : ((W × V r) × V v) × (Fin v → V l) => G (q.1.1.1, q.2 a)) T :=
    hG.comp_proj (by fun_prop)
  exact (short.share (.pi_const long)).mono (by simp)

/-- The reduction takes two. -/
theorem hasCirc_stretchedInstance (hG : HasCirc G T) (ω : W) :
    HasCirc (stretchedInstance (r := r) (v := v) G ω) (v * (2 * T)) := by
  have parameter : HasCirc (fun p : V r × (Fin v → F2 → V l) => (ω, p.1)) 0 := IsProj.hasCirc (by fun_prop)
  have label (a : Fin v) (b : F2) : HasCirc (fun p : V r × (Fin v → F2 → V l) => G (ω, p.2 a b)) T :=
    hG.comp_proj (by fun_prop)
  exact (parameter.prodMk (.pi_const fun a => .pi_const (label a))).mono (by simp)

/-- The reduction turns the instance of f at (ρ, c) into something that looks like an instance with long labels, for a
uniform public index and the same hidden bits. -/
theorem stretchedInstance_indist [Finite W] [Nonempty W] (hG : HasCirc G T)
    (secure : Pseudorandom s ε fun q : W × V l => (q.1, G q)) (hs : s' + (2 * s' + 1) * T ≤ s) (hZ : Z + v * T ≤ s')
    (ρ : V r) (c : V v) :
    (law fun p : W × (Fin v → F2 → V l) => stretchedInstance G p.1 (ρ, plant₂ (f (ρ, c)) c p.2))
      ≈[Z, (v * 2 : ℕ) * ε]
    law fun p : W × (Fin v → F2 → V N) => ((p.1, ρ), plant₂ (stretchedLabels G f ((p.1, ρ), c)) c p.2) := by
  -- The outputs on 2v independent seeds look uniform, although they share their public index.
  have matrix := Pseudorandom.shared (ι := Fin v × F2) (P := fun ω seed => G (ω, seed)) secure
    (fun seed => (hG.comp_proj (by fun_prop)).localCirc) hs
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at matrix
  -- Writing the selected labels over half of them takes v evaluations of the generator.
  let plant (q : W × (Fin v × F2 → V N)) : (W × V r) × (Fin v → F2 → V N) :=
    ((q.1, ρ), plant₂ (stretchedLabels G f ((q.1, ρ), c)) c fun a b => q.2 (a, b))
  have selected (a : Fin v) : HasCirc (fun q : W × (Fin v × F2 → V N) => G (q.1, f (ρ, c) a)) T :=
    hG.comp_proj (by fun_prop)
  have overwrite : HasCirc (fun q : (W × (Fin v × F2 → V N)) × (Fin v → V N) =>
      ((q.1.1, ρ), plant₂ q.2 c fun a b => q.1.2 (a, b))) 0 := IsProj.hasCirc (by fun_prop)
  have planted := matrix.coins_circ (X := plant) (((HasCirc.pi_const selected).share overwrite).mono (by simp)) hZ
  -- Planting after the generator is the same as planting before it.
  let uncurry (P : Type) := (Equiv.refl W).prodCongr (Equiv.curry (Fin v) F2 P).symm
  rw [← law_equiv (uncurry (V l)), ← law_equiv (uncurry (V N)) plant] at planted
  have commutes (p : W × (Fin v → F2 → V l)) :
      stretchedInstance G p.1 (ρ, plant₂ (f (ρ, c)) c p.2) = plant (p.1, fun i => G (p.1, p.2 i.1 i.2)) :=
    Prod.ext rfl (funext₂ (apply_plant₂ (fun seed => G (p.1, seed)) _ _ _))
  rwa [law_congr commutes]

end Stretch

/-- A form of **Lemma 16.5(b).** Let f compute labels of l bits for v ≤ N hidden bits, with a hard generalized hint
problem, and let a generator stretch l bits to N. Then the hint problem with N hidden bits is hard. A solver for it
would solve the problem of f followed by the generator, and so that of f, by applying the generator to every entry of
the matrix. The advantage falls by ε for each of the 2v entries. -/
theorem hint_hard_of_short_labels {r v l N S T s s' Z Z' : ℕ} {ε η : ℝ} {f : V r × V v → Fin v → V l} {i₀ : Fin v}
    (hf : HasCirc f S) (G : LongLabels.Gen l N T s ε) (hv : v ≤ N) (size : S + v * T + (T + r) ≤ N ^ 3)
    (hs : s' + (2 * s' + 1) * T ≤ s) (hZ : Z + v * T ≤ s') (hZ' : Z + v * (2 * T) ≤ Z')
    (hη : η + (v * 2 : ℕ) * ε ≤ 1 / Z) (hard : ¬Solved f i₀ Z' η) : ¬Notions.HintSolved N (N ^ 3) Z := by
  intro solved
  obtain ⟨W, _, _, _, G, short, hG, secure⟩ := G
  have longSolved : Solved (stretchedLabels G f) i₀ Z (1 / Z) :=
    solved_of_hint_solver solved (hasCirc_stretchedLabels hG hf) hv (le_trans (by simpa using short) size) i₀
  have shortSolved : Solved f i₀ (Z + v * (2 * T)) (1 / Z - (v * 2 : ℕ) * ε) :=
    longSolved.of_reduction le_rfl (hasCirc_stretchedInstance hG)
      fun ρ c => ⟨fun ω : W => ((ω, ρ), c), fun _ => rfl, stretchedInstance_indist hG secure hs hZ ρ c⟩
  exact hard (shortSolved.mono hZ' (by linarith))

end Pke.LookupMatrices
