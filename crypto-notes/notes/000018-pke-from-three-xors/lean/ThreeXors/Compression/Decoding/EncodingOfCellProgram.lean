import ThreeXors.Compression.Decoding.StraightLineCellProgram
import ThreeXors.Compression.Encoding.BiasOfEncoding
import ThreeXors.Compression.Encoding.EncodingHidesInput

/-! # The encoding of a cell program

Part of the proof of Theorem 13.8. The encoding of a cell program P is that of its input v(P), with the randomness
sampled from uniform bits (`SeededWords.text`). By Lemma 13.4 and Theorem 13.5 it is thin, is biased toward the table of
P, and reveals no more than this table. Each of its entries has a small circuit. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys.W.Shape

variable {ι : Type} [Fintype ι] (P : Shape ι)

/-- One entry of T(v; μ, φ), from the entries of the inputs, guesses and multipliers at the same point. -/
def bodyAt (v μ φ : ι → F2) : F2 := μ P.out + ∑ w, φ w * (μ w + v w + P.gate μ w)

theorem body_apply {X : Type} (v μ φ : ι → Table X) (x : X → F2) :
    P.body v μ φ x = P.bodyAt (v · x) (μ · x) (φ · x) := by
  simp only [body, bodyAt, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, P.gate_apply]

/-- For r wires this costs O(r³) gates, since each quadratic form is written out in full. -/
theorem hasCirc_bodyAt : HasCirc (fun q : (ι → F2) × (ι → F2) × (ι → F2) => P.bodyAt q.1 q.2.1 q.2.2)
    (Fintype.card ι * (2 * Fintype.card ι ^ 2 + Fintype.card ι + 4) + 1) := by
  have gate (w : ι) : HasCirc (fun q : (ι → F2) × (ι → F2) × (ι → F2) => P.gate q.2.1 w) _ :=
    HasCirc.sum Finset.univ fun i _ => HasCirc.sum Finset.univ fun j _ =>
      IsProj.op (fun a b => P.coef w i j • (a * b)) (f := fun q : (ι → F2) × (ι → F2) × (ι → F2) => q.2.1 i)
        (g := fun q => q.2.1 j) (by fun_prop) (by fun_prop)
  refine (HasCirc.add (IsProj.hasCirc (s := 0) (by fun_prop)) (HasCirc.sum Finset.univ fun w _ =>
    HasCirc.mul (IsProj.hasCirc (s := 0) (by fun_prop))
      ((IsProj.op (· + ·) (by fun_prop) (by fun_prop)).add (gate w)))).mono (le_of_eq ?_)
  simp only [Finset.card_univ, len_F2]
  ring

end Pke.Keys.W.Shape

namespace Pke.Keys.W.NoiseSystem.Samplers

variable {X : Type} [Fintype X] [DecidableEq X] {B : NoiseSystem X} {ω σ : ℕ} (sam : B.Samplers ω σ) (ι : Type)
  [Fintype ι]

/-- The uniform bits from which the randomness of an encoding is sampled. -/
abbrev Raw : Type := ((ι → V sam.ng) × (ι → V sam.ng)) × (V sam.nm × B.Coins 0) × (V sam.nm × B.Coins 1)

variable {ι}

/-- Turns the bits into guesses, multipliers, and the arguments and coins of the two noises. -/
def sample (r : sam.Raw ι) : B.TextCoins ι :=
  ((fun w => sam.sg (r.1.1 w), fun w => sam.sg (r.1.2 w)), (sam.sm r.2.1.1, r.2.1.2), sam.sm r.2.2.1, r.2.2.2)

/-- The sampled randomness is uniform, because the samplers are linear and onto. -/
theorem law_sample : law (sam.sample (ι := ι)) = unif _ := by
  have g : (law fun (b : ι → V sam.ng) w => sam.sg (b w)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun (b : ι → V sam.ng) w => sam.sg (b w)) fun _ _ => funext fun _ => by simp)
      (Function.Surjective.piMap fun _ => sam.sg_surj)
  have m : law sam.sm = unif _ := law_of_surjective sam.sm.toAddMonoidHom sam.sm_surj
  exact law_pair_unif (law_pair_unif g fun _ => g) fun _ =>
    law_pair_unif (law_pair_unif m fun _ => law_id) fun _ => law_pair_unif m fun _ => law_id

/-- The cost of one entry of an encoding, if one entry of an input table costs `c`. -/
theorem hasCirc_text {α : Type} [Bits α] (P : Shape ι) {v : α → ι → Table X} {x : X → F2} {c : ℕ}
    (hv : ∀ w, HasCirc (fun a => v a w x) c) :
    HasCirc (fun p : α × sam.Raw ι => B.text P (v p.1) (sam.sample p.2) x)
      (Fintype.card ι * (2 * Fintype.card ι ^ 2 + Fintype.card ι + 4 + c + 2 * ω) + 2 * (ω + σ) + 3) := by
  have guess {f : α × sam.Raw ι → ι → V sam.ng} (hf : IsProj f) :
      HasCirc (fun p w => (sam.sg (f p w) : Table X) x) (Fintype.card ι * ω) :=
    HasCirc.pi_const fun w => (sam.sg_circ x).comp_proj ((IsProj.apply w).comp hf)
  have block (j : Fin 2) {f : α × sam.Raw ι → V sam.nm × B.Coins j} (hf : IsProj f) :
      HasCirc (fun p => B.blk j (sam.sm (f p).1) (f p).2 x) (σ + (0 + ω)) :=
    (sam.val_circ j x).comp (hf.snd.hasCirc.prodMk ((sam.sm_circ x).comp_proj hf.fst))
  have words : HasCirc (fun (p : α × sam.Raw ι) w => v p.1 w x) (Fintype.card ι * c) :=
    HasCirc.pi_const fun w => (hv w).comp_proj IsProj.id.fst
  refine ((((P.hasCirc_bodyAt.comp
    (words.prodMk ((guess IsProj.id.snd.fst.fst).prodMk (guess IsProj.id.snd.fst.snd)))).add
    (block 0 IsProj.id.snd.snd.fst)).add (block 1 IsProj.id.snd.snd.snd)).congr fun p => ?_).mono (le_of_eq ?_)
  · simp only [text, sample, Pi.add_apply, P.body_apply]
  · simp only [len_F2]
    ring

end Pke.Keys.W.NoiseSystem.Samplers

namespace Pke.Keys.W.SeededWords

variable {X W I Ω K K' A : Type} [Fintype X] [DecidableEq X] [Bits A] [Bits Ω] [Zero Ω] {B : NoiseSystem X} {β ε : ℝ}
  {ω σ S S' : ℕ} (Γ : SeededWords B.word W I K' A Ω ω) (sam : B.Samplers ω σ)

open Classical in
/-- The encoding of the cell program `P`, made from the uniform bits `ρ`. -/
noncomputable def text (α : A) (P : Cellwise W I Ω) (ρ : sam.Raw (Wire Γ.Pr)) : Table X :=
  B.text (cubicShape Γ.Pr) (Γ.words α P) (sam.sample ρ)

/-- With h products in the coins, the straight-line program has 10h + 12 wires. -/
theorem card_wire : Fintype.card (Wire Γ.Pr) = 10 * Fintype.card Γ.Pr + 12 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  ring

/-- The encoding of a cell program lies in U. -/
theorem text_mem (sp : B.Spaces) (k : K') (P : Cellwise W I Ω) (ρ : sam.Raw (Wire Γ.Pr)) :
    Γ.text sam (Γ.expand k) P ρ ∈ B.thin := NoiseSystem.text_mem sp (Γ.words_mem k P) _

/-- At each point the encoding is biased toward the table of the program. -/
theorem pr_text (sp : B.Spaces) (bias : B.Biased β) (hβ : 0 ≤ β) (α : A) (P : Cellwise W I Ω) (x : W × I) :
    1 / 2 + β ^ 2 / 2 ^ (Fintype.card (Wire Γ.Pr) + 3) ≤
      (unif _).pr fun ρ => Γ.text sam α P ρ (Γ.e.symm x) = P.table (Γ.coin α) x := by
  classical
  obtain ⟨t, run, out⟩ := Γ.exists_runs α P
  have := NoiseSystem.pr_text_eq sp bias hβ run (Γ.e.symm x)
  rw [out, ← sam.law_sample, pr_law] at this
  simpa only [text, Equiv.apply_symm_apply] using this

/-- Cell programs with the same table have encodings that are indistinguishable on the public set. -/
theorem text_indist [Bits K] {atom : Atom X K} (sp : B.Spaces) (sec : B.Secure atom S ε)
    (hS : S' + 2 ^ Fintype.card X ≤ S) (k : K') (P P' : Cellwise W I Ω)
    (same : P.table (Γ.coin (Γ.expand k)) = P'.table (Γ.coin (Γ.expand k))) :
    atom.Indist S' (7 * 2 ^ Fintype.card X * ε) (law (Γ.text sam (Γ.expand k) P))
      (law (Γ.text sam (Γ.expand k) P')) := by
  classical
  obtain ⟨t, run, out⟩ := Γ.exists_runs (Γ.expand k) P
  obtain ⟨t', run', out'⟩ := Γ.exists_runs (Γ.expand k) P'
  unfold text
  rw [law_comp sam.law_sample, law_comp sam.law_sample]
  exact NoiseSystem.text_indist sp sec hS (Γ.words_mem k P) (Γ.words_mem k P') run run' (by rw [out, out', same])

/-- The cost of computing one entry of the encoding from the cell program and the uniform bits. -/
theorem hasCirc_text [Finite W] [Finite I] {r : ℕ} (wires : Fintype.card (Wire Γ.Pr) = r) (x : X → F2) :
    HasCirc (fun p : (A × Cellwise W I Ω) × sam.Raw (Wire Γ.Pr) => Γ.text sam p.1.1 p.1.2 p.2 x)
      (r * (2 * r ^ 2 + r + 4 + (ω + 2) + 2 * ω) + 2 * (ω + σ) + 3) :=
  wires ▸ sam.hasCirc_text _ (v := fun p : A × _ => Γ.words p.1 p.2) (Γ.hasCirc_words · x)

end Pke.Keys.W.SeededWords
