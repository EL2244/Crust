import ShallowCiphers.CircularSecurity.ExtraBit
import ShallowCiphers.Definitions.OtherHypotheses

/-! # The generalized hint problem from a hinting generator (Lemma 9.17)

The hidden bits are the seed and one more bit, whose label is the generator's first block. An instance is then what the
attacker of the generator sees, with that block placed beside a uniform string. So it looks uniform, whatever the extra bit
is. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Function

variable {p m Z : ℕ} {G : Str p × Str m → Str m × (Fin m → Str m)}

/-- The parameter holds the public coins. -/
def hintingLabels (G : Str p × Str m → Str m × (Fin m → Str m)) (z : Str p × Str (m + 1)) : Fin (m + 1) → Str m :=
  Fin.cons (G (z.1, Fin.tail z.2)).1 (G (z.1, Fin.tail z.2)).2

theorem hasCirc_hintingLabels {T : ℕ} (size : HasCirc G T) : HasCirc (hintingLabels G) T :=
  (IsProj.id.fst.cons IsProj.id.snd).comp_circ (size.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.tail))

/-- Adds a row for the extra bit, with the first block at the place b. -/
def addRow (b : F2) (row : F2 → Str m) (y : Str p × Str m × (Fin m → F2 → Str m)) : Str p × (Fin (m + 1) → F2 → Str m) :=
  (y.1, Fin.cons (update row b y.2.1) y.2.2)

/-- It only forgets one entry of the row, so it takes uniform strings to a uniform instance. -/
theorem addRow_uniform (b : F2) : ((unif (F2 → Str m)).bind fun row => (unif _).map (addRow (p := p) b row)) = unif _ := by
  refine (law_prod fun ω => addRow b ω.1 ω.2).symm.trans <|
    law_fst_of_bijective (e := fun ω : (F2 → Str m) × _ => (addRow b ω.1 ω.2, ω.1 b)) <| bijective_iff_has_inverse.2
      ⟨fun ((w, Y), forgotten) => (update (Y 0) b forgotten, w, Y 0 b, Fin.tail Y), fun _ => ?_, fun _ => ?_⟩ <;>
    simp [addRow]

theorem IsHinting.hides (secure : IsHinting G Z) {η : ℝ} (solved : HintSolved (hintingLabels G) 0 Z η) : η ≤ 1 / Z := by
  refine solved.advantage_le (unif (Str p × Str m)) Prod.fst Prod.snd (unif _) fun b => ?_
  have close := Indist.bind (unif _) fun row => Indist.map_proj secure (f := addRow b row) (by unfold addRow; fun_prop)
  simp only [addRow_uniform, Law.bind_map] at close
  simp only [hintingLabels, Fin.tail_cons, planted_cons, Law.bind_map]
  rwa [Law.bind_comm]

theorem HintingGeneratorExists.generalized {γ γ' : ℝ} (secure : HintingGeneratorExists γ) (one_lt : 1 < γ')
    (gap : γ' < γ) : GeneralizedHintProblemIsHard γ' :=
  let ⟨_, secure⟩ := secure
  generalized_of_extra_bit one_lt gap <| secure.mono fun _ ⟨p, short, G, size, hinting⟩ =>
    ⟨p, short, hintingLabels G, hasCirc_hintingLabels size, fun _ => hinting.hides⟩

end ShallowCiphers
