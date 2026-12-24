import EKEM.FourCodes.Rates.Kinds

/-! # An opposite guess looks like a wrong one, and does not feel `β`

Each of the two claims comes from one Eichler transformation of the uniform code. -/

noncomputable section
namespace EKEM.Rates
open QuadraticSpace

variable (B : Square → ℝ) (ν : Fin 2)

/-- An isometry that carries one frame to another, up to a change of the functionals, carries one padded code to the
other. -/
theorem combine_comap_smul {ψ : Isometries Short} {e e' : Word × (Fin 3 → F) →ₗ[F] Short}
    {change : Word → (Fin 3 → F) → Fin 3 → F} (carries : ∀ c s, ψ (e (c, s)) = e' (c, change c s))
    (onto : ∀ c, (change c).Surjective) {v v' : Fin 3 → F} (pad : ∀ c s, v' ⬝ᵥ change c s = v ⬝ᵥ s)
    (Z : Submodule F Short) : combine v (Z.comap e) = combine v' ((ψ • Z).comap e') := by
  ext c
  rw [mem_combine (v := v'), (onto c.1).exists]
  simp only [mem_combine, Submodule.mem_comap, ← carries, ψ.apply_mem_smul, pad]

/-- The word `x e₀ + v + ρ α + s₁ f₁ + s₂ f₂`, with the two blocks `b`. -/
def word (b : Block × Block) (x : F) (v : Fin n → F) (ρ s₁ s₂ : F) : Short :=
  ((Fin.cons x v, b.1), b.2, ![6 * ρ, s₁, 6 * s₁, s₂, 6 * s₂])

section Words
variable {b : Block × Block} {x x' ρ ρ' s₁ s₁' s₂ s₂' : F} {v v' : Fin n → F}

theorem word_congr (hx : x = x') (hv : v = v') (hρ : ρ = ρ') (hs : s₁ = s₁') :
    word b x v ρ s₁ s₂ = word b x' v' ρ' s₁' s₂ := by rw [hx, hv, hρ, hs]

theorem form_words : form (word 0 x v ρ s₁ s₂) (word b x' v' ρ' s₁' s₂') = x * x' + v ⬝ᵥ v' - ρ * ρ' := by
  have positions : (Fin.cons x v : Fin (n + 1) → F) ⬝ᵥ Fin.cons x' v' = x * x' + v ⬝ᵥ v' := Fin.sum_univ_succ _
  have spare : ![6 * ρ, s₁, 6 * s₁, s₂, 6 * s₂] ⬝ᵥ ![6 * ρ', s₁', 6 * s₁', s₂', 6 * s₂'] = -(ρ * ρ') := by
    simp [dotProduct, Fin.sum_univ_succ]
    linear_combination (ρ * ρ' + s₁ * s₁' + s₂ * s₂') * six_mul_six
  simp only [word, form_prod, form_pi, positions, spare, Prod.fst_zero, Prod.snd_zero, map_zero, LinearMap.zero_apply]
  ring

theorem word_add_smul (a : F) : word b x v ρ s₁ s₂ + a • word 0 x' v' ρ' s₁' 0 =
    word b (x + a * x') (v + a • v') (ρ + a * ρ') (s₁ + a * s₁') s₂ :=
  Prod.ext (Prod.ext (funext (Fin.cases rfl fun _ => rfl)) (by simp [word]))
    (Prod.ext (by simp [word]) (funext fun i => by fin_cases i <;> simp [word] <;> ring))

end Words

/-- The added block of `c`, and its other block. -/
def blocks (c : Word) : Block × Block := (if ν = 0 then c.2.2 else c.2.1, if ν = 0 then c.2.1 else c.2.2)

theorem frame_one (c : Word) (s : Fin 3 → F) :
    guessFrame ν 1 (c, s) = word (blocks ν c) (s 0) c.1 (s 0) (s 1) (s 2) := by
  rw [guessFrame_apply, Mask.one_apply, word, blocks]

theorem frame_flip (c : Word) (s : Fin 3 → F) :
    guessFrame ν (flip true) (c, s) = word (blocks ν c) (-s 0) c.1 (s 0) (s 1) (s 2) := by
  have : (flip true).apply (Fin.cons (s 0) c.1) = Fin.cons (-s 0) c.1 :=
    Mask.apply_eq_iff.2 (Fin.cases rfl fun _ => rfl)
  rw [guessFrame_apply, this, word, blocks]

theorem frame_pointer (l : Fin n) (c : Word) (s : Fin 3 → F) : guessFrame ν (pointer l.succ false) (c, s) =
    word (blocks ν c) (c.1 l) (Function.update c.1 l (s 0)) (s 0) (s 1) (s 2) := by
  have swap (x v) : (pointer l.succ false).apply (Fin.cons x v) = Fin.cons (v l) (Function.update v l x) :=
    Mask.apply_eq_iff.2 <| Fin.cases (by simp [pointer]) fun i => by
      by_cases h : i = l <;> simp [pointer, Equiv.swap_apply_def, h]
  rw [guessFrame_apply, swap, word, blocks]

/-- The transformation `Θ(f₁, -y' / 2)` adds `ρ` to `s₁` in the first code, and changes nothing else. -/
theorem mean_opposite : mean B ν 1 1 (flip true) = mean B ν 0 1 (flip true) := by
  have half : (2 : F) * 19 = 1 := by decide
  obtain ⟨ψ, eichler⟩ := exists_eichler (f := word 0 0 0 0 1 0) (v := word 0 19 0 (-19) 0 0)
    (by simp [form_words]) (by simp [form_words])
  have hψ (b x v ρ s₁ s₂) : ψ (word b x v ρ s₁ s₂) = word b x v ρ (s₁ + 19 * (x + ρ)) s₂ := by
    rw [eichler, sub_eq_add_neg (_ + _), ← neg_smul, word_add_smul, word_add_smul]
    simp only [form_words, zero_dotProduct]
    exact word_congr (by ring) (by simp) (by ring) (by ring)
  have left (c : Word) (s : Fin 3 → F) : ψ (guessFrame ν 1 (c, s)) = guessFrame ν 1 (c, ![s 0, s 0 + s 1, s 2]) := by
    rw [frame_one, frame_one, hψ, show s 1 + 19 * (s 0 + s 0) = s 0 + s 1 by linear_combination s 0 * half]
    rfl
  have right (c : Word) (s : Fin 3 → F) : ψ (guessFrame ν (flip true) (c, s)) = guessFrame ν (flip true) (c, s) := by
    rw [frame_flip, hψ, neg_add_cancel, mul_zero, add_zero]
  refine Eq.trans ?_ (invariant_randomSelfDual ψ _)
  refine Law.ex_congr _ fun Z => congrArg (scrambled B) (funext₂ fun i j => ?_)
  unfold arrange
  split_ifs with side
  · refine combine_comap_smul left (fun c s => ⟨![s 0, s 1 - s 0, s 2], funext fun i => ?_⟩) (fun c s => ?_) Z
    · fin_cases i <;> simp
    · rw [padOf, padOf, ite_eq_right (c := (0 : Fin 2) = 1 ∧ _) (by simp), ite_eq_left (c := (1 : Fin 2) = 1 ∧ _) ⟨rfl, side⟩]
      split_ifs <;> simp [dotProduct, Fin.sum_univ_succ]
  · exact combine_comap_smul right (fun c s => ⟨s, rfl⟩) (fun c s => by simp [padOf, side]) Z

/-- The transformation `Θ(y, -eⱼ)` turns a wrong guess into the opposite one, and changes only `ρ`. -/
theorem mean_wrong (l : Fin n) : mean B ν 0 1 (pointer l.succ false) = mean B ν 0 1 (flip true) := by
  have half : (2 : F) * 19 = 1 := by decide
  obtain ⟨ψ, eichler⟩ := exists_eichler (f := word 0 1 0 1 0 0) (v := word 0 0 (Pi.single l (-1)) 0 0 0)
    (by simp [form_words]) (by simp [form_words])
  have hψ (b x v ρ s₁ s₂) : ψ (word b x v ρ s₁ s₂) =
      word b (x - v l - 19 * (x - ρ)) (Function.update v l (v l + (x - ρ))) (ρ - v l - 19 * (x - ρ)) s₁ s₂ := by
    rw [eichler, sub_eq_add_neg (_ + _), ← neg_smul, word_add_smul, word_add_smul]
    simp only [form_words, zero_dotProduct, single_dotProduct, Pi.single_eq_same, div_eq_mul_inv,
      inv_eq_of_mul_eq_one_right half]
    exact word_congr (by ring) (funext fun i => by by_cases h : i = l <;> simp [h]) (by ring) (by ring)
  have left (c : Word) (s : Fin 3 → F) : ψ (guessFrame ν 1 (c, s)) = guessFrame ν 1 (c, ![s 0 - c.1 l, s 1, s 2]) := by
    rw [frame_one, frame_one, hψ]
    simp
  have right (c : Word) (s : Fin 3 → F) : ψ (guessFrame ν (pointer l.succ false) (c, s)) =
      guessFrame ν (flip true) (c, ![19 * (s 0 - c.1 l), s 1, s 2]) := by
    rw [frame_pointer, frame_flip, hψ, Function.update_self]
    change _ = word _ (-(19 * (s 0 - c.1 l))) c.1 (19 * (s 0 - c.1 l)) (s 1) (s 2)
    exact word_congr (by linear_combination (s 0 - c.1 l) * half) (by simp) (by ring) rfl
  have half' : (19 : F) * 2 = 1 := by decide
  have unused (i j : Bool) (x : F) (s : Fin 3 → F) : padOf ν 0 i j ⬝ᵥ ![x, s 1, s 2] = padOf ν 0 i j ⬝ᵥ s := by
    simp [padOf, dotProduct, Fin.sum_univ_succ, ite_apply]
  refine Eq.trans ?_ (invariant_randomSelfDual ψ _)
  refine Law.ex_congr _ fun Z => congrArg (scrambled B) (funext₂ fun i j => ?_)
  unfold arrange
  split_ifs
  · exact combine_comap_smul left (fun c s => ⟨![s 0 + c.1 l, s 1, s 2], funext fun i => by fin_cases i <;> simp⟩)
      (fun c s => unused ..) Z
  · exact combine_comap_smul right
      (fun c s => ⟨![2 * s 0 + c.1 l, s 1, s 2], funext fun i => by fin_cases i <;> simp [← mul_assoc, half']⟩)
      (fun c s => unused ..) Z

end EKEM.Rates
