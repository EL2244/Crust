import ThreeXors.Compression.Encoding.RowAndColumnIndicators

/-! # The encoding hides its input

Theorem 13.5. If the noise system is (S, ε)-secure, then on the public set circuits of size S − Z distinguish the
encodings of two inputs with the same output with advantage at most 7Zε, where Z is the number of points. The hybrids
change the input one point at a time, row by row. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

variable {X ι K : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Bits K] {B : NoiseSystem X} {A : Atom X K}
  {P : Shape ι} {v v' t t' : ι → Table X} {S S' : ℕ} {ε : ℝ}

variable (B P v v') in
/-- The hybrid H(g; α₁, α₂). It uses the input `v'` where g = 1 and `v` elsewhere, and adds `a₀` and `a₁` to the
arguments of the two noises. The table g is the value of `c` at σ₁. -/
private def hybrid (c : Table X → Table X) (a₀ a₁ : Table X) (ω : B.TextCoins ι) : Table X :=
  P.body (fun w => v w + c ω.2.1.1 * (v w + v' w)) (fun w => ω.1.1 w) (fun w => ω.1.2 w) +
    B.blk 0 (ω.2.1.1 + a₀) ω.2.1.2 + B.blk 1 (ω.2.2.1 + a₁) ω.2.2.2

variable (sp : B.Spaces) (sec : B.Secure A S ε) (hS : S' + 2 ^ Fintype.card X ≤ S)
include sec hS

/-- (Translation) for E₂: a function of the column can be removed from its argument. -/
private theorem translate_second_noise (c : Table X → Table X) (a₀ : Table X) {a₁ : Table X} (h : a₁ ∈ Bl B.C) :
    A.Indist S' ε (law (hybrid B P v v' c a₀ a₁)) (law (hybrid B P v v' c a₀ 0)) :=
  .law_prod fun _ => .law_prod fun _ => by simpa [hybrid] using (sec.switch 1 a₁ h).add_const _ hS

/-- (Translation) for E₁: a function of the row can be removed from its argument, if g does not depend on σ₁. -/
private theorem translate_first_noise (c : Table X) {a₀ : Table X} (h : a₀ ∈ Bl B.Cᶜ) :
    A.Indist S' ε (law (hybrid B P v v' (fun _ => c) a₀ 0)) (law (hybrid B P v v' (fun _ => c) 0 0)) :=
  .law_prod fun _ => .law_prod' fun _ => by
    simpa [hybrid, add_right_comm _ (B.blk 0 _ _)] using (sec.switch 0 a₀ h).add_const _ hS

/-- (Absorption), with a fixed table `R` added to both sides. -/
private theorem absorb_multiple (j : Fin 2) {m η : Table X} (hm : m ∈ B.mark ⊔ onPart B.C j) (hη : η ∈ B.cof j)
    (R : Table X) :
    A.Indist S' ε (law fun ξ => R + B.blk j m ξ) (law fun ξ => R + m * η + B.blk j m ξ) := by
  simpa [add_assoc, add_comm (B.blk j m _)] using (sec.inv j m hm η hη).add_const R hS

/-- The two noises together hide a difference in m₁Π₁ + m₂Π₂, by (Absorption) for each. -/
private theorem indist_of_mem_ideal {y : X → F2} (l₀ l₁ : B.mark) {f f' : Table X} (h : f + f' ∈ B.ideal y l₀ l₁) :
    A.Indist S' (ε + ε)
      (law fun ξ : B.Coins 0 × B.Coins 1 => f + B.blk 0 (l₀ + agree B.C y) ξ.1 + B.blk 1 (l₁ + agree B.Cᶜ y) ξ.2)
      (law fun ξ : B.Coins 0 × B.Coins 1 => f' + B.blk 0 (l₀ + agree B.C y) ξ.1 + B.blk 1 (l₁ + agree B.Cᶜ y) ξ.2) := by
  obtain ⟨_, ⟨η₀, h₀, rfl⟩, _, ⟨η₁, h₁, rfl⟩, e⟩ := Submodule.mem_sup.1 h
  obtain rfl : f' = f + (l₀ + agree B.C y) * η₀ + (l₁ + agree B.Cᶜ y) * η₁ := by
    rw [add_assoc, ← LinearMap.mulLeft_apply F2, ← LinearMap.mulLeft_apply F2, e, ← add_assoc, Table.add_self, zero_add]
  have m₀ : l₀ + agree B.C y ∈ B.mark ⊔ onPart B.C 0 :=
    add_mem (Submodule.mem_sup_left l₀.2) (Submodule.mem_sup_right (agree_mem _ _))
  have m₁ : l₁ + agree B.Cᶜ y ∈ B.mark ⊔ onPart B.C 1 :=
    add_mem (Submodule.mem_sup_left l₁.2) (Submodule.mem_sup_right (by simpa [onPart] using agree_mem B.Cᶜ y))
  refine Atom.Indist.trans (ν := law fun ξ : B.Coins 0 × B.Coins 1 => f + ((l₀ : Table X) + agree B.C y) * η₀ +
    B.blk 0 (l₀ + agree B.C y) ξ.1 + B.blk 1 (l₁ + agree B.Cᶜ y) ξ.2) (.law_prod' fun ξ => ?_) (.law_prod fun ξ => ?_)
  · simpa only [add_right_comm _ (B.blk 0 _ _), add_right_comm _ _ (B.blk 1 _ ξ)] using
      absorb_multiple sec hS 0 m₀ h₀ (f + B.blk 1 (l₁ + agree B.Cᶜ y) ξ)
  · simpa only [add_right_comm _ (B.blk 0 _ _) (_ * η₁)] using
      absorb_multiple sec hS 1 m₁ h₁ (f + (l₀ + agree B.C y) * η₀ + B.blk 0 (l₀ + agree B.C y) ξ)

variable (hv : ∀ w, v w ∈ B.word) (hv' : ∀ w, v' w ∈ B.word) (run : P.Runs v t) (run' : P.Runs v' t')
  (same : t P.out = t' P.out)
include sp hv hv'

omit sec hS sp hv hv' in
/-- The randomness can be drawn in the order in which the proof fixes it: first σ₁ and σ₂, then the guesses and
multipliers, and last the coins of the noises. -/
private theorem law_arguments_first (T : B.TextCoins ι → Table X) : law T =
    law fun p : (B.mark × B.mark) × ((ι → B.guess) × (ι → B.guess)) × B.Coins 0 × B.Coins 1 =>
      T (p.2.1, (p.1.1, p.2.2.1), p.1.2, p.2.2.2) :=
  (law_equiv ⟨_, fun ω => ((ω.2.1.1, ω.2.2.1), ω.1, ω.2.1.2, ω.2.2.2), fun _ => rfl, fun _ => rfl⟩ T).symm

/-- At the end of a row, σ₁ is exchanged for the indicator χ₁ in g. The difference is a multiple of m₁, and is
absorbed. -/
private theorem finish_row (c : Table X) (y : X → F2) :
    A.Indist S' ε (law (hybrid B P v v' (fun _ => c + agree B.C y) (agree B.C y) 0))
      (law (hybrid B P v v' (fun l => c + l) (agree B.C y) 0)) := by
  rw [law_arguments_first, law_arguments_first (hybrid B P v v' (fun l => c + l) _ _)]
  refine .law_prod fun l => .law_prod fun g => .law_prod' fun ξ => ?_
  have hη : 1 * (∑ w, (g.2 w : Table X) * (v w + v' w)) * 1 ∈ B.cof 0 := sp.mem_cof_zero sp.one_mark
    (NoiseSystem.mul_word_le (sum_mem fun w _ => Submodule.mul_mem_mul (g.2 w).2 (add_mem (hv w) (hv' w)))) one_mem_Bl
  have := absorb_multiple sec hS 0
    (add_mem (Submodule.mem_sup_left l.1.2) (Submodule.mem_sup_right (agree_mem B.C y))) hη
    (P.body (fun w => v w + (c + agree B.C y) * (v w + v' w)) (fun w => g.1 w) (fun w => g.2 w) +
      B.blk 1 (l.2 + 0) ξ)
  convert this using 3 with ξ₀ ξ₀
  · exact add_right_comm ..
  · simp only [hybrid, Shape.body, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, one_mul, mul_one,
      mul_left_comm _ (g.2 _ : Table X)]
    have two := Table.add_self (∑ w, (g.2 w : Table X) * (agree B.C y * v w) +
      ∑ w, (g.2 w : Table X) * (agree B.C y * v' w))
    linear_combination -two

include run run' same

/-- One more point of the row `z₀` is switched, after the rows `U₀` and the columns `U₁`. Translate E₂ by χ₂, permute
the guesses and multipliers by Lemma 13.6, absorb the difference, and translate back. -/
private theorem point {U₀ : Finset (B.C → F2)} {U₁ : Finset (↥B.Cᶜ → F2)} {z₀ : B.C → F2} {z₁ : ↥B.Cᶜ → F2}
    (h₀ : z₀ ∉ U₀) (h₁ : z₁ ∉ U₁) : A.Indist S' (4 * ε)
      (law (hybrid B P v v' (fun l => among B.C U₀ + l * among B.Cᶜ (insert z₁ U₁)) (among B.C {z₀}) 0))
      (law (hybrid B P v v' (fun l => among B.C U₀ + l * among B.Cᶜ U₁) (among B.C {z₀}) 0)) := by
  obtain ⟨y, rfl, rfl⟩ := exists_restrict_eq z₀ z₁
  have part : agree B.Cᶜ y ∈ Bl B.C := by simpa using agree_mem B.Cᶜ y
  rw [among_insert h₁, among_single, among_single]
  -- By (Translation), both hybrids may use the argument σ₂ + χ₂.
  refine (((translate_second_noise sec hS _ _ part).symm.trans (δ := ε + ε) ?_).trans
    (translate_second_noise sec hS _ _ part)).mono le_rfl (by linarith)
  -- Fix σ₁ and σ₂, and permute the guesses and multipliers on one side.
  rw [law_arguments_first, law_arguments_first (hybrid B P v v' (fun l => _ + l * among B.Cᶜ U₁) _ _)]
  refine .law_prod fun l => ?_
  obtain ⟨Φ, hΦ⟩ := sp.exists_equiv l.1.2 l.2.2 hv hv' run run' same (among_mem _ U₀)
    (by simpa using among_mem B.Cᶜ U₁) (among_eq_zero h₀) (among_eq_zero h₁)
  rw [← law_equiv (Φ.prodCongr (Equiv.refl (B.Coins 0 × B.Coins 1)))]
  -- For fixed guesses and multipliers, the two sides now differ by a member of the ideal.
  refine .law_prod fun g => ?_
  simp only [hybrid, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id]
  exact indist_of_mem_ideal sec hS l.1 l.2 (hΦ g)

/-- **Theorem 13.5.** The encodings of two inputs with the same output are indistinguishable on the public set. Each
point costs an advantage 4ε, and each row a further 3ε. -/
theorem NoiseSystem.text_indist :
    A.Indist S' (7 * 2 ^ Fintype.card X * ε) (law (B.text P v)) (law (B.text P v')) := by
  classical
  have pos := (sec.switch 0 0 (zero_mem _)).nonneg
  -- One more row `z` is switched, after the rows `U`.
  have row (z : B.C → F2) (U : Finset (B.C → F2)) (hz : z ∉ U) :
      A.Indist S' (ε + (ε + Fintype.card (↥B.Cᶜ → F2) * (4 * ε)) + ε)
        (law (hybrid B P v v' (fun _ => among B.C (insert z U)) 0 0))
        (law (hybrid B P v v' (fun _ => among B.C U) 0 0)) := by
    -- With the argument σ₁ + χ₁ for E₁, switch its points one by one. Their columns add up to 1.
    have inner := Atom.Indist.chain_univ
      (H := fun U₁ => law (hybrid B P v v' (fun l => among B.C U + l * among B.Cᶜ U₁) (among B.C {z}) 0))
      fun z₁ U₁ h₁ => point sp sec hS hv hv' run run' same hz h₁
    simp only [among_univ, among_empty, mul_one, mul_zero, add_zero] at inner
    obtain ⟨y, rfl, -⟩ := exists_restrict_eq z 0
    rw [among_insert hz]
    rw [among_single] at inner ⊢
    -- Exchange σ₁ for χ₁, and translate E₁ at both ends.
    exact ((translate_first_noise sec hS _ (agree_mem _ y)).symm.trans
      ((finish_row sp sec hS hv hv' _ y).trans inner)).trans (translate_first_noise sec hS _ (agree_mem _ y))
  -- Go through all rows. The first hybrid is the encoding of `v`, and the last that of `v'`.
  have all := (Atom.Indist.chain_univ (H := fun U => law (hybrid B P v v' (fun _ => among B.C U) 0 0)) row).symm
  have first : hybrid B P v v' (fun _ => among B.C ∅) 0 0 = B.text P v := funext fun ω => by
    simp [hybrid, NoiseSystem.text, among_empty]
  have last : hybrid B P v v' (fun _ => among B.C Finset.univ) 0 0 = B.text P v' := funext fun ω => by
    simp [hybrid, NoiseSystem.text, among_univ, ← add_assoc, Table.add_self]
  rw [first, last] at all
  -- A row with Z₂ points costs (4Z₂ + 3)ε, which is at most 7Z₂ε.
  refine all.mono le_rfl ?_
  have split : (2 : ℝ) ^ Fintype.card X = 2 ^ B.C.card * 2 ^ B.Cᶜ.card := by
    rw [← pow_add, Finset.card_add_card_compl]
  have : (1 : ℝ) ≤ 2 ^ B.Cᶜ.card := one_le_pow₀ one_le_two
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat, split]
  nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 ^ B.C.card by positivity) pos) (sub_nonneg.2 this)]

end Pke.Keys.W
