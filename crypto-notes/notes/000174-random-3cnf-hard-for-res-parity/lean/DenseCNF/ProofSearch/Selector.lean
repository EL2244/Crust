import DenseCNF.Lifting.Gadgets
/-!
# The selector gadget (Lemma 11.4 (b))

A string is stored in four copies, and a two-bit selector says which copy counts.
-/
noncomputable section
namespace DenseCNF.Search
open Finset Function Blocks
variable {Cell : Type}

/-- A value of the selector, which names one of the four copies. -/
abbrev Copy := Fin 2 → Bool

/-- The bits of the gadget: the selector, and four copies of each cell of the string. -/
abbrev GadgetBit (Cell : Type) := Fin 2 ⊕ Copy × Cell

def selector (x : GadgetBit Cell → Bool) : Copy := fun i => x (.inl i)

/-- The value of the gadget is the selected copy. -/
def selected (x : GadgetBit Cell → Bool) : Cell → Bool := fun c => x (.inr (selector x, c))

/-! ## Forcing a value -/

/-- Where the marked bit lies: it is a bit of the selector, or it is in one of the copies. -/
abbrev Place := Fin 2 ⊕ Copy

/-- The selector is drawn uniformly, except that it avoids the copy that holds the marked bit. -/
def choices (marked : Place) : Finset Copy := {t | marked ≠ .inr t}

/-- With the selector drawn as `t`, some value of the marked bit selects the copy `u`. -/
abbrev Selectable (marked : Place) (t u : Copy) : Prop := ∀ i, marked ≠ .inl i → u i = t i

/-- The copies that can be selected are set to `z`, and the others are filled with noise. -/
def fill (marked : Place) (z : Cell → Bool) (t : Copy) (noise : Copy × Cell → Bool) : GadgetBit Cell → Bool :=
  Sum.elim t fun p => if Selectable marked t p.1 then z p.2 else noise p

def drawSelector (marked : Place) : Law Copy := unifOn (choices marked) (by revert marked; decide)

theorem selected_update_fill [DecidableEq Cell] (marked : GadgetBit Cell) (z : Cell → Bool) {t : Copy}
    (ht : t ∈ choices (marked.map id Prod.fst)) (noise : Copy × Cell → Bool) (b : Bool) :
    selected (update (fill (marked.map id Prod.fst) z t noise) marked b) = z := by
  funext c
  rcases marked with i | ⟨u, c'⟩
  · rw [selected, update_of_ne Sum.inr_ne_inl]
    exact ite_eq_left fun j ne => update_of_ne (by simpa using ne.symm) ..
  · have : t ≠ u := by simpa [choices, eq_comm] using ht
    unfold selected selector
    simp [fill, Selectable, this]

/-! ## Balance -/

/-- A nonzero form in the drawn bits of the selector is not too biased. -/
theorem drawSelector_balanced (marked : Place) (s : Finset (Fin 2)) (hs : s.Nonempty)
    (drawn : ∀ i ∈ s, marked ≠ .inl i) (c : 𝔽₂) :
    (drawSelector marked).pr (fun t => ∑ i ∈ s, bit (t i) = c) ≤ 3 / 4 := by
  have count : 4 * #{t ∈ choices marked | ∑ i ∈ s, bit (t i) = c} ≤ 3 * #(choices marked) := by
    revert marked s c; decide +kernel
  rw [drawSelector, pr_unifOn]
  have := (Nat.cast_le (α := ℝ)).2 count
  push_cast at this
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith)

/-- Each copy is filled with noise at least half of the time. -/
theorem drawSelector_selectable (marked : Place) (u : Copy) :
    (drawSelector marked).pr (Selectable marked · u) ≤ 1 / 2 := by
  have count : 2 * #{t ∈ choices marked | Selectable marked t u} ≤ #(choices marked) := by
    revert marked u; decide +kernel
  rw [drawSelector, pr_unifOn]
  have := (Nat.cast_le (α := ℝ)).2 count
  push_cast at this
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith)

variable [DecidableEq Cell] [Finite Cell]

/-- A form that involves a bit of noise is unbiased, since flipping that bit changes its value. -/
theorem noise_unbiased {marked : Place} {t : Copy} {p : Copy × Cell} (noisy : ¬Selectable marked t p.1)
    {s : Finset (GadgetBit Cell)} (hp : .inr p ∈ s) (z : Cell → Bool) (c : 𝔽₂) :
    (unif (Copy × Cell → Bool)).pr (fun noise => ∑ j ∈ s, bit (fill marked z t noise j) = c) ≤ 1 / 2 := by
  let value (noise : Copy × Cell → Bool) := ∑ j ∈ s, bit (fill marked z t noise j)
  let flip (noise : Copy × Cell → Bool) := update noise p (!noise p)
  have involutive : Involutive flip := fun noise => by simp [flip]
  have changes (noise) : value (flip noise) ≠ value noise := by
    have others : ∀ j ∈ s.erase (.inr p), bit (fill marked z t (flip noise) j) = bit (fill marked z t noise j) := by
      rintro (i | q) hj
      · rfl
      · have : q ≠ p := fun h => ne_of_mem_erase hj (congrArg _ h)
        simp only [fill, flip, Sum.elim_inr, update_of_ne this]
    simp only [value, ← add_sum_erase s _ hp, sum_congr rfl others]
    simp only [fill, Sum.elim_inr, ite_eq_right noisy]
    simp [flip, bit_injective.eq_iff]
  have := (unif _).pr_mono (E := fun noise => value (flip noise) = c) (E' := fun noise => ¬value noise = c)
    fun noise h h' => changes noise (h.trans h'.symm)
  rw [pr_unif_comp (law_bijective involutive.bijective) (value · = c), Law.pr_not] at this
  linarith

/-- **Lemma 11.4 (b).** -/
theorem selected_stifling : Stifling (1 / 4) (selected (Cell := Cell)) := by
  intro z marked
  let place : Place := marked.map id Prod.fst
  refine ⟨(drawSelector place).bind fun t => (unif _).map (fill place z t), fun s hs drawn c => ?_, ?_⟩
  · simp only [Law.pr_bind, Law.pr_map]
    by_cases! involves : ∃ p, .inr p ∈ s
    · obtain ⟨p, hp⟩ := involves
      calc _ ≤ (drawSelector place).ex fun t => if Selectable place t p.1 then 1 else 1 / 2 :=
            Law.ex_mono _ fun t => by split_ifs with h; exacts [Law.pr_le_one _ _, noise_unbiased h hp z c]
        _ ≤ _ := by rw [Law.ex_ite]; linarith [drawSelector_selectable place p.1]
    · obtain ⟨s, rfl⟩ : ∃ s' : Finset (Fin 2), s = s'.image .inl :=
        ⟨s.toLeft, by ext (i | p) <;> simp [involves]⟩
      have := drawSelector_balanced place s (by simpa using hs) (by cases marked <;> grind) c
      refine le_trans ?_ (this.trans (by norm_num))
      rw [Law.pr_eq]
      refine Law.ex_mono _ fun t => ?_
      simp only [sum_image Sum.inl_injective.injOn, fill, Sum.elim_inl]
      split_ifs with h <;> simp [h]
  · simp only [Law.mem_support_bind, Law.mem_support_map, drawSelector, support_unifOn]
    rintro _ ⟨t, ht, noise, -, rfl⟩
    exact selected_update_fill marked z ht noise

end DenseCNF.Search
