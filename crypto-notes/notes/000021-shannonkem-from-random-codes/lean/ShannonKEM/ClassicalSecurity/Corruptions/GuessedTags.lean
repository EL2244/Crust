import ShannonKEM.ClassicalSecurity.Corruptions.QueryTrees
/-!
# Two facts about a random hash function

A tag cannot be guessed before its hash query is made. And the hash values at distinct inputs may be
exchanged with independent uniform blocks, even if the inputs depend on the hash function, as long as the
exchange does not move them.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Corruptions
open Classical Sum
variable {U S lm : ℕ}

/-- **Tags are not guessed.** Let `Guess H g τ` say that `τ` is a guess for the tag of the user, salt and
message `g`, made without the hash block that holds this tag. Each guess is right with probability
2^-768. -/
theorem pr_guessed_tag_le (seed : Fin U → Bytes40) {n : ℚ}
    (Guess : Hash lm → Fin U × (SaltAndMessage lm → Bit) → (Fin 768 → Bit) → Prop)
    (unaware : ∀ H g z τ, Guess (Function.update H (coinInput seed g 0) z) g τ ↔ Guess H g τ)
    (few_guesses : ∀ H u μ,
      ∑ i : (Fin 256 → Bit) × (Fin 768 → Bit), ind (Guess H (u, Sum.elim i.1 μ) i.2) ≤ n) :
    (Pr fun H => ∃ g, Guess H g (tag (H (coinInput seed g 0)))) ≤
      n * ((2 : ℚ) ^ 768)⁻¹ * (Nat.card (Fin U × (Fin lm → Bit)) : ℚ) := by
  -- For one user, salt and message, draw the block with the tag last.
  have one_tag (g : Fin U × (SaltAndMessage lm → Bit)) :
      (avg fun H => ind (Guess H g (tag (H (coinInput seed g 0))))) =
        avg fun H => (∑ τ, ind (Guess H g τ)) * ((2 : ℚ) ^ 768)⁻¹ := by
    rw [avg_set (coinInput seed g 0)]
    refine avg_congr fun H => ?_
    simp only [unaware, Function.update_self]
    rw [unif_tag fun τ => ind (Guess H g τ), avg_def, cast_card_bits]
  -- Take a union bound over the users and messages, and then over the salts.
  refine union
    (fun (a : Fin U × (Fin lm → Bit)) H => ∃ salt,
      Guess H (a.1, Sum.elim salt a.2) (tag (H (coinInput seed (a.1, Sum.elim salt a.2) 0))))
    (fun H ⟨g, right⟩ => ⟨(g.1, g.2 ∘ inr), g.2 ∘ inl, by rwa [Sum.elim_comp_inl_inr]⟩)
    fun a => (avg_le fun H => ind_exists_le_sum _).trans ?_
  rw [avg_sum, Fintype.sum_congr _ _ fun salt => one_tag _, ← avg_sum]
  refine avg_le_const fun H => ?_
  have total := few_guesses H a.1 a.2
  rw [Fintype.sum_prod_type] at total
  rw [← Finset.sum_mul, ← cast_card_bits]
  exact mul_le_mul_of_nonneg_right total card_inv_nonneg

/-- The hash function `H` with the value `Z s` at the input `e s`, for each `s` in the set `A`. -/
def overwriteAt (e : Fin S → HashInput lm → Bit) (A : Fin S → Prop) (H : Hash lm) (Z : Fin S → Block) :
    Hash lm :=
  Function.extend (fun s : Subtype A => e s.1) (fun s => Z s.1) H

theorem overwriteAt_apply {e : Fin S → HashInput lm → Bit} {A H Z s} (inj : ∀ s s', e s = e s' → s = s') :
    overwriteAt e A H Z (e s) = if A s then Z s else H (e s) := by
  split_ifs with chosen
  · exact extend_on (e := fun s : Subtype A => e s.1) (fun _ _ same => Subtype.ext (inj _ _ same))
      H _ ⟨s, chosen⟩
  · exact extend_off (fun (a : Subtype A) same => chosen (inj a.1 s same ▸ a.2)) _ _

theorem overwriteAt_of_ne {e : Fin S → HashInput lm → Bit} {A H Z q} (elsewhere : ¬ ∃ s, A s ∧ e s = q) :
    overwriteAt e A H Z q = H q :=
  extend_off (fun a same => elsewhere ⟨a.1, a.2, same⟩) _ _

/-- **Exchanging hash values with uniform blocks.** For each `s` in `A`, exchange the value of `H` at
`e H s` with `Z s`. If this turns the event `f` into the event `g`, then `g` is at least as likely. The
reason is that the exchange is its own inverse. -/
theorem pr_le_of_exchange (e : Hash lm → Fin S → HashInput lm → Bit) (A : Fin S → Prop)
    (inputs_stay : ∀ H Z, e (overwriteAt (e H) A H Z) = e H) (f g : Hash lm → (Fin S → Block) → Prop)
    (inj : ∀ H Z, f H Z → ∀ s s', e H s = e H s' → s = s')
    (becomes : ∀ H Z, f H Z → g (overwriteAt (e H) A H Z) fun s => if A s then H (e H s) else Z s) :
    (avg fun Z => Pr fun H => f H Z) ≤ avg fun Z => Pr fun H => g H Z := by
  let exchange (x : (Fin S → Block) × Hash lm) : (Fin S → Block) × Hash lm :=
    if ∀ s s', e x.2 s = e x.2 s' → s = s' then
      (fun s => if A s then x.2 (e x.2 s) else x.1 s, overwriteAt (e x.2) A x.2 x.1)
    else x
  have twice (x) : exchange (exchange x) = x := by
    by_cases distinct : ∀ s s', e x.2 s = e x.2 s' → s = s'
    · rw [show exchange x = _ from ite_eq_left distinct]
      simp only [exchange, inputs_stay, ite_eq_left distinct, overwriteAt_apply distinct]
      refine Prod.ext (funext fun s => by dsimp only; split <;> rfl) (funext fun q => ?_)
      by_cases exchanged : ∃ s, A s ∧ e x.2 s = q
      · obtain ⟨s, chosen, rfl⟩ := exchanged
        simp only [overwriteAt_apply distinct, ite_eq_left chosen]
      · simp only [overwriteAt_of_ne exchanged]
    · have fixed : exchange x = x := ite_eq_right distinct
      rw [fixed, fixed]
  simp only [Pr]
  rw [← avg_prod fun x : (Fin S → Block) × Hash lm => ind (f x.2 x.1),
    ← avg_prod fun x : (Fin S → Block) × Hash lm => ind (g x.2 x.1),
    ← avg_inv exchange exchange twice twice fun x => ind (g x.2 x.1)]
  refine avg_le fun x => ind_le fun happens => ?_
  rw [show exchange x = _ from ite_eq_left (inj _ _ happens)]
  exact becomes _ _ happens

end ShannonKEM.Transform.Corruptions
