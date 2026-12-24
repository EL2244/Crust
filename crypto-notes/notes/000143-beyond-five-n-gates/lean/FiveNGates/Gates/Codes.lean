import FiveNGates.Background.Kraft
import FiveNGates.Conversation

/-!
# Sending the wires in a code (Section 9.2)

A party may spend less than one bit on the likelier value of a wire, if it spends more on the other. By Kraft's
inequality, hidden bits that are counted in such a code are as good as plain ones. This is the counting half of Lemma
9.2.
-/

noncomputable section

namespace FiveNGates

open Finset Real Classical

variable {n : ℕ} {D : Drawing n} {C : Circuit D}

/-- A code for each wire. On the input `t`, sending the bit `b` on the wire `w` costs `length w t b`. The code may
depend on `t` only through the earlier wire into the same vertex, that is, through the first argument of a gate whose
second argument is `w`. -/
structure Code (C : Circuit D) where
  length : D.Wire → BitString n → F2 → ℝ
  kraft : ∀ w t, (2 : ℝ) ^ (-length w t 0) + 2 ^ (-length w t 1) ≤ 1
  known : ∀ w t t', (∀ w', D.head w' = D.head w → D.time w' < D.time w → C.val t' w' = C.val t w') →
    length w t' = length w t

namespace Code

variable (code : Code C)

/-- The code length of the bit that a wire carries. -/
def bits (t : BitString n) (w : D.Wire) : ℝ := code.length w t (C.val t w)

/-- Every bit costs one bit. -/
def plain (C : Circuit D) : Code C := ⟨fun _ _ _ => 1, fun _ _ => by norm_num [rpow_neg_one], fun _ _ _ _ => rfl⟩

@[simp] theorem bits_plain (t : BitString n) (w : D.Wire) : (plain C).bits t w = 1 := rfl

/-- By convexity, one can realize any fraction `θ w` of the saving on each wire. -/
def dilute (θ : D.Wire → ℝ) (h : ∀ w, 0 ≤ θ w ∧ θ w ≤ 1) : Code C where
  length w t b := 1 - θ w * (1 - code.length w t b)
  kraft w t := by
    have convex (ℓ : ℝ) : (2 : ℝ) ^ (-(1 - θ w * (1 - ℓ))) ≤ (1 - θ w) / 2 + θ w * 2 ^ (-ℓ) := by
      have := (convexOn_rpow_left two_pos).2 (Set.mem_univ (-1)) (Set.mem_univ (-ℓ)) (sub_nonneg.2 (h w).2) (h w).1
        (sub_add_cancel ..)
      simp only [smul_eq_mul, rpow_neg_one] at this
      exact le_of_eq_of_le (by ring_nf) this
    linarith [convex (code.length w t 0), convex (code.length w t 1),
      mul_le_mul_of_nonneg_left (code.kraft w t) (h w).1]
  known w t t' same := by rw [code.known w t t' same]

/-- On the inputs where it has `h` hidden bits, a party gives away one of at most `2 ^ (n - h + 1)` views. -/
theorem card_views_le {R : Set D.Vertex} {h : ℝ} {S : Finset (BitString n)}
    (hidden : ∀ t ∈ S, h ≤ D.hiddenBits R (code.bits t)) :
    #(S.image (C.view (D.exposed R))) ≤ (2 : ℝ) ^ (n - h + 1) := by
  -- The party announces the output and the inputs outside its region, and then the wires that leave it, in order.
  let Message := (Unit ⊕ {x // .input x ∉ R}) ⊕ {e // D.Leaves R e}
  refine card_image_le_of_kraft (ι := Message) _ (Sum.elim 0 fun e => D.time e + 1)
    (Sum.elim (Sum.elim (fun _ t => C.val t D.output) fun x t => t x) fun e t => C.val t e)
    (Sum.elim (fun _ _ _ => 1) fun e => code.length e) ?_ univ ?_ ?_ ?_
  · rintro (_ | e) t
    exacts [(plain C).kraft D.output t, code.kraft e t]
  · rintro (_ | e) - t - t' - same
    · rfl
    · exact code.known e t t' fun w head earlier => C.val_eq_outside (R := R)
        (fun x hx => same (.inl (.inr ⟨x, hx⟩)) (mem_univ _) (Nat.succ_pos _)) (head ▸ e.2.2)
        fun d hd le => same (.inr ⟨d, hd⟩) (mem_univ _) (Nat.succ_lt_succ (le.trans_lt earlier))
  · exact fun t _ t' _ same => C.view_exposed_eq (fun x hx => same (.inl (.inr ⟨x, hx⟩)) (mem_univ _))
      (fun e he => same (.inr ⟨e, he⟩) (mem_univ _)) (same (.inl (.inl ())) (mem_univ _))
  · intro t ht
    have inputs := sum_subtype_eq_sum_ind (fun x => .input x ∉ R) fun _ => 1
    have wires := sum_subtype_eq_sum_ind (D.Leaves R) (code.bits t)
    have := hidden t ht
    simp only [Message, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [inputs]
    simp only [Drawing.hiddenBits, bits, ind_not, mul_one, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      Fintype.card_unit, nsmul_eq_mul, Nat.cast_one] at this wires ⊢
    linarith

end Code

end FiveNGates
