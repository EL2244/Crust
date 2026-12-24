import Proof.Basic
import Proof.Statistics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! # The byte layer -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

section General
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ]

theorem fibre_eq [DecidableEq β] (f : α → β) (y : β) : fibre f y = #{a | f a = y} := by
  unfold fibre; congr

/-- An injective map misses a fraction 1 - |α| / |β| of its target. -/
theorem tv_le_of_injective {f : α → β} (hf : Function.Injective f) :
    tv f ≤ 1 - (Fintype.card α : ℝ) / Fintype.card β := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hle : (Fintype.card α : ℝ) ≤ Fintype.card β := by
    exact_mod_cast Fintype.card_le_of_injective f hf
  have h1 (y : β) : fibre f y ≤ 1 := by
    unfold fibre
    refine card_le_one.2 fun a ha b hb => hf ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    rw [ha, hb]
  rw [tv_eq_sum_pos]
  calc ∑ y, max (1 / (Fintype.card β : ℝ) - (fibre f y : ℝ) / Fintype.card α) 0
      ≤ ∑ y, (1 - (fibre f y : ℝ)) / Fintype.card β := by
        refine sum_le_sum fun y _ => ?_
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 y) with h | h
        · simp [h]
        · rw [h]
          simp only [Nat.cast_one, sub_self, zero_div]
          exact max_le (sub_nonpos.2 (one_div_le_one_div_of_le hα hle)) le_rfl
    _ = 1 - (Fintype.card α : ℝ) / Fintype.card β := by
        rw [← sum_div, sum_sub_distrib, ← Nat.cast_sum, sum_fibre]
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
        field_simp

/-- If the preimages of g dominate those of f by a factor c, then g is at most
1 - c |α| / |γ| further from uniform than f. -/
theorem tv_le_of_fibre_le {f : α → β} {g : γ → β} (c : ℕ) (h : ∀ y, c * fibre f y ≤ fibre g y) :
    tv g ≤ tv f + (1 - c * (Fintype.card α : ℝ) / Fintype.card γ) := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hγ : (0 : ℝ) < Fintype.card γ := by exact_mod_cast Fintype.card_pos
  have hle : c * (Fintype.card α : ℝ) ≤ Fintype.card γ := by
    rw [← sum_fibre f, ← sum_fibre g]
    have := sum_le_sum fun y (_ : y ∈ univ) => h y
    rw [← mul_sum] at this
    exact_mod_cast this
  have hd : (0 : ℝ) ≤ 1 / Fintype.card α - c / Fintype.card γ := by
    rw [sub_nonneg, div_le_div_iff₀ hγ hα]; linarith
  rw [tv_eq_sum_pos, tv_eq_sum_pos]
  calc ∑ y, max (1 / (Fintype.card β : ℝ) - (fibre g y : ℝ) / Fintype.card γ) 0
      ≤ ∑ y, (max (1 / (Fintype.card β : ℝ) - (fibre f y : ℝ) / Fintype.card α) 0
          + fibre f y * (1 / Fintype.card α - c / Fintype.card γ)) := by
        refine sum_le_sum fun y _ => ?_
        have h0 : (0 : ℝ) ≤ fibre f y * (1 / Fintype.card α - c / Fintype.card γ) :=
          mul_nonneg (Nat.cast_nonneg _) hd
        have h1 : (c : ℝ) * fibre f y / Fintype.card γ ≤ fibre g y / Fintype.card γ :=
          div_le_div_of_nonneg_right (by exact_mod_cast h y) hγ.le
        have h2 := le_max_left (1 / (Fintype.card β : ℝ) - (fibre f y : ℝ) / Fintype.card α) 0
        have h3 := le_max_right (1 / (Fintype.card β : ℝ) - (fibre f y : ℝ) / Fintype.card α) 0
        have h4 : (fibre f y : ℝ) * (1 / Fintype.card α - c / Fintype.card γ)
            = fibre f y / Fintype.card α - c * fibre f y / Fintype.card γ := by ring
        exact max_le (by linarith) (by linarith)
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, sum_fibre]
        congr 1
        field_simp

theorem tv_id : tv (id : α → α) = 0 := by
  have (y : α) : fibre (id : α → α) y = 1 := by
    unfold fibre; rw [card_eq_one]; exact ⟨y, by ext; simp⟩
  simp [tv, this]

/-- Pushing weights w forward along e: the L1 distance from uniform is at most that of w plus twice
the distance of e. -/
theorem push_l1_le [DecidableEq β] (e : α → β) (w : α → ℝ) :
    ∑ y, |∑ a ∈ univ.filter (fun a => e a = y), w a - 1 / Fintype.card β|
      ≤ ∑ a, |w a - 1 / Fintype.card α| + 2 * tv e := by
  have h (y : β) : |∑ a ∈ univ.filter (fun a => e a = y), w a - 1 / Fintype.card β|
      ≤ ∑ a ∈ univ.filter (fun a => e a = y), |w a - 1 / Fintype.card α|
        + |(fibre e y : ℝ) / Fintype.card α - 1 / Fintype.card β| := by
    refine le_trans ?_ (add_le_add_left (abs_sum_le_sum_abs _ _) _)
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, fibre_eq]
    ring
  refine (sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_fiberwise univ e fun a => |w a - 1 / (Fintype.card α : ℝ)|, tv]
  ring

end General

variable {C : Curve} [C.Layout]

theorem beNat_eq {m : ℕ} (b : Fin m → Fin 256) :
    beNat b = (finFunctionFinEquiv (b ∘ Fin.rev) : ℕ) := by
  rw [finFunctionFinEquiv_apply, beNat]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply, Function.comp, Fin.rev_rev, Fin.val_rev]
  congr 2; omega

theorem beNat_lt {m : ℕ} (b : Fin m → Fin 256) : beNat b < 256 ^ m := by
  rw [beNat_eq]; exact Fin.is_lt _

theorem beNat_injective {m : ℕ} : Function.Injective (beNat (m := m)) := fun a b h => by
  rw [beNat_eq, beNat_eq] at h
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  simpa using congrFun this i.rev

theorem beNat_digits {m N : ℕ} (h : N < 256 ^ m) :
    beNat (fun i : Fin m => (⟨N / 256 ^ (m - 1 - i) % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256)) = N := by
  rw [beNat_eq]
  have : ((fun i : Fin m => (⟨N / 256 ^ (m - 1 - i) % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256))
      ∘ Fin.rev) = finFunctionFinEquiv.symm ⟨N, h⟩ := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val]
    simp only [Function.comp, Fin.val_rev]
    congr 3; omega
  rw [this, Equiv.apply_symm_apply]

/-- The padding bits. -/
abbrev Pad (C : Curve) [C.Layout] := Fin (2 ^ (8 * C.bytes - C.bits))

instance : Nonempty (Pad C) := ⟨⟨0, by positivity⟩⟩

theorem pow_bytes : 256 ^ C.bytes = 2 ^ (8 * C.bytes - C.bits) * 2 ^ C.bits := by
  rw [← pow_add, Nat.sub_add_cancel C.bits_le, pow_mul]; rfl

theorem beNat_ofField (x : C.F) (pad : Pad C) : beNat (ofField x pad) = x.val + pad * 2 ^ C.bits := by
  apply beNat_digits
  have h1 : x.val < 2 ^ C.bits := (ZMod.val_lt x).trans C.p_upper
  have h2 : (pad : ℕ) + 1 ≤ 2 ^ (8 * C.bytes - C.bits) := pad.is_lt
  rw [pow_bytes]
  nlinarith [Nat.mul_le_mul_right (2 ^ C.bits) h2]

theorem toField_ofField (x : C.F) (pad) : toField (ofField x pad) = x := by
  rw [toField, beNat_ofField, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ((ZMod.val_lt x).trans C.p_upper), ZMod.natCast_zmod_val]

theorem ofField_injective : Function.Injective fun c : C.F × Pad C => ofField c.1 c.2 := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  have hx : x = y := by simpa [toField_ofField] using congrArg toField h
  subst hx
  have := congrArg beNat h
  simp only [beNat_ofField, add_right_inj] at this
  have := Nat.eq_of_mul_eq_mul_right (by positivity) this
  rw [Fin.ext this]

theorem card_bytes : (Fintype.card (Bytes C) : ℝ) = 2 ^ (8 * C.bytes - C.bits) * 2 ^ C.bits := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_bytes]; push_cast; rfl

theorem one_sub_eq : 1 - (C.p : ℝ) / 2 ^ C.bits = ((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits := by
  field_simp

theorem one_sub_sq_le : 1 - ((C.p : ℝ) / 2 ^ C.bits) ^ 2 ≤ 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  rw [← one_sub_eq]; nlinarith [sq_nonneg (1 - (C.p : ℝ) / 2 ^ C.bits)]

/-- The byte string of a pair of field elements and two paddings. -/
def encode (c : (C.F × C.F) × Pad C × Pad C) : Bytes C × Bytes C :=
  (ofField c.1.1 c.2.1, ofField c.1.2 c.2.2)

theorem encode_injective : Function.Injective (encode (C := C)) := by
  rintro ⟨⟨s, t⟩, a, b⟩ ⟨⟨s', t'⟩, a', b'⟩ h
  simp only [encode, Prod.mk.injEq] at h
  have h1 := ofField_injective (a₁ := (s, a)) (a₂ := (s', a')) h.1
  have h2 := ofField_injective (a₁ := (t, b)) (a₂ := (t', b')) h.2
  simp only [Prod.mk.injEq] at h1 h2
  rw [h1.1, h1.2, h2.1, h2.2]

/-- Encoding a preimage with any padding gives bytes that map back to the point. -/
theorem fromBytes_ofField (f : C.F × C.F → C.Point) (s t : C.F) (a b) :
    fromBytes f (ofField s a, ofField t b) = f (s, t) := by
  simp [fromBytes, toField_ofField]

theorem fromBytes_encode (f : C.F × C.F → C.Point) (c) : fromBytes f (encode c) = f c.1 :=
  fromBytes_ofField f _ _ _ _

/-- The distance from bytes: that of the map plus twice the bias of the reduction. -/
theorem tv_fromBytes_le (f : C.F × C.F → C.Point) :
    tv (fromBytes f) ≤ tv f + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  have h := tv_le_of_fibre_le (f := f) (g := fromBytes f)
    (2 ^ (8 * C.bytes - C.bits) * 2 ^ (8 * C.bytes - C.bits)) fun y => by
      have := card_le_card_of_injOn
        (s := (univ.filter fun a => f a = y) ×ˢ (univ : Finset (Pad C × Pad C)))
        (t := univ.filter fun b => fromBytes f b = y) encode
        (fun a ha => by
          simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
          rw [fromBytes_encode]; exact ha.1)
        encode_injective.injOn
      rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm] at this
      rw [fibre_eq, fibre_eq]; exact this
  refine h.trans (add_le_add_right (le_trans (le_of_eq ?_) one_sub_sq_le) _)
  rw [Fintype.card_prod, Fintype.card_prod, card_F]
  push_cast
  rw [card_bytes]; field_simp

theorem tv_encode_le : tv (encode (C := C)) ≤ 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  refine (tv_le_of_injective encode_injective).trans (le_trans (le_of_eq ?_) one_sub_sq_le)
  simp only [Fintype.card_prod, card_F, Fintype.card_fin]
  push_cast
  rw [card_bytes]; field_simp

/-! ## One string of twice the length -/

/-- The input strings. -/
abbrev Input (C : Curve) [C.Layout] := Fin (C.bytes + C.bytes) → Fin 256

/-- First half and second half. -/
def halves (b : Input C) : Bytes C × Bytes C :=
  (fun i => b (Fin.castAdd _ i), fun i => b (Fin.natAdd _ i))

theorem halves_bijective : Function.Bijective (halves (C := C)) :=
  (Fin.appendEquiv C.bytes C.bytes).symm.bijective

theorem tv_comp {α α' β : Type*} [Fintype α] [Fintype α'] [Fintype β] (f : α → β) {e : α' → α}
    (he : Function.Bijective e) : tv (f ∘ e) = tv f := by
  have h1 : Fintype.card α' = Fintype.card α := Fintype.card_of_bijective he
  have h2 (y) : fibre (f ∘ e) y = fibre f y := by
    unfold fibre
    exact Finset.card_bijective e he (by simp)
  simp only [tv, h1, h2]

end HashToGroup.Proof
