import ConstantDepthEncryption.Background.Samplers

/-! # Formulas for matrices and for selection, and formulas of polynomial size -/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography

variable {X Y Z ι κ : Type} [Bits X] [Bits Y] [Bits Z] [Finite ι] [Finite κ] {w d N a b : ℕ}

theorem ShallowMap.entry {f : X → Matrix ι κ Y} (h : ShallowMap w d f) (i : ι) (j : κ) : ShallowMap w d fun x => f x i j :=
  fun b => h ⟨i, j, b⟩

theorem ShallowMap.matrix {f : X → Matrix ι κ Y} (h : ∀ i j, ShallowMap w d fun x => f x i j) : ShallowMap w d f :=
  fun ⟨i, j, b⟩ => h i j b

/-- A bit selects one of two laws: draw from both, and keep one of the results. -/
theorem ShallowRandom.select {f g : X → Law Y} (hf : ShallowRandom w d f) (hg : ShallowRandom w d g) :
    ShallowRandom w (d + 2) fun x : X × Bool => if x.2 then f x.1 else g x.1 := by
  have b : Shallow w 0 fun z : (X × Bool) × Y × Y => z.1.2 = true := .wire _
  have first : ShallowMap w 0 fun z : (X × Bool) × Y × Y => z.2.1 := .wiring
  have second : ShallowMap w 0 fun z : (X × Bool) × Y × Y => z.2.2 := .wiring
  have keep : ShallowMap w 2 fun z : (X × Bool) × Y × Y => if z.1.2 then z.2.1 else z.2.2 := fun j =>
    ((b.and (first j)).or (b.not.and (second j))).congr fun ((_, b), _) => by cases b <;> simp
  refine (((hf.prod hg).comp_wiring Prod.fst).map (g := fun x y => if x.2 then y.1 else y.2) keep).congr ?_
  rintro ⟨x, _ | _⟩
  exacts [(Law.prod_map_snd ..).symm, (Law.prod_map_fst ..).symm]

/-! ## Polynomial size -/

private theorem size_le (two : 2 ≤ N) (short : len Y ≤ N ^ a) :
    len Y * (N ^ b + 1) ^ (d + 1) ≤ N ^ (a + (b + 1) * (d + 1)) := by
  rw [pow_add N a, pow_mul]
  exact Nat.mul_le_mul short (Nat.pow_le_pow_left (Nat.pow_lt_pow_succ two) _)

/-- If the fan-in and the number of outputs are powers of `N`, so is the size. -/
theorem ShallowMap.inAC0_pow {f : X → Y} (h : ShallowMap (N ^ b) d f) (two : 2 ≤ N) (short : len Y ≤ N ^ a)
    (wide : b ≠ 0 := by omega) (deep : 0 < d := by omega) : InAC0 f (N ^ (a + (b + 1) * (d + 1))) d :=
  (h.inAC0 (two.trans (Nat.le_self_pow wide N)) deep).mono (size_le two short) le_rfl

theorem ShallowRandom.inAC0_pow [Faithful Y] {f : X → Law Y} (h : ShallowRandom (N ^ b) d f) (two : 2 ≤ N)
    (short : len Y ≤ N ^ a) (wide : b ≠ 0 := by omega) (deep : 0 < d := by omega) :
    RandomInAC0 f (N ^ (a + (b + 1) * (d + 1))) d :=
  (h.inAC0 (two.trans (Nat.le_self_pow wide N)) deep).mono (size_le two short) le_rfl

theorem len_option_bool : len (Option Bool) = 2 := show Nat.card (Unit ⊕ Unit) = 2 by simp

theorem SchemeInAC0.of_formulas [Faithful X] [Faithful Y] [Faithful Z] {E : Encryption X Y Bool Z}
    (gen : ShallowLaw (N ^ b) d E.gen) (enc : ShallowRandom (N ^ b) d (Function.uncurry E.enc))
    (dec : ShallowMap (N ^ b) d (Function.uncurry E.dec)) (two : 2 ≤ N) (pk : len X ≤ N ^ a) (sk : len Y ≤ N ^ a)
    (ct : len Z ≤ N ^ a) (wide : b ≠ 0 := by omega) (deep : 0 < d := by omega) :
    SchemeInAC0 E (N ^ (a + 1 + (b + 1) * (d + 1))) d := by
  have double : N ^ a * 2 ≤ N ^ (a + 1) := Nat.mul_le_mul_left _ two
  have size : N ^ (a + 1) ≤ N ^ (a + 1 + (b + 1) * (d + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have answer : len (Option Bool) ≤ N ^ (a + 1) := len_option_bool ▸ two.trans (Nat.le_self_pow (by omega) N)
  exact ⟨gen.inAC0_pow two (by rw [len_prod]; omega), enc.inAC0_pow two (by omega), dec.inAC0_pow two answer, by omega⟩

end ConstantDepthEncryption
