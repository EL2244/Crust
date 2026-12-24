import ThreeXors.PuncturedKeys.SizeOfViews
import ThreeXors.PuncturedKeys.Packaging
import ThreeXors.PuncturedKeys.AnyNotion.FromObfuscator

/-! # Both notions hold for the scheme of the chain

It has punctured keys, and it is secure against chosen ciphertexts. The losses are polynomial. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.Cca.Notion
open Pke.Keys Unif

/-- The factor in the loss may be increased. -/
private theorem scale_le {x y n : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε) (le : x ≤ y) :
    x * (ε + 1 / 2 ^ n) ≤ y * (ε + 1 / 2 ^ n) :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (by positivity)

/-- The scheme of the chain has punctured keys. The loss is polynomial, since the views and the reductions have circuits
of polynomial size. -/
theorem punctured_fromChain : punctured.FromChain := by
  intro α e n r₀ b₀ r₁ b₁ S h hr₀ hb₀ hr₁ hb₁
  obtain ⟨c, hc, small⟩ := h.exists_small (.cube hr₀) (.cube hb₀) (.cube hr₁) (.cube hb₁)
  obtain ⟨w, hw, size⟩ := exists_size_of_views h hr₀ hb₀ hr₁ hb₁
  have seed := h.seed.pbound
  refine ⟨fun a => w a + 2 * c a + 12 * (n a + 1), by ptime, fun a correct σ s ε secure room => ?_⟩
  refine (system_punctured correct (small a) secure (size a).1 (size a).2
    (le_trans (Nat.le.intro (k := s * (2 * c a) + (s + 1) * (12 * (n a + 1))) (by ring)) room)).mono ?_
  exact_mod_cast scale_le (x := 12 * (n a + 1)) (n := n a) secure.long.nonneg
    ((Nat.le_add_left _ (w a + 2 * c a)).trans (Nat.le_mul_of_pos_left _ s.succ_pos))

/-- The scheme of the chain is secure against chosen ciphertexts, with a polynomial loss. -/
theorem secure_fromChain : secure.FromChain := by
  intro α e n r₀ b₀ r₁ b₁ S h hr₀ hb₀ hr₁ hb₁
  have seed := h.seed
  obtain ⟨c, hc, small⟩ := h.exists_small (.cube hr₀) (.cube hb₀) (.cube hr₁) (.cube hb₁)
  have capsules : PSpace e fun a => Capsule (n a) := by ptime
  obtain ⟨L, hL, lengths⟩ :=
    (((PTime.len capsules.idx).addNat (PTime.len h.session.idx)).pbound.add (.const 1)).exists_ptime
  have := hL.pbound
  have := seed.pbound
  refine ⟨fun a => 100 * L a * (c a + 1) + 2 * c a + 48 * (n a + 1), by ptime, fun a correct σ s ε safe room => ?_⟩
  refine secure.mono (system_secure correct (small a) safe (lengths a)
    (le_trans (Nat.le.intro (k := s * (2 * c a) + (s + 1) * (48 * (n a + 1))) (by ring)) room)) ?_
  exact_mod_cast scale_le (x := 48 * (s + 1) * (n a + 1))
    (y := (s + 1) * (100 * L a * (c a + 1) + 2 * c a + 48 * (n a + 1)))
    (n := n a) safe.long.nonneg (Nat.le.intro (k := (s + 1) * (100 * L a * (c a + 1) + 2 * c a)) (by ring))

/-- Two notions that hold for the scheme of the chain hold together, with the sum of their losses. -/
theorem FromChain.and {P Q : Notion} (hP : P.FromChain) (hQ : Q.FromChain) : (P.and Q).FromChain := by
  intro α e n r₀ b₀ r₁ b₁ S h hr₀ hb₀ hr₁ hb₁
  obtain ⟨Y, hY, first⟩ := hP h hr₀ hb₀ hr₁ hb₁
  obtain ⟨Z, hZ, second⟩ := hQ h hr₀ hb₀ hr₁ hb₁
  refine ⟨fun a => Y a + Z a, hY.add hZ, fun a correct σ s ε safe room => ?_⟩
  have left := Nat.mul_le_mul_left (s + 1) (Nat.le_add_right (Y a) (Z a))
  have right := Nat.mul_le_mul_left (s + 1) (Nat.le_add_left (Z a) (Y a))
  exact ⟨P.mono (first a correct σ s ε safe (left.trans room))
      (by exact_mod_cast scale_le (n := n a) safe.long.nonneg left),
    Q.mono (second a correct σ s ε safe (right.trans room))
      (by exact_mod_cast scale_le (n := n a) safe.long.nonneg right)⟩

end Pke.Cca.Notion
