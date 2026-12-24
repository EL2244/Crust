import Foundations.Math.TwoPow
import Foundations.Prob.Shared
import Foundations.Extra

/-! Functions that are polynomial in 2^level, and their closure rules. -/

open scoped Classical

noncomputable section

namespace Pke

variable {x y k m n s : ℕ}

theorem add_le_two_pow (hx : x ≤ 2 ^ m) (hy : y ≤ 2 ^ n) : x + y ≤ 2 ^ (m + n + 1) := by
  have := hx.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right m n))
  have := hy.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left n m))
  omega

end Pke

namespace Pke.Asymp

open Filter

universe u

variable {α : Type u} (lev : α → ℕ)

/-- True at all large levels. -/
abbrev Ev (p : α → Prop) : Prop := ∀ᶠ a in comap lev atTop, p a

/-- Polynomial in `2 ^ lev`. -/
def Poly (f : α → ℕ) : Prop := ∃ c, ∀ a, f a ≤ 2 ^ (c * lev a + c)

end Pke.Asymp

namespace Pke.Asymp

open Filter

universe u v

variable {α : Type u} {α' : Type v} {lev : α → ℕ} {f g : α → ℕ} {ε δ : α → ℝ}

theorem ev_iff {p : α → Prop} : Ev lev p ↔ ∃ l₀, ∀ a, l₀ ≤ lev a → p a := by
  rw [Ev, eventually_comap, eventually_atTop]
  exact ⟨fun ⟨l, h⟩ => ⟨l, fun a ha => h _ ha a rfl⟩, fun ⟨l, h⟩ => ⟨l, fun _ hb a e => h a (e ▸ hb)⟩⟩
theorem ev_ge (l₀ : ℕ) : Ev lev fun a => l₀ ≤ lev a := ev_iff.2 ⟨l₀, fun _ h => h⟩
theorem Poly.const (c : ℕ) : Poly lev fun _ => c :=
  ⟨c, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))⟩
theorem Poly.level : Poly lev lev :=
  ⟨1, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
theorem Poly.const_pow (b : ℕ) : Poly lev fun a => b ^ lev a :=
  ⟨b, fun a => (pow_le_two_pow_mul b _).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))⟩
theorem Poly.mul (hf : Poly lev f) (hg : Poly lev g) : Poly lev fun a => f a * g a :=
  let ⟨c, hc⟩ := hf
  let ⟨d, hd⟩ := hg
  ⟨c + d, fun a => (mul_le_pow_add (hc a) (hd a)).trans_eq (congrArg _ (by ring))⟩
theorem Poly.add (hf : Poly lev f) (hg : Poly lev g) : Poly lev fun a => f a + g a :=
  let ⟨c, hc⟩ := hf
  let ⟨d, hd⟩ := hg
  ⟨c + d + 1, fun a => (add_le_two_pow (hc a) (hd a)).trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩
theorem Poly.pow (hf : Poly lev f) (c : ℕ) : Poly lev fun a => f a ^ c := by
  induction c with
  | zero => exact .const 1
  | succ c ih => exact ih.mul hf
theorem Poly.ev_le (h : Poly lev f) : ∃ c, Ev lev fun a => f a ≤ 2 ^ (c * lev a) :=
  let ⟨c, hc⟩ := h
  ⟨2 * c, (ev_ge 1).mono fun a ha => (hc a).trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Pke.Asymp
