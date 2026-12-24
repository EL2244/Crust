import FregeModP.Background.Indicators
/-! # Rules for calculating with degrees -/
noncomputable section
namespace FregeModP.Equations
open Finset
variable {p : ℕ} {Ω α : Type} (E : Equations p Ω) [E.Filtered] {a b c : ℕ} {f g : Ω → ZMod p}

instance : SetLike.GradedMonoid E.B where
  one_mem := Filtered.one_mem
  mul_mem j k _ _ hf hg := Filtered.B_mul_B j k (Submodule.mul_mem_mul hf hg)

theorem mono_B (hf : f ∈ E.B a) (h : a ≤ b) : f ∈ E.B b := Filtered.B_mono h hf

theorem mono_I (hf : f ∈ E.I a) (h : a ≤ b) : f ∈ E.I b := Filtered.I_mono h hf

theorem one_mem (a : ℕ) : 1 ∈ E.B a := E.mono_B Filtered.one_mem a.zero_le

theorem const_mem (x : ZMod p) (a : ℕ) : (fun _ => x) ∈ E.B a :=
  mem_of_eq ((E.B a).smul_mem x (E.one_mem a)) (funext fun _ => by simp)

theorem one_sub_mem (hf : f ∈ E.B a) : 1 - f ∈ E.B a := (E.B a).sub_mem (E.one_mem a) hf

theorem mul_mem (hf : f ∈ E.B a) (hg : g ∈ E.B b) (h : a + b ≤ c) : f * g ∈ E.B c :=
  E.mono_B (SetLike.mul_mem_graded hf hg) h

/-- A multiple of a test is a test. -/
theorem mul_test (hf : f ∈ E.B a) (hg : g ∈ E.I b) (h : a + b ≤ c) : f * g ∈ E.I c :=
  E.mono_I (Filtered.B_mul_I a b (Submodule.mul_mem_mul hf hg)) h

theorem pow_mem (hf : f ∈ E.B a) (n : ℕ) : f ^ n ∈ E.B (n * a) := SetLike.pow_mem_graded n hf

theorem prod_mem {s : Finset α} {f : α → Ω → ZMod p} (h : ∀ i ∈ s, f i ∈ E.B a) : ∏ i ∈ s, f i ∈ E.B (#s * a) := by
  simpa using SetLike.prod_mem_graded E.B (fun _ => a) f h

/-- Products of functions that are equal modulo the tests are equal modulo the tests. -/
theorem prod_sub_prod_mem {s : Finset α} {f g : α → Ω → ZMod p} (hg : ∀ i ∈ s, g i ∈ E.B a)
    (h : ∀ i ∈ s, f i - g i ∈ E.I a) : ∏ i ∈ s, f i - ∏ i ∈ s, g i ∈ E.I (#s * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [forall_mem_insert] at h hg
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    have hf : f i ∈ E.B a := mem_of_eq (add_mem (Filtered.I_le_B a h.1) hg.1) (by ring)
    exact mem_of_eq (add_mem (E.mul_test hf (ih hg.2 h.2) (by omega)) (E.mul_test (E.prod_mem hg.2) h.1 le_rfl))
      (by ring)

end FregeModP.Equations
