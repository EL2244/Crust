import Vrf.Lattice.Statement.Moves
/-! # The four sets meet `Sized`, and drawn secrets are small -/
namespace Vrf.Lattice

theorem allSized : AllSized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> decide +kernel

variable {L : ℕ}
theorem abs_ternary (s : Stream L) (start i : ℕ) : |ternary s start i| ≤ 1 := by
  unfold ternary; rw [abs_le]; omega
theorem fixedWeight_abs (s : Stream L) (n w start : ℕ) : ∀ a ∈ fixedWeight s n w start, |a| ≤ 1 := by
  induction n generalizing w start with
  | zero => simp [fixedWeight]
  | succ n ih =>
    intro a ha
    rw [fixedWeight] at ha
    generalize word s start 24 = u at ha
    split_ifs at ha <;> rcases List.mem_cons.1 ha with e | h
    · rw [e, abs_pow, abs_neg, abs_one, one_pow]
    · exact ih _ _ _ h
    · rw [e]; decide
    · exact ih _ _ _ h
theorem abs_getD_fixedWeight (s : Stream L) (n w start i : ℕ) : |(fixedWeight s n w start).getD i 0| ≤ 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (fixedWeight s n w start)[i]? with
  | none => simp
  | some a => exact fixedWeight_abs s n w start a (List.mem_of_getElem? h)
theorem ternary_of {f : ℕ → ℤ} (h : ∀ i, |f i| ≤ 1) (n k : ℕ) : Ternary (Vec.of n f k) := fun _ _ => h _
theorem ternary_blocks {f : ℕ → ℤ} (h : ∀ i, |f i| ≤ 1) (r n k : ℕ) (a : Fin r) : Ternary (Blocks.of r n f k a) := fun _ _ => h _
/-- Each stream gives small secrets. -/
theorem Secrets.draw_small (P : Params) (s : P.Stream) : (Secrets.draw P s).Small :=
  have t := abs_ternary s P.afterWeight
  ⟨ternary_of (abs_getD_fixedWeight s _ _ _) _ _, ternary_of t _ _, ternary_of t _ _, ternary_of t _ _, ternary_of t _ _,
    ternary_of t _ _, ternary_of t _ _, ternary_blocks t _ _ _, ternary_blocks t _ _ _, ternary_blocks t _ _ _,
    ternary_blocks t _ _ _, ternary_blocks t _ _ _, ternary_blocks t _ _ _, ternary_blocks t _ _ _⟩
/-- A draw of Uniform(M) lies in [0, M). -/
theorem uniform_nonneg (s : Stream L) (start M i : ℕ) : 0 ≤ uniform s start M i := Int.natCast_nonneg _
theorem uniform_lt (s : Stream L) (start : ℕ) {M : ℕ} (hM : 0 < M) (i : ℕ) : uniform s start M i < M := by
  unfold uniform
  rw [List.getD_eq_getElem?_getD, Int.ofNat_lt]
  cases h : ((tries s start M).filter (· < M))[i]? with
  | none => exact hM
  | some a => simpa using (List.mem_filter.1 (List.mem_of_getElem? h)).2
end Vrf.Lattice
