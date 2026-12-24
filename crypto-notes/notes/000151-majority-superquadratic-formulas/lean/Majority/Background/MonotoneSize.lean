import Majority.Background.FormulaSize

/-!
# Monotone functions and monotone formula size

The monotone functions are exactly those with a monotone formula, and `Lmon` is subadditive on them.
-/

namespace Majority
open Complexity

variable {ι : Type} {f g : BoolFn ι}

theorem monotone_gate (c : Bool) (hf : Monotone f) (hg : Monotone g) : Monotone (gate c f g) := fun _ _ h =>
  (by decide : ∀ c a a' b b' : Bool, a ≤ a' → b ≤ b' → (if a = c then c else b) ≤ if a' = c then c else b')
    c _ _ _ _ (hf h) (hg h)

theorem monotone_restrict (hf : Monotone f) (ρ : Restriction ι) : Monotone (restrict f ρ) := fun x y h => hf fun i => by
  unfold Restriction.fill
  cases ρ i
  exacts [h i, le_rfl]

theorem monotone_of_isMonotone {F : DeMorganFormula ι} (h : F.IsMonotone) : Monotone F.eval := by
  induction F with
  | const b => exact monotone_const
  | lit i b => cases h; exact fun x y h => by simpa [DeMorganFormula.eval] using h i
  | and F G hF hG => exact (congrArg Monotone (gate_false _ _)).mp (monotone_gate false (hF h.1) (hG h.2))
  | or F G hF hG => exact (congrArg Monotone (gate_true _ _)).mp (monotone_gate true (hF h.1) (hG h.2))

theorem Lmon_le_size {F : DeMorganFormula ι} (h : F.IsMonotone) : Lmon F.eval ≤ F.size := Nat.sInf_le ⟨F, h, rfl, rfl⟩

@[simp] theorem Lmon_const (b : Bool) : Lmon (fun _ => b : BoolFn ι) = 0 := Nat.le_zero.1 (Lmon_le_size (F := .const b) trivial)

theorem Lmon_variable (i : ι) : Lmon (fun x => x i) ≤ 1 :=
  Nat.sInf_le ⟨.lit i true, rfl, funext fun x => by simp [DeMorganFormula.eval], rfl⟩

theorem majority_eq_threshold (n : ℕ) : majority n = threshold n (n / 2 + 1) :=
  funext fun _ => decide_eq_decide.2 (by omega)

theorem monotone_threshold (n k : ℕ) : Monotone (threshold n k) := fun _ _ h =>
  Bool.le_iff_imp.2 fun hx => decide_eq_true ((of_decide_eq_true hx).trans (strictMono_ones.monotone h))

theorem monotone_majority (n : ℕ) : Monotone (majority n) := majority_eq_threshold n ▸ monotone_threshold _ _

variable [DecidableEq ι]

/-- A monotone function is sensitive only to the bits that agree with its value. -/
theorem flipAt_of_monotone (hf : Monotone f) {i : ι} {x : ι → Bool} (h : x i ≠ f x) : f (flipAt i x) = f x := by
  cases hx : f x <;> rw [hx] at h
  · exact le_antisymm (hx ▸ hf fun j => by by_cases e : j = i <;> simp_all) (Bool.false_le _)
  · exact le_antisymm (Bool.le_true _) (hx ▸ hf fun j => by by_cases e : j = i <;> simp_all)

variable [Fintype ι]

theorem exists_monotoneFormula (hf : Monotone f) : ∃ F : DeMorganFormula ι, F.IsMonotone ∧ F.eval = f := by
  induction f using shannon_induction with
  | const b => exact ⟨.const b, trivial, rfl⟩
  | step f i ih =>
    have update {x y : ι → Bool} {a b : Bool} (h : x ≤ y) (hab : a ≤ b) :
        f (Function.update x i a) ≤ f (Function.update y i b) :=
      hf fun j => by simp only [Function.update_apply]; split_ifs; exacts [hab, h j]
    choose F mono eval using fun b => ih b fun _ _ h => update h le_rfl
    refine ⟨.or (F false) (.and (.lit i true) (F true)), ⟨mono _, rfl, mono _⟩, funext fun x => ?_⟩
    conv_rhs => rw [← Function.update_eq_self i x]
    simp only [DeMorganFormula.eval, eval]
    cases x i
    · simp
    · exact (by decide : ∀ a b : Bool, a ≤ b → (a || true == true && b) = b) _ _ (update le_rfl (by decide))

theorem exists_smallest_monotoneFormula (hf : Monotone f) :
    ∃ F : DeMorganFormula ι, F.IsMonotone ∧ F.eval = f ∧ F.size = Lmon f :=
  let ⟨F, mono, eval⟩ := exists_monotoneFormula hf
  Nat.sInf_mem (s := {s | ∃ F : DeMorganFormula ι, F.IsMonotone ∧ F.eval = f ∧ F.size = s}) ⟨_, F, mono, eval, rfl⟩

theorem L_le_Lmon (hf : Monotone f) : L f ≤ Lmon f := by
  obtain ⟨F, -, rfl, size⟩ := exists_smallest_monotoneFormula hf
  exact size ▸ L_le_size F

theorem Lmon_gate_le (c : Bool) (hf : Monotone f) (hg : Monotone g) : Lmon (gate c f g) ≤ Lmon f + Lmon g := by
  obtain ⟨F, hF, rfl, sizeF⟩ := exists_smallest_monotoneFormula hf
  obtain ⟨G, hG, rfl, sizeG⟩ := exists_smallest_monotoneFormula hg
  rw [← sizeF, ← sizeG]
  cases c
  · rw [gate_false]; exact Lmon_le_size (F := .and F G) ⟨hF, hG⟩
  · rw [gate_true]; exact Lmon_le_size (F := .or F G) ⟨hF, hG⟩

end Majority
