import Superquadratic.Main
/-!
# Systems with fewer connectives (Section 6)

Six more rules lead from a respelled formula back to the formula itself, with one line for each subformula. This costs
O(n²) symbols, which is negligible against the lower bound.
-/
namespace Superquadratic
open ProofSystems ProofSystems.Frege Filter
attribute [local irreducible] tseitin

section
variable {V ι : Type}

theorem exists_mem_vars_of_subst {C : Formula ι} {τ : ι → Formula V} {v : V} (h : v ∈ (C.subst τ).vars) :
    ∃ i, v ∈ (τ i).vars := by
  induction C <;> simp only [Formula.subst, Formula.vars, List.mem_append, List.not_mem_nil] at h <;> grind

theorem size_subst_le_of_nodup [Fintype ι] [DecidableEq ι] {C : Formula ι} (once : C.vars.Nodup) (τ : ι → Formula V) :
    (C.subst τ).size ≤ C.size + ∑ i, (τ i).size := by
  have : (C.subst τ).size ≤ C.size + (C.vars.map fun i => (τ i).size).sum := by
    clear once
    induction C <;> simp [Formula.subst, Formula.size, Formula.vars] <;> omega
  rw [← List.sum_toFinset _ once] at this
  exact this.trans (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _)

end

namespace Spelling
variable {V : Type} (σ : Spelling)

theorem eval_apply (A : Formula V) (x : V → Bool) : (σ.apply A).eval x = A.eval x := by
  induction A <;> simp [apply, Formula.eval, σ.eval_not, σ.eval_and, σ.eval_or, σ.eval_imp, *]

theorem vars_apply (A : Formula V) : (σ.apply A).vars ⊆ A.vars := by
  induction A with
  | var | const => exact List.Subset.refl _
  | not A ih => exact fun v hv => let ⟨_, h⟩ := exists_mem_vars_of_subst hv; ih h
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    intro v hv
    obtain ⟨i, h⟩ := exists_mem_vars_of_subst hv
    fin_cases i
    exacts [List.mem_append_left _ (ihA h), List.mem_append_right _ (ihB h)]

/-- The factor by which formulas grow. -/
def cost : ℕ := σ.not.size + σ.and.size + σ.or.size + σ.imp.size

theorem size_apply_le (A : Formula V) : (σ.apply A).size ≤ σ.cost * A.size := by
  obtain ⟨once_not, once_and, once_or, once_imp⟩ := σ.once
  have binary {C : Formula (Fin 2)} (once : C.vars.Nodup) (le : C.size ≤ σ.cost) {A B : Formula V}
      (hA : (σ.apply A).size ≤ σ.cost * A.size) (hB : (σ.apply B).size ≤ σ.cost * B.size) :
      (C.subst ![σ.apply A, σ.apply B]).size ≤ σ.cost * (A.size + B.size + 1) := by
    have := size_subst_le_of_nodup once ![σ.apply A, σ.apply B]
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [mul_add, mul_add]
    omega
  induction A with
  | var | const => have := σ.not.size_pos; simp only [apply, Formula.size, cost]; omega
  | not A ih =>
    have := size_subst_le_of_nodup once_not fun _ => σ.apply A
    have : σ.not.size ≤ σ.cost := by unfold cost; omega
    simp only [Finset.univ_unique, Finset.sum_singleton] at *
    rw [apply, Formula.size, mul_add]
    omega
  | and A B ihA ihB => exact binary once_and (by unfold cost; omega) ihA ihB
  | or A B ihA ihB => exact binary once_or (by unfold cost; omega) ihA ihB
  | imp A B ihA ihB => exact binary once_imp (by unfold cost; omega) ihA ihB

/-- The formulas of σ use only connectives of the basis. -/
def Over (basis : List Connective) : Prop :=
  σ.not.Over basis ∧ σ.and.Over basis ∧ σ.or.Over basis ∧ σ.imp.Over basis

theorem over_apply {basis : List Connective} (h : σ.Over basis) {A : Formula V}
    (hA : A.Over (.not :: .and :: .or :: .imp :: basis)) : (σ.apply A).Over basis := by
  obtain ⟨not, and, or, imp⟩ := h
  induction A with
  | var => trivial
  | const => simpa [Formula.Over, apply] using hA
  | not A ih => exact not.subst fun _ => ih hA.2
  | and A B ihA ihB => exact and.subst (Fin.forall_fin_two.2 ⟨ihA hA.2.1, ihB hA.2.2⟩)
  | or A B ihA ihB => exact or.subst (Fin.forall_fin_two.2 ⟨ihA hA.2.1, ihB hA.2.2⟩)
  | imp A B ihA ihB => exact imp.subst (Fin.forall_fin_two.2 ⟨ihA hA.2.1, ihB hA.2.2⟩)

theorem apply_subst {ι : Type} (P : Formula ι) (τ : ι → Formula V) :
    σ.apply (P.subst τ) = (σ.apply P).subst fun i => σ.apply (τ i) := by
  induction P with
  | var | const => rfl
  | not A ih => simp only [Formula.subst, apply, Formula.subst_subst, ih]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Formula.subst, apply, Formula.subst_subst, ihA, ihB]
    exact congrArg (Formula.subst · _) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- From p' ↔ p and q' ↔ q infer P'(p', q') ↔ P(p, q), where P' is the respelling of P. -/
def congruenceRule (P : Formula (Fin 2)) : Rule :=
  ⟨[iff (.var 0) (.var 1), iff (.var 2) (.var 3)],
    iff ((σ.apply P).subst ![.var 0, .var 2]) (P.subst ![.var 1, .var 3]), fun x h => by
      simp only [List.forall_mem_cons, eval_iff] at h
      rw [eval_iff, Formula.eval_subst, Formula.eval_subst, eval_apply]
      exact congrArg (P.eval ·) (funext (Fin.forall_fin_two.2 ⟨h.1, h.2.1⟩))⟩

/-- Infer p ↔ p. -/
def reflexivityRule : Rule := ⟨[], iff (.var 0) (.var 0), fun _ _ => eval_iff.2 rfl⟩

/-- From p and p ↔ q infer q. -/
def transportRule : Rule := ⟨[.var 0, iff (.var 0) (.var 1)], .var 1, fun x h => by
  simp only [List.forall_mem_cons, eval_iff] at h
  exact h.2.1.symm.trans h.1⟩

def rules : System := transportRule :: reflexivityRule ::
  [∼(.var 0), .var 0 ⋏ .var 1, .var 0 ⋎ .var 1, .var 0 ⇒ .var 1].map σ.congruenceRule

variable {F : System} {Hyp : Formula V → Prop}

theorem infers_congruence {P : Formula (Fin 2)} (mem : σ.congruenceRule P ∈ F) (A B : Formula V) :
    F.Infers Hyp [iff (σ.apply A) A, iff (σ.apply B) B] (iff (σ.apply (P.subst ![A, B])) (P.subst ![A, B])) := by
  let τ : ℕ → Formula V := ([σ.apply A, A, σ.apply B].getD · B)
  have left : ((σ.apply P).subst ![.var 0, .var 2]).subst τ = σ.apply (P.subst ![A, B]) := by
    rw [apply_subst, Formula.subst_subst]
    exact congrArg (Formula.subst · _) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have right : (P.subst ![.var 1, .var 3]).subst τ = P.subst ![A, B] := by
    rw [Formula.subst_subst]
    exact congrArg (Formula.subst · _) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [← left, ← right]
  exact .rule τ mem

/-- A formula is proved equivalent to its respelling, one subformula at a time. -/
theorem derive_iff (sub : σ.rules ⊆ F) (A : Formula V) : ∃ lines, Derivation (F.Infers Hyp) lines ∧
    iff (σ.apply A) A ∈ lines ∧ lines.length ≤ A.size ∧ ∀ L ∈ lines, L.size ≤ (2 * σ.cost + 7) * A.size := by
  have top (A : Formula V) : (iff (σ.apply A) A).size ≤ (2 * σ.cost + 7) * A.size := by
    have := σ.size_apply_le A
    have := A.size_pos
    simp only [iff, Formula.size, add_mul, mul_assoc]
    omega
  have leaf (A : Formula V) (same : σ.apply A = A) : ∃ lines, Derivation (F.Infers Hyp) lines ∧
      iff (σ.apply A) A ∈ lines ∧ lines.length ≤ A.size ∧ ∀ L ∈ lines, L.size ≤ (2 * σ.cost + 7) * A.size := by
    have infers : F.Infers Hyp [] (iff A A) := .rule (r := reflexivityRule) (fun _ => A) (sub (by simp [rules]))
    exact ⟨[iff (σ.apply A) A], .cons .nil (same.symm ▸ infers) (List.Subset.refl _), .head _, A.size_pos,
      List.forall_mem_singleton.2 (top A)⟩
  induction A with
  | var | const => exact leaf _ rfl
  | not A ih =>
    obtain ⟨lines, derived, mem, length, size⟩ := ih
    refine ⟨_, derived.cons (σ.infers_congruence (P := ∼(.var 0)) (sub (by simp [rules])) A A) (by simp [mem]), .head _,
      Nat.succ_le_succ length, List.forall_mem_cons.2 ⟨top _, fun L hL => (size L hL).trans ?_⟩⟩
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    obtain ⟨left, dA, memA, lengthA, sizeA⟩ := ihA
    obtain ⟨right, dB, memB, lengthB, sizeB⟩ := ihB
    have both (P : Formula (Fin 2)) (mem : σ.congruenceRule P ∈ σ.rules) :=
      (dA.append dB).cons (σ.infers_congruence (sub mem) A B) (by simp [memA, memB])
    refine ⟨_ :: (left ++ right), ?_, .head _, by simp only [List.length_cons, List.length_append, Formula.size]; omega,
      List.forall_mem_cons.2 ⟨top _, List.forall_mem_append.2 ⟨fun L hL => (sizeA L hL).trans ?_,
        fun L hL => (sizeB L hL).trans ?_⟩⟩⟩
    · first
        | exact both (.var 0 ⋏ .var 1) (by simp [rules])
        | exact both (.var 0 ⋎ .var 1) (by simp [rules])
        | exact both (.var 0 ⇒ .var 1) (by simp [rules])
    all_goals exact Nat.mul_le_mul_left _ (by simp only [Formula.size]; omega)

/-- A proof of the respelling of A extends to a proof of A with O(size(A)²) more symbols. -/
theorem proof_of_apply (F : System) {A : Formula V} {lines : List (Formula V)} (proof : F.Proof (σ.apply A) lines) :
    ∃ lines', System.Proof (σ.rules ++ F) A lines' ∧
      proofSize lines' ≤ proofSize lines + (2 * σ.cost + 8) * A.size ^ 2 := by
  obtain ⟨bridge, derived, mem, length, size⟩ :=
    σ.derive_iff (F := σ.rules ++ F) (Hyp := fun _ => False) (List.subset_append_left _ _) A
  have given : Derivation (System.Infers (σ.rules ++ F) fun _ => False) lines := proof.1.mono fun _ _ infers => by
    cases infers with
    | hypothesis none => exact none.elim
    | rule τ mem => exact .rule τ (List.mem_append_right _ mem)
  have last : System.Infers (σ.rules ++ F) (fun _ => False) [σ.apply A, iff (σ.apply A) A] A :=
    .rule (r := transportRule) ([σ.apply A].getD · A) (by simp [rules])
  refine ⟨_, ⟨(derived.append given).cons last (by simp [mem, proof.2]), .head _⟩, ?_⟩
  have := (proofSize_le size).trans (Nat.mul_le_mul_right _ length)
  have := A.size_pos
  rw [proofSize_cons, proofSize_append]
  nlinarith

end Spelling

/-- A constant multiple of the size of τ is still at most N r. -/
theorem mul_size_bound_le (k : ℕ) : for_large_b k * (45 * (area + 1) * (42 * μ + 9) ^ 33) ≤ r := by
  filter_upwards [polylog_le_r (fun _ => k * (45 * (area + 1)) * 51 ^ 33) 33, large_μ_pos] with _ h pos
  rw [mul_assoc _ (51 ^ 33), ← mul_pow] at h
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h

theorem hardInOtherSpellings_family {κ : ℕ} {c : ℝ} (ge : 88 ≤ κ) (dvd : 8 ∣ κ) (two : 2 ≤ c)
    (hc : c * (14 * κ + 1) < (28 + 1 / 4) * κ - 20) : HardInOtherSpellings c (family κ) := by
  intro σ F
  have pos : (0 : ℝ) < 14 * κ + 1 := by positivity
  obtain ⟨c', lt, hc'⟩ := exists_between ((lt_div_iff₀ pos).2 hc)
  have hard := hard_family ge dvd (by linarith) ((lt_div_iff₀ pos).1 hc')
  have room : ∀ᶠ n : ℕ in atTop, (2 * σ.cost + 9 : ℝ) ≤ (n : ℝ) ^ (c' - c) :=
    ((tendsto_rpow_atTop (sub_pos.2 lt)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hard.long_proofs (σ.rules ++ F), hard.small, room, eventually_ge_atTop 1, bFor_spec κ,
    (tendsto_bFor κ).eventually (eventually_large.1 (mul_size_bound_le σ.cost) κ ge dvd)]
    with n long small room one spec polylog A perm
  have size : A.size = (family κ n).size := size_eq_of_perm perm
  refine ⟨?_, fun lines proof => ?_⟩
  · letI : Parameters := ⟨κ, bFor κ n⟩
    calc _ ≤ σ.cost * τ.size := (σ.size_apply_le A).trans_eq (congrArg _ size)
      _ ≤ N * (σ.cost * _) := (Nat.mul_le_mul_left _ size_τ_le).trans_eq (mul_left_comm _ _ _)
      _ ≤ N * r := Nat.mul_le_mul_left _ polylog
      _ ≤ n := N_mul_r_eq.trans_le spec.1
  · obtain ⟨lines', proof', short⟩ := σ.proof_of_apply F proof
    have one : (1 : ℝ) ≤ n := mod_cast one
    have square : (A.size : ℝ) ^ 2 ≤ (n : ℝ) ^ c :=
      calc (A.size : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr; exact size.trans_le small
        _ ≤ _ := by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le one two
    have short : (proofSize lines' : ℝ) ≤ proofSize lines + (2 * σ.cost + 8) * (A.size : ℝ) ^ 2 := mod_cast short
    have split : (n : ℝ) ^ c' = (n : ℝ) ^ (c' - c) * (n : ℝ) ^ c := by
      rw [← Real.rpow_add (by linarith), sub_add_cancel]
    have := long A lines' perm proof'
    have := mul_le_mul_of_nonneg_right room (Real.rpow_nonneg n.cast_nonneg c)
    have := mul_le_mul_of_nonneg_left square (by positivity : (0 : ℝ) ≤ 2 * σ.cost + 8)
    linarith

theorem HardInOtherSpellings.mono {c c' : ℝ} {A : ℕ → Formula ℕ} (h : HardInOtherSpellings c' A) (le : c ≤ c') :
    HardInOtherSpellings c A := fun σ F => by
  filter_upwards [h σ F, eventually_ge_atTop 1] with n long pos A' perm
  exact ⟨(long A' perm).1, fun lines proof =>
    (Real.rpow_le_rpow_of_exponent_le (mod_cast pos) le).trans_lt ((long A' perm).2 lines proof)⟩

/-- **Section 6.** -/
theorem fewer_connectives : FewerConnectives := by
  refine ⟨fun c hc => ?_, hardInOtherSpellings_family (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨c', le, two, hc'⟩ : ∃ c', c ≤ c' ∧ 2 ≤ c' ∧ c' < 2 + 1 / 56 :=
    ⟨max c 2, le_max_left _ _, le_max_right _ _, max_lt hc (by norm_num)⟩
  filter_upwards [eventually_ge_atTop 88,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / (2 + 1 / 56 - c')))] with κ ge big dvd
  refine (hardInOtherSpellings_family ge dvd two ?_).mono le
  linarith [(div_le_iff₀ (sub_pos.2 hc')).1 big]

end Superquadratic
