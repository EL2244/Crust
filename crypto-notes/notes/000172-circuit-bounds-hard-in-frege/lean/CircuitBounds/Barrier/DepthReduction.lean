import CircuitBounds.Barrier.Translation
/-!
# Frege proofs can be made shallow at a subexponential cost

This is the theorem of Filmus, Pitassi and Santhanam. We translate every line. Since the translation provably commutes with the
connectives, the translation of an inference is provably equivalent to another instance of the same rule.
-/
namespace CircuitBounds.Barrier
open ProofSystems Frege
variable {V W : Type} {φ : Formula V → Formula V} {F : System} {H S j : ℕ}

namespace Translates
variable (translates : Translates φ H j S)
include translates

/-- The translation commutes with a whole shallow formula `P`, one connective at a time. -/
theorem commutes (σ : W → Formula V) {P : Formula W} (small : Small H j P) (size : (P.subst σ).size ≤ S) :
    rules.Derives (Small H (j + j + 3)) [] (φ (P.subst σ) ⇔ P.subst (φ ∘ σ)) (P.size * (8 ^ (H * j) + 2)) := by
  have inside {P : Formula W} (small : Small H j P) : Small H (j + j) (P.subst (φ ∘ σ)) :=
    small.subst fun _ => translates.small _
  have line {A B} (small : Small H (j + j + 1) B) : Small H (j + j + 3) (φ A ⇔ B) := .iff (translates.small A).mono small
  induction P using formula_induction with
  | var v => exact ((Step.refl _).derives (line (translates.small _).mono)).le (by simp [Formula.size])
  | const b =>
    have same := (Step.refl _).derives (line (translates.small (.const b)).mono)
    simp only [Formula.subst, translates.const] at same ⊢
    exact same.le (by simp [Formula.size])
  | not P ih =>
    exact (System.Derives.trans₂ (translates.not _ size |>.mono (by omega) le_rfl) (ih small.of_not (Nat.le_of_succ_le size))
      ((Step.replace .not ..).derives (line (inside small.of_not).not))).le (by rw [Formula.size]; linarith)
  | binary op P Q left right =>
    obtain ⟨smallP, smallQ⟩ := small.of_apply
    simp only [op.subst_apply, op.size_apply] at size ⊢
    have half := System.Derives.trans₂ (translates.binary op _ _ size |>.mono (by omega) le_rfl) (left smallP (by omega))
      ((Step.replace (.left op _) ..).derives (line ((inside smallP).apply op (translates.small _).mono)))
    exact (half.trans₂ (right smallQ (by omega))
      ((Step.replace (.right op _) ..).derives (line ((inside smallP).apply op (inside smallQ))))).le (by linarith)

/-- So one can pass from the translation of an instance of `P` to an instance of `P`, and back. -/
theorem exchange (σ : W → Formula V) {P : Formula W} (small : Small H j P) (size : (P.subst σ).size ≤ S) :
    (F ++ rules).Derives (Small H (j + j + 3)) [φ (P.subst σ)] (P.subst (φ ∘ σ)) (((2 ^ H) ^ j) ^ 5) ∧
      (F ++ rules).Derives (Small H (j + j + 3)) [P.subst (φ ∘ σ)] (φ (P.subst σ)) (((2 ^ H) ^ j) ^ 5) := by
  have cost : P.size * (8 ^ (H * j) + 2) + 1 ≤ ((2 ^ H) ^ j) ^ 5 := by
    have few := small.size_lt
    rw [show 8 ^ (H * j) = ((2 ^ H) ^ j) ^ 3 by rw [show 8 = 2 ^ 3 from rfl]; simp only [← pow_mul]; rw [mul_comm]]
    generalize (2 ^ H) ^ j = B at *
    have two : 2 ≤ B := lt_of_le_of_lt P.size_pos few
    calc _ ≤ B * (B ^ 3 + 2) := Nat.mul_lt_mul_of_pos_right few (by omega)
      _ ≤ B * (B ^ 3 * 2) := Nat.mul_le_mul_left _ (by have := Nat.le_self_pow three_ne_zero B; omega)
      _ ≤ B * (B ^ 3 * B) := by gcongr
      _ = _ := by ring
  have same {Γ} := (translates.commutes σ small size).weaken (List.nil_subset Γ)
  constructor <;> refine ((same.cut ?_).le cost).more_rules (List.subset_append_right ..)
  · exact (Step.forward ..).derives (small.subst fun _ => translates.small _).mono
  · exact (Step.backward ..).derives (translates.small _).mono

/-- The translated lines of a refutation can be filled in to a refutation with small lines. -/
theorem simulates {Φ : CNF V} {lines : List (Formula V)} (short : S < (2 ^ H) ^ j) (large : 3 ≤ j)
    (schemes : ∀ r ∈ F, r.premises.length + 2 ≤ (2 ^ H) ^ j ∧ ∀ P ∈ r.conclusion :: r.premises, Small H j P)
    (derivation : Derivation (F.Infers fun A => ∃ C ∈ Φ, A.IsClause C) lines) (sizes : ∀ A ∈ lines, A.size ≤ S) :
    ∃ new, Derivation (System.Infers (F ++ rules) fun A => ∃ C ∈ Φ, A.IsClause C) new ∧ lines.map φ ⊆ new ∧
      new.length ≤ lines.length * ((2 ^ H) ^ j) ^ 6 ∧ ∀ A ∈ new, Small H (j + j + 3) A := by
  have pos : 0 < ((2 ^ H) ^ j) ^ 5 := by positivity
  have budget {k} (le : k + 2 ≤ (2 ^ H) ^ j) : (k + 2) * ((2 ^ H) ^ j) ^ 5 ≤ ((2 ^ H) ^ j) ^ 6 :=
    (Nat.mul_le_mul_right _ le).trans_eq (pow_succ' ..).symm
  induction derivation with
  | nil => exact ⟨[], .nil, List.Subset.refl _, Nat.zero_le _, nofun⟩
  | @cons earlier premises A _ infers used ih =>
    obtain ⟨size, earlierSizes⟩ := List.forall_mem_cons.1 sizes
    obtain ⟨old, derivation, translated, length, small⟩ := ih earlierSizes
    rw [List.length_cons, Nat.succ_mul]
    cases infers with
    | hypothesis clause =>
      have shallow : Small H j A := ⟨let ⟨_, _, is⟩ := clause; is.depth_le.trans (by omega), by omega⟩
      have enter := (translates.exchange (F := F) .var shallow (by simpa)).2
      rw [show φ ∘ .var = .var from funext translates.var, A.subst_var] at enter
      obtain ⟨new, derivation, more, length', small⟩ := (enter.weaken (Δ := A :: old) (by simp)).extend
        (derivation.cons (.hypothesis clause) (List.nil_subset _)) (List.forall_mem_cons.2 ⟨shallow.mono, small⟩)
      have := budget (k := 0) (by have := A.size_pos; omega)
      exact ⟨new, derivation, List.Subset.trans (List.cons_subset_cons _ (List.subset_cons_of_subset _ translated)) more,
        by rw [List.length_cons] at length'; omega, small⟩
    | @rule r σ mem =>
      obtain ⟨few, shallow⟩ := schemes r mem
      -- Exchange the premises, apply the rule, and exchange the conclusion.
      have apply := System.Derives.rule (P := Small H (j + j + 3)) r (φ ∘ σ) (List.mem_append_left rules mem)
        ((shallow _ (.head _)).subst fun _ => translates.small _).mono
      have whole := derives_of_premises (Γ := old) (apply.trans (translates.exchange σ (shallow _ (.head _)) size).2) <|
        List.forall_mem_map.2 fun P premise =>
          have line := used (List.mem_map_of_mem premise)
          (translates.exchange σ (shallow P (.tail _ premise)) (earlierSizes _ line)).1.weaken
            (by simpa using translated (List.mem_map_of_mem line))
      obtain ⟨new, derivation, more, length', small⟩ := whole.extend derivation small
      rw [List.length_map] at length'
      exact ⟨new, derivation, List.Subset.trans (List.cons_subset_cons _ translated) more, by linarith [budget few], small⟩

end Translates

/-- **Filmus, Pitassi and Santhanam.** A Frege refutation of size `S` yields one of depth `O(d)` and size `2^O(d S^(1/d))`,
in a system with a few more rules. -/
theorem depth_reduction (F : System) : ∃ (F' : System) (C : ℕ), ∀ {V : Type} {Φ : CNF V} {lines} {t d : ℕ}, 0 < t → 0 < d →
    F.Refutation Φ lines → proofSize lines ≤ t ^ d →
    ∃ new, F'.Refutation Φ new ∧ (∀ A ∈ new, A.depth ≤ C * d) ∧ proofSize new ≤ 2 ^ (C * d * t) := by
  obtain ⟨K, bound⟩ : ∃ K, ∀ r ∈ F, proofSize (r.conclusion :: r.premises) ≤ K :=
    ⟨(F.map fun r => proofSize (r.conclusion :: r.premises)).sum,
      fun r mem => List.le_sum_of_mem (List.mem_map.2 ⟨r, mem, rfl⟩)⟩
  refine ⟨F ++ rules, 30 * (K + 6), fun {V Φ lines t d} ht hd refutation size => ?_⟩
  obtain ⟨φ, translates⟩ := exists_translation (V := V) (j := K + 3) ht (by omega) d
  have levels : K + 3 + 3 * d ≤ (K + 6) * d := by linarith [Nat.le_mul_of_pos_right (K + 3) hd]
  generalize hj : K + 3 + 3 * d = j at translates levels
  have short : 3 * t ^ d < (2 ^ (3 * t)) ^ j := calc
    _ ≤ (3 * t) ^ d := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow hd.ne' 3)
    _ < (2 ^ (3 * t)) ^ d := Nat.pow_lt_pow_left Nat.lt_two_pow_self hd.ne'
    _ ≤ _ := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
  have exceeds : j < (2 ^ (3 * t)) ^ j := j.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (Nat.le_self_pow (by omega) 2) j)
  obtain ⟨new, derivation, translated, length, small⟩ := translates.simulates short (by omega)
    (fun r mem => ⟨by have := (length_le_proofSize _).trans (bound r mem); rw [List.length_cons] at this; omega,
      fun P scheme => .of_size_le (by omega) ((size_le_proofSize scheme).trans ((bound r mem).trans (by omega)))⟩)
    refutation.1 fun A line => (size_le_proofSize line).trans (by omega)
  refine ⟨new, ⟨derivation, translates.const false ▸ translated (List.mem_map_of_mem refutation.2)⟩,
    fun A line => (small A line).depth_le.trans (by linarith), ?_⟩
  have few : lines.length ≤ (2 ^ (3 * t)) ^ j := (length_le_proofSize lines).trans (by omega)
  calc proofSize new ≤ new.length * (2 ^ (3 * t)) ^ (3 * j) := proofSize_le fun A line => ((small A line).mono).size_lt.le
    _ ≤ (2 ^ (3 * t)) ^ j * ((2 ^ (3 * t)) ^ j) ^ 6 * (2 ^ (3 * t)) ^ (3 * j) :=
      Nat.mul_le_mul_right _ (length.trans (Nat.mul_le_mul_right _ few))
    _ = 2 ^ (30 * j * t) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right t (by linarith))

end CircuitBounds.Barrier
