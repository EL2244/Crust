import WordEquations.Arithmetic
import WordEquations.Gadgets

/-!
# From arithmetic systems to words (Lemmas 6.1 and 6.2)

Over any two letters, regular systems express divisibility and admissibility. So a gadget defines every relation that an
arithmetic system defines, and multiplication is one of them.
-/

namespace WordEquations

open Function

variable {α β ι : Type} {a b : α}

/-! ## Divisibility -/

/-- **Lemma 6.1.** A rotation that preserves both `aX` and `bX` fixes the one position where they differ. -/
theorem divides_iff (ab : a ≠ b) {u v : ℤ} : Divides u v ↔ ∃ X Y Z₁ Z₂ : List α,
    (a :: X ++ Z₁ = Z₁ ++ a :: Y ∧ Z₂ ++ b :: Y = b :: X ++ Z₂) ∧
      X.length = u - 1 ∧ Z₁.length = v ∧ Z₂.length = v := by
  constructor
  · rintro ⟨hu, hv, dvd⟩
    obtain ⟨X, rfl⟩ : ∃ X : List α, u = (X.length + 1 : ℕ) := ⟨.replicate (u - 1).toNat a, by simp; omega⟩
    obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hv
    obtain ⟨q, rfl⟩ := Int.natCast_dvd_natCast.1 dvd
    obtain ⟨Z₁, h₁, l₁⟩ := exists_commuting_power (a :: X) q
    obtain ⟨Z₂, h₂, l₂⟩ := exists_commuting_power (b :: X) q
    exact ⟨X, X, Z₁, Z₂, ⟨h₁, h₂.symm⟩, by simp [l₁, l₂]⟩
  · rintro ⟨X, Y, Z₁, Z₂, ⟨h₁, h₂⟩, lX, rfl, l₂⟩
    obtain rfl : u = (X.length + 1 : ℕ) := by omega
    refine ⟨by omega, by omega, Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero ?_)⟩
    have ha : (a :: X)[Z₁.length % (X.length + 1)]? = some a := letter_of_period h₁ (by simp)
    have hb : (b :: X)[Z₂.length % (X.length + 1)]? = some b := letter_of_period h₂.symm (by simp)
    rw [Int.ofNat_inj.1 l₂] at hb
    generalize Z₁.length % (X.length + 1) = t at ha hb ⊢
    cases t with
    | zero => rfl
    | succ t => exact absurd (Option.some.inj (ha.symm.trans hb)) ab

/-! ## Three letters from two -/

section TwoLetters

variable {c : Fin 3 → α} {c' : Fin 3 → β} {m : ℤ} {P : Triple}

/-- A map of alphabets, applied letter by letter, takes solutions to solutions. -/
def BorderSystem.map (s : BorderSystem c m P) (f : α → β) : BorderSystem (f ∘ c) m P where
  A i := (s.A i).map f
  B i := (s.B i).map f
  L i := (s.L i).map f
  V i := (s.V i).map f
  eq_A i := by simpa using congrArg (List.map f) (s.eq_A i)
  eq_B i := by simpa using congrArg (List.map f) (s.eq_B i)
  length_A := by simpa using s.length_A
  length_B := by simpa using s.length_B
  length_L := by simpa using s.length_L

/-- Two solutions with the same lengths form one solution over pairs of letters. -/
def BorderSystem.zip (s : BorderSystem c m P) (t : BorderSystem c' m P) : BorderSystem (fun i => (c i, c' i)) m P :=
  have hA (i) : (s.A i).length = (t.A i).length := Int.ofNat_inj.1 ((s.length_A i).trans (t.length_A i).symm)
  have hB (i) : (s.B i).length = (t.B i).length := Int.ofNat_inj.1 ((s.length_B i).trans (t.length_B i).symm)
  have hL (i) : (s.L i).length = (t.L i).length := Int.ofNat_inj.1 ((s.length_L i).trans (t.length_L i).symm)
  { A i := (s.A i).zip (t.A i)
    B i := (s.B i).zip (t.B i)
    L i := (s.L i).zip (t.L i)
    V i := (s.V i).zip (t.V i)
    eq_A i := by simpa [List.zip_append, hA, hL] using congrArg₂ List.zip (s.eq_A i) (t.eq_A i)
    eq_B i := by simpa [List.zip_append, hB, hL] using congrArg₂ List.zip (s.eq_B i) (t.eq_B i)
    length_A := by simpa [hA] using t.length_A
    length_B := by simpa [hB] using t.length_B
    length_L := by simpa [hL] using t.length_L }

/-- **Lemma 6.2.** A triple is admissible if and only if the systems ℰ(a, b, b) and ℰ(b, a, b) are both solvable. -/
theorem admissible_iff (ab : a ≠ b) :
    Admissible m P ↔ 1 ≤ m ∧ Nonempty (BorderSystem ![a, b, b] m P) ∧ Nonempty (BorderSystem ![b, a, b] m P) := by
  refine and_congr_right' ⟨fun ⟨_, c, distinct, ⟨s⟩⟩ => ?_, fun ⟨⟨s⟩, ⟨t⟩⟩ => ⟨_, _, ?_, ⟨s.zip t⟩⟩⟩
  · have any (letters : Fin 3 → α) : Nonempty (BorderSystem letters m P) :=
      extend_comp distinct letters (fun _ => a) ▸ ⟨s.map _⟩
    exact ⟨any _, any _⟩
  · simp [Injective, Fin.forall_fin_succ, ab, ab.symm]

end TwoLetters

/-! ## The gadgets -/

/-- Some gadget over the alphabet `α` defines the relation `R`. -/
def Definable (α : Type) (R : (ι → ℕ) → Prop) : Prop := ∃ G : Gadget α ι, G.Defines R

/-- The system (6.1). -/
def divisibilitySystem (a b : α) : List (WordEquation α) :=
  let X := var 0; let Z₁ := var 1; let Z₂ := var 2; let Y := var 3
  [⟨[letter a, X, Z₁], [Z₁, letter a, Y]⟩, ⟨[Z₂, letter b, Y], [letter b, X, Z₂]⟩]

/-- The system ℰ(a₀, a₁, a₂). -/
def borderEquations (a : Fin 3 → α) : List (WordEquation α) :=
  let A (i : Fin 3) := var i; let B (i : Fin 3) := var (3 + i)
  let L (i : Fin 3) := var (6 + i); let V (i : Fin 3) := var (9 + i)
  [0, 1, 2].flatMap fun i =>
    [⟨[A i, letter (a i), V i], [L (i + 1), A (i + 1)]⟩, ⟨[L i, B i], [B (i + 1), letter (a (i + 1)), V (i + 1)]⟩]

theorem isStrictlyRegular_borderEquations (a : Fin 3 → α) :
    (WordEquation.concat (borderEquations a)).IsStrictlyRegular := by
  change List.Nodup [0, 9, 6, 3, 1, 10, 7, 4, 2, 11, 8, 5] ∧
    List.Perm [0, 9, 6, 3, 1, 10, 7, 4, 2, 11, 8, 5] [7, 1, 4, 10, 8, 2, 5, 11, 6, 0, 3, 9]
  decide

namespace Definable

variable {R R' : (ι → ℕ) → Prop} {m u v : (ι → ℕ) → ℤ} {P : (ι → ℕ) → Triple}

theorem congr (h : Definable α R) (iff : ∀ ξ, R' ξ ↔ R ξ) : Definable α R' :=
  h.imp fun _ hG => hG.congr fun ξ => (iff ξ).symm

theorem and : Definable α R → Definable α R' → Definable α fun ξ => R ξ ∧ R' ξ
  | ⟨_, h⟩, ⟨_, h'⟩ => ⟨_, h.and h'⟩

theorem eq (hu : Affine u) (hv : Affine v) : Definable α fun ξ => u ξ = v ξ :=
  let ⟨f, hf⟩ := hu.sub hv
  ⟨_, (Gadget.defines_linear f).congr fun ξ => by rw [hf, sub_eq_zero]⟩

theorem project [Nonempty α] {R : (ι → ℕ) → ℕ → Prop}
    (h : Definable α fun ξ : ι ⊕ Unit → ℕ => R (fun i => ξ (.inl i)) (ξ (.inr ()))) :
    Definable α fun ξ => ∃ n, R ξ n :=
  let ⟨_, hG⟩ := h
  ⟨_, hG.project.congr fun _ => ⟨fun ⟨η, h⟩ => ⟨η (), h⟩, fun ⟨n, h⟩ => ⟨fun _ => n, h⟩⟩⟩

/-- A strictly regular system in which the lengths of the first `n` variables are prescribed by affine forms. -/
theorem of_system (system : List (WordEquation α)) (regular : (WordEquation.concat system).IsStrictlyRegular)
    {n : ℕ} (ℓ : (ι → ℕ) → Fin n → ℤ) (hℓ : ∀ k, Affine fun ξ => ℓ ξ k) :
    Definable α fun ξ => ∃ σ, (∀ E ∈ system, E.IsSolution σ) ∧ ∀ k : Fin n, (σ k).length = ℓ ξ k := by
  choose f hf using hℓ
  refine ⟨⟨system, (List.finRange n).map fun k : Fin n => .sub (.unknown (.inr k)) ((f k).rename .inl)⟩, regular, ?_⟩
  simp [Gadget.IsSolution, hf, sub_eq_zero]

theorem divides [Nontrivial α] (hu : Affine u) (hv : Affine v) : Definable α fun ξ => Divides (u ξ) (v ξ) := by
  obtain ⟨a, b, ab⟩ := exists_pair_ne α
  refine (of_system (divisibilitySystem a b) ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    (fun ξ => ![u ξ - 1, v ξ, v ξ]) fun k => ?_).congr fun ξ => (divides_iff ab).trans ?_
  · fin_cases k <;> simp <;> affine [hu, hv]
  · simp [divisibilitySystem, WordEquation.IsSolution, Fin.forall_fin_succ]
    exact ⟨fun ⟨X, Y, Z₁, Z₂, h⟩ => ⟨([X, Z₁, Z₂].getD · Y), h⟩, fun ⟨σ, h⟩ => ⟨_, _, _, _, h⟩⟩

theorem borderSystem (a : Fin 3 → α) (hm : Affine m) (hP : ∀ i, Affine fun ξ => P ξ i) :
    Definable α fun ξ => Nonempty (BorderSystem a (m ξ) (P ξ)) := by
  let lengths (m : ℤ) (P : Triple) :=
    ![P 0 - m, P 1 - m, P 2 - m, P 0 - m, P 1 - m, P 2 - m, P 1 + P 2, P 2 + P 0, P 0 + P 1]
  refine (of_system (borderEquations a) (isStrictlyRegular_borderEquations a)
    (fun ξ => lengths (m ξ) (P ξ)) fun k => ?_).congr fun ξ => ⟨fun ⟨A, B, L, V, eqA, eqB, hA, hB, hL⟩ => ?_, ?_⟩
  · fin_cases k <;> simp [lengths] <;> affine [hm, hP _]
  · refine ⟨([A 0, A 1, A 2, B 0, B 1, B 2, L 0, L 1, L 2, V 0, V 1, V 2].getD · []), ?_, ?_⟩
    · simp [borderEquations, WordEquation.IsSolution, eqA, eqB]
    · simp [lengths, Fin.forall_fin_succ, hA, hB, hL]
  · rintro ⟨σ, solves, hσ⟩
    simp [borderEquations, WordEquation.IsSolution, lengths, Fin.forall_fin_succ] at solves hσ
    refine ⟨fun i => σ i, fun i => σ (3 + i), fun i => σ (6 + i), fun i => σ (9 + i), ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Fin.forall_fin_succ, solves, hσ]

theorem admissible [Nontrivial α] (hm : Affine m) (hP : ∀ i, Affine fun ξ => P ξ i) :
    Definable α fun ξ => Admissible (m ξ) (P ξ) := by
  obtain ⟨a, b, ab⟩ := exists_pair_ne α
  have pos : Definable α fun ξ => 1 ≤ m ξ :=
    (project (R := fun ξ n => 1 + (n : ℤ) = m ξ) (eq (by affine []) (by affine [hm]))).congr
      fun _ => ⟨Int.le.dest, fun ⟨_, _⟩ => by omega⟩
  exact (pos.and ((borderSystem _ hm hP).and (borderSystem _ hm hP))).congr fun _ => admissible_iff ab

end Definable

/-- Over at least two letters, a gadget defines whatever an arithmetic system defines. -/
theorem Arithmetic.definable (α : Type) [Nontrivial α] {R : (ι → ℕ) → Prop} (h : Arithmetic R) : Definable α R := by
  induction h with
  | eq hf hg => exact .eq hf hg
  | divides hu hv => exact .divides hu hv
  | admissible hm hP => exact .admissible hm hP
  | and _ _ ih ih' => exact ih.and ih'
  | project _ ih => exact .project ih

/-- **A regular system with length constraints can multiply.** -/
theorem definable_product (α : Type) [Nontrivial α] : Definable α fun ξ : Fin 3 → ℕ => ξ 2 = ξ 0 * ξ 1 :=
  (Arithmetic.product 0 1 2).definable α

end WordEquations
