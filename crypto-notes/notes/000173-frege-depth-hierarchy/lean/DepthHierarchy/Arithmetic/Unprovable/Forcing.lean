import DepthHierarchy.Arithmetic.Unprovable.Bounded
import DepthHierarchy.Trees
/-!
# Bounded formulas as layers of narrow DNFs

To confirm that a universal statement is false one gives a counterexample, and to confirm that a sharply bounded one is true one goes
through its few cases. The only thing that cannot be confirmed by looking at a few bits is that a long quantifier has no
counterexample. So we introduce a gate for each such statement. A Σᵇ formula of level `j + 1` is then a narrow DNF in the bits of
the oracle and the gates of levels up to `j`.

These gates stand for the predicates `R_φ` of the paper. The formulas need not be strict.
-/
namespace DepthHierarchy.Arithmetic.Unprovable
open ProofSystems

/-- A bit of the oracle, or the statement that a formula fails for some given numbers. -/
inductive Gate
  | bit (x : ℕ)
  | fails {n : ℕ} (φ : Formula n) (v : Fin n → ℕ)

open Classical in
/-- `Forces ℓ L φ v b`: the values of gates listed in `L` confirm that `φ` has the truth value `b` at `v`. We go through the
cases of a sharply bounded quantifier only if its bound is at most `ℓ`. -/
def Forces (ℓ : ℕ) (L : Set (Literal Gate)) : {n : ℕ} → Formula n → (Fin n → ℕ) → Bool → Prop
  | _, .falsum, _, b => b = false
  | _, .equal s t, v, b => eval v s = eval v t ↔ b
  | _, .rel .le ts, v, b => eval v (ts 0) ≤ eval v (ts 1) ↔ b
  | _, .rel .oracle ts, v, b => (.bit (eval v (ts 0)), b) ∈ L
  | _, .imp φ ψ, v, true => Forces ℓ L φ v false ∨ Forces ℓ L ψ v true
  | _, .imp φ ψ, v, false => Forces ℓ L φ v true ∧ Forces ℓ L ψ v false
  | _, .all φ, v, false => ∃ x ≤ eval v (bound φ), Forces ℓ L φ (Fin.snoc v x) false
  | _, .all φ, v, true =>
    if Sharp φ then eval v (bound φ) ≤ ℓ ∧ ∀ x ≤ eval v (bound φ), Forces ℓ L φ (Fin.snoc v x) true
    else (.fails φ.all v, false) ∈ L

open Classical in
/-- The highest level of a gate that is consulted in confirming that `φ` has the value `b`. -/
noncomputable def rank : {n : ℕ} → Formula n → Bool → ℕ
  | _, .falsum, _ | _, .equal _ _, _ | _, .rel _ _, _ => 0
  | _, .imp φ ψ, b => max (rank φ (!b)) (rank ψ b)
  | _, .all φ, false => rank φ false
  | _, .all φ, true => if Sharp φ then rank φ true else rank φ false + 1

noncomputable def Gate.level : Gate → ℕ
  | .bit _ => 0
  | .fails φ _ => rank φ false + 1

/-- The gate of a formula is true when the formula is confirmed to be false. -/
def Gate.Fires (ℓ : ℕ) : Gate → Set (Literal Gate) → Prop
  | .bit _, _ => False
  | .fails φ v, L => Forces ℓ L φ v false

/-- The number of nested connectives and quantifiers. -/
def nesting : {n : ℕ} → Formula n → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ ψ => max (nesting φ) (nesting ψ) + 1
  | _, .all φ => nesting φ + 1

variable {n ℓ : ℕ} {L L' : Set (Literal Gate)} {φ : Formula n} {v : Fin n → ℕ} {b : Bool}

theorem rank_le_of_inClass {i p} (h : InClass i p φ) : rank φ p ≤ i - 1 ∧ rank φ (!p) ≤ i := by
  have guard {n} (s t : Term n) (b) : rank (s.le t) b = 0 := rfl
  induction h with
  | bot => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | atomic h => cases h <;> exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | imp _ _ ih ih' => simp only [rank]; omega
  | @sharp _ p _ _ _ _ ih => cases p <;> simpa [allLE, rank, Sharp, guard] using ih
  | all _ _ ih => simp only [Bool.not_false, allLE, rank, guard] at ih ⊢; split <;> omega
  | @up _ p p' _ _ _ ih => cases p <;> cases p' <;> simp only [Bool.not_true, Bool.not_false] at ih ⊢ <;> omega

/-- A Σᵇ formula of level `d + 1` is confirmed by the gates of levels up to `d`. -/
theorem rank_le_of_isSigma {d} (h : IsSigma (d + 1) φ) : rank φ true ≤ d := (rank_le_of_inClass h).1

theorem Forces.mono (h : Forces ℓ L φ v b) (sub : ∀ l : Literal Gate, l.1.level ≤ rank φ b → l ∈ L → l ∈ L') :
    Forces ℓ L' φ v b := by
  induction φ generalizing b with
  | falsum | equal => simpa only [Forces] using h
  | rel R =>
    cases R <;> simp only [Forces] at h ⊢
    exacts [sub _ (Nat.zero_le _) h, h]
  | imp φ ψ ih ih' =>
    simp only [rank] at sub
    have left := fun h => ih (v := v) h fun l hl => sub l (le_max_of_le_left hl)
    have right := fun h => ih' (v := v) h fun l hl => sub l (le_max_of_le_right hl)
    cases b <;> simp only [Forces] at h ⊢ <;> exact h.imp left right
  | all φ ih =>
    cases b <;> simp only [Forces, rank] at h sub ⊢
    · exact h.imp fun x hx => ⟨hx.1, ih hx.2 sub⟩
    · split_ifs at h sub ⊢
      · exact ⟨h.1, fun x hx => ih (h.2 x hx) sub⟩
      · exact sub _ (by simp [Gate.level, rank]) h

/-- What is confirmed by bits of the oracle alone is true for every oracle that has these bits. -/
theorem Forces.sat {α : ℕ → Prop} (h : Forces ℓ L φ v b) (bounded : IsBounded φ) (low : rank φ b = 0)
    (agree : ∀ x c, (Gate.bit x, c) ∈ L → (α x ↔ c)) : Sat α φ v ↔ b := by
  induction bounded generalizing b with
  | falsum => simp only [Forces] at h; exact iff_of_false id (by simp [h])
  | equal => simpa only [Forces, sat_equal] using h
  | le => simpa only [Forces, sat_le] using h
  | oracle => simp only [Forces] at h; exact sat_oracle.trans (agree _ _ h)
  | imp _ _ ih ih' =>
    simp only [rank, Nat.max_eq_zero_iff] at low
    cases b <;> simp only [Forces] at h
    · simp [ih h.1 low.1, ih' h.2 low.2]
    · obtain h | h := h
      exacts [by simp [ih h low.1], by simp [ih' h low.2]]
  | all φ ψ e _ ih =>
    cases b <;> simp only [Forces, rank] at h low
    · obtain ⟨x, -, h⟩ := h
      exact ⟨fun all => (ih h low).1 (all x), nofun⟩
    · split_ifs at h low
      have each (x hx) := (ih (h.2 x hx) low).2 rfl
      exact iff_of_true ((sat_all e).2 each) rfl

/-! ## The DNFs are narrow -/

section
variable {G : Type} {k k' : ℕ} {P Q : Set (Literal G) → Prop} {R : ℕ → Set (Literal G) → Prop}

theorem narrow_const (p : Prop) : Narrow k fun _ : Set (Literal G) => p := fun _ h => ⟨[], by simp [h]⟩

theorem narrow_mem (l : Literal G) : Narrow 1 (l ∈ ·) := fun _ h => ⟨[l], by simpa using h⟩

theorem narrow_guard {p : Prop} (h : p → Narrow k P) : Narrow k fun L => p ∧ P L :=
  fun L hL => (h hL.1 L hL.2).imp fun _ ht => ⟨ht.1, ht.2.1, fun L' h' => ⟨hL.1, ht.2.2 L' h'⟩⟩

theorem narrow_or (hP : Narrow k P) (hQ : Narrow k Q) : Narrow k fun L => P L ∨ Q L := by
  rintro L (h | h)
  · exact (hP L h).imp fun _ ht => ⟨ht.1, ht.2.1, fun L' h' => .inl (ht.2.2 L' h')⟩
  · exact (hQ L h).imp fun _ ht => ⟨ht.1, ht.2.1, fun L' h' => .inr (ht.2.2 L' h')⟩

theorem narrow_exists (h : ∀ x, Narrow k (R x)) : Narrow k fun L => ∃ x, R x L :=
  fun L ⟨x, hx⟩ => (h x L hx).imp fun _ ht => ⟨ht.1, ht.2.1, fun L' h' => ⟨x, ht.2.2 L' h'⟩⟩

theorem narrow_and (hP : Narrow k P) (hQ : Narrow k' Q) : Narrow (k + k') fun L => P L ∧ Q L := by
  intro L h
  obtain ⟨s, s₁, s₂, s₃⟩ := hP L h.1
  obtain ⟨t, t₁, t₂, t₃⟩ := hQ L h.2
  exact ⟨s ++ t, by rw [List.length_append]; omega, List.forall_mem_append.2 ⟨s₂, t₂⟩,
    fun L' h' => (List.forall_mem_append.1 h').imp (s₃ L') (t₃ L')⟩

theorem narrow_forall_lt (h : ∀ x, Narrow k (R x)) (m : ℕ) : Narrow (m * k) fun L => ∀ x < m, R x L := by
  induction m with
  | zero => exact fun _ _ => ⟨[], by simp⟩
  | succ m ih => simpa only [Nat.forall_lt_succ_right, Nat.succ_mul] using narrow_and ih (h m)

end

/-- Few gates are needed to confirm a formula. -/
theorem narrow_forces (ℓ : ℕ) (φ : Formula n) (v b) : Narrow ((ℓ + 2) ^ nesting φ) fun L => Forces ℓ L φ v b := by
  have grow : ∀ {i j}, i ≤ j → (ℓ + 2) ^ i ≤ (ℓ + 2) ^ j := Nat.pow_le_pow_right (by omega)
  induction φ generalizing b with
  | falsum | equal => simp only [Forces]; exact narrow_const _
  | rel R =>
    cases R <;> simp only [Forces, nesting]
    exacts [narrow_mem _, narrow_const _]
  | imp φ ψ ih ih' =>
    have left := (ih v !b).mono (grow (le_max_left _ (nesting ψ)))
    have right := (ih' v b).mono (grow (le_max_right (nesting φ) _))
    cases b <;> simp only [Forces, nesting]
    · exact (narrow_and left right).mono (by rw [Nat.pow_succ, Nat.mul_add]; omega)
    · exact (narrow_or left right).mono (grow (Nat.le_succ _))
  | all φ ih =>
    cases b <;> simp only [Forces, nesting]
    · exact narrow_exists fun x => narrow_guard fun _ => (ih _ _).mono (grow (Nat.le_succ _))
    · split_ifs
      · refine narrow_guard fun few => ?_
        have := narrow_forall_lt (fun x => ih (Fin.snoc v x) true) (eval v (bound φ) + 1)
        simp only [Nat.lt_succ_iff] at this
        exact this.mono (by rw [Nat.pow_succ']; gcongr; omega)
      · exact (narrow_mem _).mono (grow (Nat.zero_le _))

end DepthHierarchy.Arithmetic.Unprovable
