import CircuitBounds.Barrier.Pieces
/-!
# Shallow translations that provably respect the connectives

Suppose that we can translate the formulas of size `2m + 1` into shallow ones. To translate a formula of size `Hm`, evaluate it
piece by piece, translate the pieces, and write the decision tree as an OR of its at most `2 ^ H` branches. This adds a
constant to the depth. The tree for `A ∧ B` begins with the trees for `A` and for `B`, so a short proof relates the three
translations.
-/
namespace CircuitBounds.Barrier
open ProofSystems Frege
variable {V : Type} {φ : Formula V → Formula V} {T : Procedure V} {answers : List (Formula V)} {H S j m c h h' r r' : ℕ}

/-- Each `φ A` is small, and short proofs show that `φ` commutes with the connectives on formulas of size at most `S`. -/
structure Translates (φ : Formula V → Formula V) (H j S : ℕ) : Prop where
  small : ∀ A, Small H j (φ A)
  var : ∀ v, φ (.var v) = .var v
  const : ∀ b, φ (.const b) = .const b
  not : ∀ A : Formula V, A.size + 1 ≤ S → Proves H (j + 3) (H * j) (φ A.not ⇔ (φ A).not)
  binary : ∀ (op : Binary) (A B : Formula V), A.size + B.size + 1 ≤ S →
    Proves H (j + 3) (H * j) (φ (op.apply A B) ⇔ op.apply (φ A) (φ B))

/-- An OR over the branches of a procedure: the answers on this branch are right, and the formula at its end is true. -/
def dnf (φ : Formula V → Formula V) (answers : List (Formula V)) : Procedure V → Formula V
  | .leaf P => answers.foldr .and (φ P)
  | .query Q next => (dnf φ (answers ++ [φ Q]) (next true)).or (dnf φ (answers ++ [(φ Q).not]) (next false))

section
variable (small : ∀ A, Small H j (φ A))
include small

theorem small_answers (each : ∀ Q ∈ answers, Small H (j + 1) Q) (Q : Formula V) :
    (∀ R ∈ answers ++ [φ Q], Small H (j + 1) R) ∧ ∀ R ∈ answers ++ [(φ Q).not], Small H (j + 1) R := by
  simp only [List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨⟨each, (small Q).mono⟩, each, (small Q).not⟩

theorem dnf_small (ends : Ends r h T) (each : ∀ Q ∈ answers, Small H (j + 1) Q) (room : answers.length + h ≤ H) :
    Small H (j + 3) (dnf φ answers T) := by
  suffices (if (dnf φ answers T).isOr then (dnf φ answers T).depth else (dnf φ answers T).depth + 1) ≤ j + 3 ∧
      (dnf φ answers T).size < (2 ^ H) ^ (j + 2) * 2 ^ h from
    ⟨by grind, this.2.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega)))⟩
  induction ends generalizing answers with
  | @leaf h P =>
    have branch : let A := answers.foldr .and (φ P)
        (if A.isAnd then A.depth else A.depth + 1) ≤ j + 2 ∧ A.size < (2 ^ H) ^ (j + 1) * (answers.length + 1) := by
      clear room
      induction answers with
      | nil => obtain ⟨_, _⟩ : Small H (j + 1) (φ P) := (small P).mono; grind
      | cons Q rest ih =>
        obtain ⟨⟨_, _⟩, others⟩ := List.forall_mem_cons.1 each
        obtain ⟨_, _⟩ := ih others
        refine ⟨max_le (by split <;> omega) ‹_›, ?_⟩
        rw [List.foldr_cons, Formula.size, List.length_cons, Nat.mul_succ]
        omega
    have few : answers.length + 1 ≤ 2 ^ H := lt_of_le_of_lt (by omega) H.lt_two_pow_self
    exact ⟨by have := branch.1; rw [dnf]; grind,
      branch.2.trans_le ((Nat.mul_le_mul_left _ few).trans (Nat.le_mul_of_pos_right _ h.two_pow_pos))⟩
  | @query h Q _ _ ih =>
    obtain ⟨depth₁, size₁⟩ := ih true (small_answers small each Q).1 (by simp; omega)
    obtain ⟨depth₀, size₀⟩ := ih false (small_answers small each Q).2 (by simp; omega)
    exact ⟨max_le depth₁ depth₀, by rw [dnf, Formula.size, Nat.pow_succ 2 h, ← mul_assoc]; omega⟩

theorem dnf_nil_small (ends : Ends r h T) (room : h ≤ H) : Small H (j + 3) (dnf φ [] T) :=
  dnf_small small ends nofun (by simpa)

/-- The first answer can be taken out of all the branches. -/
theorem dnf_cons {R : Formula V} (ends : Ends r h T) (each : ∀ Q ∈ R :: answers, Small H (j + 1) Q)
    (room : answers.length + 1 + h ≤ H) : Proves H (j + 6) h (dnf φ (R :: answers) T ⇔ R.and (dnf φ answers T)) := by
  induction ends generalizing answers with
  | @leaf h P size => exact .refl (j := j + 4) (dnf_small small (.leaf size) each room).mono
  | query Q ends ih =>
    obtain ⟨first, others⟩ := List.forall_mem_cons.1 each
    refine (Step.distribute ..).proves (.iff (j := j + 4) (dnf_small small (.query Q ends) each room).mono
      (.apply .and first.mono (dnf_small small (.query Q ends) others (by omega)))) ?_
    simp only [List.forall_mem_cons]
    exact ⟨ih true (small_answers small each Q).1 (by simp; omega),
      ih false (small_answers small each Q).2 (by simp; omega), nofun⟩

/-- **If going on from each end `P` of a procedure amounts to applying a connective to `P`,** then the whole amounts to
applying that connective to the procedure. -/
theorem dnf_andThen (κ : Context V) {rest : Formula V → Procedure V}
    (fill : ∀ A, Small H (j + 3) A → Small H (j + 4) (κ.fill A))
    (ends : Ends r h T) (later : ∀ P, P.size = r → Ends r' h' (rest P)) (room : h' + h ≤ H) (tall : H ≤ c)
    (leaves : ∀ P, P.size = r → Proves H (j + 6) c (dnf φ [] (rest P) ⇔ κ.fill (φ P))) :
    Proves H (j + 6) (c + h) (dnf φ [] (andThen T rest) ⇔ κ.fill (dnf φ [] T)) := by
  induction ends with
  | leaf size => exact (leaves _ size).mono
  | @query h Q next ends ih =>
    have whole := Ends.query Q ends
    obtain ⟨yes, no⟩ := small_answers small (answers := []) nofun Q
    have factor {R r h₁} {U : Procedure V} (ends : Ends r h₁ U) (each : ∀ Q ∈ [R], Small H (j + 1) Q) (le : h₁ ≤ h' + h) :
        Proves H (j + 6) (c + h) (dnf φ [R] U ⇔ R.and (dnf φ [] U)) := (dnf_cons small ends each (by simp; omega)).mono
    have line := Small.iff (j := j + 4) (dnf_nil_small small (whole.andThen later) room).mono
      (fill _ (dnf_nil_small small whole (by omega)))
    refine (Step.branches κ (φ Q) _ _ (dnf φ [] (andThen (next true) rest)) (dnf φ [] (andThen (next false) rest))
      _ _ (dnf φ [] (next true)) (dnf φ [] (next false))).proves line ?_
    simp only [List.forall_mem_cons]
    exact ⟨factor ((ends true).andThen later) yes le_rfl, factor ((ends false).andThen later) no le_rfl,
      factor (ends true) yes (by omega), factor (ends false) no (by omega), ih true (by omega), ih false (by omega), nofun⟩

/-- Replacing a piece by its value changes nothing. -/
theorem dnf_cut {P A : Formula V} (const : ∀ b, φ (.const b) = .const b) (pos : 0 < H) (smallA : Small H (j + 1) A)
    (proves : Proves H (j + 3) c (φ P ⇔ A)) : Proves H (j + 6) (c + H) (dnf φ [] (cut m P) ⇔ A) := by
  rw [cut]
  split
  · exact proves.mono
  · have line : Small H (j + 6) (dnf φ [] (.query P fun b => .leaf (.const b)) ⇔ A) :=
      .iff (j := j + 4) (dnf_nil_small small (r := 1) (.query P fun _ => .leaf rfl) pos).mono smallA.mono
    simp only [dnf, const] at line ⊢
    exact ((Step.ask (φ P) A).proves (h := c) line (List.forall_mem_singleton.2 proves.mono)).mono

end

/-- **Three more levels of depth serve formulas that are larger by a factor of about `H / 2`.** -/
theorem Translates.grow (old : Translates φ H j S) (pos : 0 < m) (fits : 2 * m + 1 ≤ S) :
    ∃ ψ : Formula V → Formula V, Translates ψ H (j + 3) (H * m) := by
  have few {h} (used : h * m ≤ H * m) : h ≤ H := Nat.le_of_mul_le_mul_right used pos
  have fewer {h} (used : h * m < H * m) : h < H := Nat.lt_of_mul_lt_mul_right used
  refine ⟨fun A => if A.size ≤ H * m then dnf φ [] (pieces m A) else φ A, fun A => ?_,
    fun v => (ite_self _).trans (old.var v), fun b => (ite_self _).trans (old.const b), fun A size => ?_, fun op A B size => ?_⟩
  · obtain ⟨h, r, used, -, ends⟩ := pieces_ends pos A
    split
    exacts [dnf_nil_small old.small ends (few (by omega)), (old.small A).mono]
  · obtain ⟨h, r, used, short, ends⟩ := pieces_ends pos A
    obtain ⟨h', _, one, -, -, last⟩ := cut_ends (V := V) pos (r + 1)
    have room : h < H := fewer (by omega)
    rw [ite_eq_left (show A.not.size ≤ _ from size), ite_eq_left (by omega)]
    refine Proves.mono (dnf_andThen old.small .not (c := H * j + H) (fun _ => .not) ends
      (fun P e => last P.not (congrArg (· + 1) e)) (by omega) (by omega) fun P e => ?_) le_rfl (by linarith)
    exact dnf_cut old.small old.const (by omega) (old.small P).not (old.not P (by omega))
  · obtain ⟨⟨h₁, r₁, used₁, short₁, ends₁⟩, h₂, r₂, used₂, short₂, ends₂⟩ := And.intro (pieces_ends pos A) (pieces_ends pos B)
    obtain ⟨h', _, one, -, -, last⟩ := cut_ends (V := V) pos (r₁ + r₂ + 1)
    have room : h₁ + h₂ < H := fewer (by linarith)
    have last (P) (e : P.size = r₁) (Q) (e' : Q.size = r₂) := last (op.apply P Q) (by simp [e, e'])
    rw [op.size_apply, ite_eq_left size, ite_eq_left (by omega), ite_eq_left (by omega), pieces_apply]
    -- Pass the connective through the tree of `A`, and then through the tree of `B`. At the end it joins two pieces.
    refine Proves.mono (dnf_andThen old.small (.left op (dnf φ [] (pieces m B))) (c := H * j + H + h₂)
      (fun _ small => small.apply op (dnf_nil_small old.small ends₂ (by omega))) ends₁
      (fun P e => ends₂.andThen (last P e)) (by omega) (by omega) fun P e => ?_) le_rfl (by linarith)
    refine dnf_andThen old.small (.right op (φ P)) (fun _ => .apply op (old.small P).mono) ends₂ (last P e)
      (by omega) (by omega) fun Q e' => ?_
    exact dnf_cut old.small old.const (by omega) ((old.small P).apply op (old.small Q)) (old.binary op P Q (by omega))

/-- The formulas of size `3 tᵈ` have translations of depth `O(d)` and size `2^O(dt)`. -/
theorem exists_translation {t : ℕ} (pos : 0 < t) (start : 3 ≤ j) (d : ℕ) :
    ∃ φ : Formula V → Formula V, Translates φ (3 * t) (j + 3 * d) (3 * t ^ d) := by
  induction d with
  | zero =>
    show ∃ φ, Translates φ (3 * t) j 3
    have tiny {A : Formula V} (size : A.size ≤ 3) : Small (3 * t) j A := .of_size_le (by omega) (by omega)
    refine ⟨fun A => if A.size ≤ 3 then A else .const false, fun A => tiny (by split <;> simp_all [Formula.size]),
      fun _ => rfl, fun _ => rfl, fun A size => ?_, fun op A B size => ?_⟩
    · rw [ite_eq_left (show A.not.size ≤ 3 from size), ite_eq_left (by omega)]
      exact .refl (j := j + 1) (tiny (by omega)).not
    · rw [op.size_apply, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      exact .refl (j := j + 1) (.apply op (tiny (by omega)) (tiny (by omega)))
  | succ d ih =>
    obtain ⟨φ, old⟩ := ih
    have := Nat.pow_pos (n := d) pos
    rw [pow_succ', ← mul_assoc]
    exact old.grow this (by omega)

end CircuitBounds.Barrier
