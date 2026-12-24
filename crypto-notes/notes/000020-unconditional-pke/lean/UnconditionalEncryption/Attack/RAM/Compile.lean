import UnconditionalEncryption.Attack.RAM.Formula

/-!
# The word RAM evaluates a formula

A formula becomes a command of the shared library's language for the word RAM, with one loop for each sum. The numbers that it
stores are polynomial in those of the input, so they fit into words.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity WordRAM Finset
open Function (update update_apply)

/-- The memory of a machine with the input `x` and the arrays `A`. -/
def memory (x : List ℕ) (A : ℕ → ℕ → ℕ) : Memory := ⟨fun i => x.getD i 0, A⟩

def Memory.AtMost (M : Memory) (B : ℕ) : Prop := (∀ i, M.input i ≤ B) ∧ ∀ a i, M.array a i ≤ B

namespace Formula
variable {V : Type} [DecidableEq V] {M : Memory} {ρ : V → ℕ} {F : Formula V} {B B' : ℕ}

/-! ## The numbers stay small -/

/-- All the numbers that arise in the evaluation are at most `B`. -/
def Fits (M : Memory) (B : ℕ) (ρ : V → ℕ) (F : Formula V) : Prop :=
  F.eval M ρ ≤ B ∧ match F with
    | literal _ | var _ => True
    | input i | entry _ i => i.Fits M B ρ
    | operate _ a b => a.Fits M B ρ ∧ b.Fits M B ρ
    | total v n body => n.Fits M B ρ ∧ ∀ i < n.eval M ρ, body.Fits M B (update ρ v i)
    | letIn v a body => a.Fits M B ρ ∧ body.Fits M B (update ρ v (a.eval M ρ))

theorem Fits.le (h : F.Fits M B ρ) : F.eval M ρ ≤ B := by cases F <;> exact h.1

def degree : Formula V → ℕ
  | literal c => c
  | var _ => 1
  | input i | entry _ i => i.degree + 1
  | operate _ a b => (a.degree + b.degree + 2) * 2
  | total _ a body | letIn _ a body => (a.degree + 1) * body.degree + (a.degree + 1)

/-- If the memory and the variables are at most `B`, then all the numbers are polynomial in `B`. -/
theorem fits (two_le : 2 ≤ B) (small : M.AtMost B) (values : ∀ v, ρ v ≤ B) (le : B ^ F.degree ≤ B') : F.Fits M B' ρ := by
  have power {B d e B' : ℕ} (two_le : 2 ≤ B) (le : B ^ e ≤ B') (d_le : d ≤ e) : B ^ d ≤ B' :=
    (Nat.pow_le_pow_right (by omega) d_le).trans le
  have grow {B : ℕ} (d : ℕ) : B ≤ B ^ (d + 1) := Nat.le_self_pow d.succ_ne_zero B
  -- A new variable is at most a power of `B`, which takes the place of `B`.
  have bound {body : Formula V} {B B' d c : ℕ} {ρ : V → ℕ} (v : V)
      (ih : ∀ {ρ B B'}, 2 ≤ B → M.AtMost B → (∀ v, ρ v ≤ B) → B ^ body.degree ≤ B' → body.Fits M B' ρ) (two_le : 2 ≤ B)
      (small : M.AtMost B) (values : ∀ v, ρ v ≤ B) (c_le : c ≤ B ^ (d + 1)) (le : B ^ ((d + 1) * body.degree) ≤ B') :
      body.Fits M B' (update ρ v c) :=
    ih (two_le.trans (grow d)) ⟨fun i => (small.1 i).trans (grow d), fun a i => (small.2 a i).trans (grow d)⟩
      (fun u => by rw [update_apply]; split; exacts [c_le, (values u).trans (grow d)]) ((pow_mul ..).ge.trans le)
  induction F generalizing ρ B B' with
  | literal c => exact ⟨(Nat.lt_pow_self two_le).le.trans le, trivial⟩
  | var v => exact ⟨(values v).trans ((grow 0).trans le), trivial⟩
  | input i ih => exact ⟨(small.1 _).trans ((grow _).trans le), ih two_le small values (power two_le le (Nat.le_succ _))⟩
  | entry a i ih => exact ⟨(small.2 a _).trans ((grow _).trans le), ih two_le small values (power two_le le (Nat.le_succ _))⟩
  | operate o a b first second =>
    rw [degree] at le
    refine ⟨le_trans ?_ le, first two_le small values (power two_le le (by omega)),
      second two_le small values (power two_le le (by omega))⟩
    have room : B ^ (a.degree + b.degree) + 2 ≤ B ^ (a.degree + b.degree + 2) :=
      (Nat.succ_le_succ (Nat.pow_lt_pow_succ two_le)).trans (Nat.pow_lt_pow_succ two_le)
    rw [pow_mul, sq]
    exact (o.eval_le (first two_le small values (power two_le le_rfl (Nat.le_add_right ..))).le
      (second two_le small values (power two_le le_rfl (Nat.le_add_left ..))).le).trans (Nat.mul_le_mul room room)
  | letIn v a body first second =>
    rw [degree] at le
    have rest := bound v second two_le small values (first two_le small values (power two_le le_rfl (Nat.le_succ _))).le
      (power two_le le (Nat.le_add_right ..))
    exact ⟨rest.le, first two_le small values (power two_le le (by omega)), rest⟩
  | total v n body first second =>
    rw [degree] at le
    have count := (first two_le small values (power two_le le_rfl (Nat.le_succ _))).le
    have terms {B'} (i) (lt : i < n.eval M ρ) := bound (B' := B') v second two_le small values (lt.le.trans count)
    refine ⟨le_trans ?_ le, first two_le small values (power two_le le (by omega)),
      fun i lt => terms i lt (power two_le le (Nat.le_add_right ..))⟩
    refine (sum_le_sum fun i mem => (terms i (mem_range.1 mem) le_rfl).le).trans ?_
    rw [sum_const, card_range, smul_eq_mul, mul_comm, pow_add B]
    exact Nat.mul_le_mul_left _ count

/-! ## The code -/

/-- The command that puts the value into the register `d`. The variable `v` is in the register `reg v`, and the registers above
`d` are free. -/
def code (reg : V → ℕ) (d : ℕ) : Formula V → Cmd ℕ
  | literal c => .set d (.const c)
  | var v => .set d (.var (reg v))
  | input i => i.code reg d ;; .set d (.input (.var d))
  | entry a i => i.code reg d ;; .set d (.get a (.var d))
  | operate o a b => a.code reg d ;; b.code reg (d + 1) ;; .set d (.op o (.var d) (.var (d + 1)))
  | total v n body => .set d (.const 0) ;; n.code reg (d + 1) ;; .for (d + 2) (.var (d + 1))
      (body.code (update reg v (d + 2)) (d + 3) ;; .set d (.op .add (.var d) (.var (d + 3))))
  | letIn v a body => a.code reg d ;; body.code (update reg v d) (d + 1) ;; .set d (.var (d + 1))

variable {x out : List ℕ} {A : ℕ → ℕ → ℕ} {reg : V → ℕ} {r : ℕ → ℕ} {d t c : ℕ} {Q : State ℕ → Prop}

private theorem set_ends {e : Expr ℕ} (small : c ≤ B) (value : e.eval ⟨x, r, A, [], out, t⟩ = c)
    (next : ∀ r' : ℕ → ℕ, (∀ u ≠ d, r' u = r u) → r' d = c → Q ⟨x, r', A, [], out, t⟩) :
    (Cmd.set d e).Ends B ⟨x, r, A, [], out, t⟩ Q :=
  Cmd.ends_set.2 ⟨value.trans_le small, next _ (fun _ ne => ite_eq_right ne) ((ite_eq_left rfl).trans value)⟩

/-- The code computes the value, takes the time `cost`, and changes only free registers. -/
theorem code_ends (fits : F.Fits (memory x A) B ρ) (stored : ∀ v, reg v < d ∧ r (reg v) = ρ v)
    (next : ∀ r' : ℕ → ℕ, (∀ u < d, r' u = r u) → r' d = F.eval (memory x A) ρ →
      Q ⟨x, r', A, [], out, t + F.cost (memory x A) ρ⟩) :
    (F.code reg d).Ends B ⟨x, r, A, [], out, t⟩ Q := by
  induction F generalizing reg r ρ d t Q with
  | literal c => exact set_ends fits.le rfl fun r' kept => next r' fun u lt => kept u lt.ne
  | var v => exact set_ends fits.le (stored v).2 fun r' kept => next r' fun u lt => kept u lt.ne
  | input i ih | entry _ i ih =>
    refine Cmd.ends_seq.2 <| ih fits.2 stored fun r₁ kept₁ address => ?_
    exact set_ends fits.le (by rw [eval, ← address]; rfl) fun r' kept => next r' fun u lt => (kept u lt.ne).trans (kept₁ u lt)
  | operate o a b first second =>
    refine Cmd.ends_seq.2 <| first fits.2.1 stored fun r₁ kept₁ left => ?_
    refine Cmd.ends_seq.2 <| second fits.2.2 (by clear first second next; grind) fun r₂ kept₂ right => ?_
    refine set_ends fits.le (by rw [eval, ← left, ← right, ← kept₂ d d.lt_succ_self]; rfl) fun r' kept value => ?_
    rw [add_assoc]
    exact next r' (fun u lt => by rw [kept u lt.ne, kept₂ u (by omega), kept₁ u lt]) value
  | letIn v a body first second =>
    refine Cmd.ends_seq.2 <| first fits.2.1 stored fun r₁ kept₁ left => ?_
    refine Cmd.ends_seq.2 <| second fits.2.2 (by clear first second next; grind) fun r₂ kept₂ right => ?_
    refine set_ends fits.le right fun r' kept value => ?_
    rw [add_assoc]
    exact next r' (fun u lt => by rw [kept u lt.ne, kept₂ u (by omega), kept₁ u lt]) value
  | total v n body first second =>
    refine Cmd.ends_seq.2 <| set_ends B.zero_le rfl fun r₁ kept₁ zero => ?_
    refine Cmd.ends_seq.2 <| first fits.2.1 (by clear first second next; grind) fun r₂ kept₂ count => ?_
    -- After `k` rounds, the register `d` holds the sum of the first `k` terms.
    refine .for (fun k s => ∃ r' : ℕ → ℕ, s = ⟨x, r', A, [], out,
        t + n.cost (memory x A) ρ + ∑ i ∈ range k, (body.cost (memory x A) (update ρ v i) + 1)⟩ ∧ (∀ u < d, r' u = r u) ∧
        r' (d + 1) = n.eval (memory x A) ρ ∧ r' d = ∑ i ∈ range k, body.eval (memory x A) (update ρ v i))
      _ fits.2.1.le ⟨_, rfl, by clear first second next; rw [sum_range_zero]; grind⟩
      (by rintro _ _ ⟨_, rfl, -, count, -⟩; exact count) ?round ?stop
    case stop =>
      rintro _ ⟨r', rfl, kept, -, value⟩
      rw [add_assoc]
      exact next r' kept value
    case round =>
      rintro k lt _ ⟨r₃, rfl, kept₃, count, sum⟩ (counter : r₃ (d + 2) = k)
      refine Cmd.ends_seq.2 <| second (r := r₃) (fits.2.2 k lt) (by clear first second next; grind) fun r₄ kept₄ term => ?_
      refine set_ends ((sum_le_sum_of_subset (range_mono (Nat.succ_le_of_lt lt))).trans fits.le)
        (by rw [sum_range_succ, ← sum, ← term, ← kept₄ d (by omega)]; rfl) fun r₅ kept₅ value => ?_
      clear first second next
      exact ⟨by grind, fun u => if u = d + 2 then k + 1 else r₅ u,
        congrArg (State.mk x _ A [] out) (by rw [sum_range_succ]; dsimp only; omega), by grind⟩

end Formula
end UnconditionalEncryption.RAM
