import WhiteBox.Background.FreshAnswers
import WhiteBox.Ideal.Ring

/-!
# Chains and walks

A transcript is bad if its queries, in some order, follow one state all the way around the ring. Unless an answer collides
with an earlier state, the adversary can build such a chain only by extending it at its ends. So it has walked half of the
ring in order.
-/

noncomputable section
namespace WhiteBox.Ideal
open Complexity Cryptography Function

/-- A query to the ring, with its answer. -/
abbrev Exchange (p : Params) : Type := RingQuery p × Block p

variable {p : Params} {T T' : Tables p} {e e' : Exchange p} {τ : List (Exchange p)} {w : ℕ} {f f' : ℕ → Exchange p}

/-! Whatever its direction, an exchange records that `π member input = output`. -/

def member (e : Exchange p) : Fin p.L := (tripleOf e).1
def input (e : Exchange p) : Block p := (tripleOf e).2.1
def output (e : Exchange p) : Block p := (tripleOf e).2.2

def IsForward (e : Exchange p) : Prop := e.1.2.1 = true

/-- The lookup after `e` leads to `e'`. -/
def Linked (T : Tables p) (e e' : Exchange p) : Prop := member e' = member e + 1 ∧ input e' = lookup T (member e) (output e)

/-- A transcript is bad if it has a chain of `L` exchanges. -/
def IsBad (T : Tables p) (τ : List (Exchange p)) : Prop :=
  ∃ i : ℕ → Fin τ.length, ∀ j, j + 1 < p.L → Linked T τ[i j] τ[i (j + 1)]

/-! ## Collisions -/

/-- The two states agree outside the word that a lookup changes. -/
def Equivalent (x y : Block p) : Prop := withWord x 0 = withWord y 0

/-- The lookup at which the answer to a query lies. -/
def answerTable (q : RingQuery p) : Fin p.L := if q.2.1 then q.1 else q.1 - 1

/-- The answer of `e'` is equivalent to a state of `e` at the same lookup. -/
def Collides (e e' : Exchange p) : Prop :=
  member e = answerTable e'.1 ∧ Equivalent e'.2 (output e) ∨ member e = answerTable e'.1 + 1 ∧ Equivalent e'.2 (input e)

/-- No answer collides with an earlier exchange. -/
def NoCollision (τ : List (Exchange p)) : Prop := τ.Pairwise fun e e' => ¬Collides e e'

theorem add_one_ne (two : 2 ≤ p.L) (ℓ : Fin p.L) : ℓ + 1 ≠ ℓ := by simpa using Nat.ne_of_gt two

@[simp] theorem withWord_lookup (ℓ : Fin p.L) (x : Block p) (y : Str p.b) : withWord (lookup T ℓ x) y = withWord x y :=
  withWord_withWord ..

@[simp] theorem withWord_unlookup (ℓ : Fin p.L) (x : Block p) (y : Str p.b) : withWord (unlookup T ℓ x) y = withWord x y :=
  withWord_withWord ..

/-! ## Walks -/

/-- The query that carries the answer of an exchange one step further in the same direction. -/
def onward (T : Tables p) : Exchange p → RingQuery p
  | ((ℓ, true, _), x) => (ℓ + 1, true, lookup T ℓ x)
  | ((ℓ, false, _), y) => (ℓ - 1, false, unlookup T (ℓ - 1) y)

/-- Of two linked exchanges, the later one was asked away from the link, or else it collides. -/
theorem Linked.away (h : Linked T e e') : (¬Collides e e' → IsForward e') ∧ (¬Collides e' e → ¬IsForward e) := by
  obtain ⟨⟨ℓ, _ | _, x⟩, y⟩ := e <;> obtain ⟨⟨ℓ', _ | _, x'⟩, y'⟩ := e' <;>
    simp_all [Linked, Collides, IsForward, Equivalent, answerTable, member, input, output, tripleOf]

theorem Linked.onward (h : Linked T e e') :
    (IsForward e → IsForward e' → e'.1 = onward T e) ∧ (¬IsForward e → ¬IsForward e' → e.1 = onward T e') := by
  obtain ⟨⟨ℓ, _ | _, x⟩, y⟩ := e <;> obtain ⟨⟨ℓ', _ | _, x'⟩, y'⟩ := e' <;>
    simp_all [Linked, Ideal.onward, IsForward, member, input, output, tripleOf]

/-- **Step 1.** A long chain has a long part that was queried in order, from the middle outward. -/
theorem IsBad.exists_walk (bad : IsBad T τ) (apart : NoCollision τ) (half : 2 * w + 2 ≤ p.L) :
    ∃ f, IsWalk (onward T) τ w f := by
  obtain ⟨i, chain⟩ := bad
  have linked (j k : ℕ) (h : k = j + 1 ∧ k < p.L) : Linked T τ[i j] τ[i k] := by
    obtain ⟨rfl, lt⟩ := h
    exact chain j lt
  have order (j k : ℕ) (h : k = j + 1 ∧ k < p.L) : i j < i k ∧ IsForward τ[i k] ∨ i k < i j ∧ ¬IsForward τ[i j] := by
    rcases lt_trichotomy (i j) (i k) with lt | same | gt
    · exact .inl ⟨lt, (linked j k h).away.1 (List.pairwise_iff_get.1 apart _ _ lt)⟩
    · exact absurd ((linked j k h).1.symm.trans (congrArg (member τ[·]) same.symm)) (add_one_ne (p := p) (by omega) _)
    · exact .inr ⟨gt, (linked j k h).away.2 (List.pairwise_iff_get.1 apart _ _ gt)⟩
  rcases order w (w + 1) (by omega) with ⟨-, start⟩ | ⟨-, start⟩
  · have step (j : ℕ) (hj : j < w) (h : IsForward τ[i (w + 1 + j)]) :=
      (order (w + 1 + j) (w + 1 + (j + 1)) (by omega)).resolve_right (·.2 h)
    have all (j : ℕ) (hj : j ≤ w) : IsForward τ[i (w + 1 + j)] := by
      induction j with
      | zero => exact start
      | succ j ih => exact (step j hj (ih (by omega))).2
    exact ⟨_, .of_positions (fun j => i (w + 1 + j)) fun j hj =>
      ⟨(step j hj (all j hj.le)).1, (linked _ _ (by omega)).onward.1 (all j hj.le) (all (j + 1) hj)⟩⟩
  · have step (j : ℕ) (hj : j < w) (h : ¬IsForward τ[i (w - j)]) :=
      (order (w - (j + 1)) (w - j) (by omega)).resolve_left (h ·.2)
    have all (j : ℕ) (hj : j ≤ w) : ¬IsForward τ[i (w - j)] := by
      induction j with
      | zero => exact start
      | succ j ih => exact (step j hj (ih (by omega))).2
    exact ⟨_, .of_positions (fun j => i (w - j)) fun j hj =>
      ⟨(step j hj (all j hj.le)).1, (linked _ _ (by omega)).onward.2 (all (j + 1) hj) (all j hj.le)⟩⟩

/-! ## What a walk says about the tables -/

theorem collides_of_onward_eq (same : onward T e = onward T' e') : Collides e e' := by
  have similar := congrArg (fun q : RingQuery p => (q.1, q.2.1, withWord q.2.2 0)) same
  clear same
  obtain ⟨⟨ℓ, _ | _, x⟩, y⟩ := e <;> obtain ⟨⟨ℓ', _ | _, x'⟩, y'⟩ := e' <;>
    simp_all [onward, Collides, Equivalent, answerTable, member, input, output, tripleOf]

/-- Without a collision, a walk is determined by its last exchange, whatever the tables are. -/
theorem NoCollision.walk_unique (apart : NoCollision τ) (walk : IsWalk (onward T) τ w f) (walk' : IsWalk (onward T') τ w f')
    (last : f w = f' w) {j : ℕ} (le : j ≤ w) : f j = f' j := by
  have back := List.Pairwise.forall_of_forall_of_flip (R := fun e e' => onward T e = onward T' e' → e = e')
    (fun _ _ _ => rfl) (apart.imp fun h same => (h (collides_of_onward_eq same)).elim)
    (apart.imp fun h same => (h (collides_of_onward_eq same.symm)).elim)
  induction le using Nat.decreasingInduction with
  | self => exact last
  | of_succ j lt ih => exact back (walk.mem lt.le) (walk'.mem lt.le) (by rw [← walk.follows j lt, ← walk'.follows j lt, ih])

/-- The table and the address at which the answer of an exchange is looked up. -/
def cell (e : Exchange p) : Fin p.L × Str p.a := (answerTable e.1, addr e.2)

/-- To take a step is to know its entry. -/
theorem entry_eq_of_onward_eq (same : onward T e = onward T' e) : uncurry T (cell e) = uncurry T' (cell e) := by
  have determined {ℓ : Fin p.L} {x : Block p} (h : lookup T ℓ x = lookup T' ℓ x) : T ℓ (addr x) = T' ℓ (addr x) := by
    rw [← solve_lookup T, h, solve_lookup]
  obtain ⟨⟨ℓ, _ | _, _⟩, y⟩ := e
  · obtain ⟨x, rfl⟩ := (lookup_bijective T (ℓ - 1)).2 y
    obtain ⟨x', h⟩ := (lookup_bijective T' (ℓ - 1)).2 (lookup T (ℓ - 1) x)
    have back : unlookup T (ℓ - 1) (lookup T (ℓ - 1) x) = unlookup T' (ℓ - 1) (lookup T (ℓ - 1) x) := congrArg (·.2.2) same
    rw [unlookup_lookup, ← h, unlookup_lookup] at back
    subst back
    simpa [cell, answerTable] using determined h.symm
  · exact determined (congrArg (·.2.2) same)

open Fin.NatCast in
/-- A walk that goes around at most once meets each table at most once. -/
theorem cell_injOn (walk : IsWalk (onward T) τ w f) (short : w ≤ p.L) : Set.InjOn (fun j => cell (f j)) {j | j < w} := by
  have position (j : ℕ) (hj : j < w) : (f j).1.2.1 = (f 0).1.2.1 ∧
      answerTable (f j).1 = if (f 0).1.2.1 then answerTable (f 0).1 + j else answerTable (f 0).1 - j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨direction, table⟩ := ih (by omega)
      rw [walk.follows j (by omega), Nat.cast_succ, ← add_assoc, ← sub_sub]
      rw [← direction] at table ⊢
      generalize answerTable (f 0).1 = start at table ⊢
      generalize f j = e at table ⊢
      obtain ⟨⟨ℓ, _ | _, _⟩, _⟩ := e
      exacts [⟨rfl, congrArg (· - 1) table⟩, ⟨rfl, congrArg (· + 1) table⟩]
  intro j hj k hk same
  have tables := (position j hj).2.symm.trans ((congrArg Prod.fst same).trans (position k hk).2)
  refine CharP.natCast_injOn_Iio (Fin p.L) p.L (short.trans_lt' hj) (short.trans_lt' hk) ?_
  split_ifs at tables
  exacts [add_left_cancel tables, sub_right_injective tables]

end WhiteBox.Ideal
