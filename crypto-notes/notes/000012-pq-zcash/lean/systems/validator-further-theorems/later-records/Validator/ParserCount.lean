import Validator.Spec
/-! The count that forms recurses on never runs out: each form takes bytes of column 1, and no column is longer than its block. -/
namespace ByteValidator.ParserCount
variable {α β : Type} {c : Cfg} {t : Nat}
theorem bind_inv {p : Rd α} {f : α → Rd β} {s z} (h : (p >>= f) s = some z) : ∃ a u, p s = some (a, u) ∧ f a u = some z :=
  let ⟨⟨a, u⟩, h⟩ := Option.bind_eq_some_iff.1 h; ⟨a, u, h⟩
theorem get_inv {k n s a u} (h : get k n s = some (a, u)) : a.length = n ∧ a = (s.getD k []).take n ∧ u = s.set k ((s.getD k []).drop n) := by
  simp only [get] at h; split at h <;> cases h; exact ⟨‹_›, rfl, rfl⟩
theorem get_len {k n s a u} (h : get k n s = some (a, u)) (j) : (u.getD j []).length + (if j = k then n else 0) = (s.getD j []).length := by
  obtain ⟨l, rfl, rfl⟩ := get_inv h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_take] at l ⊢
  by_cases e : k = j
  · subst e; by_cases g : k < s.length <;> simp [g] at l ⊢ <;> omega
  · simp [e, Ne.symm e]
/-- p makes no column longer. -/
def Cuts (p : Rd α) : Prop := ∀ s a u, p s = some (a, u) → ∀ j, (u.getD j []).length ≤ (s.getD j []).length
namespace Cuts
theorem pure (a : α) : Cuts (pure a) := fun _ _ _ h _ => by cases h; exact Nat.le_refl _
theorem bind {p : Rd α} {f : α → Rd β} (x : Cuts p) (y : ∀ a, Cuts (f a)) : Cuts (p >>= f) := fun _ _ _ h j =>
  let ⟨_, _, u, v⟩ := bind_inv h; Nat.le_trans (y _ _ _ _ v j) (x _ _ _ u j)
theorem get (k n) : Cuts (get k n) := fun _ _ _ h j => by have := get_len h j; omega
theorem num (k n) : Cuts (num k n) := (get k n).bind fun _ => pure _
theorem ite {q} [Decidable q] {p p' : Rd α} (x : Cuts p) (y : Cuts p') : Cuts (if q then p else p') := by split <;> assumption
theorem leb (k) : ∀ f, Cuts (leb k f)
  | 0 => nofun
  | f + 1 => (num _ _).bind fun _ => ite (pure _) ((leb k f).bind fun _ => pure _)
theorem many {p : Rd α} (x : Cuts p) : ∀ n, Cuts (many p n)
  | 0 => pure _
  | n + 1 => x.bind fun _ => (many x n).bind fun _ => pure _
end Cuts
local macro "cuts" : tactic => `(tactic| repeat' first
  | exact .pure _ | exact .num _ _ | exact .leb _ _ | exact .get _ _ | refine .many ?_ _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_)
/-- A form takes at least nine bytes of column 1. -/
theorem form_takes {s f u} (h : form c t s = some (f, u)) : (u.getD 1 []).length + 9 ≤ (s.getD 1 []).length := by
  obtain ⟨_, _, a, b⟩ := bind_inv h; obtain ⟨_, _, a, ⟨⟩⟩ := bind_inv (f := fun x => pure (val x)) a
  have := get_len a 1
  have := (show Cuts _ by dsimp only; cuts) _ _ _ b 1
  simp only [if_true] at *; omega
theorem forms_nil {s : List Str} (h : s.getD 1 [] = []) : ∀ n, forms c t n s = some ([], s)
  | 0 => rfl
  | _ + 1 => if_pos h
/-- All counts from the length of column 1 on give the same result. -/
theorem forms_count : ∀ n m s, (s.getD 1 []).length ≤ n → (s.getD 1 []).length ≤ m → forms c t n s = forms c t m s
  | 0, _, _, a, _ | _ + 1, 0, _, _, a => have e := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 a); (forms_nil e _).trans (forms_nil e _).symm
  | n + 1, m + 1, _, a, b => ite_congr rfl (fun _ => rfl) fun _ => Option.bind_congr fun _ h =>
    have := form_takes h; congrArg (Option.bind · _) (forms_count n m _ (by omega) (by omega))
/-- At such a count, success leaves column 1 empty. -/
theorem forms_empty : ∀ n s {l u}, (s.getD 1 []).length ≤ n → forms c t n s = some (l, u) → u.getD 1 [] = []
  | 0, _, _, _, a, h => by cases h; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 a)
  | n + 1, s, _, _, a, h => by
    rw [forms] at h; dsimp only at h
    split at h
    · cases h; assumption
    obtain ⟨_, _, x, h⟩ := bind_inv h; obtain ⟨_, _, y, ⟨⟩⟩ := bind_inv h
    have := form_takes x
    exact forms_empty n _ (by omega) y
theorem many_le {b} : ∀ n s {l u}, (s.getD 0 []).length ≤ b → many (leb 0 5 >>= get 0) n s = some (l, u) → ∀ x ∈ l, x.length ≤ b
  | 0, _, _, _, _, h => by cases h; nofun
  | n + 1, _, _, _, a, h => by
    obtain ⟨_, _, x, h⟩ := bind_inv h; obtain ⟨_, _, y, ⟨⟩⟩ := bind_inv h; obtain ⟨_, _, v, w⟩ := bind_inv x
    have := Cuts.leb _ _ _ _ _ v 0; have := get_len w 0; have := (get_inv w).1
    simp only [if_true] at *
    exact List.forall_mem_cons.2 ⟨by omega, many_le n _ (by omega) y⟩
/-- No column of a block is longer than the block. -/
theorem cols_le {b u} (h : cols b = some u) (j) : (u.getD j []).length ≤ b.length := by
  obtain ⟨⟨l, _⟩, a, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [List.getD_eq_getElem?_getD]
  cases e : l[j]? with
  | none => exact Nat.zero_le _
  | some x => exact many_le 12 _ (by simp) a x (List.mem_of_getElem? e)
/-- After any reader that makes no column longer, the count b.length is as good as any larger one, and success leaves column 1 empty. -/
theorem never_out {b u p a v} (h : cols b = some u) (x : Cuts (α := α) p) (e : p u = some (a, v)) :
    (∀ n, b.length ≤ n → forms c t n v = forms c t b.length v) ∧ ∀ l w, forms c t b.length v = some (l, w) → w.getD 1 [] = [] :=
  have := Nat.le_trans (x _ _ _ e 1) (cols_le h 1)
  ⟨fun _ l => forms_count _ _ _ (Nat.le_trans this l) this, fun _ _ => forms_empty _ _ this⟩
/-- The readers that come before forms in the parser. -/
theorem before : Cuts (mints t) ∧ Cuts (leb 0 5 >>= many (get 0 52)) ∧ Cuts (pure () : Rd Unit) := by
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold mints) <;> cuts
end ByteValidator.ParserCount
#print axioms ByteValidator.ParserCount.never_out
#print axioms ByteValidator.ParserCount.before
