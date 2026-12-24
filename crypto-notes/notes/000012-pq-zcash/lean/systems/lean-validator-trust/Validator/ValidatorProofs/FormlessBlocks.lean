import Validator.ValidatorProofs.Glue
/-! A block without forms has no log: reading its mints leaves column 9 alone, and the log starts there. -/
namespace ByteValidator.Formless
variable {α β : Type}
/-- The reader leaves column 9 as it is. -/
def Keeps (p : Rd α) : Prop := ∀ s z, p s = some z → z.2.getD 9 [] = s.getD 9 []
theorem Keeps.pure (a : α) : Keeps (pure a) := fun _ _ h => by cases h; rfl
theorem Keeps.bind {p : Rd α} {f : α → Rd β} (a : Keeps p) (b : ∀ x, Keeps (f x)) : Keeps (p >>= f) := fun s z h => by
  obtain ⟨y, u, v⟩ := Option.bind_eq_some_iff.1 h
  exact (b _ _ _ v).trans (a _ _ u)
theorem get0 (n) : Keeps (get 0 n) := fun s z h => by
  simp only [get, Option.ite_none_right_eq_some, Option.some.injEq] at h
  rw [← h.2]; simp [List.getD_eq_getElem?_getD]
theorem leb0 : ∀ f, Keeps (leb 0 f)
  | 0 => nofun
  | f + 1 => .bind (.bind (get0 1) fun _ => .pure _) fun _ => by split; exacts [.pure _, .bind (leb0 f) fun _ => .pure _]
theorem many0 {p : Rd α} (h : Keeps p) : ∀ n, Keeps (many p n)
  | 0 => .pure _
  | n + 1 => .bind h fun _ => .bind (many0 h n) fun _ => .pure _
theorem mints0 (t) : Keeps (mints t) := .bind (leb0 5) fun _ => .bind (get0 _) fun _ => .bind (leb0 5) fun _ => .bind (many0 (get0 _) _) fun _ => .pure _
theorem forms_nil {c t s r} : ∀ {n}, forms c t n s = some ([], r) → r = s
  | 0, h => by cases h; rfl
  | n + 1, h => by
    rw [forms] at h; dsimp only at h; split at h
    · cases h; rfl
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
theorem no_log {c t n cs ms r} (h : rdBlk c t n cs = some ((ms, []), r)) (e : ∀ x ∈ r, x = []) : rlog cs = none := by
  obtain ⟨⟨_, y⟩, u, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, z⟩, v, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  have k : cs.getD 9 [] = [] := by
    rw [← mints0 t cs _ u, ← forms_nil v, List.getD_eq_getElem?_getD]
    cases m : r[9]? with
    | none => rfl
    | some x => exact e x (List.mem_of_getElem? m)
  have : get 9 1 cs = none := by simp [get, ← List.getD_eq_getElem?_getD, k]
  refine Option.eq_none_iff_forall_ne_some.2 fun _ h => ?_
  obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
  exact nomatch this.symm.trans h
theorem mines_nil {c net g s xs} : ∀ {fs}, mines c net g s fs xs = some [] → fs = []
  | [], _ => rfl
  | _ :: _, h => by
    cases xs; · cases h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
end ByteValidator.Formless
