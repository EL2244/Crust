import LookupModel.LookupSyncModel
/-! The fold by height and the record. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LookupSessions.Sy
open List
variable {I R K V N : Type} [DecidableEq I] [DecidableEq V] [DecidableEq N] (Y : Sy I R K V N) (bs : List R) (ex : List I)
def Hit (x : I) (b : R) : Prop := b ∈ bs ∧ Y.t x < Y.ht b ∧ Y.hit x b = true
/-- closures, functions of keys and chain: hits on facts with A are followed; lazy facts also on own rows -/
inductive Cl (A : I → Prop) : I → Prop
  | seed {b r y} : b ∈ bs → y ∈ Y.seed b r → Cl A y
  | ext {x} : x ∈ ex → Cl A x
  | next {x b y} : Cl A x → A x → Y.Hit bs x b → y ∈ Y.next x b → Cl A y
  | lzM {x b r y} : Cl A x → Y.lazy x = true → Y.Hit bs x b → Y.marks b r = true → y ∈ Y.next x b → Cl A y
  | lzH {x u b y} : Cl A x → Y.lazy x = true → Y.Hit bs x b → Cl A u → A u → Y.opens u = true → Y.Hit bs u b → y ∈ Y.next x b → Cl A y
/-- THE closure; and the closure less what rows hit by lazy facts alone give -/
abbrev All := Y.Cl bs ex fun _ => True
abbrev Rc := Y.Cl bs ex (Y.lazy · = false)
def Rel (b : R) (r : Nat) : Prop := Y.seed b r ≠ [] ∨ Y.marks b r = true
/-- of the code alone -/
structure Law : Prop where
  on : ∀ c, Y.off c = false
  born : ∀ x b, ∀ y ∈ Y.next x b, Y.t y = Y.ht b
  sown : ∀ b r, ∀ y ∈ Y.seed b r, Y.t y = Y.ht b
  files : ∀ k b, Y.files k b = (Y.filed b).contains (Y.word k (Y.ht b / Y.E))
  ents : ∀ b r, Y.Rel b r → r ∈ Y.ents b
  pos : 0 < Y.pg ∧ 0 < Y.t0
variable {Y bs ex} {met : List (Job I R V)} {S : List I} {x y : I} {n m : Nat} {j : Job I R V}
theorem mem_tried {b} : y ∈ Y.tried S b ↔ ∃ x ∈ S, Y.lazy x = true ∧ Y.hit x b = true ∧ y ∈ Y.next x b := by
  simp only [tried, mem_flatMap, mem_filter, Bool.and_eq_true, and_assoc]
theorem mem_ent {i b r} : y ∈ Y.gives S (.row i b (.inl r)) ↔ y ∈ Y.seed b r ∨ Y.marks b r = true ∧ y ∈ Y.tried S b := by
  simp only [gives, mem_append, mem_ite_nil_right]
theorem mem_wrd {i b v} : y ∈ Y.gives S (.row i b (.inr v)) ↔ ∃ x ∈ S, Y.wd x (Y.ht b) = v ∧ Y.hit x b = true ∧
    (y ∈ Y.next x b ∨ Y.opens x = true ∧ y ∈ Y.tried S b) := by
  simp only [gives, mem_append, mem_ite_nil_right, mem_flatMap, mem_filter, Bool.and_eq_true, beq_iff_eq, any_eq_true, and_assoc]
  exact ⟨fun | .inl ⟨x, a, c, d, e⟩ => ⟨x, a, c, d, .inl e⟩ | .inr ⟨⟨x, a, c, d, e⟩, f⟩ => ⟨x, a, c, d, .inr ⟨e, f⟩⟩,
    fun ⟨x, a, c, d, e⟩ => e.imp (⟨x, a, c, d, ·⟩) fun e => ⟨⟨x, a, c, d, e.1⟩, e.2⟩⟩
theorem mem_close : x ∈ Y.close met n ↔ ∃ j ∈ met, Y.jh j < n ∧ x ∈ Y.gives (Y.close met (Y.jh j)) j := by
  induction n with
  | zero => simp [close]
  | succ n ih =>
    simp only [close, mem_append, ih, mem_eraseDups, mem_flatMap, mem_filter, beq_iff_eq]
    refine ⟨fun | .inl ⟨j, a, b, c⟩ => ⟨j, a, Nat.lt_succ_of_lt b, c⟩ | .inr ⟨j, ⟨a, b⟩, c⟩ => ⟨j, a, by omega, b ▸ c⟩, fun ⟨j, a, b, c⟩ => ?_⟩
    exact (Nat.lt_succ_iff_lt_or_eq.1 b).imp (⟨j, a, ·, c⟩) fun e => ⟨j, ⟨a, e⟩, e ▸ c⟩
variable (L : Y.Law)
include L
theorem gives_t (m : y ∈ Y.gives S j) : Y.t y = Y.jh j := by
  have t {b} (m : y ∈ Y.tried S b) : Y.t y = Y.ht b := let ⟨_, _, _, _, b⟩ := mem_tried.1 m; L.born _ _ _ b
  obtain ⟨i, b, r | v⟩ | x := j
  · exact (mem_ent.1 m).elim (L.sown _ _ _) (t ·.2)
  · exact let ⟨_, _, _, _, e⟩ := mem_wrd.1 m; e.elim (L.born _ _ _) (t ·.2)
  · cases mem_singleton.1 m; rfl
theorem close_lt (h : x ∈ Y.close met n) : Y.t x < n := let ⟨_, _, b, c⟩ := mem_close.1 h; gives_t L c ▸ b
theorem close_at (h : x ∈ Y.close met n) (l : Y.t x < m) : x ∈ Y.close met m := let ⟨j, a, _, c⟩ := mem_close.1 h; mem_close.2 ⟨j, a, gives_t L c ▸ l, c⟩
omit L in
variable (Y bs ex) in
/-- a true birthday: no entry and no mint of the account lies below it -/
def Born (c : Nat) : Prop := (∀ b ∈ bs, Y.ht b < c → ∀ r, ¬ Y.Rel b r) ∧ ∀ x ∈ ex, c ≤ Y.t x
end LedgerRules.LookupSessions.Sy
