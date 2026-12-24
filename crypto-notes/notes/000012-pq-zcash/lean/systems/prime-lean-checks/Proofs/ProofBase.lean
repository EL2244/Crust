import LedgerSpec.Primitives
/-! Proof base: a program returns a on calls inside a set of events. -/
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop}
/-- p returns a, and all it logs lies in C. -/
def Ok (E : Env) (C : Ev → Prop) (p : Pg α) (a : α) : Prop := p.run E = some a ∧ ∀ e ∈ p.log E, C e
/-- w is the answer of a call in C. -/
def Hs (E : Env) (C : Ev → Prop) (t : Tag) (l : List W) (w : W) : Prop := C (.call (t, l)) ∧ E.H (t, l) = w
theorem run_bind (p : Pg α) (f : α → Pg β) : (p.bind f).run E = (p.run E).bind fun a => (f a).run E := by
  induction p with
  | done a => rfl | fail => rfl
  | ask c k ih => exact ih _
  | sig a y m g k ih => simp only [Pg.bind, Pg.run]; split <;> simp [ih]
  | say l r k ih => exact ih
theorem log_bind (p : Pg α) (f : α → Pg β) : (p.bind f).log E = p.log E ++ ((p.run E).map fun a => (f a).log E).getD [] := by
  induction p with
  | done a => rfl | fail => rfl
  | ask c k ih => simp [Pg.bind, Pg.log, Pg.run, ih]
  | sig a y m g k ih => simp only [Pg.bind, Pg.run, Pg.log]; split <;> simp [ih]
  | say l r k ih => simp [Pg.bind, Pg.log, Pg.run, ih]
@[simp] theorem ok_bind {p : Pg α} {f : α → Pg β} {b : β} : Ok E C (p >>= f) b ↔ ∃ a, Ok E C p a ∧ Ok E C (f a) b := by
  show Ok E C (p.bind f) b ↔ _
  simp only [Ok, run_bind, log_bind]
  cases hp : p.run E with
  | none => simp
  | some a =>
    simp only [Option.bind_some, Option.map_some, Option.getD_some, List.mem_append, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨a, ⟨rfl, fun e he => h2 e (.inl he)⟩, h1, fun e he => h2 e (.inr he)⟩
    · rintro ⟨_, ⟨rfl, h0⟩, h1, h2⟩; exact ⟨h1, fun e he => he.elim (h0 e) (h2 e)⟩
@[simp] theorem ok_pure {a b : α} : Ok E C (pure a) b ↔ a = b := by
  show Ok E C (.done a) b ↔ _; simp [Ok, Pg.run, Pg.log]
@[simp] theorem ok_done {a b : α} : Ok E C (.done a) b ↔ a = b := ok_pure
@[simp] theorem ok_fail {b : α} : Ok E C .fail b ↔ False := by simp [Ok, Pg.run]
@[simp] theorem ok_map {p : Pg α} {f : α → β} {b : β} : Ok E C (f <$> p) b ↔ ∃ a, Ok E C p a ∧ f a = b := by
  have : f <$> p = p >>= fun a => pure (f a) := rfl
  simp [this]
@[simp] theorem ok_h {t : Tag} {l : List W} {w : W} : Ok E C (h t l) w ↔ Hs E C t l w := by
  simp [Ok, h, Hs, Pg.run, Pg.log, and_comm]
@[simp] theorem ok_need {p : Prop} [Decidable p] {u : Unit} : Ok E C (need p) u ↔ p := by
  unfold need; split <;> simp [*]
@[simp] theorem ok_get {o : Option α} {a : α} : Ok E C (get o) a ↔ o = some a := by cases o <;> simp [get]
@[simp] theorem ok_say {l r : List W} {k : Pg α} {a : α} : Ok E C (.say l r k) a ↔ C (.same l r) ∧ Ok E C k a := by
  simp [Ok, Pg.run, Pg.log, and_left_comm]
@[simp] theorem ok_sig {n : Nat} {y g : Str} {m : W} {k : Pg α} {a : α} :
    Ok E C (.sig n y m g k) a ↔ E.vf n y m g = true ∧ C (.sig n y m) ∧ Ok E C k a := by
  simp only [Ok, Pg.run, Pg.log]; split <;> simp [*, and_left_comm]
@[simp] theorem ok_ite {p : Prop} [Decidable p] {x y : Pg α} {a : α} :
    Ok E C (if p then x else y) a ↔ (p ∧ Ok E C x a) ∨ (¬ p ∧ Ok E C y a) := by split <;> simp [*]
theorem Ok.fn {C' : Ev → Prop} {p : Pg α} {a b : α} (h1 : Ok E C p a) (h2 : Ok E C' p b) : a = b := by
  have := h1.1.symm.trans h2.1; simpa using this
theorem Ok.mono {C' : Ev → Prop} {p : Pg α} {a : α} (hc : ∀ e, C e → C' e) (h1 : Ok E C p a) : Ok E C' p a := ⟨h1.1, fun e he => hc e (h1.2 e he)⟩
theorem ok_self {p : Pg α} {a : α} (h1 : p.run E = some a) : Ok E (· ∈ p.log E) p a := ⟨h1, fun _ he => he⟩
instance : LawfulMonad Pg := LawfulMonad.mk' Pg
  (id_map := fun {α} x => by
    show x.bind _ = x
    induction x with
    | done a => rfl | fail => rfl
    | ask c k ih => simp only [Pg.bind]; congr 1; funext w; exact ih w
    | sig a y m g k ih => simp only [Pg.bind]; congr 1
    | say l r k ih => simp only [Pg.bind]; congr 1)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun {α β γ} x f g => by
    show (x.bind f).bind g = x.bind fun a => (f a).bind g
    induction x with
    | done a => rfl | fail => rfl
    | ask c k ih => simp only [Pg.bind]; congr 1; funext w; exact ih w
    | sig a y m g k ih => simp only [Pg.bind]; congr 1
    | say l r k ih => simp only [Pg.bind]; congr 1)
/-- Pointwise relation of two lists. -/
inductive All2 (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] [] | cons {a b l m} : R a b → All2 R l m → All2 R (a :: l) (b :: m)
theorem ok_mapM {f : α → Pg β} {l : List α} {m : List β} : Ok E C (l.mapM f) m ↔ All2 (fun a b => Ok E C (f a) b) l m := by
  induction l generalizing m with
  | nil => simp only [List.mapM_nil, ok_pure]; exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
  | cons a l ih =>
    simp only [List.mapM_cons, ok_bind, ok_pure, ih]
    exact ⟨fun ⟨b, h1, m', h2, h3⟩ => h3 ▸ .cons h1 h2, fun h => by cases h with | cons h1 h2 => exact ⟨_, h1, _, h2, rfl⟩⟩
@[simp] theorem ok_foldlM_nil {f : β → α → Pg β} {s r : β} : Ok E C (List.foldlM f s []) r ↔ s = r := by simp
@[simp] theorem ok_foldlM_cons {f : β → α → Pg β} {s r : β} {a : α} {l : List α} :
    Ok E C (List.foldlM f s (a :: l)) r ↔ ∃ t, Ok E C (f s a) t ∧ Ok E C (List.foldlM f t l) r := by simp
theorem ok_foldlM_append {f : β → α → Pg β} {s r : β} {l m : List α} :
    Ok E C (List.foldlM f s (l ++ m)) r ↔ ∃ t, Ok E C (List.foldlM f s l) t ∧ Ok E C (List.foldlM f t m) r := by simp
/-- No two calls of C share an answer; every logged product test is a permutation. -/
structure Good (E : Env) (C : Ev → Prop) : Prop where
  inj : ∀ x y, C (.call x) → C (.call y) → E.H x = E.H y → x = y
  perm : ∀ l r, C (.same l r) → l.Perm r
  nz : ∀ x, C (.call x) → E.H x ≠ 0
theorem Good.hs (G : Good E C) {t u : Tag} {l m : List W} {w : W} (h1 : Hs E C t l w) (h2 : Hs E C u m w) : t = u ∧ l = m := by
  have := G.inj _ _ h1.1 h2.1 (h1.2.trans h2.2.symm); simpa using this
theorem Good.ne0 (G : Good E C) {t : Tag} {l : List W} {w : W} (h1 : Hs E C t l w) : w ≠ 0 := h1.2 ▸ G.nz _ h1.1
theorem Hs.fn {t : Tag} {l : List W} {w v : W} (h1 : Hs E C t l w) (h2 : Hs E C t l v) : w = v := h1.2.symm.trans h2.2
theorem num_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h1 : num a = num b) : a = b := by
  have := congrArg BitVec.toNat h1
  simpa [num, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
end PrimeDesign
