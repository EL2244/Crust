import MerklePuzzles.Cost.Sizes

/-!
# Local maps

A map is *local* if each word of its output costs `n ^ o(1)`, given access to its input. The input and the output may be
huge, and need never be written out. Local maps are closed under composition, tuples, table lookup and tabulation, so
that a formula built from local operations is local. These are the rules from which the tactic `locality` starts.
-/

noncomputable section
namespace MerklePuzzles
open Words

variable [Scale] [Model] {J X Y Z : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)]

/-- A lazy routine takes the layout of `x` to that of `f x`. -/
structure Local (f : ∀ N, X N → Y N) : Prop where
  routine : ∃ F, Lazy F ∧ ∀ N x, F N (word x) = word (f N x)

/-- The elements of `J` can serve as the positions of a table: they are numbered, and the numbering is local. -/
class Index (J : ℕ → Type) [∀ N, Stored (J N)] [∀ N, Numbered (J N)] : Prop where
  param : Param fun N => count (J N)
  toNumber : Local fun N (j : J N) => number j
  ofNumber : Local fun N (i : Fin (count (J N))) => (number.symm i : J N)

attribute [instance] Index.param

namespace Local
variable {f : ∀ N, X N → Y N} {u v : ∀ N, X N → ℕ}

/-- Only the layouts matter. -/
theorem recode {g : ∀ N, X N → Z N} (h : Local f) (eq : ∀ N x, word (f N x) = word (g N x)) : Local g :=
  let ⟨F, lazy, spec⟩ := h
  ⟨F, lazy, fun N x => (spec N x).trans (eq N x)⟩

theorem of_eq {g : ∀ N, X N → Y N} (h : Local f) (eq : ∀ N x, f N x = g N x) : Local g :=
  h.recode fun N x => congrArg word (eq N x)

protected theorem id : Local fun N (x : X N) => x := ⟨_, .id, fun _ _ => rfl⟩

theorem comp {g : ∀ N, Y N → Z N} : Local g → Local f → Local fun N x => g N (f N x)
  | ⟨_, lazy, spec⟩, ⟨_, lazy', spec'⟩ => ⟨_, lazy.comp lazy', fun N x => by rw [spec', spec]⟩

theorem pair {g : ∀ N, X N → Z N} : Local f → Local g → Local fun N x => (f N x, g N x)
  | ⟨_, lazy, spec⟩, ⟨_, lazy', spec'⟩ => ⟨_, lazy.interleave lazy', fun N x => by rw [spec', spec]; rfl⟩

theorem fst {f : ∀ N, X N → Y N × Z N} : Local f → Local fun N x => (f N x).1
  | ⟨_, lazy, spec⟩ => ⟨_, lazy.read (Lazy.index.op .mul (.const 2)), fun N x => funext fun k => by
    rw [spec]; simp [word, interleave, Op.eval]⟩

theorem snd {f : ∀ N, X N → Y N × Z N} : Local f → Local fun N x => (f N x).2
  | ⟨_, lazy, spec⟩ => ⟨_, lazy.read ((Lazy.index.op .mul (.const 2)).op .add (.const 1)), fun N x => funext fun k => by
    rw [spec]
    show (if (k * 2 + 1) % 2 = 0 then _ else word (f N x).2 ((k * 2 + 1) / 2)) = _
    rw [ite_eq_right (by omega), show (k * 2 + 1) / 2 = k by omega]⟩

theorem param (m : ℕ → ℕ) [h : Param m] : Local fun N (_ : X N) => m N :=
  ⟨_, Lazy.index.branch (.param h.runs) (.const 0), fun _ _ => rfl⟩

theorem op (op : Op) : Local u → Local v → Local fun N x => op.eval (u N x) (v N x)
  | ⟨_, lazy, spec⟩, ⟨_, lazy', spec'⟩ => ⟨_, lazy.op op lazy', fun N x => funext fun k => by
    rw [spec, spec']; by_cases zero : k = 0 <;> cases op <;> simp [word, single, Op.eval, zero]⟩

theorem mod (hu : Local u) (hv : Local v) : Local fun N x => u N x % v N x :=
  (hu.op .sub (hv.op .mul (hu.op .div hv))).of_eq fun _ _ => (Nat.mod_def ..).symm

theorem subtype_val {p : ∀ N, Y N → Prop} {f : ∀ N, X N → {y // p N y}} (h : Local f) : Local fun N x => (f N x).val :=
  h.recode fun _ _ => rfl

theorem fin_val {m : ℕ → ℕ} {f : ∀ N, X N → Fin (m N)} (h : Local f) : Local fun N x => (f N x).val :=
  h.recode fun _ _ => rfl

theorem fin_mk {m : ℕ → ℕ} {lt : ∀ N x, u N x < m N} (h : Local u) : Local fun N x => Fin.mk (u N x) (lt N x) :=
  h.recode fun _ _ => rfl

theorem le (hu : Local u) (hv : Local v) : Local fun N x => u N x ≤ v N x :=
  ((param fun _ => 1).op .sub (hu.op .sub hv)).recode fun N x => congrArg single <| by
    simp only [Op.eval]; split_ifs <;> omega

protected theorem dite {c : ∀ N, X N → Prop} {dec : ∀ N x, Decidable (c N x)}
    {f : ∀ N x, c N x → Y N} {g : ∀ N x, ¬ c N x → Y N} :
    Local c → (Local fun N (x : {x // c N x}) => f N x.1 x.2) → (Local fun N (x : {x // ¬ c N x}) => g N x.1 x.2) →
      Local fun N x => @dite _ (c N x) (dec N x) (f N x) (g N x)
  | ⟨_, lazy, test⟩, ⟨_, lazyF, yes⟩, ⟨_, lazyG, no⟩ =>
    ⟨_, (lazy.read (.const 0)).branch lazyG lazyF, fun N x => funext fun k => by
      rw [test]
      by_cases h : c N x
      · rw [dite_eq_left h, ite_eq_right (by simp [word, single, h])]; exact congrFun (yes N ⟨x, h⟩) k
      · rw [dite_eq_right h, ite_eq_left (by simp [word, single, h])]; exact congrFun (no N ⟨x, h⟩) k⟩

theorem read : Local f → Local u → Local fun N x => word (f N x) (u N x)
  | ⟨_, lazy, spec⟩, ⟨_, lazy', spec'⟩ =>
    ⟨_, Lazy.index.branch (lazy.read lazy') (.const 0), fun N x => funext fun k => by
      rw [spec, spec']; by_cases zero : k = 0 <;> simp [word, single, zero]⟩

theorem of_words : (Local fun N (p : X N × ℕ) => word (f N p.1) p.2) → Local f
  | ⟨_, lazy, spec⟩ => ⟨_, lazy.tabulate, fun N x => funext fun k => congrFun (spec N (x, k)) 0⟩

variable [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J]

/-- Looking up an entry of a table. -/
theorem app {f : ∀ N, X N → J N → Y N} {j : ∀ N, X N → J N} (hf : Local f) (hj : Local j) :
    Local fun N x => f N x (j N x) :=
  have x : Local fun N (p : X N × ℕ) => p.1 := Local.id.fst
  have k : Local fun N (p : X N × ℕ) => p.2 := Local.id.snd
  of_words <| ((hf.comp x).read ((k.op .mul (param fun N => count (J N))).op .add
    (Index.toNumber.comp (hj.comp x)).fin_val)).of_eq fun _ _ => word_entry ..

/-- Tabulating a function. -/
theorem table {f : ∀ N, X N → J N → Y N} (h : Local fun N (p : X N × J N) => f N p.1 p.2) : Local f := by
  have p : Local fun N (p : {_p : X N × ℕ // 0 < count (J N)}) => p.val := Local.id.subtype_val
  have size : Local fun N (_ : {_p : X N × ℕ // 0 < count (J N)}) => count (J N) := param _
  have i : Local fun N (p : {_p : X N × ℕ // 0 < count (J N)}) =>
    (⟨p.val.2 % count (J N), Nat.mod_lt _ p.2⟩ : Fin (count (J N))) := (p.snd.mod size).recode fun _ _ => rfl
  have j := (Index.ofNumber (J := J)).comp i
  exact of_words <| Local.dite (X := fun N => X N × ℕ) (Y := fun _ => ℕ) (c := fun N _ => 0 < count (J N))
    (dec := fun _ _ => inferInstance) (g := fun _ _ _ => 0)
    (f := fun N p pos => word (f N p.1 (number.symm ⟨p.2 % count (J N), Nat.mod_lt _ pos⟩)) (p.2 / count (J N)))
    ((param fun _ => 1).le (param fun N => count (J N))) ((h.comp (p.fst.pair j)).read (p.snd.op .div size))
    (param fun _ => 0)

end Local

end MerklePuzzles
