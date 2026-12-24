import SixRounds.Six.Simulator
import SixRounds.Six.Hidden
import SixRounds.Six.Variables
import Shared.Complexity.Math.F2

/-!
# What a table with variables stands for in the real world

The `i`-th variable of an attempt stands for the value of `F` at the point of its `i`-th entry. So every formal sum stands for an
expression, which has a value and is changed or not by a perturbation.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W V : Type} [AddCommGroup W] [Module F2 W] {M : ℕ}

/-! ## Formal sums -/

namespace Formal

theorem eval_add (ω : Fin M → W) (f g : Formal W M) : eval ω (f + g) = eval ω f + eval ω g := by
  simp only [eval, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem eval_concrete (ω : Fin M → W) {f : Formal W M} (h : f.IsConcrete) : eval ω f = f.1 := by
  simp [eval, show f.2 = 0 from h]

@[simp] theorem eval_const (ω : Fin M → W) (w : W) : eval ω (const w) = w := eval_concrete ω rfl

theorem eval_congr {ω ω' : Fin M → W} {f : Formal W M} (h : ∀ v, f.2 v ≠ 0 → ω v = ω' v) : eval ω f = eval ω' f :=
  congrArg _ (Finset.sum_congr rfl fun v _ => by by_cases e : f.2 v = 0 <;> simp [e, h])

/-- The expression that results from substituting expressions for the variables. -/
def expr (τ : Fin M → Expr K W) (f : Formal W M) : Expr K W :=
  (List.finRange M).foldr (fun v e => if f.2 v = 0 then e else .add e (τ v)) (.word f.1)

theorem val_expr (F : Point K W → W) (τ : Fin M → Expr K W) (f : Formal W M) :
    (expr τ f).val F = eval (fun v => (τ v).val F) f := by
  rw [eval, Fin.sum_univ_def, expr]
  induction List.finRange M with
  | nil => simp
  | cons v l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [ih, h, zero_smul, zero_add]
    · rw [Expr.val, ih, F2.eq_one_of_ne_zero h, one_smul, add_assoc, add_comm ((τ v).val F)]

omit [Module F2 W] in
theorem change_expr (F : Point K W → W) (δ : Point K W → F2) (τ : Fin M → Expr K W) (f : Formal W M) :
    (expr τ f).change F δ = f.2 ⬝ᵥ fun v => (τ v).change F δ := by
  rw [dotProduct, Fin.sum_univ_def, expr]
  induction List.finRange M with
  | nil => simp
  | cons v l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [ih, h, zero_mul, zero_add]
    · rw [Expr.change, ih, F2.eq_one_of_ne_zero h, one_mul, add_comm]

omit [Module F2 W] in
theorem readsIn_expr {F : Point K W → W} {S} {τ : Fin M → Expr K W} {f : Formal W M}
    (h : ∀ v, f.2 v ≠ 0 → (τ v).ReadsIn F S) : (expr τ f).ReadsIn F S := by
  rw [expr]
  induction List.finRange M with
  | nil => trivial
  | cons v l ih =>
    rw [List.foldr_cons]
    split_ifs with e
    exacts [ih, ⟨ih, h v e⟩]

end Formal

/-! ## The meaning of the variables -/

/-- The expression for which a variable of the table stands. -/
def meaning (T : Table K (Formal W M)) (v : Fin M) : Expr K W :=
  match T[v.val]? with
  | none => .word 0
  | some u => .call u.1.1 u.1.2.1 (u.1.input.expr fun v' => if _h : v'.val < v.val then meaning T v' else .word 0)
termination_by v.val

omit [Module F2 W] in
/-- The recursion equation of `meaning`, for an entry whose input involves only earlier variables. -/
theorem meaning_eq {T : Table K (Formal W M)} {v : Fin M} {u} (h : T[v.val]? = some u)
    (below : ∀ v', u.1.input.2 v' ≠ 0 → v'.val < v.val) : meaning T v = .call u.1.1 u.1.2.1 (u.1.input.expr (meaning T)) := by
  rw [meaning, h]
  simp only [Formal.expr]
  congr 2
  funext v' e
  by_cases zero : u.1.input.2 v' = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
  · rw [dite_eq_left (below v' zero)]

/-- The variable has been introduced as the output of an entry. -/
def Drawn (T : Table K (Formal W M)) (v : Fin M) : Prop := ∃ p, T[v.val]? = some (p, .var v)

omit [Module F2 W] in
theorem Drawn.lt {T : Table K (Formal W M)} {v} (h : Drawn T v) : v.val < T.length :=
  let ⟨_, h⟩ := h; (List.getElem?_eq_some_iff.1 h).1

theorem getElem?_of_prefix {α : Type} {l l' : List α} {i : ℕ} {a} (pre : l <+: l') (h : l[i]? = some a) : l'[i]? = some a := by
  obtain ⟨t, rfl⟩ := pre
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]

/-- An attempt of the simulator, seen from the real world. -/
structure Scene (K W : Type) (M : ℕ) where
  /-- The round functions. -/
  F : Point K W → W
  /-- The points of the table before the query. -/
  T : Set (Point K W)
  /-- The queried chains. -/
  C : Set (Side K W)
  /-- A closed set that contains everything that the distinguisher will ever use. -/
  S : Finset (Point K W)
  /-- The table at the end of the attempt. -/
  final : Table K (Formal W M)

namespace Scene
variable (R : Scene K W M)

/-- The true values of the variables. -/
def truth (v : Fin M) : W := (meaning R.final v).val R.F

/-- The change of the variables under a perturbation. -/
def motion (δ : Point K W → F2) (v : Fin M) : F2 := (meaning R.final v).change R.F δ

/-- The point for which a formal point stands. -/
def site (p : Point K (Formal W M)) : Point K W := p.map (Formal.eval R.truth)

/-- The points for which the entries of a table stand. -/
def points (T : Table K (Formal W M)) : Set (Point K W) := {p | ∃ u ∈ T, R.site u.1 = p}

/-- `f` is a sum of variables of the table `T` that stands for the word `w`, and the perturbation `δ` changes it by `m δ`. -/
structure Stands (T : Table K (Formal W M)) (f : Formal W M) (w : W) (m : (Point K W → F2) → F2) : Prop where
  drawn : ∀ v, f.2 v ≠ 0 → Drawn T v
  value : f.eval R.truth = w
  change : ∀ δ, Perturbs R.F R.T R.C δ → f.2 ⬝ᵥ R.motion δ = m δ

variable {R} {T T' : Table K (Formal W M)} {f g : Formal W M} {w w' : W} {m m' : (Point K W → F2) → F2}

@[simp] theorem site_const (p : Point K W) : R.site (p.map .const) = p := Prod.ext rfl (Prod.ext rfl (Formal.eval_const _ _))

theorem stands_const (w : W) : R.Stands T (.const w) w fun _ => 0 :=
  ⟨fun _ h => (h rfl).elim, Formal.eval_const _ _, fun _ _ => by simp [Formal.const]⟩

theorem Stands.add (h : R.Stands T f w m) (h' : R.Stands T g w' m') : R.Stands T (f + g) (w + w') fun δ => m δ + m' δ where
  drawn v n := by
    by_cases e : f.2 v = 0
    exacts [h'.drawn v (by simpa [e] using n), h.drawn v e]
  value := by rw [Formal.eval_add, h.value, h'.value]
  change δ hδ := by rw [Prod.snd_add, add_dotProduct, h.change δ hδ, h'.change δ hδ]

theorem Stands.congr (h : R.Stands T f w m) (hw : w = w') (hm : ∀ δ, Perturbs R.F R.T R.C δ → m δ = m' δ) :
    R.Stands T f w' m' :=
  ⟨h.drawn, h.value.trans hw, fun δ hδ => (h.change δ hδ).trans (hm δ hδ)⟩

theorem Stands.mono (h : R.Stands T f w m) (pre : T <+: T') : R.Stands T' f w m :=
  ⟨fun v n => (h.drawn v n).imp fun _ => getElem?_of_prefix pre, h.value, h.change⟩

theorem points_mono (pre : T <+: T') : R.points T ⊆ R.points T' := fun _ ⟨u, hu, e⟩ => ⟨u, pre.subset hu, e⟩

end Scene

/-! ## Tables -/

variable [DecidableEq K]

theorem mem_row {T : Table K V} {d k j} {u : V × V} : u ∈ row T d k j ↔ ((nthRound d j, k, u.1), u.2) ∈ T := by
  simp only [row, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨by rintro ⟨⟨⟨_, _, _⟩, _⟩, ⟨h, rfl, rfl⟩, rfl⟩; exact h, fun h => ⟨_, ⟨h, rfl, rfl⟩, rfl⟩⟩

theorem mem_frames {T : Table K V} {d k j u} (h : u ∈ row T d k j) : (d, k) ∈ frames T :=
  List.mem_flatMap.2 ⟨_, mem_row.1 h, by cases d <;> simp⟩

theorem mem_of_lookup [BEq V] [LawfulBEq V] {T : Table K V} {p y} (h : T.lookup p = some y) : (p, y) ∈ T := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem Defined.exists_lookup [BEq V] [LawfulBEq V] {T : Table K V} {p} (h : Defined T p) : ∃ y, T.lookup p = some y :=
  Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 (h.imp fun _ h => ⟨h.1, beq_of_eq h.2.symm⟩))

variable [DecidableEq W] {T : Table K (Formal W M)}
omit [Module F2 W]

/-! A table only grows during an attempt. -/

theorem prefix_put {p y} : T <+: put T p y := by unfold put; split_ifs <;> simp

theorem prefix_fill {e j} : T <+: fill e T j := by
  unfold fill
  cases trace T e.1 j <;> cases trace T e.1 (j + 1) <;> simp [prefix_put]

theorem prefix_complete {e} : T <+: complete e T := by
  rw [complete]
  induction List.range 6 generalizing T with
  | nil => simp
  | cons j l ih => exact prefix_fill.trans ih

/-- Either a required point is missing and `grow` extends the table there, or none is. -/
theorem grow_cases (T : Table K (Formal W M)) :
    (∃ p ∈ required T, ¬ Defined T p ∧ grow T = put T p none) ∨ (∀ p ∈ required T, Defined T p) ∧ grow T = T := by
  unfold grow
  cases h : (required T).find? fun p => ¬ Defined T p with
  | none => exact .inr ⟨fun p hp => by_contra fun n => List.find?_eq_none.1 h p hp (decide_eq_true n), rfl⟩
  | some p => exact .inl ⟨p, List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some h :), rfl⟩

theorem prefix_grow : T <+: grow T := by
  rcases grow_cases T with ⟨p, -, -, e⟩ | ⟨-, e⟩ <;> simp [e, prefix_put]

end SixRounds.Six
