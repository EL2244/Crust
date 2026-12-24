import MerklePuzzles.Cost.Rules

/-! # Positions of tables, and entrywise operations -/

noncomputable section
namespace MerklePuzzles

variable [Scale] [Model] {I J X Y Z : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)]
  [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [Index I] [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] {m k : ℕ → ℕ}

/-- To show that a map is local, give a formula for it. -/
theorem Local.formula {g : ∀ N, X N → Y N} (f : ∀ N, X N → Y N) (eq : ∀ N x, f N x = g N x)
    (h : Local f := by locality) : Local g := h.of_eq eq

@[locality] theorem Local.toNumber {j : ∀ N, X N → J N} (h : Local j) : Local fun N x => number (j N x) :=
  Index.toNumber.comp h

@[locality] theorem Local.ofNumber {i : ∀ N, X N → Fin (count (J N))} (h : Local i) :
    Local fun N x => (number.symm (i N x) : J N) := Index.ofNumber.comp h

@[locality] theorem Local.index_eq {i j : ∀ N, X N → J N} (hi : Local i) (hj : Local j) :
    Local fun N x => i N x = j N x :=
  (hi.toNumber.fin_val.eq hj.toNumber.fin_val).of_iff fun _ _ => Fin.val_inj.trans number.injective.eq_iff

instance [h : Param m] : Index fun N => Fin (m N) := ⟨h, .id, .id⟩

-- Instance search does not recognize `Fin` as `fun N => Fin N`.
instance : Index Fin := ⟨inferInstanceAs (Param fun N => N), .id, .id⟩
instance : Sized Fin 0 := .single (fun _ i => i.val) fun _ _ => rfl
instance : Short Fin := .single (fun _ i => i.val) (fun _ _ => rfl) Grows.length.poly fun _ i => i.2.le
instance {a : ℝ} [h : Grows (fun N => N) a] : Count Fin a := ⟨h⟩
instance [h : Small fun N => N] : Few Fin := ⟨h⟩

instance [h : Param m] [∀ N, NeZero (m N)] : Index fun N => ZMod (m N) :=
  ⟨h, Local.id.recode fun _ z => congrArg Words.single (number_zmod z).symm,
    Local.id.fin_val.zmod_cast.of_eq fun _ i => (number_symm_zmod i).symm⟩

instance : Index fun _ => Unit := ⟨inferInstance, Local.id.recode fun _ _ => rfl, .unit⟩

instance : Index fun _ => Bool :=
  ⟨inferInstance, Local.id.recode fun _ b => by cases b <;> rfl,
    Local.id.recode fun _ (i : Fin 2) => by fin_cases i <;> rfl⟩

instance : Index fun N => I N × J N where
  param := inferInstanceAs (Param fun N => count (I N) * count (J N))
  toNumber := Local.recode (f := fun N (p : I N × J N) => (number p.2).val + count (J N) * (number p.1).val)
    (by locality) fun _ _ => rfl
  ofNumber :=
    have i : Local fun N (i : Fin (count (I N) * count (J N))) => i.val := Local.id.fin_val
    have size : Local fun N (_ : Fin (count (I N) * count (J N))) => count (J N) := .param _
    have div : Local fun N (i : Fin (count (I N) * count (J N))) => (finProdFinEquiv.symm i).1 :=
      (i.div size).recode fun _ _ => rfl
    have mod : Local fun N (i : Fin (count (I N) * count (J N))) => (finProdFinEquiv.symm i).2 :=
      (i.mod size).recode fun _ _ => rfl
    (div.ofNumber (J := I)).pair (mod.ofNumber (J := J))

instance : Index fun N => Option (J N) where
  param := inferInstanceAs (Param fun N => count (J N) + 1)
  toNumber := Local.recode (f := fun N (o : Option (J N)) => o.elim 0 fun j => (number j).val + 1) (by locality)
    fun _ o => by cases o <;> rfl
  ofNumber := Local.formula (X := fun N => Fin (count (J N) + 1))
    (fun N i => if h : i.val = 0 then none else some (number.symm ⟨i.val - 1, by omega⟩ : J N)) fun N i => by
      show _ = Option.map number.symm (finSuccEquiv _ i)
      cases i using Fin.cases <;> simp

namespace Local

/-- A constant of a type that does not depend on `N`. -/
theorem const {C : Type} [Stored C] [Numbered C] [Index fun _ => C] (c : C) : Local fun N (_ : X N) => c :=
  (ofNumber (J := fun _ => C) ((param fun _ => (number c).val).recode (g := fun _ _ => number c) fun _ _ => rfl)).of_eq
    fun _ _ => number.symm_apply_apply c

/-- A distinction of finitely many cases. -/
theorem cases {C : Type} [Stored C] [Numbered C] [Index fun _ => C] {c : ∀ N, X N → C} (f : C → ∀ N, X N → Y N)
    (hf : ∀ c, Local (f c)) (hc : Local c) : Local fun N x => f (c N x) N x := by
  classical
  rcases isEmpty_or_nonempty C with empty | ⟨⟨c₀⟩⟩
  · exact ⟨_, .id, fun N x => empty.elim (c N x)⟩
  have among (l : List C) : Local fun N x => f (if c N x ∈ l then c N x else c₀) N x := by
    induction l with
    | nil => exact (hf c₀).of_eq fun _ _ => by simp
    | cons a l ih =>
      refine ((hc.index_eq (const a)).ite (dec := fun _ _ => inferInstance) (hf a) ih).of_eq fun N x => ?_
      by_cases h : c N x = a <;> simp [h]
  exact (among (List.ofFn (number.symm : _ → C))).of_eq fun N x => by
    rw [ite_eq_left (List.mem_ofFn.2 ⟨number (c N x), number.symm_apply_apply _⟩)]

/-! Operations on vectors and pairs are local if they are so in each coordinate. -/

section
variable {f g : ∀ N, X N → J N → Y N}

@[locality] theorem pi_zero [∀ N, Zero (Y N)] (h : Local fun N (_ : X N × J N) => (0 : Y N)) :
    Local fun N (_ : X N) => (0 : J N → Y N) := table h
@[locality] theorem pi_add [∀ N, Add (Y N)] (h : Local fun N x j => f N x j + g N x j) :
    Local fun N x => f N x + g N x := h
@[locality] theorem pi_sub [∀ N, Sub (Y N)] (h : Local fun N x j => f N x j - g N x j) :
    Local fun N x => f N x - g N x := h
@[locality] theorem pi_neg [∀ N, Neg (Y N)] (h : Local fun N x j => -f N x j) : Local fun N x => -f N x := h
@[locality] theorem pi_smul {R : ℕ → Type} [∀ N, SMul (R N) (Y N)] {r : ∀ N, X N → R N}
    (h : Local fun N x j => r N x • f N x j) : Local fun N x => r N x • f N x := h

end

section
variable {f g : ∀ N, X N → Y N × Z N}

@[locality] theorem prod_zero [∀ N, Zero (Y N)] [∀ N, Zero (Z N)]
    (h : Local fun N (_ : X N) => ((0 : Y N), (0 : Z N))) :
    Local fun N (_ : X N) => (0 : Y N × Z N) := h
@[locality] theorem prod_add [∀ N, Add (Y N)] [∀ N, Add (Z N)]
    (h : Local fun N x => ((f N x).1 + (g N x).1, (f N x).2 + (g N x).2)) : Local fun N x => f N x + g N x := h
@[locality] theorem prod_sub [∀ N, Sub (Y N)] [∀ N, Sub (Z N)]
    (h : Local fun N x => ((f N x).1 - (g N x).1, (f N x).2 - (g N x).2)) : Local fun N x => f N x - g N x := h
@[locality] theorem prod_neg [∀ N, Neg (Y N)] [∀ N, Neg (Z N)]
    (h : Local fun N x => (-(f N x).1, -(f N x).2)) : Local fun N x => -f N x := h
@[locality] theorem prod_smul {R : ℕ → Type} [∀ N, SMul (R N) (Y N)] [∀ N, SMul (R N) (Z N)] {r : ∀ N, X N → R N}
    (h : Local fun N x => (r N x • (f N x).1, r N x • (f N x).2)) : Local fun N x => r N x • f N x := h

end

@[locality] theorem fin_append [Param m] [Param k] {u : ∀ N, X N → Fin (m N) → Y N} {v : ∀ N, X N → Fin (k N) → Y N}
    (hu : Local u) (hv : Local v) : Local fun N x => Fin.append (u N x) (v N x) :=
  Local.formula (fun N x (i : Fin (m N + k N)) => if h : i.val < m N then u N x ⟨i, h⟩ else v N x ⟨i - m N, by omega⟩)
    fun N x => funext fun i => by induction i using Fin.addCases <;> simp

@[locality] protected theorem update {_ : ∀ N, DecidableEq (J N)} {f : ∀ N, X N → J N → Y N} {j : ∀ N, X N → J N}
    {y : ∀ N, X N → Y N} (hf : Local f) (hj : Local j) (hy : Local y) :
    Local fun N x => Function.update (f N x) (j N x) (y N x) :=
  formula (fun N x i => if i = j N x then y N x else f N x i) fun _ _ => funext fun _ => (Function.update_apply ..).symm

@[locality] theorem matrix_of {f : ∀ N, X N → I N → J N → Y N} (h : Local f) : Local fun N x => Matrix.of (f N x) :=
  h.recode fun _ _ => rfl

end Local

end MerklePuzzles
