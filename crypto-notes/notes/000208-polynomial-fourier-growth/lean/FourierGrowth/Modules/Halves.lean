import FourierGrowth.Modules.Fibres
/-!
# The two halves of a module (Lemma 4.2 (e))

Forgetting the variable `u` adds the fibres with u = 0 and u = 1, and if `u` is free then these two fibres are alike.
Each of them by itself is the image of the multiplication by t - u or by `u`.
-/
noncomputable section
namespace FourierGrowth.GradedModule
open CategoryTheory Module

variable {K : Type} [Field K] {n : ℕ} (M : GradedModule K (n + 1)) (b : Bool) (y : Fin n → Bool)

/-! ## Multiplication by t - u and by u -/

/-- Multiplication by `u` if `b` is true, and by t - u otherwise. -/
def timesHalf (j : ℤ) : M.obj ⟨j + -1⟩ →ₗ[K] M.obj ⟨j⟩ :=
  if b then M.act (Fin.cons true ⊥) _ j else M.act (Fin.cons false ⊥) (j + -1) j - M.act (Fin.cons true ⊥) (j + -1) j

variable (K n) in
/-- This is a map Res M(-1) → Res M. -/
def half : resFunctor K n ⋙ twistFunctor K n (-1) ⟶ resFunctor K n where
  app M := homMk (A := M.res.twist (-1)) (B := M.res) (M.timesHalf b) (by cases b <;> simp [timesHalf])
  naturality A B f := hom_ext fun j (v : A.obj ⟨j + -1⟩) =>
    show B.timesHalf b j (f.app _ v) = f.app _ (A.timesHalf b j v) by cases b <;> simp [timesHalf]

/-- It is a projection: e² = te. -/
theorem half_idempotent : (twistFunctor K n (-1)).map ((half K n b).app M) ≫ (half K n b).app M =
    (twistFunctor K n (-1)).map ((half K n b).app M) ≫ (timesT K n 1 zero_le_one).app ((resFunctor K n).obj M) :=
  hom_ext fun j (v : M.obj ⟨j + -1 + -1⟩) =>
    show M.timesHalf b j (M.timesHalf b _ v) = (M.act (Fin.cons false ⊥) (j + -1) j) (M.timesHalf b _ v) by
      cases b <;> simp [timesHalf]

/-- (t - u) u = 0. -/
theorem half_comp_half : (twistFunctor K n (-1)).map ((half K n true).app M) ≫ (half K n false).app M = 0 :=
  hom_ext fun j (v : M.obj ⟨j + -1 + -1⟩) => show M.timesHalf false j (M.timesHalf true _ v) = 0 by simp [timesHalf]

/-! ## The fibres of Res M -/

theorem oneVar_zero : oneVar (0 : Fin (n + 1)) = Fin.cons true ⊥ := funext (Fin.cases rfl fun _ => rfl)

theorem oneVar_succ (i : Fin n) : oneVar i.succ = Fin.cons false (oneVar i) := funext (Fin.cases rfl (by simp [oneVar]))

/-- Forgetting a variable does not change the classes. -/
def ungradedRes : M.res.Ungraded ≃ₗ[K] M.Ungraded where
  __ := onClasses (M := M.res) M.classOf (by simp [cons_bot])
  invFun := onClasses (M := M) M.res.classOf fun j k fits v =>
    have same : M.act ⊥ j k fits v = M.act (Fin.cons false ⊥) j k (by simpa using fits) v := by simp only [cons_bot]
    (congrArg _ same).trans (M.res.classOf_act_bot (by simpa using fits) v)
  left_inv w := by obtain ⟨j, v, rfl⟩ := exists_classOf w; simp
  right_inv w := by obtain ⟨j, v, rfl⟩ := exists_classOf w; simp

theorem ungradedRes_classOf (j : ℤ) (v : M.obj ⟨j⟩) : M.ungradedRes (M.res.classOf j v) = M.classOf j v :=
  onClasses_classOf (M := M.res) M.classOf (by simp [cons_bot]) v

theorem ungradedRes_select (i w) : M.ungradedRes (M.res.select i b w) = M.select i.succ b (M.ungradedRes w) := by
  have times : M.ungradedRes (M.res.times (oneVar i) w) = M.times (oneVar i.succ) (M.ungradedRes w) := by
    obtain ⟨j, v, rfl⟩ := exists_classOf w
    rw [← classOf_act le_rfl, ungradedRes_classOf, ungradedRes_classOf, oneVar_succ]
    exact classOf_act ..
  cases b <;> simp [select, times]

theorem mem_map_classesAt_res {w : M.Ungraded} :
    w ∈ (M.res.classesAt y).map M.ungradedRes.toLinearMap ↔ ∀ i, M.select i.succ (y i) w = w := by
  obtain ⟨w, rfl⟩ := M.ungradedRes.surjective w
  simp [mem_classesAt, ← ungradedRes_select]

theorem mem_classesAt_cons {w : M.Ungraded} :
    w ∈ M.classesAt (Fin.cons b y) ↔ M.select 0 b w = w ∧ ∀ i, M.select i.succ (y i) w = w :=
  Fin.forall_fin_succ

theorem map_select :
    ((M.res.classesAt y).map M.ungradedRes.toLinearMap).map (M.select 0 b) = M.classesAt (Fin.cons b y) := by
  ext w
  rw [Submodule.mem_map, mem_classesAt_cons]
  simp only [mem_map_classesAt_res]
  refine ⟨?_, fun h => ⟨w, h.symm⟩⟩
  rintro ⟨w, fixed, rfl⟩
  exact ⟨select_select .., fun i => by rw [select_comm, fixed]⟩

/-- The rank of the multiplication by t - u or by `u` is the dimension of the fibre with u = 0 or u = 1. -/
theorem finrank_range_half : finrank K (LinearMap.range ((fibre y).map ((half K n b).app M)).hom) =
    finrank K ((fibre (Fin.cons b y)).obj M) := by
  refine (finrank_range_fibre (M := M.res) zero_le_one ((half K n b).app M) M.ungradedRes.toLinearMap (M.select 0 b)
    (by simp) fun j v => ?_).trans (by rw [map_select]; rfl)
  change M.ungradedRes (M.res.classOf j (M.timesHalf b j v)) = M.select 0 b (M.ungradedRes _)
  rw [ungradedRes_classOf, ungradedRes_classOf]
  cases b <;> simp [timesHalf, select, oneVar_zero, cons_bot]

variable {M} in
/-- **Lemma 4.2 (e)**: (Res M)|_y = M|_(0,y) ⊕ M|_(1,y). -/
theorem IsFinite.finrank_fibre_res (finite : M.IsFinite) : finrank K ((fibre y).obj M.res) =
    finrank K ((fibre (Fin.cons false y)).obj M) + finrank K ((fibre (Fin.cons true y)).obj M) := by
  have (x : Fin (n + 1) → Bool) : FiniteDimensional K (M.classesAt x) := finite.finiteDimensional_fibre x
  have disjoint : Disjoint (M.classesAt (Fin.cons false y)) (M.classesAt (Fin.cons true y)) :=
    Submodule.disjoint_def.2 fun w h₀ h₁ => (h₁ 0).symm.trans (sub_eq_self.1 (h₀ 0))
  have sum : (M.res.classesAt y).map M.ungradedRes.toLinearMap =
      M.classesAt (Fin.cons false y) ⊔ M.classesAt (Fin.cons true y) := by
    refine le_antisymm (fun w mem => ?_) (sup_le ?_ ?_)
    · rw [← map_select, ← map_select]
      exact Submodule.mem_sup.2 ⟨_, ⟨w, mem, rfl⟩, _, ⟨w, mem, rfl⟩, sub_add_cancel w _⟩
    all_goals exact fun w mem => (M.mem_map_classesAt_res y).2 fun i => mem i.succ
  refine .trans ?_ (Submodule.finrank_sup_of_disjoint disjoint)
  rw [← sum]
  exact (M.ungradedRes.finrank_map_eq _).symm

/-! ## The fibres of Ind X -/

/-- A free variable may as well be negated: a + ub ↦ a + (t - u)b. -/
def negateInd (X : GradedModule K n) : X.ind.negate ≅ X.ind :=
  let ι (j : ℤ) : Module.End K (X.obj ⟨j⟩ × X.obj ⟨j + -1⟩) :=
    (LinearMap.id.coprod (X.act ⊥ (j + -1) j)).prod (-.snd K _ _)
  isoMk (fun j => .ofInvolutive (ι j) fun v => by simp [ι]) fun S j k fits (v : X.obj ⟨j⟩ × X.obj ⟨j + -1⟩) => by
    induction S using Fin.consCases with | _ b S
    have room : j + (b.toNat + weight S) ≤ k := by simpa using fits
    let without := (X.act S j k).prodMap (X.act S (j + -1) (k + -1))
    cases b
    · change ι k (without v) = without (ι j v)
      simp [ι, without]
    · let withU := LinearMap.inr K (X.obj ⟨k⟩) _ ∘ₗ (X.act S j (k + -1) (by grind)).coprod (X.act S (j + -1) (k + -1))
      change ι k (without v - withU v) = withU (ι j v)
      simp [ι, without, withU]

/-- Negating the variable exchanges the two halves. -/
theorem finrank_fibre_negate :
    finrank K ((fibre (Fin.cons true y)).obj M.negate) = finrank K ((fibre (Fin.cons false y)).obj M) := by
  let rank (e : Arrow (GradedModule K n)) := finrank K (LinearMap.range ((fibre y).map e.hom).hom)
  have same : Arrow.mk ((half K n true).app M.negate) = Arrow.mk ((half K n false).app M) := rfl
  exact (M.negate.finrank_range_half true y).symm.trans ((congrArg rank same).trans (M.finrank_range_half false y))

/-- **Lemma 4.2 (e)**: the two halves of Ind X are alike. -/
theorem finrank_fibre_ind (X : GradedModule K n) :
    finrank K ((fibre (Fin.cons false y)).obj X.ind) = finrank K ((fibre (Fin.cons true y)).obj X.ind) :=
  (X.ind.finrank_fibre_negate y).symm.trans ((fibre (Fin.cons true y)).mapIso X.negateInd).toLinearEquiv.finrank_eq

end FourierGrowth.GradedModule
