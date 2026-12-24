import FourierGrowth.Modules.Basic
/-!
# Twisting a module, and forgetting, adding or negating a variable (Section 4.1)

These four operations are exact functors that preserve finite generation. The variable `u` that is forgotten or added is
the first one, where the paper takes the last.
-/
noncomputable section
namespace FourierGrowth.GradedModule
open CategoryTheory Limits Filter

variable {K : Type} [Field K] {n : ℕ}

@[simp] theorem cons_sup_cons (a b : Bool) (S T : Fin n → Bool) :
    (Fin.cons a S ⊔ Fin.cons b T : Fin (n + 1) → Bool) = Fin.cons (a || b) (S ⊔ T) :=
  funext (Fin.cases rfl fun _ => rfl)

@[simp] theorem tail_bot : Fin.tail (⊥ : Fin (n + 1) → Bool) = ⊥ := rfl

theorem cons_bot : (Fin.cons false ⊥ : Fin (n + 1) → Bool) = ⊥ := Fin.cons_self_tail ⊥

/-! ## The operations on modules -/

/-- The twist M(d): the same module, with all degrees lowered by `d`. -/
abbrev twist (d : ℤ) (M : GradedModule K n) : GradedModule K n :=
  ofAction (fun j => M.obj ⟨j + d⟩) (fun S j k _ => M.act S (j + d) (k + d)) (by simp) (by simp)

/-- Forget how `u` acts. -/
abbrev res (M : GradedModule K (n + 1)) : GradedModule K n :=
  ofAction (fun j => M.obj ⟨j⟩) (fun S j k _ => M.act (Fin.cons false S) j k) (by simp [cons_bot]) (by simp)

/-- Add `u` as a free variable. The pair (a, b) stands for a + ub, and u (a + ub) = u (a + tb). -/
abbrev ind (X : GradedModule K n) : GradedModule K (n + 1) :=
  ofAction (fun j => .of K (X.obj ⟨j⟩ × X.obj ⟨j + -1⟩))
    (fun S j k _ =>
      if h : S 0 then
        .inr K _ _ ∘ₗ (X.act (Fin.tail S) j _ (by grind [weight_eq_tail S])).coprod
          (X.act (Fin.tail S) _ _ (by grind [weight_eq_tail S]))
      else (X.act (Fin.tail S) j k (by grind [weight_eq_tail S])).prodMap
        (X.act (Fin.tail S) _ _ (by grind [weight_eq_tail S])))
    (by simp) (by simp [Fin.forall_fin_succ_pi])

/-- The module M^ι, on which `u` acts as t - u. -/
abbrev negate (M : GradedModule K (n + 1)) : GradedModule K (n + 1) :=
  ofAction (fun j => M.obj ⟨j⟩)
    (fun S j k _ =>
      if S 0 then M.act (Fin.cons false (Fin.tail S)) j k (by grind [weight_cons, weight_eq_tail S]) - M.act S j k
      else M.act S j k)
    (by simp) (by simp [Fin.forall_fin_succ_pi])

/-! ## They preserve finite generation -/

theorem IsFinite.twist {M : GradedModule K n} (finite : M.IsFinite) (d : ℤ) : (M.twist d).IsFinite where
  finiteDimensional _ := finite.finiteDimensional _
  low := (tendsto_atBot_add_const_right _ d tendsto_id).eventually finite.low
  high := ((tendsto_atTop_add_const_right _ d tendsto_id).eventually finite.high).mono fun j h =>
    (by rintro _ rfl _; exact h : ∀ k, k = j + d + 1 → ∀ fits, Function.Bijective (M.act ⊥ (j + d) k fits)) _
      (add_right_comm ..) _

theorem IsFinite.res {M : GradedModule K (n + 1)} (finite : M.IsFinite) : M.res.IsFinite :=
  ⟨finite.finiteDimensional, finite.low, by simpa only [act_ofAction, cons_bot] using finite.high⟩

theorem IsFinite.negate {M : GradedModule K (n + 1)} (finite : M.IsFinite) : M.negate.IsFinite :=
  ⟨finite.finiteDimensional, finite.low, finite.high⟩

theorem IsFinite.ind {X : GradedModule K n} (finite : X.IsFinite) : X.ind.IsFinite where
  finiteDimensional _ := have := finite.finiteDimensional; Module.Finite.prod
  low := (finite.low.and (finite.twist (-1)).low).mono fun _ h => @instSubsingletonProd _ _ h.1 h.2
  high := (finite.high.and (finite.twist (-1)).high).mono fun _ h => h.1.prodMap h.2

/-! ## They are exact functors -/

variable (K n)

def twistFunctor (d : ℤ) : GradedModule K n ⥤ GradedModule K n where
  obj := twist d
  map f := homMk (fun j => (f.app ⟨j + d⟩).hom) fun _ _ _ _ => app_act f _

def resFunctor : GradedModule K (n + 1) ⥤ GradedModule K n where
  obj := res
  map f := homMk (fun j => (f.app ⟨j⟩).hom) fun _ _ _ _ => app_act f _

def indFunctor : GradedModule K n ⥤ GradedModule K (n + 1) where
  obj := ind
  map f := homMk (fun j => (f.app ⟨j⟩).hom.prodMap (f.app ⟨j + -1⟩).hom) (by simp [Fin.forall_fin_succ_pi])

def negateFunctor : GradedModule K (n + 1) ⥤ GradedModule K (n + 1) where
  obj := negate
  map f := homMk (fun j => (f.app ⟨j⟩).hom) (by simp [Fin.forall_fin_succ_pi])

instance (d : ℤ) : (twistFunctor K n d).Additive := ⟨rfl⟩
instance : (resFunctor K n).Additive := ⟨rfl⟩
instance : (indFunctor K n).Additive := ⟨rfl⟩
instance : (negateFunctor K n).Additive := ⟨rfl⟩

instance (d : ℤ) : (twistFunctor K n d).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C h => (exact_iff _).2 fun j => (exact_iff C).1 h (j + d)

instance : (resFunctor K n).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C h => (exact_iff _).2 ((exact_iff C).1 h)

instance : (indFunctor K n).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C h => (exact_iff _).2 fun j v =>
    Prod.ext_iff.trans <| (and_congr ((exact_iff C).1 h j v.1) ((exact_iff C).1 h _ v.2)).trans
      (Set.ext_iff.1 Set.range_prodMap v).symm

instance : (negateFunctor K n).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C h => (exact_iff _).2 ((exact_iff C).1 h)

/-- Multiplication by t^d. -/
def timesT (d : ℤ) (nonneg : 0 ≤ d) : twistFunctor K n (-d) ⟶ 𝟭 _ where
  app M := homMk (A := M.twist (-d)) (B := M) (fun j => M.act ⊥ (j + -d) j) (by simp)
  naturality _ _ f := hom_ext fun _ v => (app_act f _ v).symm

/-! ## The twist and the negation are equivalences, and forgetting the variable commutes with them -/

def twistCancel {d d' : ℤ} (opposite : d + d' = 0) : twistFunctor K n d ⋙ twistFunctor K n d' ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M => isoMk (A := (M.twist d).twist d') (B := M)
      (fun j => .ofLinearMap (M.act ⊥ (j + d' + d) j) (M.act ⊥ j _) (by ext; simp) (by ext; simp)) (by simp))
    fun f => hom_ext fun j v => (app_act f (S := ⊥) (j := j + d' + d) (k := j) (by simp; omega) v).symm

def negateCancel : negateFunctor K n ⋙ negateFunctor K n ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M => isoMk (A := M.negate.negate) (B := M) (fun _ => .refl K _) (by simp [Fin.forall_fin_succ_pi]))
    fun _ => rfl

def resNegate : negateFunctor K n ⋙ resFunctor K n ≅ resFunctor K n := .refl _

def resTwist (d : ℤ) : twistFunctor K (n + 1) d ⋙ resFunctor K n ≅ resFunctor K n ⋙ twistFunctor K n d := .refl _

end FourierGrowth.GradedModule
