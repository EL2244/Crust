import EKEM.Straight.Coordinates
import EKEM.Straight.PutSizes
import EKEM.Background.Parameters

/-! # Operations on subspaces and linear maps

Each is a few matrix products and at most two eliminations. The tactic `add_up` evaluates their costs. -/

noncomputable section
namespace EKEM
open Complexity Finset Submodule

variable {α U V W : Type} [Bits α] [AddCommGroup U] [Module F U] [Bits U] [Coordinates U]
  [AddCommGroup V] [Module F V] [Bits V] [Coordinates V] [AddCommGroup W] [Module F W] [Bits W] [Coordinates W]
  {s t u a : ℕ}

theorem productCost_eq (a k b : ℕ) : productCost a k b = k * (24 * a * b + 2 ^ 21) := by rw [productCost]

theorem eliminationCost_eq (a b : ℕ) :
    eliminationCost a b = a * (30 * (a + 3) * (b + 1) + 2 ^ 23) + 6 * b * (b + 2 ^ 17) := by rw [eliminationCost]

/-- Proves an inequality between costs by putting in the sizes, or the upper bounds for them that follow `using`. -/
syntax "add_up" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" using " Lean.Parser.Tactic.rwRuleSeq)? : tactic

macro_rules
  | `(tactic| add_up $[using $bounds]?) => `(tactic| add_up [] $[using $bounds]?)
  | `(tactic| add_up [$extra,*] $[using $bounds]?) => do
    let weaken ← bounds.elim `(tactic| skip) fun bounds => `(tactic| grw $bounds:rwRuleSeq)
    `(tactic|
      ((put_sizes [productCost_eq, eliminationCost_eq, dim_vector, dim_F, dim_prod,
        len_subspace, len_linearMap, len_prod, len_fun, len_matrix, len_F, len_prop, len_bool, len_unit,
        Cryptography.len_option, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, G_eq, n_eq, R_eq,
          w_eq, half_eq,
        κ_eq, $extra,*]) <;> $weaken:tactic <;> first | exact True.intro | omega))

theorem range_append {β : Type} {a b : ℕ} (f : Fin a → β) (g : Fin b → β) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g :=
  Set.ext fun v => ⟨fun ⟨i, h⟩ => by induction i using Fin.addCases <;> simp [← h],
    fun h => h.elim (fun ⟨i, h⟩ => ⟨_, (Fin.append_left f g i).trans h⟩) fun ⟨i, h⟩ =>
      ⟨_, (Fin.append_right f g i).trans h⟩⟩

namespace Straight

/-! ## Vectors -/

theorem toCoords {g : α → Fin a → V} (hg : Straight g s) : Straight (fun x i => coords (g x i)) s :=
  hg.then_free (fun g i => coords (g i)) (.pi fun i => Coordinates.isProj_coords.comp (.apply i))

theorem ofCoords {g : α → Fin a → V} (hg : Straight (fun x i => coords (g x i)) s) : Straight g s :=
  (hg.then_free (fun g i => (coords.symm (g i) : V)) (.pi fun i => Coordinates.isProj_symm.comp (.apply i))).congr
    (by simp)

/-- An operation on two lists of vectors that acts on each coordinate separately. -/
theorem entrywise {f g h : α → Fin a → V} (hf : Straight f s) (hg : Straight g t) (op : F → F → F)
    (eq : ∀ x i j, op (coords (f x i) j) (coords (g x i) j) = coords (h x i) j) :
    Straight h (s + t + (18 * (a * dim V) + 2 ^ 15)) := by
  have := (((hf.toCoords.pair hg.toCoords).then_free fun r (p : Fin a × Fin (dim V)) => (r.1 p.1 p.2, r.2 p.1 p.2)).map
    fun r => op r.1 r.2).then_free fun r i j => r (i, j)
  exact (ofCoords (this.congr fun x => funext₂ (eq x))).mono (by add_up)

theorem add {f g : α → V} (hf : Straight f s) (hg : Straight g t) :
    Straight (fun x => f x + g x) (s + t + (18 * dim V + 2 ^ 15)) :=
  (((hf.then_free fun v (_ : Fin 1) => v).entrywise (h := fun x _ => f x + g x) (hg.then_free fun v _ => v) (· + ·)
    (by simp)).then_free (· 0)).mono (by omega)

/-! ## Linear maps -/

omit [Coordinates W] in
theorem linearMap {f : α → V →ₗ[F] W} (h : Straight (fun x i => f x (unit i)) s) : Straight f s := h

omit [Coordinates W] in
theorem rows {f : α → V →ₗ[F] W} (h : Straight f s) : Straight (fun x i => f x (unit i)) s := h

omit [Coordinates W] in
theorem ofRows {g : α → Fin (dim V) → W} (h : Straight g s) : Straight (fun x => ofRows (g x)) s :=
  linearMap (h.congr (by simp))

theorem applyMany {f : α → V →ₗ[F] W} {g : α → Fin a → V} (hf : Straight f s) (hg : Straight g t) :
    Straight (fun x i => f x (g x i)) (t + s + productCost a (dim V) (dim W)) :=
  ofCoords ((hg.toCoords.product hf.rows.toCoords).congr fun x => funext fun i => by
    simpa using congrArg (fun v => coords (f x v)) (sum_unit (g x i)))

theorem apply {f : α → V →ₗ[F] W} {v : α → V} (hf : Straight f s) (hv : Straight v t) :
    Straight (fun x => f x (v x)) (t + s + productCost 1 (dim V) (dim W)) :=
  (hf.applyMany (hv.then_free fun v (_ : Fin 1) => v)).then_free (· 0)

/-- A fixed linear function. -/
theorem linear {v : α → V} (hv : Straight v t) (f : V → W) (hf : IsLinearMap F f) :
    Straight (fun x => f (v x)) (t + productCost 1 (dim V) (dim W)) :=
  (const (hf.mk' f)).apply hv

theorem compLinear {g : α → V →ₗ[F] W} {f : α → U →ₗ[F] V} (hg : Straight g s) (hf : Straight f t) :
    Straight (fun x => g x ∘ₗ f x) (t + s + productCost (dim U) (dim V) (dim W)) :=
  linearMap (hg.applyMany hf.rows)

omit [Coordinates V] [Coordinates W] in
theorem prodLinear {f : α → U →ₗ[F] V} {g : α → U →ₗ[F] W} (hf : Straight f s) (hg : Straight g t) :
    Straight (fun x => (f x).prod (g x)) (s + t) :=
  linearMap ((hf.rows.pair hg.rows).then_free fun r i => (r.1 i, r.2 i))

/-! ## Subspaces -/

variable {C D : α → Submodule F V}

theorem generators (hC : Straight C s) : Straight (fun x => generators (C x)) s := hC

theorem subspace (hC : Straight (fun x => EKEM.generators (C x)) s) : Straight C s := hC

theorem span {g : α → Fin a → V} (hg : Straight g s) (ha : a < 2 ^ 16 := by add_up) :
    Straight (fun x => span F (Set.range (g x))) (s + eliminationCost a (dim V)) := by
  refine subspace (ofCoords ((hg.toCoords.echelon ha).congr fun x => ?_))
  have : asCode (.span F (Set.range (g x))) = .span F (Set.range fun i => coords (g x i)) := by
    rw [asCode, ← map_equiv_eq_comap_symm, Submodule.map_span, ← Set.range_comp]
    rfl
  simp [EKEM.generators, this]

theorem mapSubspace {f : α → V →ₗ[F] W} (hC : Straight C s) (hf : Straight f t) (small : dim V < 2 ^ 16 := by add_up) :
    Straight (fun x => (C x).map (f x))
      (s + t + productCost (dim V) (dim V) (dim W) + eliminationCost (dim V) (dim W)) :=
  ((hf.applyMany hC.generators).span small).congr fun x => by
    conv_rhs => rw [← span_generators (C x), Submodule.map_span, ← Set.range_comp]
    rfl

/-- The image under a fixed linear function. -/
theorem image (hC : Straight C s) (f : V → W) (hf : IsLinearMap F f) (small : dim V < 2 ^ 16 := by add_up) :
    Straight (fun x => image f (C x)) (s + productCost (dim V) (dim V) (dim W) + eliminationCost (dim V) (dim W)) :=
  (hC.mapSubspace (const (hf.mk' f)) small).congr fun _ => (image_eq_map _ _).symm

section Product
variable {X : α → Submodule F (U × V)}

theorem map_fst (hX : Straight X s) : Straight (fun x => (X x).map (.fst F U V)) s :=
  subspace ((hX.generators.then_free fun g i => (g (left i)).1).congr fun _ => (funext (generators_map_fst _)).symm)

theorem comap_inr (hX : Straight X s) : Straight (fun x => (X x).comap (.inr F U V)) s :=
  subspace ((hX.generators.then_free fun g j => (g (right j)).2).congr (by simp [generators_right]))

theorem asMap (hX : Straight X s) : Straight (fun x => asMap (X x)) s :=
  (hX.generators.then_free fun g i => (g (left i)).2).ofRows

end Product

/-- Solve the equations `f c = 0` in `C`, and apply `g` to the solutions. -/
theorem solve {f : α → V →ₗ[F] U} {g : α → V →ₗ[F] W} (hC : Straight C s) (hf : Straight f t) (hg : Straight g u)
    (small : dim V < 2 ^ 16 := by add_up) :
    Straight (fun x => (C x ⊓ LinearMap.ker (f x)).map (g x))
      (s + (t + u) + productCost (dim V) (dim V) (dim U + dim W) + eliminationCost (dim V) (dim U + dim W)) :=
  (hC.mapSubspace (hf.prodLinear hg) small).comap_inr.congr fun x => by ext; simp [and_assoc]

theorem reduce (hC : Straight C s) : Straight (fun x => reduce (C x)) (s + (18 * (dim V * dim V) + 2 ^ 15)) :=
  (linearMap ((const unit).entrywise hC.generators (· - ·) (by simp [EKEM.reduce]))).mono (by omega)

theorem inf (hC : Straight C s) (hD : Straight D t) (small : dim V < 2 ^ 16 := by add_up) :
    Straight (fun x => C x ⊓ D x) (s + (t + (18 * (dim V * dim V) + 2 ^ 15)) +
      productCost (dim V) (dim V) (dim V + dim V) + eliminationCost (dim V) (dim V + dim V)) :=
  (hC.solve hD.reduce (const .id) small).congr fun x => by ext; simp [reduce_eq_zero]

theorem comap {f : α → U →ₗ[F] V} (hC : Straight C s) (hf : Straight f t) (small : dim U < 2 ^ 16 := by add_up) :
    Straight (fun x => (C x).comap (f x)) (s + t + 18 * (dim V * dim V) + 2 ^ 15 + productCost (dim U) (dim V) (dim V) +
      productCost (dim U) (dim U) (dim V + dim U) + eliminationCost (dim U) (dim V + dim U)) :=
  (((const ⊤).solve (hC.reduce.compLinear hf) (const .id) small).congr fun x => by ext; simp [reduce_eq_zero]).mono
    (by omega)

theorem sup (hC : Straight C s) (hD : Straight D t) (small : dim V + dim V < 2 ^ 16 := by add_up) :
    Straight (fun x => C x ⊔ D x) (s + t + eliminationCost (dim V + dim V) (dim V)) := by
  refine (((hC.generators.pair hD.generators).then_free fun r => Fin.append r.1 r.2).span small).congr fun x => ?_
  conv_rhs => rw [← span_generators (C x), ← span_generators (D x), ← span_union]
  exact congrArg _ (range_append _ _)

theorem prodSubspace {B : α → Submodule F U} (hB : Straight B s) (hC : Straight C t)
    (small : dim U + dim V < 2 ^ 16 := by add_up) :
    Straight (fun x => (B x).prod (C x)) (s + t + eliminationCost (dim U + dim V) (dim (U × V))) := by
  refine (((hB.generators.pair hC.generators).then_free
    fun r => Fin.append (fun i => (r.1 i, (0 : V))) fun i => (0, r.2 i)).span small).congr fun x => ?_
  conv_rhs => rw [LinearMap.prod_eq_sup_map, ← span_generators (B x), ← span_generators (C x), Submodule.map_span,
    Submodule.map_span, ← span_union, ← Set.range_comp, ← Set.range_comp]
  exact congrArg _ (range_append _ _)

theorem mem [Faithful V] {v : α → V} (hC : Straight C s) (hv : Straight v t) :
    Straight (fun x => v x ∈ C x) (s + t + 18 * (dim V * dim V) + 2 ^ 15 + productCost 1 (dim V) (dim V) +
      14 * len V) :=
  (((hC.reduce.apply hv).eq (const 0)).congr fun _ => propext reduce_eq_zero).mono (by omega)

end Straight

end EKEM
