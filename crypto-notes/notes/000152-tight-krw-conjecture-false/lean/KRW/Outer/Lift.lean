import KRW.Towers.Basic

/-!
# A Boolean function as a polynomial in matrices (Definition 11.6)

Each input bit is replaced by a pair of ring elements, one for each of its values. This file has the algebra, and no costs.
-/

noncomputable section

namespace KRW

open Complexity Finset

variable {A B : Type} [Semiring A] [Semiring B] {m n : ℕ}

/-- The sum of `C₁(a₁) ⋯ Cₘ(aₘ)` over the strings `a` with `f(a) = β`. The paper's `Mat_k(f)` is one entry of this for
`β = 1`, with the factors in the opposite order. -/
def lift (f : BoolFn (Fin m)) (C : Fin m → Bool → A) (β : Bool) : A := ∑ a with f a = β, (List.ofFn fun i => C i (a i)).prod

theorem map_lift {Φ : Type} [FunLike Φ A B] [RingHomClass Φ A B] (φ : Φ) (f : BoolFn (Fin m)) (C : Fin m → Bool → A) (β : Bool) :
    φ (lift f C β) = lift f (fun i a => φ (C i a)) β := by
  simp only [lift, map_sum, map_list_prod, List.map_ofFn, Function.comp_def]

theorem lift_id (C : Fin 1 → Bool → A) : lift (fun x => x 0) C = C 0 := by
  funext β
  rw [lift, sum_eq_single (fun _ => β) (fun a ha ne => ?_) (by simp)]
  · simp
  · exact absurd (funext fun i => Subsingleton.elim 0 i ▸ (mem_filter.1 ha).2) ne

theorem prod_ofFn_sum {γ : Type} [Fintype γ] (F : Fin m → γ → A) :
    (List.ofFn fun i => ∑ y, F i y).prod = ∑ Y : Fin m → γ, (List.ofFn fun i => F i (Y i)).prod := by
  simpa only [MultilinearMap.mkPiAlgebraFin_apply] using (MultilinearMap.mkPiAlgebraFin ℕ m A).map_sum F

theorem prod_ofFn_ite (a b : Fin m → Bool) (x : Fin m → A) :
    (List.ofFn fun i => if a i = b i then x i else 0).prod = if a = b then (List.ofFn x).prod else 0 := by
  by_cases h : a = b
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, ite_eq_right hi⟩)

theorem prod_ofFn_blocks (x : Fin (m * n) → A) :
    (List.ofFn x).prod = (List.ofFn fun i => (List.ofFn fun j => x (finProdFinEquiv (i, j))).prod).prod := by
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  refine congrArg (fun y => (List.ofFn y).prod) (funext fun i => congrArg (fun y => (List.ofFn y).prod) (funext fun j => ?_))
  exact congrArg x (Fin.ext (show i.val * n + j.val = j.val + n * i.val by ring))

/-- Lifting respects composition, by distributivity. -/
theorem lift_stack (f : BoolFn (Fin m)) (g : BoolFn (Fin n)) (C : Fin (m * n) → Bool → A) :
    lift (stack f g) C = lift f fun i => lift g fun j => C (finProdFinEquiv (i, j)) := by
  funext β
  let blocks : (Fin (m * n) → Bool) ≃ (Fin m → Fin n → Bool) := (finProdFinEquiv.symm.arrowCongr (.refl _)).trans (.curry ..)
  have inner (i : Fin m) (b : Bool) : lift g (fun j => C (finProdFinEquiv (i, j))) b =
      ∑ y, if g y = b then (List.ofFn fun j => C (finProdFinEquiv (i, j)) (y j)).prod else 0 := sum_filter _ _
  rw [lift, lift]
  simp only [inner, prod_ofFn_sum, prod_ofFn_ite]
  rw [sum_comm, ← blocks.sum_comp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq, prod_ofFn_blocks]
  exact if_congr (by rw [mem_filter, and_iff_right (mem_univ _)]; rfl) rfl rfl

/-! ## Matrices -/

variable {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

/-- A matrix with zero rows and columns added. -/
def pad (e : K ↪ K') (X : Matrix K K A) : Matrix K' K' A :=
  .of fun p q => Function.extend (Prod.map e e) (fun v => X v.1 v.2) (fun _ => 0) (p, q)

theorem prod_pad (e : K ↪ K') (X : Fin m → Matrix K K A) (p q : K) :
    (List.ofFn fun i => pad e (X i)).prod (e p) (e q) = (List.ofFn X).prod p q := by
  induction m generalizing p with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun r hr => ?_) fun r => ?_).symm
    · rw [pad, Matrix.of_apply, Function.extend_apply' _ _ _ fun ⟨v, h⟩ => hr ⟨v.2, congrArg Prod.snd h⟩, zero_mul]
    · rw [ih, pad, Matrix.of_apply, ← Prod.map_apply e e, (e.injective.prodMap e.injective).extend_apply]

theorem lift_pad (e : K ↪ K') (f : BoolFn (Fin m)) (C : Fin m → Bool → Matrix K K A) (β : Bool) (p q : K) :
    lift f (fun i a => pad e (C i a)) β (e p) (e q) = lift f C β p q := by
  simp only [lift, Matrix.sum_apply, prod_pad]

/-- If an additive map sends each product of entries of the `Eᵢ` to the same product of entries of the `Cᵢ`, then it does so
for the entries of the matrix products, which are sums of these. -/
theorem map_prod_entry (φ : A →+ B) (z : B) (E : Fin m → Matrix K K A) (C : Fin m → Matrix K K B)
    (h : ∀ v : Fin m → K × K, φ (List.ofFn fun i => E i (v i).1 (v i).2).prod = z * (List.ofFn fun i => C i (v i).1 (v i).2).prod)
    (p q : K) : φ ((List.ofFn E).prod p q) = z * (List.ofFn C).prod p q := by
  induction m generalizing φ z p with
  | zero =>
    have := h Fin.elim0
    by_cases e : p = q <;> simp_all
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, map_sum, mul_sum, ← mul_assoc] at h ⊢
    exact sum_congr rfl fun r _ => ih (φ.comp (AddMonoidHom.mulLeft (E 0 p r))) (z * C 0 p r) _ _
      (fun v => h (Fin.cons (p, r) v)) r

end KRW
