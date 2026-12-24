import Froberg.Dual.DirectSums
import Froberg.Elementary.Semicontinuity
/-!
# Semicontinuity, transposed

Lemma 5.1 for kernels: in a polynomial family of maps, the kernel at all but finitely many points is no larger than
the kernel at a given point.
-/
namespace Froberg.Dual
open Module
open Filter (cofinite)
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

/-! ## Polynomial families of maps -/

theorem _root_.Froberg.IsPolynomial.const_smul {f : F → M} (h : IsPolynomial f) (a : F) :
    IsPolynomial fun s => a • f s := h.map (LinearMap.lsmul F M a)

theorem _root_.Froberg.IsPolynomial.pow_smul {f : F → M} (h : IsPolynomial f) (e : ℕ) :
    IsPolynomial fun s => s ^ e • f s := by
  induction e with
  | zero => simpa using h
  | succ e ih => simpa only [pow_succ', mul_smul] using ih.smul

theorem _root_.Froberg.IsPolynomial.sum {ι : Type} (S : Finset ι) {f : ι → F → M} (h : ∀ i ∈ S, IsPolynomial (f i)) :
    IsPolynomial fun s => ∑ i ∈ S, f i s :=
  Finset.sum_fn S f ▸ Finset.sum_induction f IsPolynomial (fun _ _ => .add) (.const 0) h

theorem _root_.Froberg.IsPolynomial.mul {f g : F → End F M} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial fun s => f s * g s := (hf.map (LinearMap.mul F (End F M))).app hg

theorem _root_.Froberg.IsPolynomial.pow {f : F → End F M} (hf : IsPolynomial f) (k : ℕ) :
    IsPolynomial fun s => f s ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using .const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem _root_.Froberg.IsPolynomial.diag (W : Type) {f : F → M →ₗ[F] M'} (hf : IsPolynomial f) :
    IsPolynomial fun s => diag W (f s) := hf.map ⟨⟨Dual.diag W, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem _root_.Froberg.IsPolynomial.pi {β : Type} [Fintype β] {f : F → β → M} (h : ∀ b, IsPolynomial fun s => f s b) :
    IsPolynomial f := by
  classical
  exact (IsPolynomial.sum Finset.univ fun b _ => (h b).map (.single F (fun _ => M) b)).congr fun s =>
    Finset.univ_sum_single (f s)

theorem _root_.Froberg.IsPolynomial.shiftSum {I β : Type} [Fintype β] (up : β → I → I) {Y : F → β → End F M}
    (h : ∀ b, IsPolynomial fun s => Y s b) : IsPolynomial fun s => shiftSum up (Y s) :=
  (IsPolynomial.pi h).map
    { toFun := Dual.shiftSum up
      map_add' _ _ := by ext; simp [shiftSum_apply, Finset.sum_add_distrib]
      map_smul' _ _ := by ext; simp [shiftSum_apply, Finset.smul_sum] }

/-! ## Their kernels -/

variable (T : Submodule F M) [FiniteDimensional F T]

/-- The kernel is smallest at a general point, since the image is largest there. -/
theorem eventually_dim_inf_ker_le (f : F → M →ₗ[F] M') (hf : ∀ m ∈ T, IsPolynomial fun s => f s m) (s₀ : F) :
    ∀ᶠ s in cofinite, dim (T ⊓ LinearMap.ker (f s)) ≤ dim (T ⊓ LinearMap.ker (f s₀)) := by
  have image (s : F) : Submodule.span F (Set.range fun m : T => f s m) = T.map (f s) :=
    (congrArg _ (Set.image_eq_range (f s) T)).symm.trans (T.map (f s)).span_eq
  filter_upwards [eventually_finrank_span_le (fun s (m : T) => f s m) (fun m => hf m m.2)
    (fun s => image s ▸ inferInstance) s₀] with s hs
  rw [image, image] at hs
  have larger : dim (T.map (f s₀)) ≤ dim (T.map (f s)) := Nat.cast_le.2 hs
  linarith [dim_split T (f s), dim_split T (f s₀)]

theorem eventually_dim_ker_le (f : F → M →ₗ[F] M') (hf : IsPolynomial f) (s₀ : F) :
    ∀ᶠ s in cofinite, dim (T ⊓ LinearMap.ker (f s)) ≤ dim (T ⊓ LinearMap.ker (f s₀)) :=
  eventually_dim_inf_ker_le T f (fun m _ => hf.app (.const m)) s₀

/-- In finite dimension, finitely many of the maps already have the same joint kernel. -/
theorem exists_finset_jointKernel {ι : Type} (f : ι → M →ₗ[F] M') :
    ∃ J : Finset ι, ∀ m ∈ T, (∀ i ∈ J, f i m = 0) → ∀ i, f i m = 0 := by
  classical
  let P (J : Finset ι) : Submodule F M := jointKernel T fun i : J => f i
  let J := Function.argmin fun J => finrank F (P J)
  refine ⟨J, fun m hm h i => ?_⟩
  have same : P (insert i J) = P J := Submodule.eq_of_le_of_finrank_le
    (fun _ hx => ⟨hx.1, fun j => hx.2 ⟨j, Finset.mem_insert_of_mem j.2⟩⟩)
    (Function.argmin_le (fun J => finrank F (P J)) _)
  exact (same.ge ⟨hm, fun j => h j j.2⟩).2 ⟨i, Finset.mem_insert_self _ _⟩

/-- **Lemma 5.1**, transposed. The joint kernel at a general point is no larger than at `s₀`. -/
theorem eventually_dim_jointKernel_le {ι : Type} (f : F → ι → M →ₗ[F] M')
    (hf : ∀ i, ∀ m ∈ T, IsPolynomial fun s => f s i m) (s₀ : F) :
    ∀ᶠ s in cofinite, dim (jointKernel T (f s)) ≤ dim (jointKernel T (f s₀)) := by
  obtain ⟨J, hJ⟩ := exists_finset_jointKernel T (f s₀)
  filter_upwards [eventually_dim_inf_ker_le T (fun s => LinearMap.pi fun i : J => f s i)
    (fun m hm => .pi fun i => hf i m hm) s₀] with s hs
  refine le_trans (dim_mono ?_) (hs.trans (dim_mono ?_))
  · exact fun m hm => ⟨hm.1, LinearMap.mem_ker.2 (funext fun i => hm.2 i)⟩
  · exact fun m hm => ⟨hm.1, hJ m hm.1 fun i hi => congrFun (LinearMap.mem_ker.1 hm.2) ⟨i, hi⟩⟩

theorem eventually_dim_moduloPowers_le {Λ : Type} (S : Finset Λ) (y : F → Λ → End F M)
    (hy : ∀ l ∈ S, IsPolynomial fun s => y s l) (k : Λ → ℕ) (s₀ : F) :
    ∀ᶠ s in cofinite, dim (moduloPowers T S (y s) k) ≤ dim (moduloPowers T S (y s₀) k) :=
  eventually_dim_jointKernel_le T (fun s (l : S) => y s l ^ k l)
    (fun l m _ => ((hy l l.2).pow (k l)).app (.const m)) s₀

end Froberg.Dual
