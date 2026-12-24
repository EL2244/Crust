import AnyHardCode.Basic.Draw
import AnyHardCode.Basic.Subspaces.Definitions

/-! # Linear algebra with subspaces, in polynomial time -/

noncomputable section
open Complexity Cryptography Matrix

variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree} {F ι κ : α → Type} [∀ a, Field (F a)]

/-! ## Linear maps -/

namespace LinearMap
variable {M N : α → Type} [∀ a, Coded (M a)] [∀ a, Coded (N a)] [∀ a, AddCommMonoid (M a)] [∀ a, AddCommMonoid (N a)]
  [∀ a, Module (F a) (M a)] [∀ a, Module (F a) (N a)] {f : ∀ a, M a →ₗ[F a] N a}

/-- The linear maps are computed in polynomial time. -/
structure Efficient (e : α → Tree) (f : ∀ a, M a →ₗ[F a] N a) : Prop where
  ptime : PTime (Complexity.ext e M) fun p => f p.1 p.2

theorem Efficient.pull (h : LinearMap.Efficient e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    LinearMap.Efficient e' fun a => f (φ a) :=
  ⟨h.ptime.pull (fun p : Σ a, M (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map M)⟩

@[ptime] theorem Efficient.apply {v : ∀ a, M a} (h : LinearMap.Efficient e f) (hv : PTime e v) :
    PTime e fun a => f a (v a) :=
  h.ptime.pull (fun a => ⟨a, v a⟩) hv.ptree_ext

@[ptime] theorem Efficient.of_fun {g : ∀ a, M a → N a} {add : ∀ a x y, g a (x + y) = g a x + g a y}
    {smul : ∀ a (c : F a) x, g a (c • x) = c • g a x} (h : PTime (Complexity.ext e M) fun p => g p.1 p.2) :
    LinearMap.Efficient e fun a => (⟨⟨g a, add a⟩, smul a⟩ : M a →ₗ[F a] N a) := ⟨h⟩

end LinearMap

namespace Submodule
variable [∀ a, Coded (F a)] [∀ a, Finite (F a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Fintype (ι a)]
  [∀ a, Fintype (κ a)] {V W : ∀ a, Submodule (F a) (ι a → F a)} {f : ∀ a, (ι a → F a) →ₗ[F a] κ a → F a}
  {v : ∀ a, ι a → F a}

private theorem pfield (hF : PRing e F) : PField e F := .of_listed hF.listed hF.add hF.mul

private theorem ptime_toMatrix [∀ a, DecidableEq (ι a)] (hF : PRing e F) (hι : Listed e ι) (hκ : Listed e κ)
    (hf : LinearMap.Efficient e f) : PTime e fun a => LinearMap.toMatrix' (f a) := by
  obtain ⟨_, _, _⟩ := hF
  have : PTime e fun a k i => f a (Pi.single i 1) k := by ptime
  exact (PTime.matrixOf this).congr fun a => by ext k i; simp [LinearMap.toMatrix'_apply]

/-! ## From generators to a subspace, and back -/

omit [∀ a, Finite (F a)] in
@[ptime] theorem ptime_rows (hι : Listed e ι) (hV : PTime e V) : PTime e fun a => (V a).rows := by
  classical
  have lists : PTime e fun a => (allOf (ι a)).map fun i => (allOf (ι a)).map ((V a).rows i) := hV
  have entry : PTime (Complexity.ext (Complexity.ext e ι) fun p => ι p.1) fun p =>
      (((allOf (ι p.1.1)).map fun i => (allOf (ι p.1.1)).map ((V p.1.1).rows i))[(allOf (ι p.1.1)).idxOf p.1.2]?).bind
        fun row => row[(allOf (ι p.1.1)).idxOf p.2]? := by ptime
  refine .lam hι (.lam (hι.pull _ ptree_ext) (.of_some (entry.congr fun p => ?_)))
  simp

omit [∀ a, Finite (F a)] in
@[ptime] theorem ptime_row {i : ∀ a, ι a} (hι : Listed e ι) (hV : PTime e V) (hi : PTime e i) :
    PTime e fun a => (V a).rows (i a) := .app _ _ (ptime_rows hι hV) hi

omit [∀ a, Finite (F a)] in
@[ptime] theorem ptime_entry {i j : ∀ a, ι a} (hι : Listed e ι) (hV : PTime e V) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => (V a).rows (i a) (j a) := .app _ _ (ptime_row hι hV hi) hj

@[ptime] theorem ptime_span {g : ∀ a, κ a → ι a → F a} (hF : PRing e F) (hι : Listed e ι) (hg : PTime e g) :
    PTime e fun a => span (F a) (Set.range (g a)) := by
  have rows : PTime e fun a => (span (F a) (Set.range (g a))).rows := by
    let _ (a) := codeOrder (ι a)
    exact (PTime.echelon (pfield hF) hι (.enc_le .var (PTime.var (ι := ι)).weaken) hg).rows.congr fun a => rows_eq _
  have entries {M : ∀ a, ι a → ι a → F a} (hM : PTime e M) :
      PTime e fun a => (allOf (ι a)).map fun i => (allOf (ι a)).map fun j => M a i j := by ptime
  exact entries rows

/-- A subspace is computed if some spanning vectors are. -/
theorem ptime_of_spanning {g : ∀ a, κ a → ι a → F a} (hF : PRing e F) (hι : Listed e ι) (hg : PTime e g)
    (spans : ∀ a, V a = span (F a) (Set.range (g a))) : PTime e V := (ptime_span hF hι hg).congr spans

@[ptime] theorem efficient_project (hF : PRing e F) (hι : Listed e ι) (hV : PTime e V) :
    LinearMap.Efficient e fun a => (V a).project := by
  obtain ⟨_, _, _⟩ := hF
  constructor
  show PTime _ fun (p : Σ a, ι a → F a) j => ∑ i, p.2 i * (V p.1).rows i j
  ptime

@[ptime] theorem pdec_mem (hF : PRing e F) (hV : PTime e V) (hv : PTime e v) : PDec e fun a => v a ∈ V a :=
  (PDec.eq ((efficient_project hF hv.listed hV).apply hv) hv).congr fun _ => mem_iff_project _

@[ptime] theorem papprox_unif (hF : PRing e F) (hι : Listed e ι) (hV : PTime e V) : PApprox e fun a => (V a).unif := by
  refine (PApprox.law (f := fun a => (V a).project) (.arrow hι (.of_listed hF.listed))
    (efficient_project hF hι hV).ptime).congr fun a => ?_
  let onto : (ι a → F a) →+ V a := ((V a).project.codRestrict (V a) (V a).project_mem).toAddMonoidHom
  exact (law_comp (law_of_surjective onto fun w => ⟨w, Subtype.ext (project_of_mem w.2)⟩) fun w : V a => w.1).symm

/-! ## Operations -/

@[ptime] theorem ptime_map (hF : PRing e F) (hι : Listed e ι) (hκ : Listed e κ) (hf : LinearMap.Efficient e f)
    (hV : PTime e V) : PTime e fun a => (V a).map (f a) :=
  ptime_of_spanning (g := fun a i => f a ((V a).rows i)) hF hκ (by ptime) fun a =>
    (congrArg (map (f a)) (V a).span_rows.symm).trans (by rw [map_span, ← Set.range_comp]; rfl)

@[ptime] theorem ptime_ker (hF : PRing e F) (hι : Listed e ι) (hκ : Listed e κ) (hf : LinearMap.Efficient e f) :
    PTime e fun a => LinearMap.ker (f a) := by
  classical
  have columns := ((PTime.kernelProjection (pfield hF) hι (ptime_toMatrix hF hι hκ hf)).transpose hι).rows
  refine ptime_of_spanning hF hι columns fun a => le_antisymm (fun v hv => ?_) (span_le.2 ?_)
  · refine (mem_span_range_iff_exists_fun _).2 ⟨v, Eq.trans ?_ (kernelProjection_mulVec _
      ((LinearMap.toMatrix'_mulVec (f a) v).trans hv))⟩
    funext j
    simp [Finset.sum_apply, mulVec, dotProduct, mul_comm]
  · rintro _ ⟨i, rfl⟩
    exact (LinearMap.toMatrix'_mulVec (f a) _).symm.trans
      (funext fun k => congrFun (congrFun (mul_kernelProjection (LinearMap.toMatrix' (f a))) k) i)

@[ptime] theorem ptime_comap {U : ∀ a, Submodule (F a) (κ a → F a)} (hF : PRing e F) (hι : Listed e ι) (hκ : Listed e κ)
    (hf : LinearMap.Efficient e f) (hU : PTime e U) : PTime e fun a => (U a).comap (f a) := by
  refine (ptime_ker (f := fun a => (U a).project ∘ₗ f a - f a) hF hι hκ ⟨?_⟩).congr fun a => ?_
  · obtain ⟨_, _, _⟩ := id hF
    show PTime _ fun (p : Σ a, ι a → F a) k => (U p.1).project (f p.1 p.2) k - f p.1 p.2 k
    ptime
  · exact Submodule.ext fun v => ((U a).mem_iff_project).trans sub_eq_zero.symm

@[ptime] theorem ptime_inf (hF : PRing e F) (hι : Listed e ι) (hV : PTime e V) (hW : PTime e W) :
    PTime e fun a => V a ⊓ W a := by
  have project := efficient_project hF hι hV
  refine (ptime_map hF hι hι project (ptime_comap hF hι hι project hW)).congr fun a => Submodule.ext fun v => ⟨?_, ?_⟩
  · exact fun ⟨h, h'⟩ => ⟨v, show (V a).project v ∈ W a from (project_of_mem h).symm ▸ h', project_of_mem h⟩
  · rintro ⟨w, h, rfl⟩
    exact ⟨project_mem _ w, h⟩

@[ptime] theorem ptime_sup (hF : PRing e F) (hι : Listed e ι) (hV : PTime e V) (hW : PTime e W) :
    PTime e fun a => V a ⊔ W a :=
  ptime_of_spanning hF hι (.sumElimTable (ptime_rows hι hV) (ptime_rows hι hW)) fun a => by
    rw [Set.Sum.elim_range, span_union, span_rows, span_rows]

@[ptime] theorem ptime_iInf {U : ∀ a, κ a → Submodule (F a) (ι a → F a)} (hF : PRing e F) (hι : Listed e ι)
    (hκ : Listed e κ) (hU : PTime (Complexity.ext e κ) fun p => U p.1 p.2) : PTime e fun a => ⨅ k, U a k := by
  have table : PTime e U := .lam hκ hU
  refine (ptime_ker (F := F) (ι := ι) (κ := fun a => κ a × ι a) (f := fun a => LinearMap.pi fun k : κ a × ι a =>
    (LinearMap.proj k.2 : (ι a → F a) →ₗ[F a] F a) ∘ₗ ((U a k.1).project - LinearMap.id))
    hF hι (hκ.prod hι) ⟨?_⟩).congr fun a => ?_
  · obtain ⟨_, _, _⟩ := id hF
    clear hU
    show PTime _ fun (p : Σ a, ι a → F a) (k : κ p.1 × ι p.1) => (U p.1 k.1).project p.2 k.2 - p.2 k.2
    ptime
  · ext v
    rw [mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h => funext fun k => sub_eq_zero.2 (congrFun (project_of_mem (h k.1)) k.2),
      fun h k => (mem_iff_project _).2 (funext fun i => sub_eq_zero.1 (congrFun h (k, i)))⟩

@[ptime] theorem ptime_solve {b : ∀ a, κ a → F a} {i : ∀ a, ι a} (hF : PRing e F) (hι : Listed e ι)
    (hf : LinearMap.Efficient e f) (hV : PTime e V) (hb : PTime e b) (hi : PTime e i) :
    PTime e fun a => (V a).solve (f a) (b a) (i a) := by
  classical
  have project := efficient_project hF hι hV
  have both : LinearMap.Efficient e fun a => f a ∘ₗ (V a).project := ⟨(hf.pull Sigma.fst ptree_ext).apply project.ptime⟩
  exact .app (fun a => (V a).solve (f a) (b a)) i
    (project.apply (.mulVec hF.add hF.mul (.genInverse (pfield hF) hι (ptime_toMatrix hF hι hb.listed both)) hb)) hi

end Submodule
