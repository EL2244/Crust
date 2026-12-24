import Foundations.Bits.Linear
import Foundations.PolyTime.Bits.Space
import Foundations.PolyTime.Search.Solve

/-! Linear maps between spaces of bit strings; the images of the unit vectors serve as the code. -/

noncomputable section

namespace Pke.Unif

universe u v

noncomputable instance {X Y : Type} [AddCommGroup X] [Module F2 X] [Bits X] [LinearBits X] [Coded (Idx X)]
    [AddCommGroup Y] [Module F2 Y] [Coded Y] : Coded (X →ₗ[F2] Y) := .comap columns columns_bijective.1

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y Z W W' ι : α → Type}
  [∀ a, AddCommGroup (X a)] [∀ a, Module F2 (X a)] [∀ a, Bits (X a)] [∀ a, LinearBits (X a)] [∀ a, Coded (X a)]
  [∀ a, Coded (Idx (X a))]
  [∀ a, AddCommGroup (Y a)] [∀ a, Module F2 (Y a)] [∀ a, Bits (Y a)] [∀ a, LinearBits (Y a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (Idx (Y a))]
  [∀ a, AddCommGroup (W a)] [∀ a, Module F2 (W a)] [∀ a, Coded (W a)]
  [∀ a, AddCommGroup (W' a)] [∀ a, Module F2 (W' a)] [∀ a, Coded (W' a)]
  [∀ a, Coded (ι a)]

/-! ## Linear maps -/

omit [∀ a, Coded (X a)] in
/-- A linear map is coded by the table that lists the images of the unit vectors. -/
theorem ptime_columns_iff {A : ∀ a, X a →ₗ[F2] W a} : (PTime e fun a => columns (A a)) ↔ PTime e A := .rfl

/-- If the values of a linear map are computable in polynomial time, then so is the map itself. -/
theorem PTime.linear {A : ∀ a, X a →ₗ[F2] W a} (hX : PSpace e X) (h : PTime (ext e X) fun p => A p.1 p.2) :
    PTime e A := by
  have idx := hX.idx
  refine ptime_columns_iff.1 (.lam idx ?_)
  unfold columns
  ptime
@[ptime] theorem PTime.linearApply {A : ∀ a, X a →ₗ[F2] W a} {x : ∀ a, X a} (hX : PBits e X) (hW : PAdd e W)
    (hA : PTime e A) (hx : PTime e x) : PTime e fun a => A a (x a) := by
  have col := ptime_columns_iff.2 hA
  have idx := col.listed
  simp only [apply_eq_sum_columns]
  ptime
omit [∀ a, Coded (X a)] in
@[ptime] theorem Bounded.linear (hX : Listed e fun a => Idx (X a)) (hW : Bounded e W) :
    Bounded e fun a => X a →ₗ[F2] W a :=
  (Bounded.pi hX (hW.pull _ ptree_ext)).of_codes (fun _ => columns) fun _ _ => rfl
omit [∀ a, Coded (X a)] in
@[ptime] theorem PAdd.linear (hX : Listed e fun a => Idx (X a)) (hW : PAdd e W) : PAdd e fun a => X a →ₗ[F2] W a :=
  have tables : PAdd e fun a => Idx (X a) → W a := .pi hX (hW.pull _ ptree_ext)
  ⟨.linear hX hW.bounded, tables.zero, ptime_columns_iff.1 (PTime.add (tables.pull _ ptree_ext)
    (ptime_columns_iff.2 PTime.var.fst) (ptime_columns_iff.2 PTime.var.snd))⟩
omit [∀ a, Coded (X a)] in
@[ptime] theorem UAffine.linearMap [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))] {A : ∀ a, X a →ₗ[F2] Y a}
    {f : ∀ a, Z a → X a} (hZ : Listed e fun a => Idx (Z a)) (hY : PBits e Y) (hA : PTime e A) (hf : UAffine e f) :
    UAffine e fun a z => A a (f a z) := by
  have col := ptime_columns_iff.2 hA
  simp only [apply_eq_sum_columns]
  exact .sum hZ (.univ col.listed) (.smul_const (.bit .var (hf.pull _ ptree_ext)) (hY.pull _ ptree_ext) col.unlam)
omit [∀ a, Coded (X a)] [∀ a, LinearBits (Y a)] in
theorem UAffine.ptime_linear {A : ∀ a, X a →ₗ[F2] Y a} (h : UAffine e fun a x => A a x)
    (hX : Listed e fun a => Idx (X a)) (hY : PSpace e Y) : PTime e A := by
  classical
  have tables : Listed e fun a => Idx (Idx (X a) → F2) := by ptime
  have cube := (h.comp (uProj_bitsEquiv_symm.uAffine tables) tables).pull (e' := ext e fun a => Idx (X a)) _ ptree_ext
  exact ptime_columns_iff.1 (.lam hX (cube.eval (by ptime) (hY.pull _ ptree_ext)
    (.piSingle (hX.pull _ ptree_ext) (.const F2) .var (.const 1))))
omit [∀ a, Coded (X a)] in
@[ptime] theorem PTime.linearComp {A : ∀ a, Y a →ₗ[F2] W a} {B : ∀ a, X a →ₗ[F2] Y a} (hY : PBits e Y)
    (hW : PAdd e W) (hA : PTime e A) (hB : PTime e B) : PTime e fun a => A a ∘ₗ B a := by
  have col := ptime_columns_iff.2 hB
  have idx := col.listed
  exact ptime_columns_iff.1 (show PTime e fun a i => A a (columns (B a) i) by ptime)
omit [∀ a, Coded (X a)] in
@[ptime] theorem PTime.linearProd {A : ∀ a, X a →ₗ[F2] W a} {B : ∀ a, X a →ₗ[F2] W' a} (hA : PTime e A)
    (hB : PTime e B) : PTime e fun a => (A a).prod (B a) :=
  have col := ptime_columns_iff.2 hA
  ptime_columns_iff.1 (.lam col.listed (col.unlam.pair (ptime_columns_iff.2 hB).unlam))
omit [∀ a, Coded (X a)] in
@[ptime] theorem PTime.linearPi [∀ a, Finite (ι a)] {A : ∀ a, ι a → X a →ₗ[F2] W a}
    (hX : Listed e fun a => Idx (X a)) (hA : PTime e A) : PTime e fun a => LinearMap.pi (A a) := by
  have hι := hA.listed
  have col : PTime (ext e ι) fun p => columns (A p.1 p.2) := ptime_columns_iff.2 hA.unlam
  exact ptime_columns_iff.1 (show PTime e fun a i k => columns (A a k) i by ptime)

omit [∀ a, Coded (X a)] in
/-- A single computed map gives the factor whenever there is one: every row of `B` is written in terms of
the rows of `A`. -/
theorem PTime.exists_factor [∀ a, AddCommGroup (Z a)] [∀ a, Module F2 (Z a)] [∀ a, Bits (Z a)]
    [∀ a, LinearBits (Z a)] [∀ a, Coded (Z a)] [∀ a, Coded (Idx (Z a))] {A : ∀ a, X a →ₗ[F2] Y a}
    {B : ∀ a, X a →ₗ[F2] Z a} (hY : PSpace e Y) (hZ : PSpace e Z) (hA : PTime e A) (hB : PTime e B) :
    ∃ Q : ∀ a, Y a →ₗ[F2] Z a, PTime e Q ∧ ∀ a, (∀ x, A a x = 0 → B a x = 0) → ∀ x, B a x = Q a (A a x) := by
  have colA := ptime_columns_iff.2 hA
  have colB := ptime_columns_iff.2 hB
  have ⟨hX, idxY, idxZ, readY, readZ⟩ := And.intro colA.listed (And.intro hY.idx (And.intro hZ.idx
    (And.intro hY.read hZ.read)))
  obtain ⟨M, hM, solve⟩ := PTime.exists_solver (e := e) (v := fun a j i => Bits.bit j (columns (A a) i)) (by ptime) hX
  refine ⟨fun a => ofColumns fun j => (bitsEquiv (Z a)).symm fun k => ∑ i, Bits.bit k (columns (B a) i) * M a i j,
    ptime_columns_iff.1 (by simp only [columns_ofColumns]; ptime), fun a ker => ?_⟩
  obtain ⟨Q, hQ⟩ := Pke.exists_factor (A a) (B a) ker
  refine LinearMap.congr_fun (g := ofColumns _ ∘ₗ A a)
    (columns_bijective.1 (funext fun i => Faithful.inj (funext fun k => ?_)))
  have row := solve a (fun i => Bits.bit k (columns (B a) i)) <| (Submodule.mem_span_range_iff_exists_fun F2).2
    ⟨fun j => Bits.bit k (columns Q j), funext fun i => by
      rw [show columns (B a) i = Q (columns (A a) i) from hQ _, apply_eq_sum_columns Q]
      simp [bit_sum, bit_smul, mul_comm]⟩
  refine (congrFun row i).trans ?_
  change _ = Bits.bit k (∑ j, Bits.bit j (columns (A a) i) • _)
  simp [bit_sum, bit_smul, bit_bitsEquiv_symm, mul_comm]

end Pke.Unif
