import Mathlib

/-!
# Multilinear maps in some of the arguments

A factor `a(x_S)` of a product is a multilinear map in the arguments in `S` alone. To add and multiply such factors, for
various sets `S`, we regard them all as functions of the whole tuple `x`.
-/

namespace PartitionRank

open Function

variable {ι α : Type} {K : Type} [Field K]
  {V V' : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module K (V' i)]
  {W W' W'' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] [AddCommGroup W''] [Module K W'']
  {S T : Finset ι} {i : ι} {f g : (∀ i, V i) → W}

variable (K) in
/-- `f(x) = a(x_S)` for a multilinear map `a`. -/
def IsMultilinearIn (S : Finset ι) (f : (∀ i, V i) → W) : Prop :=
  ∃ a : MultilinearMap K (fun i : S => V i) W, ∀ x, f x = a (S.restrict x)

namespace IsMultilinearIn

/-! ## Operations that keep the set of arguments -/

theorem const (w : W) : IsMultilinearIn K ∅ fun _ : ∀ i, V i => w := ⟨.constOfIsEmpty K _ w, fun _ => rfl⟩

theorem zero : IsMultilinearIn K S fun _ : ∀ i, V i => (0 : W) := ⟨0, fun _ => rfl⟩

theorem add : IsMultilinearIn K S f → IsMultilinearIn K S g → IsMultilinearIn K S fun x => f x + g x
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by simp [ha, hb]⟩

theorem sum {s : Finset α} {f : α → (∀ i, V i) → W} (h : ∀ j, IsMultilinearIn K S (f j)) :
    IsMultilinearIn K S fun x => ∑ j ∈ s, f j x := by
  choose a ha using h
  exact ⟨∑ j ∈ s, a j, by simp [ha]⟩

theorem pi {f : (∀ i, V i) → α → W} (h : ∀ j, IsMultilinearIn K S (f · j)) : IsMultilinearIn K S f := by
  choose a ha using h
  exact ⟨.pi a, fun x => funext (ha · x)⟩

theorem map (hf : IsMultilinearIn K S f) (l : W →ₗ[K] W') : IsMultilinearIn K S fun x => l (f x) :=
  hf.elim fun a ha => ⟨l.compMultilinearMap a, fun x => congrArg l (ha x)⟩

theorem entry {f : (∀ i, V i) → α → W} (hf : IsMultilinearIn K S f) (j : α) : IsMultilinearIn K S (f · j) :=
  hf.map (LinearMap.proj j)

theorem comp (hf : IsMultilinearIn K S f) (l : ∀ i, V' i →ₗ[K] V i) :
    IsMultilinearIn K S fun y : ∀ i, V' i => f fun i => l i (y i) :=
  hf.elim fun a ha => ⟨a.compLinearMap fun i => l i, fun _ => ha _⟩

theorem dependsOn : IsMultilinearIn K S f → DependsOn f S
  | ⟨a, ha⟩, x, y, h => by rw [ha, ha, S.dependsOn_restrict h]

/-! ## One argument at a time -/

variable [DecidableEq ι]

theorem isLinearMap (hf : IsMultilinearIn K S f) (hi : i ∈ S) (x) : IsLinearMap K fun v => f (update x i v) := by
  obtain ⟨a, ha⟩ := hf
  have (v : V i) : S.restrict (update x i v) = update (S.restrict x) ⟨i, hi⟩ v :=
    update_comp_eq_of_injective' x Subtype.val_injective (⟨i, hi⟩ : S) v
  constructor <;> simp [ha, this]

theorem update_sub (hf : IsMultilinearIn K S f) (hi : i ∈ S) (x) (v w : V i) :
    f (update x i (v - w)) = f (update x i v) - f (update x i w) := (hf.isLinearMap hi x).map_sub v w

theorem update_of_notMem (hf : IsMultilinearIn K S f) (hi : i ∉ S) (x) (v : V i) : f (update x i v) = f x :=
  hf.dependsOn fun _ hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _

/-- It is enough that `f` is linear in each argument in `S`, and ignores the others. -/
theorem of_linear (linear : ∀ i ∈ S, ∀ x, IsLinearMap K fun v => f (update x i v)) (depends : DependsOn f S) :
    IsMultilinearIn K S f := by
  let extend := updateFinset (0 : ∀ i, V i) S
  have (y : ∀ i : S, V i) (i : S) (v : V i) : extend (update y i v) = update (extend y) i.1 v :=
    eq_update_iff.2 ⟨by simp [extend, updateFinset], fun j hj => by simp [extend, updateFinset, Subtype.ext_iff, hj]⟩
  refine ⟨.mk' (fun y => f (extend y)) (fun y i v w => ?_) fun y i c v => ?_,
    fun x => depends fun i hi => by simp [extend, updateFinset, Finset.mem_coe.1 hi]⟩
  · simpa only [this] using (linear i i.2 _).map_add v w
  · simpa only [this] using (linear i i.2 _).map_smul c v

/-! ## Operations that change the set of arguments -/

theorem argument (i : ι) : IsMultilinearIn K {i} fun x : ∀ i, V i => x i :=
  of_linear (by simpa using ⟨fun _ _ => rfl, fun _ _ => rfl⟩) fun _ _ h => h i (by simp)

theorem coordinate (i : ι) (a : α) : IsMultilinearIn K {i} fun x : ι → α → K => x i a :=
  (argument (K := K) (V := fun _ : ι => α → K) i).entry a

/-- A product of multilinear maps in disjoint sets of arguments is multilinear. -/
theorem bilinear {g : (∀ i, V i) → W'} (hf : IsMultilinearIn K S f) (hg : IsMultilinearIn K T g) (h : Disjoint S T)
    (B : W →ₗ[K] W' →ₗ[K] W'') : IsMultilinearIn K (S ∪ T) fun x => B (f x) (g x) := by
  refine of_linear (fun i hi x => ?_) fun x y same => ?_
  · obtain hi | hi := Finset.mem_union.1 hi
    · simp only [hg.update_of_notMem (Finset.disjoint_left.1 h hi)]
      exact (hf.map (B.flip (g x))).isLinearMap hi x
    · simp only [hf.update_of_notMem (Finset.disjoint_right.1 h hi)]
      exact (hg.map (B (f x))).isLinearMap hi x
  · exact congrArg₂ (B · ·) (hf.dependsOn.mono (by simp) same) (hg.dependsOn.mono (by simp) same)

theorem mul {a b : (∀ i, V i) → K} (ha : IsMultilinearIn K S a) (hb : IsMultilinearIn K T b) (h : Disjoint S T) :
    IsMultilinearIn K (S ∪ T) fun x => a x * b x :=
  ha.bilinear hb h (.mul K K)

theorem dot [Fintype α] {a b : (∀ i, V i) → α → K} (ha : IsMultilinearIn K S a) (hb : IsMultilinearIn K T b)
    (h : Disjoint S T) : IsMultilinearIn K (S ∪ T) fun x => a x ⬝ᵥ b x :=
  ha.bilinear hb h (dotProductBilin K K)

/-- Adding a last argument, which is ignored. -/
theorem init {d : ℕ} {V : Fin (d + 1) → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {S : Finset (Fin d)}
    {f : (∀ i : Fin d, V i.castSucc) → W} (hf : IsMultilinearIn K S f) :
    IsMultilinearIn K (S.image Fin.castSucc) fun x : ∀ i, V i => f (Fin.init x) := by
  refine of_linear (fun i hi x => ?_) fun x y h => hf.dependsOn fun j hj => h _ (Finset.mem_image_of_mem _ hj)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  simp only [Fin.init_update_castSucc]
  exact hf.isLinearMap hj _

end IsMultilinearIn

/-! ## All the arguments -/

variable [Fintype ι] [DecidableEq ι]

theorem isMultilinearIn_univ (F : MultilinearMap K V W) : IsMultilinearIn K .univ F :=
  .of_linear (fun i _ x => (F.toLinearMap x i).isLinear) (by simpa using dependsOn_univ F)

/-- A function that is multilinear in all its arguments, as a multilinear map. -/
def IsMultilinearIn.toMultilinearMap (hf : IsMultilinearIn K .univ f) : MultilinearMap K V W :=
  .mk' f (fun x i => (hf.isLinearMap (Finset.mem_univ i) x).map_add)
    fun x i => (hf.isLinearMap (Finset.mem_univ i) x).map_smul

end PartitionRank
