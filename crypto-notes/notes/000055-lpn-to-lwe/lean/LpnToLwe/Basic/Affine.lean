import Shared.Complexity.Bits.Projection

/-!
# Affine maps

Once its coins are fixed, nearly every reduction in the paper is an affine map. `Affine f` says this of a map between
abelian groups, and `fun_prop` proves it. `affineIn B X` is the group of maps to `X` that are affine in given bits.
-/

noncomputable section
namespace LpnToLwe
open Complexity Matrix

variable {X Y Z ι κ R : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [CommRing R]

/-- A homomorphism plus a constant. -/
@[fun_prop] def Affine (f : X → Y) : Prop := ∀ x y z, f (x + y - z) = f x + f y - f z

namespace Affine
variable {f g : X → Y}

@[fun_prop] protected theorem id : Affine fun x : X => x := fun _ _ _ => rfl
@[fun_prop] theorem const (c : Y) : Affine fun _ : X => c := fun _ _ _ => by simp
@[fun_prop] theorem comp {g : Y → Z} (hg : Affine g) (hf : Affine f) : Affine fun x => g (f x) := fun x y z => by
  simp only [hf x y z, hg _ _ _]
@[fun_prop] theorem apply {A : ι → Type} [∀ i, AddCommGroup (A i)] (i : ι) : Affine fun x : ∀ i, A i => x i :=
  fun _ _ _ => rfl
@[fun_prop] theorem pi {A : ι → Type} [∀ i, AddCommGroup (A i)] {f : X → ∀ i, A i} (h : ∀ i, Affine fun x => f x i) :
    Affine fun x i => f x i := fun x y z => funext fun i => h i x y z
@[fun_prop] theorem prodMk {g : X → Z} (hf : Affine f) (hg : Affine g) : Affine fun x => (f x, g x) :=
  fun x y z => Prod.ext (hf x y z) (hg x y z)
@[fun_prop] theorem fst {f : X → Y × Z} (h : Affine f) : Affine fun x => (f x).1 :=
  fun x y z => congrArg Prod.fst (h x y z)
@[fun_prop] theorem snd {f : X → Y × Z} (h : Affine f) : Affine fun x => (f x).2 :=
  fun x y z => congrArg Prod.snd (h x y z)
@[fun_prop] theorem add (hf : Affine f) (hg : Affine g) : Affine fun x => f x + g x := fun x y z => by
  simp only [hf x y z, hg x y z]; abel
@[fun_prop] theorem sub (hf : Affine f) (hg : Affine g) : Affine fun x => f x - g x := fun x y z => by
  simp only [hf x y z, hg x y z]; abel
@[fun_prop] theorem neg (hf : Affine f) : Affine fun x => -f x := fun x y z => by simp only [hf x y z]; abel
@[fun_prop] theorem sum (s : Finset ι) {f : ι → X → Y} (h : ∀ i, Affine (f i)) : Affine fun x => ∑ i ∈ s, f i x :=
  fun x y z => by simp only [h _ x y z, Finset.sum_sub_distrib, Finset.sum_add_distrib]
@[fun_prop] theorem smul {K : Type} [Monoid K] [DistribMulAction K Y] (c : K) (hf : Affine f) :
    Affine fun x => c • f x := fun x y z => by simp only [hf x y z, smul_sub, smul_add]
@[fun_prop] theorem const_mul (c : R) {f : X → R} (hf : Affine f) : Affine fun x => c * f x := hf.smul c
@[fun_prop] theorem mul_const (c : R) {f : X → R} (hf : Affine f) : Affine fun x => f x * c := by
  simpa only [mul_comm c] using hf.const_mul c
@[fun_prop] theorem ite (p : Prop) [Decidable p] (hf : Affine f) (hg : Affine g) :
    Affine fun x => if p then f x else g x := by split_ifs <;> assumption
@[fun_prop] theorem sumElim {f : X → ι → Y} {g : X → κ → Y} (hf : Affine f) (hg : Affine g) (c : ι ⊕ κ) :
    Affine fun x => Sum.elim (f x) (g x) c :=
  c.rec (fun i x y z => congrFun (hf x y z) i) fun i x y z => congrFun (hg x y z) i
@[fun_prop] theorem mulVec [Fintype κ] {f : X → Matrix ι κ R} (hf : Affine f) (v : κ → R) :
    Affine fun x => f x *ᵥ v := fun x y z => by simp only [hf x y z, sub_mulVec, add_mulVec]
@[fun_prop] theorem const_mulVec [Fintype κ] (A : Matrix ι κ R) {f : X → κ → R} (hf : Affine f) :
    Affine fun x => A *ᵥ f x := fun x y z => by simp only [hf x y z, mulVec_sub, mulVec_add]

theorem of_hom (f : X →+ Y) : Affine f := fun x y z => by simp

/-- The same map, bundled as an affine map of `ℤ`-modules. -/
def toAffineMap (h : Affine f) : X →ᵃ[ℤ] Y :=
  let linear : X →+ Y := .mk' (fun x => f x - f 0) fun x y => by rw [← sub_zero (x + y), h]; abel
  .mk' f linear.toIntLinearMap 0 (by simp [linear])

end Affine

variable {Ω Ω' : Type} {B B' : Set (Ω → F2)} {g : Ω → X}

/-- The maps that are affine in the bits `B`: the sums of terms each of which depends on at most one of these bits. -/
def affineIn (B : Set (Ω → F2)) (X : Type) [AddCommGroup X] : AddSubgroup (Ω → X) :=
  AddSubgroup.closure {g | ∃ b ∈ insert 0 B, ∃ h : F2 → X, g = fun ω => h (b ω)}

namespace affineIn

theorem const (c : X) : (fun _ => c) ∈ affineIn B X := AddSubgroup.subset_closure ⟨0, .inl rfl, fun _ => c, rfl⟩

theorem of_bit {b : Ω → F2} (hb : b ∈ B) (h : F2 → X) : (fun ω => h (b ω)) ∈ affineIn B X :=
  AddSubgroup.subset_closure ⟨b, .inr hb, h, rfl⟩

@[elab_as_elim] theorem induction {P : (Ω → X) → Prop} (hg : g ∈ affineIn B X) (const : ∀ c, P fun _ => c)
    (bit : ∀ b ∈ B, ∀ h : F2 → X, P fun ω => h (b ω)) (add : ∀ f g, P f → P g → P (f + g)) : P g := by
  have term (b) (hb : b ∈ insert 0 B) (h : F2 → X) : P fun ω => h (b ω) := by
    obtain rfl | hb := hb
    exacts [const (h 0), bit b hb h]
  induction hg using AddSubgroup.closure_induction'' with
  | mem _ h => obtain ⟨b, hb, h, rfl⟩ := h; exact term b hb h
  | neg_mem _ h => obtain ⟨b, hb, h, rfl⟩ := h; exact term b hb (-h)
  | zero => exact const 0
  | add f g _ _ hf hg => exact add f g hf hg

theorem sum (s : Finset ι) {g : ι → Ω → X} (h : ∀ i ∈ s, g i ∈ affineIn B X) :
    (fun ω => ∑ i ∈ s, g i ω) ∈ affineIn B X := by
  rw [← Finset.sum_fn]; exact sum_mem h

theorem map (hg : g ∈ affineIn B X) {f : X → Y} (hf : Affine f) : (fun ω => f (g ω)) ∈ affineIn B Y := by
  refine induction hg (fun c => const _) (fun b hb h => of_bit hb fun β => f (h β)) fun g g' h h' => ?_
  convert sub_mem (add_mem h h') (const (f 0)) using 1
  exact funext fun ω => by simpa using hf (g ω) (g' ω) 0

theorem comp (hg : g ∈ affineIn B X) (f : Ω' → Ω) {B' : Set (Ω' → F2)}
    (hf : ∀ b ∈ B, ∀ h : F2 → X, (fun ω => h (b (f ω))) ∈ affineIn B' X) : (fun ω => g (f ω)) ∈ affineIn B' X :=
  induction (P := fun g => (fun ω => g (f ω)) ∈ affineIn B' X) hg const hf fun _ _ => add_mem

theorem mono (hg : g ∈ affineIn B X) (h : B ⊆ B') : g ∈ affineIn B' X := comp hg id fun _ hb => of_bit (h hb)

theorem pi [Finite ι] {A : ι → Type} [∀ i, AddCommGroup (A i)] {g : Ω → ∀ i, A i}
    (h : ∀ i, (fun ω => g ω i) ∈ affineIn B (A i)) : g ∈ affineIn B (∀ i, A i) := by
  classical
  have := Fintype.ofFinite ι
  convert sum Finset.univ fun i _ => map (h i) (.of_hom (AddMonoidHom.single A i)) with ω
  exact (Finset.univ_sum_single (g ω)).symm

theorem prodMk {g' : Ω → Y} (h : g ∈ affineIn B X) (h' : g' ∈ affineIn B Y) :
    (fun ω => (g ω, g' ω)) ∈ affineIn B (X × Y) := by
  convert add_mem (map h (.of_hom (AddMonoidHom.inl X Y))) (map h' (.of_hom (AddMonoidHom.inr X Y))) using 1
  ext <;> simp

/-- An affine function of some bits depends only on these bits. -/
theorem eq_of_bits (hg : g ∈ affineIn B X) {ω ω' : Ω} (h : ∀ b ∈ B, b ω = b ω') : g ω = g ω' :=
  induction (P := fun g => g ω = g ω') hg (fun _ => rfl) (fun b hb f => congrArg f (h b hb))
    fun _ _ h h' => congrArg₂ (· + ·) h h'

end affineIn
end LpnToLwe
