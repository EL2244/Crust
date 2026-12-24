import BeyondAlekhnovich.Definitions
import Shared.Cryptography.Ensembles
import Shared.Complexity.Circuit.Degree

/-!
# Sizes and efficient maps

Every object depends on the security parameter, which is called `λ` in the paper and `n` here, and need not be a power
of two. Most indices take `n ^ d` values for a constant `d`, the number of their *digits*.

Attackers are circuits, so a reduction may have all its coins wired in. What is then left of each reduction in the proof
is a polynomial map of constant degree, and every such map between spaces of polynomial dimension has small circuits.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- An index of `d` digits: it takes `n ^ d` values. -/
structure Index (d : ℕ) : Type 1 where
  type : ℕ → Type
  [fintype : ∀ n, Fintype (type n)]
  [decEq : ∀ n, DecidableEq (type n)]
  card_eq : ∀ n, Fintype.card (type n) = n ^ d

namespace Index
variable {d e : ℕ}

instance : CoeFun (Index d) fun _ => ℕ → Type := ⟨type⟩
instance (I : Index d) (n : ℕ) : Fintype (I n) := I.fintype n
instance (I : Index d) (n : ℕ) : DecidableEq (I n) := I.decEq n

@[simp] theorem card (I : Index d) (n : ℕ) [h : Fintype (I n)] : Fintype.card (I n) = n ^ d := by
  rw [Subsingleton.elim h (I.fintype n)]
  exact I.card_eq n

/-- The numbers below `n ^ d`. -/
abbrev digits (d : ℕ) : Index d := ⟨fun n => Fin (n ^ d), fun _ => Fintype.card_fin _⟩

/-- One index followed by another. -/
abbrev prod (I : Index d) (J : Index e) : Index (d + e) := ⟨fun n => I n × J n, fun n => by simp [pow_add]⟩

/-- Indices with the same number of digits can be identified. -/
def equiv (I : Index d) (J : Index e) (h : d = e) (n : ℕ) : I n ≃ J n := Fintype.equivOfCardEq (by simp [h])

end Index

/-- An index that takes polynomially many values. -/
class PolyCard (ι : ℕ → Type) : Prop where
  finite : ∀ n, Finite (ι n)
  bounded : PolyBounded fun n => Nat.card (ι n)

namespace PolyCard
variable {ι κ : ℕ → Type} {d : ℕ}

theorem of_card [∀ n, Fintype (ι n)] (h : PolyBounded fun n => Fintype.card (ι n)) : PolyCard ι :=
  ⟨fun _ => inferInstance, by simpa using h⟩

theorem card (ι : ℕ → Type) [∀ n, Fintype (ι n)] [h : PolyCard ι] : PolyBounded fun n => Fintype.card (ι n) := by
  simpa using h.bounded

theorem fin {k : ℕ → ℕ} (h : PolyBounded k) : PolyCard fun n => Fin (k n) := of_card (by simpa using h)

instance (I : Index d) : PolyCard fun n => I n := of_card (by simpa using PolyBounded.id.pow d)
instance : PolyCard fun n => Fin n := fin .id
instance : PolyCard fun n => Fin (n ^ d) := fin (PolyBounded.id.pow d)
instance {α : Type} [Finite α] : PolyCard fun _ => α := ⟨fun _ => inferInstance, .const _⟩
instance [h : PolyCard ι] [h' : PolyCard κ] : PolyCard fun n => ι n × κ n :=
  have := h.finite; have := h'.finite
  ⟨fun _ => inferInstance, by simpa only [Nat.card_prod] using h.bounded.mul h'.bounded⟩
instance [h : PolyCard ι] [h' : PolyCard κ] : PolyCard fun n => ι n ⊕ κ n :=
  have := h.finite; have := h'.finite
  ⟨fun _ => inferInstance, by simpa only [Nat.card_sum] using h.bounded.add h'.bounded⟩
instance {α : Type} [Finite α] [h : PolyCard ι] : PolyCard fun n => α → ι n := by
  classical
  have := Fintype.ofFinite α
  have (n : ℕ) := @Fintype.ofFinite _ (h.finite n)
  exact of_card (by simpa using (card ι).pow (Fintype.card α))

end PolyCard

/-- A space of bit strings of polynomial length. -/
class PolySpace (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Bits (V n)] : Prop where
  linear : ∀ n, LinearBits (V n)
  bounded : PolyBounded fun n => len (V n)

namespace PolySpace
variable {ι κ V W : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Bits (V n)] [∀ n, AddCommGroup (W n)] [∀ n, Bits (W n)]

instance : PolySpace fun _ => F2 := ⟨fun _ => inferInstance, .const _⟩
instance [h : PolySpace V] [h' : PolySpace W] : PolySpace fun n => V n × W n :=
  have := h.linear; have := h'.linear
  ⟨fun _ => inferInstance, by simpa only [len_prod] using h.bounded.add h'.bounded⟩
instance [∀ n, Finite (ι n)] [PolyCard ι] [h : PolySpace V] : PolySpace fun n => ι n → V n :=
  have := h.linear; have (n : ℕ) := Fintype.ofFinite (ι n)
  ⟨fun _ => inferInstance, by simpa only [len_fun] using (PolyCard.card ι).mul h.bounded⟩
instance [∀ n, Finite (ι n)] [∀ n, Finite (κ n)] [PolyCard ι] [PolyCard κ] : PolySpace fun n => Matrix (ι n) (κ n) F2 :=
  inferInstanceAs (PolySpace fun n => ι n → κ n → F2)

end PolySpace

/-- A constant factor costs less than one power of `n`. -/
theorem eventually_const_div_le (K : ℝ) (θ : ℕ) : ∀ᶠ n : ℕ in atTop, K / n ^ (θ + 1) ≤ 1 / (n : ℝ) ^ θ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K, eventually_gt_atTop 0] with n large hn
  calc K / n ^ (θ + 1) ≤ n / n ^ (θ + 1) := by gcongr
    _ = 1 / (n : ℝ) ^ θ := by rw [pow_succ]; field_simp

/-! ## Maps of constant degree -/

theorem affine_sumElim {X ι κ V : Type} [Bits X] [Bits V] [Finite ι] [Finite κ] {f : X → ι → V} {g : X → κ → V}
    (hf : IsAffine f) (hg : IsAffine g) : IsAffine fun x => Sum.elim (f x) (g x) :=
  .pi fun
    | .inl i => (IsAffine.apply i).comp hf
    | .inr k => (IsAffine.apply k).comp hg

section
variable {X V W : Type} [Bits X] [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W] {d : ℕ} {f : X → V}

theorem degLE_pair {g : X → W} (hf : DegLE f d) (hg : DegLE g d) : DegLE (fun x => (f x, g x)) d :=
  ((hf.linearMap (LinearMap.inl F2 V W)).add (hg.linearMap (LinearMap.inr F2 V W))).congr fun x => by simp

variable [Bits V] [LinearBits V]

/-- A bit of a vector, as a linear form. -/
def bitForm (j : Idx V) : V →ₗ[F2] F2 := F2.linearMap (AddMonoidHom.mk' (bit j) (LinearBits.bit_add j))

theorem degLE_of_affine (h : IsAffine f) : DegLE f 1 := by
  classical
  choose e he using fun j => LinearBits.surj (α := V) fun i => if i = j then 1 else 0
  have hbit (j : Idx V) : DegLE (fun x => bit j (f x)) 1 := (DegLE.bit j).comp_affine h
  refine (DegLE.sum Finset.univ fun j _ => (hbit j).smul (DegLE.const (d := 0) (e j))).congr fun x =>
    Faithful.inj (funext fun i => ?_)
  have basis (j : Idx V) : bitForm i (e j) = if i = j then 1 else 0 := congrFun (he j) i
  show bit i (f x) = bitForm i _
  simp [basis]

theorem hasCirc_of_degLE (h : DegLE f d) : HasCirc f (len V * ((len X + 1) ^ d * (d + 2))) :=
  .of_bits fun j => (h.linearMap (bitForm j)).hasCirc

end

section
variable {X V : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Bits (X n)] [hX : PolySpace X]
  [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [hV : PolySpace V] {f : ∀ n, X n → V n}

/-- Maps of constant degree are efficient. -/
theorem polySize_of_degLE {d : ℕ} (h : ∀ n, DegLE (f n) d) : PolySize f :=
  have := hV.linear
  ⟨_, hV.bounded.mul (((hX.bounded.add (.const 1)).pow d).mul (.const (d + 2))), fun n => hasCirc_of_degLE (h n)⟩

theorem polySize_of_affine (h : ∀ n, IsAffine (f n)) : PolySize f :=
  have := hV.linear
  polySize_of_degLE fun n => degLE_of_affine (h n)

end

end BeyondAlekhnovich
