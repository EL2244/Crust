import AnyHardCode.Basic.Subspaces
import AnyHardCode.Tactic.Efficient

/-! # Linear secret sharing

A gate is a linear secret-sharing scheme. The shares need not determine the secret, and a secret need not have a sharing.
A true input hides its share, so a gate asserts that some sharing of 1 vanishes on all its false inputs.

Some definitions ask for `Fintype` and `Coded` only so that `@[efficient]` can speak of their running time. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- A space of vectors whose entry `none` is a secret and whose other entries are its shares. -/
abbrev Gate (F : Type) [Field F] (ι : Type) : Type := Submodule F (Option ι → F)

namespace Gate
variable {F ι κ : Type} [Field F] {Ξ Ξ' : Gate F ι} {s s' : F} {c c' : ι → F}

/-- `c` is a sharing of `s`. -/
def Shares (Ξ : Gate F ι) (s : F) (c : ι → F) : Prop := (fun o : Option ι => o.elim s c) ∈ Ξ

theorem shares_parts {w : Option ι → F} : Ξ.Shares (w none) (fun i => w (some i)) ↔ w ∈ Ξ :=
  iff_of_eq (congrArg (· ∈ Ξ) (funext fun o => by cases o <;> rfl))

theorem Shares.congr (h : Ξ.Shares s c) (secret : s' = s) (shares : ∀ i, c' i = c i) : Ξ.Shares s' c' := by
  rwa [secret, funext shares]

theorem shares_zero (Ξ : Gate F ι) : Ξ.Shares 0 fun _ => 0 := shares_parts.2 Ξ.zero_mem

theorem Shares.add (h : Ξ.Shares s c) (h' : Ξ.Shares s' c') : Ξ.Shares (s + s') fun i => c i + c' i :=
  shares_parts.2 (Ξ.add_mem h h')

theorem Shares.sub (h : Ξ.Shares s c) (h' : Ξ.Shares s' c') : Ξ.Shares (s - s') fun i => c i - c' i :=
  shares_parts.2 (Ξ.sub_mem h h')

theorem Shares.mul (h : Ξ.Shares s c) (a : F) : Ξ.Shares (a * s) fun i => a * c i := shares_parts.2 (Ξ.smul_mem a h)

@[simp] theorem shares_inf : Shares (Ξ ⊓ Ξ') s c ↔ Ξ.Shares s c ∧ Ξ'.Shares s c := Iff.rfl

@[simp] theorem shares_iInf {Θ : κ → Gate F ι} : Shares (⨅ k, Θ k) s c ↔ ∀ k, (Θ k).Shares s c := Submodule.mem_iInf _

/-- Each entry of `f s c` is a linear function of the secret `s` and the shares `c`. -/
abbrev IsLinear (f : F → (ι → F) → κ → F) : Prop :=
  ∀ a s c s' c' k, f (a * s + s') (fun i => a * c i + c' i) k = a * f s c k + f s' c' k

theorem IsLinear.zero {f : F → (ι → F) → κ → F} (h : IsLinear f) (k : κ) : f 0 (fun _ => 0) k = 0 := by
  simpa using h (-1) 0 (fun _ => 0) 0 (fun _ => 0) k

/-- Such a function as a linear map. -/
def linearMap (f : F → (ι → F) → κ → F) (h : IsLinear f) : (Option ι → F) →ₗ[F] κ → F where
  toFun w k := f (w none) (fun i => w (some i)) k
  map_add' w w' := funext fun k => by simpa using h 1 (w none) (fun i => w (some i)) (w' none) (fun i => w' (some i)) k
  map_smul' a w := funext fun k => by simpa [h.zero] using h a (w none) (fun i => w (some i)) 0 (fun _ => 0) k

/-- The gate that is given by the equations `f s c k = 0`. -/
@[efficient] def ofEquations [Fintype F] [Coded F] [Fintype ι] [Coded ι] [Fintype κ] [Coded κ] (f : F → (ι → F) → κ → F)
    (linear : IsLinear f) : Gate F ι :=
  LinearMap.ker (linearMap f linear)

/-- The gate whose sharings are those that `f` takes to sharings for `Θ`. -/
@[efficient] def preimage [Fintype F] [Coded F] [Fintype ι] [Coded ι] [Fintype κ] [Coded κ] (Θ : Gate F κ)
    (f : F → (ι → F) → κ → F) (linear : IsLinear f) : Gate F ι :=
  Submodule.comap (linearMap (fun s c (o : Option κ) => o.elim s fun k => f s c k) fun a s c s' c' o => by
    cases o; exacts [rfl, linear ..]) Θ

/-- The gate whose condition is that `f s c` be a sharing of `g s c` for `Θ`. -/
@[efficient] def pullback [Fintype F] [Coded F] [Fintype ι] [Coded ι] [Fintype κ] [Coded κ] (Θ : Gate F κ)
    (g : F → (ι → F) → F) (f : F → (ι → F) → κ → F) (secret : IsLinear fun s c (_ : Unit) => g s c) (linear : IsLinear f) :
    Gate F ι :=
  Submodule.comap (linearMap (fun s c (o : Option κ) => o.elim (g s c) fun k => f s c k) fun a s c s' c' o => by
    cases o; exacts [secret a s c s' c' (), linear ..]) Θ

/-- A uniform pair of a secret and a sharing of it. -/
@[efficient] def draw [Fintype F] [Coded F] [Fintype ι] [Coded ι] (Ξ : Gate F ι) : Law (F × (ι → F)) :=
  (Submodule.unif Ξ).map fun w => (w none, fun i => w (some i))

/-- A uniform sharing of `s`, given one sharing of 1. -/
@[efficient] def sharings [Fintype F] [Coded F] [Fintype ι] [Coded ι] (Ξ : Gate F ι) (one : ι → F) (s : F) : Law (ι → F) :=
  Ξ.draw.map fun p i => (s - p.1) * one i + p.2 i

/-- A sharing of 1, if there is any. -/
@[efficient] def witness [Fintype F] [Coded F] [Fintype ι] [Coded ι] (Ξ : Gate F ι) : ι → F := fun i =>
  Submodule.solve Ξ (linearMap (fun s _ (_ : Unit) => s) fun _ _ _ _ _ _ => rfl) (fun _ => 1) (some i)

/-- Conjunction: every share is the secret. -/
@[efficient] def all (F ι : Type) [Field F] [Fintype F] [Coded F] [Fintype ι] [Coded ι] : Gate F ι :=
  ofEquations (fun s c i => c i - s) fun _ _ _ _ _ _ => by ring

/-- Disjunction: the shares add up to the secret. -/
@[efficient] def any (F ι : Type) [Field F] [Fintype F] [Coded F] [Fintype ι] [Coded ι] : Gate F ι :=
  ofEquations (fun s c (_ : Unit) => ∑ i, c i - s) fun _ _ _ _ _ _ => by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

variable [Fintype F] [Coded F] [Fintype ι] [Coded ι] [Fintype κ] [Coded κ]

@[simp] theorem shares_ofEquations {f : F → (ι → F) → κ → F} {linear : IsLinear f} :
    (ofEquations f linear).Shares s c ↔ ∀ k, f s c k = 0 :=
  LinearMap.mem_ker.trans funext_iff

@[simp] theorem shares_preimage {Θ : Gate F κ} {f : F → (ι → F) → κ → F} {linear : IsLinear f} :
    (Θ.preimage f linear).Shares s c ↔ Θ.Shares s (f s c) := Iff.rfl

@[simp] theorem shares_pullback {Θ : Gate F κ} {g : F → (ι → F) → F} {f : F → (ι → F) → κ → F} {secret linear} :
    (Θ.pullback g f secret linear).Shares s c ↔ Θ.Shares (g s c) (f s c) := Iff.rfl

@[simp] theorem mem_draw {p : F × (ι → F)} : p ∈ Ξ.draw.support ↔ Ξ.Shares p.1 p.2 := by
  simp only [draw, Law.mem_support_map, Submodule.mem_support_unif]
  exact ⟨fun ⟨w, hw, h⟩ => h ▸ shares_parts.2 hw, fun h => ⟨_, h, rfl⟩⟩

/-- Adding a fixed sharing to a uniform one changes nothing. -/
theorem draw_shift {β : Type} (h : Ξ.Shares s c) (f : F × (ι → F) → Law β) :
    (Ξ.draw.bind fun p => f (s + p.1, fun i => c i + p.2 i)) = Ξ.draw.bind f :=
  congrArg (Law.bind · fun w : Ξ => f (w.1 none, fun i => w.1 (some i))) (law_add_left (⟨_, h⟩ : Ξ))

theorem shares_of_mem {one : ι → F} (h : Ξ.Shares 1 one) (hc : c ∈ (Ξ.sharings one s).support) : Ξ.Shares s c := by
  obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 hc
  exact ((h.mul _).add (mem_draw.1 hp)).congr (by ring) fun _ => rfl

theorem sharings_shift {β : Type} (h : Ξ.Shares s c) (one : ι → F) (s' : F) (f : (ι → F) → Law β) :
    ((Ξ.sharings one s').bind fun c' => f fun i => c i + c' i) = (Ξ.sharings one (s + s')).bind f := by
  refine Eq.trans ?_ (draw_shift h fun p => f fun i => (s + s' - p.1) * one i + p.2 i)
  exact Ξ.draw.bind_congr fun p => congrArg f (funext fun i => by ring)

theorem shares_witness (h : Ξ.Shares s c) (hs : s ≠ 0) : Ξ.Shares 1 Ξ.witness := by
  have one := Submodule.apply_solve Ξ (linearMap (fun s _ (_ : Unit) => s) fun _ _ _ _ _ _ => rfl) (fun _ => 1)
    ⟨_, h.mul s⁻¹, funext fun _ => inv_mul_cancel₀ hs⟩
  exact (shares_parts.2 (Submodule.solve_mem ..)).congr (congrFun one ()).symm fun _ => rfl

@[simp] theorem shares_all : (all F ι).Shares s c ↔ ∀ i, c i = s := by simp [all, sub_eq_zero]

@[simp] theorem shares_any : (any F ι).Shares s c ↔ ∑ i, c i = s := by simp [any, sub_eq_zero]

end Gate

end AnyHardCode
