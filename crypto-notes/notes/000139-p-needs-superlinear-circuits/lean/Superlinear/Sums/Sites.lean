import Superlinear.Gates.Rules

/-! # Sites, and how they translate the data (Section 8.1)

The variables of a repetitive sum are divided among *sites*, and every site runs the same circuit on the data as seen
from there. In the paper the sites are the strings of `k` bits and the data is an array. Here the sites are any finite
abelian group `G`, and the data is any type of bits on which `G` acts by rearranging them. The advantage is that the
data stays as it is when we pass to a subgroup of the sites, which halving does all the time. -/

noncomputable section
namespace Superlinear
open Complexity Finset

/-- An action of the sites `G` on the data `Δ` that takes no gates. `act a δ` is `δ` as seen from the site `a`. This is
not an instance of `AddAction`, because the same sites act on the same type in several ways. -/
structure Translations (G Δ : Type) [AddCommGroup G] [Bits Δ] where
  act : G → Δ → Δ
  act_zero : ∀ δ, act 0 δ = δ
  act_act : ∀ a b δ, act a (act b δ) = act (a + b) δ
  wiring : ∀ a, HasCirc (act a) 0

attribute [simp] Translations.act_zero Translations.act_act

variable {G K Δ Δ' α γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits Δ] [Bits Δ'] [Bits α]

namespace Translations

@[gate_rule] theorem circ {A : Translations G Δ} {a : G} {f : α → Δ} {s : ℕ} (h : HasCirc f s) :
    HasCirc (fun x => A.act a (f x)) s := ((A.wiring a).comp h).mono (by omega)

/-- Arrays, with one entry at each site. A site finds its own entry at the place 0. -/
def arrays (G α : Type) [AddCommGroup G] [Finite G] [Bits α] : Translations G (G → α) :=
  ⟨fun a D b => D (b + a), by simp, by simp [add_assoc], fun _ => Circ.reindex Circ.id _⟩

/-- Data that all sites have in common. -/
def common (G α : Type) [AddCommGroup G] [Bits α] : Translations G α :=
  ⟨fun _ x => x, by simp, by simp, fun _ => Circ.id⟩

/-- Two kinds of data side by side. -/
def prod (A : Translations G Δ) (B : Translations G Δ') : Translations G (Δ × Δ') :=
  ⟨fun a p => (A.act a p.1, B.act a p.2), by simp, by simp, fun a => by gates⟩

/-- The data together with an array of new variables. -/
abbrev withArray [Finite G] (A : Translations G Δ) (γ : Type) [Bits γ] : Translations G (Δ × (G → γ)) :=
  A.prod (arrays G γ)

/-- The action of a subgroup, which `β` embeds in the sites. -/
def restrict (A : Translations G Δ) (β : K →+ G) : Translations K Δ :=
  ⟨fun b => A.act (β b), by simp, by simp, fun _ => A.wiring _⟩

@[simp] theorem arrays_act [Finite G] (a : G) (D : G → α) : (arrays G α).act a D = fun b => D (b + a) := rfl

@[simp] theorem common_act (a : G) (x : α) : (common G α).act a x = x := rfl

@[simp] theorem prod_act (A : Translations G Δ) (B : Translations G Δ') (a : G) (p : Δ × Δ') :
    (A.prod B).act a p = (A.act a p.1, B.act a p.2) := rfl

@[simp] theorem restrict_act (A : Translations G Δ) (β : K →+ G) (b : K) (δ : Δ) :
    (A.restrict β).act b δ = A.act (β b) δ := rfl

end Translations

/-! ## Subgroups of the sites -/

/-- A site of `k + a` bits consists of `a` bits that are split off and `k` bits that remain. -/
def joinSites (k a : ℕ) : Word a × Word k ≃+ Word (k + a) :=
  { (Equiv.prodComm _ _).trans (Fin.appendEquiv k a) with
    map_add' := fun p q => by
      show Fin.append (p.2 + q.2) (p.1 + q.1) = Fin.append p.2 p.1 + Fin.append q.2 q.1
      exact funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i }

/-- The subgroup of the sites that remains when the factor `H` is split off. -/
def remaining {H K : Type} [AddCommGroup H] [AddCommGroup K] (φ : H × K ≃+ G) : K →+ G :=
  φ.toAddMonoidHom.comp (.inr H K)

@[simp] theorem remaining_apply {H K : Type} [AddCommGroup H] [AddCommGroup K] (φ : H × K ≃+ G) (b : K) :
    remaining φ b = φ (0, b) := rfl

theorem remaining_injective {H K : Type} [AddCommGroup H] [AddCommGroup K] (φ : H × K ≃+ G) :
    Function.Injective (remaining φ) := fun _ _ same => congrArg Prod.snd (φ.injective same)

variable [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] [Strings γ] [Fintype γ]

/-- The sites are a disjoint union of cosets of a subgroup: `site (i, a)` is the element `a` of the coset `i`. -/
theorem exists_cosets {β : K →+ G} (injective : Function.Injective β) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (site : I × K ≃ G),
      ∀ i a b, site (i, a + b) = site (i, a) + β b := by
  classical
  -- Choose a leader in each coset, and name the cosets by their leaders.
  obtain ⟨leaders, complement, -⟩ := β.range.exists_isComplement_left 0
  exact ⟨leaders, inferInstance, inferInstance,
    ((Equiv.refl _).prodCongr (β.ofInjective injective).toEquiv).trans (.ofBijective _ complement),
    fun i a b => (by simp [add_assoc] : i.1 + β (a + b) = i.1 + β a + β b)⟩

/-- The number of cosets is the index of the subgroup. -/
theorem card_cosets {I : Type} [Fintype I] (site : I × K ≃ G) {index : ℕ}
    (sites : Fintype.card G = index * Fintype.card K) : Fintype.card I = index := by
  rw [← Fintype.card_congr site, Fintype.card_prod] at sites
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := K)) sites

/-- An array on all sites is an array on the subgroup, in which each entry has one part for every coset. -/
def byCosets {I : Type} (site : I × K ≃ G) (γ : Type) : (K → I → γ) ≃ (G → γ) where
  toFun Y g := Y (site.symm g).2 (site.symm g).1
  invFun Y b i := Y (site (i, b))
  left_inv Y := by simp
  right_inv Y := by simp

/-- This regrouping commutes with the translations of the subgroup. -/
theorem byCosets_shift {I : Type} {β : K →+ G} {site : I × K ≃ G} (h : ∀ i a b, site (i, a + b) = site (i, a) + β b)
    (Y : K → I → γ) (a : K) : byCosets site γ (fun b => Y (b + a)) = fun g => byCosets site γ Y (g + β a) := by
  funext g
  obtain ⟨⟨i, b⟩, rfl⟩ := site.surjective g
  simp [byCosets, ← h]

theorem byCosets_wiring {I : Type} [Fintype I] (site : I × K ≃ G) : HasCirc (fun Y => byCosets site γ Y) 0 := by
  show HasCirc (fun (Y : K → I → γ) g => Y (site.symm g).2 (site.symm g).1) 0
  gates

end Superlinear
