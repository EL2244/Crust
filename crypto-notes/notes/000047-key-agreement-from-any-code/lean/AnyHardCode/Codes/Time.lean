import AnyHardCode.Basic.Groups
import AnyHardCode.Basic.Subspaces
import AnyHardCode.Codes.Matrices

/-! # Masks are drawn and applied in polynomial time -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

instance {F : Type} [Field F] [Coded F] {n : ℕ} : Coded (Mask F n) :=
  .comap (fun g : Mask F n => (g.perm, g.scale)) Mask.equivProd.injective

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] {n : α → ℕ}
  {g : ∀ a, Mask (F a) (n a)}

@[ptime] theorem Mask.ptime_perm (hg : PTime e g) : PTime e fun a => (g a).perm := PTree.fst hg

@[ptime] theorem Mask.ptime_scale (hg : PTime e g) : PTime e fun a => (g a).scale := PTree.snd hg

@[ptime] theorem Mask.ptime_mk {σ : ∀ a, Equiv.Perm (Fin (n a))} {c : ∀ a, Fin (n a) → (F a)ˣ} (hσ : PTime e σ)
    (hc : PTime e c) : PTime e fun a => Mask.mk (σ a) (c a) := PTree.node hσ hc

theorem Mask.ptime_length (hg : PTime e g) : PTime e n := .of_listed_fin (Mask.ptime_scale hg).listed

variable [∀ a, Finite (F a)]

@[ptime] theorem pmul_units (hF : PRing e F) : PMul e fun a => (F a)ˣ := by
  obtain ⟨_, _, _⟩ := id hF
  refine ⟨(Listed.units hF).bounded, hF.mul.one, ?_⟩
  show PTime _ fun p : Σ a, (F a)ˣ × (F a)ˣ => (p.2.1 : F p.1) * p.2.2
  ptime

@[ptime] theorem Mask.bounded (hF : PRing e F) (hn : PTime e n) : Bounded e fun a => Mask (F a) (n a) :=
  Bounded.of_codes (β := fun a => Equiv.Perm (Fin (n a)) × (Fin (n a) → (F a)ˣ))
    (.prod (.equiv (.fin hn) (Listed.fin hn).bounded) (.pi (.fin hn) ((Listed.units hF).bounded.pull _ ptree_ext)))
    (fun _ g => (g.perm, g.scale)) fun _ _ => rfl

@[ptime] theorem Mask.pgroup (hF : PRing e F) (hn : PTime e n) : PGroup e fun a => Mask (F a) (n a) where
  bounded := Mask.bounded hF hn
  one := show PTime e fun a => Mask.mk (F := F a) (n := n a) 1 fun _ => 1 by ptime
  mul := show PTime _ fun p : Σ a, Mask (F a) (n a) × Mask (F a) (n a) =>
    Mask.mk (p.2.1.perm * p.2.2.perm) fun i => p.2.1.scale (p.2.2.perm i) * p.2.2.scale i by ptime
  inv := show PTime _ fun p : Σ a, Mask (F a) (n a) =>
    Mask.mk p.2.perm.symm fun i => (p.2.scale (p.2.perm.symm i))⁻¹ by ptime

@[ptime] theorem Mask.ptime_smul_point {u : ∀ a, Point (F a) (n a)} (hF : PRing e F) (hg : PTime e g) (hu : PTime e u) :
    PTime e fun a => g a • u a :=
  show PTime e fun a => ((g a).perm (u a).1, (g a).scale (u a).1 * (u a).2) by ptime

@[ptime] theorem Mask.efficient_onWords (hF : PRing e F) (hg : PTime e g) :
    LinearMap.Efficient e fun a => (g a).onWords := by
  obtain ⟨_, _, _⟩ := hF
  have := Mask.ptime_length hg
  constructor
  show PTime _ fun (p : Σ a, Fin (n a) → F a) j =>
    ((g p.1).scale ((g p.1).perm.symm j) : F p.1) * p.2 ((g p.1).perm.symm j)
  ptime

@[ptime] theorem Mask.ptime_smul_code {x : ∀ a, Code (F a) (n a)} (hF : PRing e F) (hg : PTime e g) (hx : PTime e x) :
    PTime e fun a => g a • x a :=
  have columns := Listed.fin (Mask.ptime_length hg)
  (Submodule.ptime_map hF columns columns (Mask.efficient_onWords hF hg) hx).congr fun _ => Mask.smul_eq_map _ _

@[ptime] theorem Mask.paction_point (hF : PRing e F) : PAction e (fun a => Mask (F a) (n a)) fun a => Point (F a) (n a) :=
  ⟨Mask.ptime_smul_point (hF.pull _ ptree_ext) (PTime.fst .var) (PTime.snd .var)⟩

@[ptime] theorem bounded_subspace {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (hF : PRing e F)
    (hι : Listed e ι) : Bounded e fun a => Submodule (F a) (ι a → F a) :=
  have := hF.listed
  Bounded.of_surjective (β := fun a => ι a → ι a → F a) (f := fun a rows => Submodule.span (F a) (Set.range rows))
    (by ptime) (Submodule.ptime_span (hF.pull _ ptree_ext) (hι.pull _ ptree_ext) .var) fun _ V => ⟨V.rows, V.span_rows⟩

/-! ## Matrices -/

variable {x x' h : ∀ a, Mat (F a) (n a)}

@[ptime] theorem Mask.ptime_toMatrix (hF : PRing e F) (hg : PTime e g) : PTime e fun a => (g a).toMatrix := by
  obtain ⟨_, _, _⟩ := hF
  have := Mask.ptime_length hg
  unfold Mask.toMatrix
  ptime

@[ptime] theorem ptime_ofGenerator (hF : PRing e F) (hx : PTime e x) : PTime e fun a => LinearCode.ofGenerator (x a) :=
  Submodule.ptime_span hF hx.rows.listed hx.rows

@[ptime] theorem pdec_isMask (hF : PRing e F) (hh : PTime e h) : PDec e fun a => IsMask (h a) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨t, ht, eq⟩ : ∃ t : ∀ a, Fin (n a) → Fin (n a) → F a, PTime e t ∧ ∀ a i j, h a i j = t a i j :=
    ⟨_, hh.rows, fun _ _ _ => rfl⟩
  have := ht.listed
  simp only [isMask_iff_entries, eq]
  ptime

@[ptime] theorem pdec_unmasks (hF : PRing e F) (hx : PTime e x) (hx' : PTime e x') (hh : PTime e h) :
    PDec e fun a => Unmasks (x a) (x' a) (h a) :=
  (pdec_isMask hF hh).and
    (.eq (ptime_ofGenerator hF (.matrixMul hF.add hF.mul hx.rows.listed hx hh)) (ptime_ofGenerator hF hx'))

/-! ## Random masks -/

@[ptime] theorem Mask.puniform (hF : PRing e F) (hn : PTime e n) : PUniform e fun a => Mask (F a) (n a) :=
  ((PUniform.perm hn).prod (.arrow (.fin hn) (.of_listed (Listed.units hF)))).of_bijective
    (f := fun _ p => Mask.mk p.1 p.2) (Mask.ptime_mk (PTime.fst .var) (PTime.snd .var)) fun _ => Mask.equivProd.symm.bijective

section
variable {K : Type} [Field K] {m : ℕ} {Z : Finset (Fin m)}

theorem Mask.mem_on_iff {g : Mask K m} : g ∈ Mask.on Z ↔ ∀ i ∉ Z, g.perm i = i ∧ g.scale i = 1 :=
  mem_on.trans (by simp [Prod.ext_iff])

/-- The mask that is given by a permutation of the columns `Z` and a scalar for each of them. -/
def Mask.extend (p : Equiv.Perm Z × (Z → Kˣ)) : Mask.on (F := K) Z :=
  ⟨⟨Equiv.Perm.ofSubtype p.1, fun i => if h : i ∈ Z then p.2 ⟨i, h⟩ else 1⟩,
    Mask.mem_on_iff.2 fun _ h => ⟨Equiv.Perm.ofSubtype_apply_of_not_mem _ h, dite_eq_right h⟩⟩

theorem Mask.extend_bijective : Function.Bijective (Mask.extend (K := K) (Z := Z)) := by
  refine ⟨fun p q h => Prod.ext (Equiv.Perm.ofSubtype_injective congr(($h).1.perm)) (funext fun i => ?_), fun ⟨g, mem⟩ => ?_⟩
  · simpa [Mask.extend] using congr(($h).1.scale i)
  · have fixed := Mask.mem_on_iff.1 mem
    obtain ⟨σ, eq⟩ := (Equiv.Perm.mem_range_ofSubtype_iff (p := (· ∈ Z)) (g := g.perm)).2 fun i moved =>
      by_contra fun outside => Equiv.Perm.mem_support.1 moved (fixed i outside).1
    exact ⟨(σ, fun i => g.scale i), Subtype.ext (Mask.ext eq (funext fun i => by simp +contextual [Mask.extend, fixed]))⟩

end

variable {Z : ∀ a, Finset (Fin (n a))}

@[ptime] theorem Mask.pdec_mem_on (hF : PRing e F) (hZ : PTime e Z) (hg : PTime e g) :
    PDec e fun a => g a ∈ Mask.on (Z a) := by
  have := Mask.ptime_length hg
  simp only [Mask.mem_on_iff]
  ptime

@[ptime] theorem Mask.puniform_on (hF : PRing e F) (hn : PTime e n) (hZ : PTime e Z) :
    PUniform e fun a => Mask.on (F := F a) (Z a) := by
  have columns := Listed.coeFinset hZ
  refine ((PUniform.perm_of_listed columns).prod (.arrow columns (.of_listed (Listed.units hF)))).of_bijective
    (f := fun _ => Mask.extend) (.subtypeMk (Mask.ptime_mk (.equiv ?_) (by ptime))) fun _ => Mask.extend_bijective
  have : PTime (Complexity.ext e fun a => Equiv.Perm (Z a) × (Z a → (F a)ˣ)) fun p (i : Fin (n p.1)) =>
      if h : i ∈ Z p.1 then (p.2.1 ⟨i, h⟩).1 else i := by ptime
  refine this.congr fun p => funext fun i => ?_
  split_ifs with h
  exacts [Equiv.Perm.ofSubtype_apply_of_mem _ h, Equiv.Perm.ofSubtype_apply_of_not_mem _ h]

end AnyHardCode
