import LowDegreeSharing.Statements
import LowDegreeSharing.Background.CubePolynomials
import Shared.Algebra.MvPolynomial.Functions

/-!
# Polynomials have low functional degree

A derivative lowers the degree of a polynomial. This is why theorems about abelian groups apply to polynomial dealers.
-/

namespace LowDegreeSharing

open Finset

variable {G H ι : Type} [AddCommGroup G] [AddCommGroup H] {d e : ℕ}

/-! ## Functional degree -/

section
variable {f g : G → H}

theorem degreeLE_zero_iff : DegreeLE g 0 ↔ ∀ r, g r = g 0 := by
  refine ⟨fun h r => ?_, fun h => fun | [a], _ => funext fun r => ?_⟩
  · simpa [fwdDiff, sub_eq_zero] using congrFun (h [r] rfl) 0
  · exact sub_eq_zero.2 ((h _).trans (h r).symm)

theorem degreeLE_succ_iff : DegreeLE g (d + 1) ↔ ∀ a, DegreeLE (fwdDiff a g) d := by
  refine ⟨fun h a l hl => by simpa using h (l ++ [a]) (by simp [hl]), fun h l hl => ?_⟩
  obtain rfl | ⟨l, a, rfl⟩ := l.eq_nil_or_concat
  · simp at hl
  · simpa using h a l (by simpa using hl)

theorem DegreeLE.mono (hg : DegreeLE g d) (h : d ≤ e) : DegreeLE g e := by
  induction h with
  | refl => exact hg
  | step _ ih =>
    intro | a :: l, hl => ?_
    rw [List.foldr_cons, ih l (by simpa using hl)]
    exact fwdDiff_const a 0

theorem DegreeLE.const (a : H) : DegreeLE (fun _ : G => a) d := (degreeLE_zero_iff.2 fun _ => rfl).mono d.zero_le

theorem DegreeLE.add (hf : DegreeLE f d) (hg : DegreeLE g d) : DegreeLE (f + g) d := by
  have additive (l : List G) : l.foldr fwdDiff (f + g) = l.foldr fwdDiff f + l.foldr fwdDiff g := by
    induction l <;> simp [*]
  intro l hl
  rw [additive, hf l hl, hg l hl, add_zero]

end

/-- A map into a product has degree `d` if each of its coordinates does. -/
theorem DegreeLE.pi {H : ι → Type} [∀ i, AddCommGroup (H i)] {g : G → ∀ i, H i} (h : ∀ i, DegreeLE (g · i) d) :
    DegreeLE g d := by
  induction d generalizing g with
  | zero => exact degreeLE_zero_iff.2 fun r => funext fun i => degreeLE_zero_iff.1 (h i) r
  | succ d ih => exact degreeLE_succ_iff.2 fun a => ih fun i => degreeLE_succ_iff.1 (h i) a

/-- Homomorphisms on either side do not raise the degree. -/
theorem DegreeLE.comp {G' H' : Type} [AddCommGroup G'] [AddCommGroup H'] {g : G → H} (h : DegreeLE g d) (φ : G' →+ G)
    (ψ : H →+ H') : DegreeLE (fun r => ψ (g (φ r))) d := by
  induction d generalizing g with
  | zero => exact degreeLE_zero_iff.2 fun r => by rw [degreeLE_zero_iff.1 h, map_zero]
  | succ d ih =>
    refine degreeLE_succ_iff.2 fun a => ?_
    convert ih (degreeLE_succ_iff.1 h (φ a)) using 1
    ext r
    simp [fwdDiff]

/-- A polynomial of total degree `d` has functional degree at most `d`. -/
theorem DegreeLE.of_polynomial {F : Type} [CommRing F] {g : (ι → F) → F} (h : HasDegreeLE g d) : DegreeLE g d := by
  induction d generalizing g with
  | zero =>
    obtain ⟨a, ha⟩ := hasDegreeLEIn_zero_iff.1 h
    exact degreeLE_zero_iff.2 fun r => by rw [ha, ha]
  | succ d ih => exact degreeLE_succ_iff.2 fun a => ih (h.difference a)

theorem polynomials_have_low_degree : PolynomialsHaveLowDegree := by
  intro ι R _ m ℓ d g polynomial
  have each (i : ι) : DegreeLE (g i) d := .pi fun j => .of_polynomial (polynomial i j)
  exact ⟨each, .pi fun i => (each i).comp (Pi.evalAddMonoidHom (fun i => Fin (m i) → R i) i) (.id _)⟩

/-! ## Total degree in a group element and coins -/

namespace TotalDegreeLE

variable {ℓ : ℕ} {f g : G × (Fin ℓ → Bool) → H}

theorem congr (hf : TotalDegreeLE f d) (h : ∀ r z, f (r, z) = g (r, z)) : TotalDegreeLE g d :=
  (funext fun x => h x.1 x.2 : f = g) ▸ hf

theorem term {I : Finset (Fin ℓ)} {c : G → H} (hc : DegreeLE c e) (h : e + #I ≤ d) :
    TotalDegreeLE (fun x => monomial I x.2 • c x.1) d := by
  refine ⟨fun J => if J = I then c else 0, fun J _ => ?_, fun r z => ?_⟩
  · dsimp only
    split_ifs with same
    exacts [hc.mono (by rw [same]; omega), .const 0]
  · rw [sum_eq_single_of_mem I (by simp; omega) fun J _ hJ => by simp [hJ]]
    simp [monomial]

theorem of_degreeLE {c : G → H} (hc : DegreeLE c d) : TotalDegreeLE (fun x : G × (Fin ℓ → Bool) => c x.1) d :=
  (term (I := ∅) hc le_rfl).congr fun r z => by simp [monomial]

theorem add : TotalDegreeLE f d → TotalDegreeLE g d → TotalDegreeLE (fun x => f x + g x) d
  | ⟨a, da, ha⟩, ⟨b, db, hb⟩ =>
    ⟨a + b, fun I hI => (da I hI).add (db I hI), fun r z => by simp [ha, hb, sum_add_distrib]⟩

theorem sum {s : Finset ι} {f : ι → G × (Fin ℓ → Bool) → H} (h : ∀ k ∈ s, TotalDegreeLE (f k) d) :
    TotalDegreeLE (fun x => ∑ k ∈ s, f k x) d :=
  sum_fn s f ▸ sum_induction f (TotalDegreeLE · d) (fun _ _ => add) (of_degreeLE (.const 0)) h

theorem map {H' : Type} [AddCommGroup H'] (ψ : H →+ H') : TotalDegreeLE g d → TotalDegreeLE (fun x => ψ (g x)) d
  | ⟨c, degree, expand⟩ => ⟨fun I r => ψ (c I r), fun I hI => (degree I hI).comp (.id G) ψ, fun r z => by
    simp only [expand, map_sum, map_nsmul]⟩

theorem pi {H : ι → Type} [∀ i, AddCommGroup (H i)] {g : G × (Fin ℓ → Bool) → ∀ i, H i}
    (h : ∀ i, TotalDegreeLE (g · i) d) : TotalDegreeLE g d := by
  choose c degree expand using h
  exact ⟨fun I r i => c i I r, fun I hI => .pi fun i => degree i I hI, fun r z => funext fun i => by
    rw [Finset.sum_apply]; exact expand i r z⟩

/-- Each monomial of a polynomial is a product of coins times a monomial in the ring elements. -/
theorem of_polynomial {F : Type} [CommRing F] [Fintype ι] {p : MvPolynomial (ι ⊕ Fin ℓ) F} (h : p.totalDegree ≤ d) :
    TotalDegreeLE (fun x : (ι → F) × (Fin ℓ → Bool) =>
      MvPolynomial.eval (Sum.elim x.1 fun i => if x.2 i then 1 else 0) p) d := by
  simp only [MvPolynomial.eval_eq']
  refine sum fun s hs => ?_
  have total := (MvPolynomial.le_totalDegree hs).trans h
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type] at total
  have coins : #{j | s (.inr j) ≠ 0} ≤ ∑ j, s (.inr j) := by
    rw [card_filter]
    exact sum_le_sum fun j _ => by split_ifs <;> omega
  have elements : HasDegreeLE (fun r : ι → F => p.coeff s * ∏ i, r i ^ s (.inl i)) (∑ i, s (.inl i)) :=
    .const_mul _ (.prod fun i _ => by simpa using (hasDegreeLE_apply (R := F) i).pow (s (.inl i)))
  refine (term (I := {j | s (.inr j) ≠ 0}) (.of_polynomial elements) (by omega)).congr fun r z => ?_
  rw [nsmul_eq_mul, mul_comm, Fintype.prod_sum_type, mul_assoc, monomial, Nat.cast_prod, prod_filter]
  congr 2
  refine prod_congr rfl fun j _ => ?_
  by_cases zero : s (.inr j) = 0 <;> cases hz : z j <;> simp [zero, hz]

end TotalDegreeLE

/-! ## Kinds of dealers -/

namespace Scheme

variable {n : ℕ} {P : Scheme n} {F : Type} [CommRing F]

theorem HasDegree.mono : P.HasDegree d → d ≤ e → P.HasDegree e
  | ⟨G, H, degree⟩, h => ⟨G, H, fun s => (degree s).mono h⟩

theorem IsJointlyPolynomial.isPolynomial : P.IsJointlyPolynomial F d → P.IsPolynomial F d := by
  rintro ⟨secret, c, h⟩
  refine ⟨c, fun s i j => ?_⟩
  simpa using (h i j).comp_affine (w := fun r => r) (g := fun r k => k.elim (secret.symm s) r)
    fun | none => .const _ | some k => hasDegreeLE_apply k

theorem IsPolynomial.hasDegree : P.IsPolynomial F d → P.HasDegree d := by
  rintro ⟨c, h⟩
  let G := c.randomness.symm.addCommGroup
  let H (i : Fin n) := (c.share i).addCommGroup
  refine ⟨G, H, fun s => .pi fun i => ?_⟩
  convert (DegreeLE.pi fun j => .of_polynomial (h s i j)).comp c.randomness.symm.addEquiv.toAddMonoidHom
    (c.share i).addEquiv.symm.toAddMonoidHom using 2 with r
  show _ = (c.share i).symm (c.share i (P.deal s (c.randomness (c.randomness.symm r)) i))
  simp

theorem HasDegree.withCoins : P.HasDegree d → P.HasDegreeWithCoins d
  | ⟨G, H, degree⟩ => ⟨P.Randomness, G, 0, Equiv.prodUnique _ _, H, fun s => .of_degreeLE (degree s)⟩

end Scheme

theorem kinds_of_dealers : KindsOfDealers := fun _ _ _ _ _ => ⟨(·.isPolynomial), (·.hasDegree), (·.withCoins)⟩

theorem polynomials_in_coins : PolynomialsInCoins := by
  intro n d m ℓ length P F _ randomness share h
  choose p degree value using h
  let H (i : Fin n) := (share i).addCommGroup
  refine ⟨Fin m → F, inferInstance, ℓ, randomness, H, fun s => .pi fun i => ?_⟩
  exact ((TotalDegreeLE.pi fun j => .of_polynomial (degree s i j)).map (share i).addEquiv.symm.toAddMonoidHom).congr
    fun r z => (share i).symm_apply_eq.2 (funext fun j => (value s i j r z).symm)

end LowDegreeSharing
