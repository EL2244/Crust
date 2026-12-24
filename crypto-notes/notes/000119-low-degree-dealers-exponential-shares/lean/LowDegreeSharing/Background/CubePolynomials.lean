import Mathlib

/-!
# Polynomials in bits, with coefficients in an abelian group
-/

namespace LowDegreeSharing

open Finset

/-- The number of subsets of an `m`-set that have at most `d` elements. -/
def chooseAtMost (m d : ℕ) : ℕ := ∑ j ∈ range (d + 1), m.choose j

theorem lt_chooseAtMost (m : ℕ) {d : ℕ} (hd : 1 ≤ d) : m < chooseAtMost m d :=
  calc m < ∑ j ∈ range 2, m.choose j := by simp [sum_range_succ]
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))

variable {ι κ H H' : Type} {d e : ℕ}

theorem card_small_subsets [Fintype ι] : #{I : Finset ι | #I ≤ d} = chooseAtMost (Fintype.card ι) d := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (d + 1)) fun I hI => by
    simpa [Nat.lt_succ_iff] using hI]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext I
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, mem_range] at hj ⊢
  omega

/-- The product of the bits in `I`, read as integers. -/
def monomial (I : Finset ι) (u : ι → Bool) : ℕ := ∏ i ∈ I, (u i).toNat

theorem monomial_insert [DecidableEq ι] (i : ι) (I : Finset ι) (u : ι → Bool) :
    monomial (insert i I) u = (u i).toNat * monomial I u := by
  by_cases h : i ∈ I
  · rw [insert_eq_of_mem h, monomial, ← mul_prod_erase _ _ h]
    cases u i <;> simp
  · exact prod_insert h

variable [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {f g : (ι → Bool) → H}

/-- `f` is a polynomial of degree at most `d` in the bits of its argument, with coefficients in `H`. -/
def IsCubePolynomial (f : (ι → Bool) → H) (d : ℕ) : Prop :=
  ∃ c : Finset ι → H, ∀ u, f u = ∑ I : Finset ι with #I ≤ d, monomial I u • c I

/-- A polynomial is described by its coefficients. -/
theorem card_cubePolynomials [Finite H] :
    Nat.card {f : (ι → Bool) → H // IsCubePolynomial f d} ≤ Nat.card H ^ chooseAtMost (Fintype.card ι) d := by
  choose c hc using fun f : {f : (ι → Bool) → H // IsCubePolynomial f d} => f.2
  refine (Nat.card_le_card_of_injective (fun f (I : ({I | #I ≤ d} : Finset (Finset ι))) => c f I) ?_).trans_eq ?_
  · intro f g same
    ext u
    rw [hc, hc]
    exact sum_congr rfl fun I hI => congrArg _ (congrFun same ⟨I, hI⟩)
  · rw [Nat.card_fun, Nat.card_eq_finsetCard, card_small_subsets]

namespace IsCubePolynomial

theorem congr (hf : IsCubePolynomial f d) (h : ∀ u, f u = g u) : IsCubePolynomial g d := funext h ▸ hf

theorem term {I : Finset ι} (hI : #I ≤ d) (a : H) : IsCubePolynomial (fun u => monomial I u • a) d := by
  classical
  refine ⟨fun J => if J = I then a else 0, fun u => ?_⟩
  rw [sum_eq_single_of_mem I (by simpa using hI) fun J _ hJ => by simp [hJ]]
  simp

theorem const (a : H) : IsCubePolynomial (fun _ : ι → Bool => a) d :=
  (term (I := ∅) (Nat.zero_le d) a).congr fun u => by simp [monomial]

theorem add : IsCubePolynomial f d → IsCubePolynomial g d → IsCubePolynomial (fun u => f u + g u) d
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun u => by simp [ha, hb, sum_add_distrib]⟩

theorem sum {s : Finset κ} {f : κ → (ι → Bool) → H} (h : ∀ k ∈ s, IsCubePolynomial (f k) d) :
    IsCubePolynomial (fun u => ∑ k ∈ s, f k u) d :=
  sum_fn s f ▸ sum_induction f (IsCubePolynomial · d) (fun _ _ => add) (const 0) h

theorem mono (hf : IsCubePolynomial f d) (h : d ≤ e) : IsCubePolynomial f e := by
  obtain ⟨c, hc⟩ := hf
  exact (sum fun I hI => term ((mem_filter.1 hI).2.trans h) (c I)).congr fun u => (hc u).symm

theorem map (φ : H →+ H') : IsCubePolynomial f d → IsCubePolynomial (fun u => φ (f u)) d
  | ⟨c, hc⟩ => ⟨fun I => φ (c I), fun u => by simp only [hc, map_sum, map_nsmul]⟩

/-- Multiplying by a bit raises the degree by at most one. -/
theorem bit_smul (hf : IsCubePolynomial f d) (i : ι) : IsCubePolynomial (fun u => (u i).toNat • f u) (d + 1) := by
  classical
  obtain ⟨c, hc⟩ := hf
  simp only [hc, smul_sum, smul_smul, ← monomial_insert]
  exact sum fun I hI => term ((card_insert_le i I).trans (Nat.succ_le_succ (mem_filter.1 hI).2)) (c I)

/-- So does multiplying by a bit or its negation. -/
theorem literal_smul (hf : IsCubePolynomial f d) (i : ι) :
    ∀ b, IsCubePolynomial (fun u => (xor (u i) b).toNat • f u) (d + 1)
  | false => by simpa using hf.bit_smul i
  | true => ((hf.mono d.le_succ).add ((hf.bit_smul i).map (-AddMonoidHom.id H))).congr fun u => by
    cases u i <;> simp

theorem literals_smul (hf : IsCubePolynomial f d) (J : Finset κ) (i : κ → ι) (b : κ → Bool) :
    IsCubePolynomial (fun u => monomial J (fun j => xor (u (i j)) (b j)) • f u) (d + #J) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa [monomial] using hf
  | insert j J hj ih =>
    simp only [monomial_insert, mul_smul, card_insert_of_notMem hj]
    exact ih.literal_smul (i j) (b j)

/-- Renaming the variables keeps the degree. -/
theorem rename [Fintype κ] (hf : IsCubePolynomial f d) (e : ι → κ) :
    IsCubePolynomial (fun u : κ → Bool => f fun i => u (e i)) d := by
  obtain ⟨c, hc⟩ := hf
  simp only [hc]
  refine sum fun I hI => mono ?_ (mem_filter.1 hI).2
  simpa using (const (d := 0) (c I)).literals_smul I e fun _ => false

end IsCubePolynomial

end LowDegreeSharing
