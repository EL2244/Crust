import PlainMinRank.Decomposition.Narrow
import PlainMinRank.BlowUp
import PlainMinRank.Garbling

/-!
# Narrow noise under garbling and blow-up (Steps 2 and 3 of Proposition 10.1)

Narrow noise is a bilinear function of its factors, so both tools apply to it.
-/

noncomputable section
namespace PlainMinRank
open Complexity

variable {H H' : Type} {𝒟 : Tests} {ε ε' : ℝ} {n K K' r r' : ℕ}

/-- One term of rank one at each cut. -/
def cutProduct (n : ℕ) :
    (Fin (n + 1) → Fin (2 ^ n) → H → F2) →+ (Fin (n + 1) → Fin (2 ^ n) → H' → F2) →+ (Fin (2 ^ n) → Matrix H H' F2) :=
  .mk' (fun α => .mk' (fun β θ => .of fun x y =>
      ∑ c : Fin (n + 1), α c ⟨θ % 2 ^ c.1, (Nat.mod_le _ _).trans_lt θ.2⟩ x *
        β c ⟨θ / 2 ^ c.1, (Nat.div_le_self _ _).trans_lt θ.2⟩ y)
    fun _ _ => by ext; simp [mul_add, Finset.sum_add_distrib]) fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib]

theorem cutProduct_apply (α β θ) (x : H) (y : H') : cutProduct n α β θ x y =
    ∑ c : Fin (n + 1), α c ⟨θ % 2 ^ c.1, (Nat.mod_le _ _).trans_lt θ.2⟩ x *
        β c ⟨θ / 2 ^ c.1, (Nat.div_le_self _ _).trans_lt θ.2⟩ y :=
  rfl

/-- Narrow noise of rank `r` is a sum of `r` such products. -/
theorem narrow_eq_products : (narrow Fin.val n r : Set (Fin (2 ^ n) → Matrix H H' F2)) = products (cutProduct n) r := by
  refine Set.ext fun T => ⟨?_, ?_⟩
  · rintro ⟨E, factors, rfl⟩
    choose L R h using fun c => (factors c).exists_factors
    refine ⟨fun i c a x => L c a x i, fun i c b y => R c b i y, ?_⟩
    ext θ x y
    simp only [Finset.sum_range, Finset.sum_apply, Matrix.sum_apply, h, Matrix.mul_apply, cutProduct_apply]
    exact Finset.sum_comm
  · rintro ⟨α, β, rfl⟩
    refine ⟨_, fun c => ⟨Fin r, inferInstance, fun a => .of fun x i => α i (.ofNat _ c) (.ofNat _ a) x,
      fun b => .of fun i y => β i (.ofNat _ c) (.ofNat _ b) y, by simp, fun _ => rfl⟩, ?_⟩
    ext θ x y
    simp only [Finset.sum_range, Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply, cutProduct_apply, Matrix.of_apply,
      Fin.ofNat, Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt θ.2),
      Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt θ.2)]
    exact Finset.sum_comm

/-- **Step 2.** Garble two pads with narrow noise: a short one for the inputs, and one with much less noise for the gates. In the
result the public tensors, the secret and the noise are independent. -/
theorem Tests.Hint.narrow_productPad {M g k k' G d w w' : ℕ} (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G)
    (input : 𝒟.Pad (V := Fin (2 ^ n) → Mat d d) ε k (narrow Fin.val n w))
    (gate : 𝒟.Pad (V := Fin (2 ^ n) → Mat d d) ε k' (narrow Fin.val n w')) (length : M + G + G * k' ≤ K)
    (rank : M * w + G * w' ≤ r) (loss : (2 * (M + G) + 1 : ℕ) * ε ≤ ε') :
    ∃ K' ≤ K, 𝒟.ProductPad (V := Fin (2 ^ n) → Mat d d) ε' K' (narrow Fin.val n r) := by
  rw [narrow_eq_products] at input gate ⊢
  obtain ⟨elements, noise, thin, garbled⟩ := hint.productPad gates input gate
  exact ⟨_, length, elements, noise, fun E hE => products_mono _ rank (thin E hE), Tests.Pseudorandom.mono garbled loss⟩

/-- The rule (Uniform-secret), when the coefficients are public and the elements that they combine are the secret. -/
theorem Tests.Pseudorandom.fresh_elements {Ω X ι V : Type} [Finite X] [Fintype ι] [AddCommGroup V] [Module F2 V] [Finite V]
    {μ : Law Ω} {Γ : Ω → X → ι → F2} {Y : Ω → X → V} (h : 𝒟.Pseudorandom ε μ Γ Y) (E : Ω → X → V)
    (eq : ∀ ω, ∃ U, ∀ x, Y ω x = codeword U (Γ ω x) + E ω x) :
    𝒟.Pseudorandom ε (μ.prod (unif (ι → V))) (fun p => Γ p.1) fun p x => codeword p.2 (Γ p.1 x) + E p.1 x := by
  choose U eq using eq
  have shifted : 𝒟.Pseudorandom ε (μ.prod (unif (ι → V))) (fun p => Γ p.1)
      fun p x => codeword (U p.1 + p.2) (Γ p.1 x) + E p.1 x :=
    .fix_right fun U' _ => h.add (fun ω x => codeword U' (Γ ω x)) fun ω => funext fun x => by
      simp only [Pi.add_apply, eq, codeword_add_left, add_right_comm]
  refine shifted.of_eq ?_
  to_expectations
  rename_i φ
  exact μ.ex_congr fun ω => (ex_unif_comp (law_add_left (U ω)) fun U => φ (Γ ω, fun x => codeword U (Γ ω x) + E ω x)).symm

/-- A sum of `r` products is bilinear in the two lists of factors. -/
theorem exists_sum_of_products {V₁ V₂ V : Type} [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V] (b : V₁ →+ V₂ →+ V)
    (r : ℕ) : ∃ B : (Fin r → V₁) →+ (Fin r → V₂) →+ V, ∀ α β, B α β = ∑ i, b (α i) (β i) :=
  ⟨.mk' (fun α => .mk' (fun β => ∑ i, b (α i) (β i)) (by simp [Finset.sum_add_distrib]))
    fun _ _ => AddMonoidHom.ext fun _ => by simp [Finset.sum_add_distrib], fun _ _ => rfl⟩

section Grid
variable {X : Type} {h d C : ℕ}

/-- A grid of families, as one family of larger matrices. -/
def flattenGrid : (Fin h → Fin h → X → Mat d d) →+ (X → Mat (h * d) (h * d)) :=
  .mk' (fun T θ => .of fun i j => T i.divNat j.divNat θ i.modNat j.modNat) fun _ _ => rfl

theorem flattenGrid_apply (T : Fin h → Fin h → X → Mat d d) (θ i j) :
    flattenGrid T θ i j = T i.divNat j.divNat θ i.modNat j.modNat := rfl

theorem flattenGrid_surjective : Function.Surjective (flattenGrid (X := X) (h := h) (d := d)) := fun T =>
  ⟨fun u u' θ => .of fun x y => T θ (finProdFinEquiv (u, x)) (finProdFinEquiv (u', y)), funext fun θ => Matrix.ext fun i j =>
    congrArg₂ (fun i j => T θ i j) (finProdFinEquiv.apply_symm_apply i) (finProdFinEquiv.apply_symm_apply j)⟩

/-- A grid of codewords is a codeword with the roles exchanged: its coefficients are the entries of the public matrices. -/
theorem flattenGrid_codeword (P : Fin K → X → Mat d d) (U : Fin K → Mat h h) (θ : X) :
    flattenGrid (fun u u' => codeword P fun k => U k u u') θ =
      codeword (fun k : Fin K × Fin d × Fin d => .of fun i j : Fin (h * d) =>
        if k.2 = (i.modNat, j.modNat) then U k.1 i.divNat j.divNat else 0) fun k => P k.1 θ k.2.1 k.2.2 := by
  ext i j
  simp only [flattenGrid_apply, codeword, Finset.sum_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_comm (U k i.divNat j.divNat) (P k θ i.modNat j.modNat)

/-- The noise of the blow-up is narrow: each row of cells shares its left factors, and each column its right factors. -/
theorem flattenGrid_mem_narrow (α β : Fin h → Fin C → Fin r → Fin (n + 1) → Fin (2 ^ n) → Fin d → F2) :
    flattenGrid (fun u u' => ∑ c, ∑ i, cutProduct n (α u c i) (β u' c i)) ∈ narrow Fin.val n (C * r) := by
  rw [narrow_eq_products]
  refine Set.mem_of_eq_of_mem ?_ (sum_mem_products (ι := Fin C × Fin r) (cutProduct n)
    (fun t c a (i : Fin (h * d)) => α i.divNat t.1 t.2 c a i.modNat)
    (fun t c b (j : Fin (h * d)) => β j.divNat t.1 t.2 c b j.modNat) (by simp))
  ext θ i j
  simp only [flattenGrid_apply, Fintype.sum_prod_type, Finset.sum_apply, Matrix.sum_apply, cutProduct_apply]

/-- **Step 3.** The blow-up of a product pad with narrow noise is a decomposition. The entries of the public matrices become the
public coefficients. -/
theorem Tests.ProductPad.decomposition (pad : 𝒟.ProductPad (V := Fin (2 ^ n) → Mat d d) ε K (narrow Fin.val n r))
    (tiling : HasTiling h C) : 𝒟.Decomposition ((h * h : ℕ) * ε) n (h * d) (K * (d * d)) (C * r) := by
  obtain ⟨ρ, ν, small, hides⟩ := pad
  obtain ⟨tiling⟩ := tiling
  obtain ⟨B, eq⟩ := exists_sum_of_products (cutProduct (H := Fin d) (H' := Fin d) n) r
  rw [narrow_eq_products] at small
  obtain ⟨factors, grid⟩ := hides.blowUp tiling B fun E hE => by simp only [eq]; exact small E hE
  simp only [eq, Fintype.card_fin] at grid
  let Γ (P : Fin K → Fin (2 ^ n) → Mat d d) (θ) (k : Fin K × Fin d × Fin d) := P k.1 θ k.2.1 k.2.2
  have flat := (grid.image flattenGrid flattenGrid_surjective).given ((AffineIn.refl _).additive Γ fun _ _ => rfl)
  have fresh := flat.fresh_elements (fun p => flattenGrid fun u u' => ∑ c, ∑ i, cutProduct n (p.1.2.1 u c i) (p.1.2.2 u' c i))
    fun p => ⟨_, fun θ => congrArg (· + flattenGrid (fun u u' => ∑ c, ∑ i, cutProduct n (p.1.2.1 u c i) (p.1.2.2 u' c i)) θ)
      (flattenGrid_codeword p.1.1 p.2 θ)⟩
  refine ⟨_, inferInstance, ρ.map Γ, factors.map fun f => flattenGrid fun u u' => ∑ c, ∑ i, cutProduct n (f.1 u c i) (f.2 u' c i),
    by simp, fun E hE => ?_, fresh.of_eq (by same_law)⟩
  obtain ⟨f, -, rfl⟩ := Law.mem_support_map.1 hE
  exact flattenGrid_mem_narrow _ _

end Grid

theorem Tests.Decomposition.mono {D : ℕ} (h : 𝒟.Decomposition ε n D K r) (hε : ε ≤ ε') (hK : K ≤ K') (hr : r ≤ r') :
    𝒟.Decomposition ε' n D K' r' :=
  let ⟨ι, _, ρ, ν, card, small, h⟩ := h
  ⟨ι, _, ρ, ν, card.trans hK, fun E hE => narrow_mono hr (small E hE), h.mono hε⟩

end PlainMinRank
