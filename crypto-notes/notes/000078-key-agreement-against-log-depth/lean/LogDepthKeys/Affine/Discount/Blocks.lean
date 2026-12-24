import LogDepthKeys.Affine.Codes
import LogDepthKeys.Affine.Discount.Rates

/-!
# Many blocks of variables (the step "All blocks" of Lemma 11.2)

For one block of variables the discount starts only at a batch that is far larger than the cube. With many blocks we sum
over one block at a time. Their cubes multiply and so do their rates, but the factor by which the batch must exceed the
cube stays the same. With enough blocks it no longer matters. Each block adds one product of matrices to the depth of
the weights.
-/

noncomputable section

namespace LogDepthKeys.Discount

open Complexity Finset

variable {K Γ Γ' : Type} [Field K] [Fintype K] [Fintype Γ] [Fintype Γ'] {𝒞 : Code K Γ} {𝒞' : Code K Γ'} {χ : K →+ F2}
  {w D ρ ρ' P d d' n q b : ℕ}

/-- Take `P` labels of a bit of the sum for each point of the cube. They can be replaced by `ρ P` labels of each bit of
each entry, with weights of depth `d`. There are also at most `ρ` subcubes. -/
structure Spreads (𝒞 : Code K Γ) (χ : K →+ F2) (D ρ P d : ℕ) : Prop where
  cover : 𝒞.Covers ρ
  labels : ∀ (Y : Type) (G : Y → Γ → K) (γ : K), (∀ y, G y ∈ 𝒞.degree D) →
    Weighted (Set.range (valueBits χ G)) d (fun (_ : Fin (P * #𝒞.cube)) y => χ (γ * ∑ c ∈ 𝒞.cube, G y c))
      fun p : Fin (ρ * P) × K × Γ => valueBits χ G p.2

namespace Spreads

/-- With no variables, the sum is the only entry. -/
theorem point : Spreads (Code.point K) χ D 1 P d where
  cover := ⟨fun _ => id, fun _ _ _ => id, fun x => ⟨0, x, mem_univ x, rfl⟩⟩
  labels Y G γ _ := Weighted.refl.pad
    ⟨fun i => (i.cast (by simp [Code.point]), γ, ()), fun _ _ h => Fin.ext (congrArg (·.1.val) h)⟩ (.refl _)
    (fun _ => funext fun y => congrArg (fun v => χ (γ * v)) (Fintype.sum_unique (G y)).symm) fun _ => rfl

/-- Several batches side by side. -/
theorem mul (h : Spreads 𝒞 χ D ρ P d) (n : ℕ) : Spreads 𝒞 χ D ρ (n * P) d where
  cover := h.cover
  labels Y G γ hG := by
    have old : Fin n × Fin (P * #𝒞.cube) ≃ Fin (n * P * #𝒞.cube) := finProdFinEquiv.trans (finCongr (by ring))
    have new : Fin n × Fin (ρ * P) ≃ Fin (ρ * (n * P)) := finProdFinEquiv.trans (finCongr (by ring))
    exact (Weighted.pi fun _ : Fin n => h.labels Y G γ hG).pad old.symm.toEmbedding
      ((Equiv.prodAssoc _ _ _).symm.trans (new.prodCongr (.refl _))).toEmbedding (fun _ => rfl) fun _ => rfl

/-- Two blocks of variables: the rates multiply, and `P` stays the same. -/
theorem prod (h : Spreads 𝒞 χ D ρ P d) (h' : Spreads 𝒞' χ D ρ' P d') (few : ρ * P * Fintype.card (K × Γ) ≤ 2 ^ n)
    (cube : #𝒞'.cube ≤ 2 ^ q) (hd : q + d ≤ d') :
    Spreads (𝒞.prod 𝒞') χ D (Fintype.card K * ρ * ρ') P (d' + 1 + (q + n)) where
  cover := (h.cover.prod h'.cover).mono (Nat.mul_le_mul_right ρ' (Nat.le_mul_of_pos_left ρ Fintype.card_pos))
  labels Y G γ hG := by
    let rowSums := valueBits χ fun y x => ∑ c ∈ 𝒞'.cube, G y (x, c)
    refine .trans (φ := fun p : (K × Γ) × Fin (ρ * P * #𝒞'.cube) => rowSums p.1) ?whole ?rows
      (le_of_eq_of_le (by simp only [Fintype.card_prod, Fintype.card_fin]; ring) (Size.mul cube few le_rfl))
    case whole =>
      -- Labels of the whole sum are replaced by labels of the sums over the second block,
      have shallow (p : K × Γ) : HasDepth (Set.range (valueBits χ G)) (0 + q) (rowSums p) :=
        (HasDepth.sum cube fun c _ => .input (Set.mem_range_self (p.1, p.2, c))).congr fun y => by
          simp only [rowSums, valueBits, mul_sum, map_sum]
      have first := (h.mul #𝒞'.cube).labels Y _ γ fun y => Code.partialSum_mem (hG y)
      exact (first.mono (Set.forall_mem_range.2 shallow) (by omega)).pad
        (finCongr (by rw [Code.prod_cube, card_product]; ring)).toEmbedding
        (((finCongr (by ring)).prodCongr (.refl _)).trans (.prodComm _ _)).toEmbedding
        (fun _ => by simp only [Code.prod_cube, sum_product]) fun _ => rfl
    case rows =>
      -- and those of each such sum by labels of its entries.
      have second := Weighted.pi (A := Set.range (valueBits χ G)) (d := d') fun p : K × Γ =>
        ((h'.mul ρ).labels Y _ p.1 fun y => (Code.mem_prod.1 (hG y)).2 p.2).mono (k := 0)
          (Set.forall_mem_range.2 fun p' => .input ⟨(p'.1, p.2, p'.2), rfl⟩) (by omega)
      have e : K × Fin (ρ' * (ρ * P)) ≃ Fin (Fintype.card K * ρ * ρ' * P) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin]; ring)
      refine second.pad (.refl _) ⟨fun ((γ, x), j, γ', x') => (e (γ, j), γ', x, x'), ?_⟩ (fun _ => rfl) fun _ => rfl
      rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨⟨_, _⟩, _, _, _⟩
      simp +contextual

/-- Any number `ω` of blocks. -/
theorem pow (h : Spreads 𝒞 χ D ρ P d) (few : ρ * P * Fintype.card (K × Γ) ≤ 2 ^ n) (block : #𝒞.cube = 2 ^ b) (ω : ℕ)
    (hq : ω * b ≤ q) : ∃ (Γ' : Type) (_ : Fintype Γ') (𝒞' : Code K Γ'),
      #𝒞'.cube = 2 ^ (ω * b) ∧ Spreads 𝒞' χ D ((Fintype.card K * ρ) ^ ω) P (q + d + ω * (1 + q + n)) := by
  induction ω with
  | zero => exact ⟨Unit, inferInstance, .point K, by simp [Code.point], point⟩
  | succ ω ih =>
    obtain ⟨Γ', _, 𝒞', cube, h'⟩ := ih (by linarith)
    refine ⟨Γ × Γ', inferInstance, 𝒞.prod 𝒞', by rw [Code.prod_cube, card_product, block, cube]; ring, ?_⟩
    convert h.prod h' few (Size.mono (b := q) cube.le (by linarith)) (by omega) using 1 <;> ring

/-- A batch of the size of the cube is padded by the factor `P`. -/
theorem hasDiscount (h : Spreads 𝒞 χ D ρ P d) (hP : 1 ≤ P) (hw : ρ * P ≤ 2 ^ w) (hK : Fintype.card K ≤ 2 ^ w)
    (hd : d ≤ w ^ 2) : 𝒞.HasDiscount χ D w where
  card_field := hK
  cover := h.cover.mono ((Nat.le_mul_of_pos_right ρ hP).trans hw)
  discount Y G hG :=
    ((h.labels Y G 1 hG).mono (k := 0) (fun _ => .input) (by omega)).pad
      (𝒞.cube.equivFin.toEmbedding.trans (Fin.castLEEmb (Nat.le_mul_of_pos_left _ hP)))
      ((Fin.castLEEmb hw).prodMap (.refl _)) (fun _ => by simp only [one_mul]) fun _ => rfl

end Spreads

end LogDepthKeys.Discount
