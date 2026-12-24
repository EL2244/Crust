import ClosedFormWeights
open Finset Polynomial
namespace AesProofSig.Lay
variable {S L P ι X Rw Y Dd Sp G : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Rw] [DecidableEq Rw] [Fintype Y] [Fintype Dd]
  [DecidableEq Dd] [Fintype Sp] {n κ a m q n1 n2 η l l' : ℕ}
/-- The weights that Ver uses (Pub.wt) are those of fmt_weights (Lay.g). -/
theorem wt_g (z : Lay S L ι X Rw Y Dd Sp κ a m q (n1 + 1) n2) (e : Fin n ≃ Rw ⊕ Bool × Dd) (x : P → S) (d cf)
    (k : Coins S L P X Rw Dd κ a m (n1 + 1) n2 η l) (g : G) (J : Fin l' ↪ P) (ε) :
    let k' : CoinsR L P X G a m n1 n2 l' := ⟨g, (k.τ1, k.τ2), k.r, k.c, k.χ, k.δ1, Sum.elim k.θ k.θ', k.δ2, J⟩
    ((z.toPub e x d cf).f0 k' ε).2 = (z.f0 k ε).2 ∧ (∀ t, ((z.toPub e x d cf).Gf k' t).2 = (z.G k t).2) ∧
    ∀ u, (z.toPub e x d cf).wt k' ε u = z.g k ε (rw e u.1) u.2 := by
  intro k'
  let pl : (Rw → Cube κ → L) →ₗ[L] Form L (Rows Rw Y Dd × Cube κ) := (LinearMap.inl L _ L).comp (pad0.comp ex0)
  have hp : ∀ w, pad w = pl w := fun _ => rfl
  have hf : (z.toPub e x d cf).f0 k' ε = re (σ e) (z.f0 k ε) := by
    simp only [f0, fd, atr, kpw, hp, map_add, map_sub, map_sum, map_smul]; rfl
  have hG : ∀ t, (z.toPub e x d cf).Gf k' t = re (σ e) (z.G k t) := fun t => by
    simp only [Lay.G, fd, atr, map_add, map_sum, map_smul]; rfl
  have h1 : (z.toPub e x d cf).f1 k' ε = z.f1 k ε ∘ σ e := by
    unfold Pub.f1; rw [hf]
    refine congrArg₂ (· + ·) (dC_re (σ e) (n1 + 1) z.φ k.δ1 (z.f0 k ε).1) ?_
    funext u i
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hG, Pi.add_apply, Finset.sum_apply, Function.comp]; rfl
  refine ⟨by rw [hf]; rfl, fun t => by rw [hG]; rfl, fun u => ?_⟩
  show dC n2 ((z.φ ^ 2 ^ n1) ^ 2) k.δ2 ((z.toPub e x d cf).f1 k' ε) u 0 = _
  rw [h1, dC_re, Lay.g, pow_succ 2, pow_mul]; rfl
end AesProofSig.Lay
#print axioms AesProofSig.Lay.wt_g
