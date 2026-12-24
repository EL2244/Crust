import PlainMinRank.BlowUp.Tiling

/-!
# The tensor blow-up (Lemma 8.3)

A grid of codewords with independent secrets is hidden by noise whose inner dimension is about the side of the grid, and not
its area. The cells of one class share inner coordinates. That creates cross terms, but each falls on a cell that the chain rule
has already dealt with.
-/

noncomputable section
namespace PlainMinRank
open Complexity

variable {Ω₀ Ω A K V V₁ V₂ H H' C : Type} [AddCommGroup A] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module F2 V] [Finite V]
  [AddCommGroup V₁] [AddCommGroup V₂] [Fintype H] [Fintype H'] [Fintype C] {𝒟 : Tests} {ε : ℝ}

/-- **Lemma 8.3(a).** Take a pad with a public part `σ`, whose noise is `B α β`. Each factor of the new noise is zero or an old
factor, at coins that are independent of `σ`. -/
theorem blowUp (tiling : Tiling H H' C) (B : V₁ →+ V₂ →+ V) {μ₀ : Law Ω₀} {μ : Law Ω} {σ : Ω₀ → A} (P : Ω₀ → K → V)
    (α : Ω₀ → Ω → V₁) (β : Ω₀ → Ω → V₂) (hP : AffineIn σ P) (cross : ∀ ω ω', AffineIn σ fun x => B (α x ω) (β x ω'))
    (pad : 𝒟.Pseudorandom ε (μ₀.prod ((unif (K → F2)).prod μ)) (fun p => σ p.1)
      fun p => codeword (P p.1) p.2.1 + B (α p.1 p.2.2) (β p.1 p.2.2)) :
    ∃ coins : Law ((H → C → Option Ω) × (H' → C → Option Ω)),
      𝒟.Pseudorandom ((Fintype.card H * Fintype.card H' : ℕ) * ε) ((μ₀.prod coins).prod (unif (K → Matrix H H' F2)))
        (fun p => σ p.1.1) fun p u u' => codeword (P p.1.1) (fun k => p.2 k u u') +
          ∑ c, B ((p.1.2.1 u c).elim 0 (α p.1.1)) ((p.1.2.2 u' c).elim 0 (β p.1.1)) := by
  classical
  -- Each cell has its own secret and coins. A row or column uses, for each class, the coins of its cell of that class.
  let inRow (u : H) := Function.partialInv (tiling.class_ u)
  let inColumn (u' : H') := Function.partialInv (tiling.class_ · u')
  have hRow (u c u') : inRow u c = some u' ↔ tiling.class_ u u' = c := (tiling.row u).isPartialInv u' c
  have hColumn (u' c u) : inColumn u' c = some u ↔ tiling.class_ u u' = c := (tiling.column u').isPartialInv u c
  let pick (w : H × H' → Ω) :=
    (fun u c => (inRow u c).map fun u' => w (u, u'), fun u' c => (inColumn u' c).map fun u => w (u, u'))
  let term (x : Ω₀) (w : H × H' → Ω) (q : H × H') (c : C) : V :=
    B (((pick w).1 q.1 c).elim 0 (α x)) (((pick w).2 q.2 c).elim 0 (β x))
  let level (q : H × H') := tiling.level q.1 q.2
  have affine_term (w q c) : AffineIn σ fun x => term x w q c := by
    simp only [term, pick]
    cases inRow q.1 c <;> cases inColumn q.2 c <;> first | exact cross _ _ | simpa using AffineIn.const (σ := σ) (0 : V)
  -- On its own level and above, the coins of a cell occur only in its own noise.
  have update_term (x w q ω j c) (above : level q ≤ level j) : term x (Function.update w q ω) j c =
      if j = q ∧ c = tiling.class_ q.1 q.2 then B (α x ω) (β x ω) else term x w j c := by
    simp only [term, pick]
    split_ifs with own
    · simp [own.1, own.2, (hRow _ _ _).2 rfl, (hColumn q.2 _ q.1).2 rfl]
    rcases row : inRow j.1 c with _ | u₁
    · simp
    rcases column : inColumn j.2 c with _ | u₂
    · simp
    rw [hRow] at row
    rw [hColumn] at column
    have ne : (j.1, u₁) ≠ q ∧ (u₂, j.2) ≠ q := by
      rcases tiling.cross (row.trans column.symm) with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
      · constructor <;> rintro rfl <;> exact own ⟨rfl, row.symm⟩
      · constructor <;> rintro rfl <;> simp only [level] at above <;> omega
    simp [Function.update_of_ne ne.1, Function.update_of_ne ne.2]
  let cell (x : Ω₀) (w : H × H' → (K → F2) × Ω) (q : H × H') : V :=
    codeword (P x) (w q).1 + ∑ c, term x (fun q => (w q).2) q c
  have cells : 𝒟.Pseudorandom (Fintype.card (H × H') * ε) (μ₀.prod (((unif (K → F2)).prod μ).iid (H × H')))
      (fun p => σ p.1) fun p => cell p.1 p.2 := by
    refine .chain level fun q => ?_
    rw [Law.iid, ← Law.pi_resample_one _ q]
    refine .bind_right _ fun w _ => ?_
    let rest (x : Ω₀) (j : H × H') : V := (if j = q then 0 else codeword (P x) (w j).1) +
      ∑ c, if j = q ∧ c = tiling.class_ q.1 q.2 then 0 else term x (fun q => (w q).2) j c
    have hrest : AffineIn σ rest :=
      .pi fun j => .add (by affine) (.sum _ fun c => .ite _ (fun _ => .const 0) fun _ => affine_term (fun q => (w q).2) j c)
    refine pad.link (fun p => cell p.1 (Function.update w q p.2)) level q (fun p => rest p.1) (fun p j above => ?_)
      (hrest.comap _) (.refl _)
    have : (fun j => (Function.update w q p.2 j).2) = Function.update (fun j => (w j).2) q p.2.2 :=
      funext fun j => by by_cases e : j = q <;> simp [e]
    simp only [cell, rest, this, update_term _ _ _ _ _ _ above]
    by_cases e : j = q
    · simp only [e, true_and, ite_true, Function.update_self, zero_add, add_assoc, add_right_inj]
      conv_rhs => rw [← Fintype.sum_ite_eq' (tiling.class_ q.1 q.2) fun _ => B (α p.1 p.2.2) (β p.1 p.2.2)]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    · simp [e]
  refine ⟨(μ.iid (H × H')).map pick, ?_⟩
  rw [Fintype.card_prod] at cells
  refine (cells.image (.mk' Function.curry fun _ _ => rfl) fun T => ⟨Function.uncurry T, rfl⟩).of_eq ?_
  rw [Law.iid, Law.iid, Law.pi_prod, ← unif_pi]
  have secrets : (law fun (U : K → Matrix H H' F2) (q : H × H') k => U k q.1 q.2) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun s k u u' => s (u, u') k, fun _ => rfl, fun _ => rfl⟩)
  rw [← secrets]
  same_law
  rfl

/-- **Lemma 8.3(b).** For a product pad, the new factors are independent of the public elements. -/
theorem Tests.Hides.blowUp (tiling : Tiling H H' C) (B : V₁ →+ V₂ →+ V) {ρ : Law (K → V)} {ν : Law V}
    (pad : 𝒟.Hides ε ρ ν) (noise : ∀ E ∈ ν.support, ∃ α β, E = B α β) :
    ∃ factors : Law ((H → C → V₁) × (H' → C → V₂)),
      𝒟.Pseudorandom ((Fintype.card H * Fintype.card H' : ℕ) * ε) ((ρ.prod factors).prod (unif (K → Matrix H H' F2)))
        (fun p => p.1.1) fun p u u' => codeword p.1.1 (fun k => p.2 k u u') + ∑ c, B (p.1.2.1 u c) (p.1.2.2 u' c) := by
  have (E : V) : ∃ α β, E ∈ ν.support → E = B α β := by
    by_cases h : E ∈ ν.support
    · simpa [h] using noise E h
    · simp [h]
  choose α β eq using this
  obtain ⟨coins, h⟩ := PlainMinRank.blowUp (μ₀ := ρ) (μ := ν) (σ := fun P => P) tiling B (fun P => P) (fun _ => α) (fun _ => β)
    (.refl _) (fun _ _ => .const _) (Tests.Pseudorandom.congr pad (fun _ _ => rfl) fun x hx => by
      rw [← eq _ (Law.mem_support_prod.1 (Law.mem_support_prod.1 hx).2).2])
  exact ⟨coins.map fun w => (fun u c => (w.1 u c).elim 0 α, fun u' c => (w.2 u' c).elim 0 β), h⟩

end PlainMinRank
