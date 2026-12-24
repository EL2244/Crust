import ThreeXors.IndependentFactors.Share.IdentityOfOneStep

/-! # One step hides the data

The second half of the proof of Theorem 20.18. Whichever side is chosen, the observer sees the shares with the sign + in
one branch of each left component, and those with the sign − in the other. The row F of that other branch looks uniform,
and hides the component (`Arrays.hides`). -/

noncomputable section

set_option synthInstance.maxSize 512

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- A uniform family indexed by a bit is a uniform pair, in either order. -/
theorem law_pair_bit {C : F2 → Type} [∀ t, Finite (C t)] [∀ t, Nonempty (C t)] (β : F2) :
    (law fun c : ∀ t, C t => (c β, c (β + 1))) = unif _ := by
  rcases F2.eq_zero_or_one β with rfl | rfl
  · exact law_bijective (piFinTwoEquiv C).bijective
  · exact law_bijective ((piFinTwoEquiv C).trans (Equiv.prodComm _ _)).bijective

variable {X : Type} [Fintype X] [DecidableEq X] {P : Pairs X} {Name Col Mask Cl : Type} [Fintype Name] [Fintype Col]
  [Fintype Mask] [Fintype Cl] {a : Arrays P Name Col Mask} {F : ∀ g, a.Factors g} {s : ℕ} {ε : ℝ}

namespace Arrays

/-- For one left component and the side `β`, the post looks uniform and the shares can be simulated. First replace the
branch `β + 1`, whose row F absorbs the rest of the post, and then the branch `β`. -/
theorem hides_component (good : a.Good) (h : ∀ g, (F g).Hide s ε) {d : P.Data} (hd : P.Valid d) (i : P.A) (β : F2) :
    (law fun c : ∀ t, (F (i, t)).Coins => (d.1 i + ∑ t, Factors.post (c t),
      Factors.prods (c β) (P.right d (P.orgA i)) true, Factors.prods (c (β + 1)) (P.right d (P.orgA i)) false))
      ≈[s, 2 * ε] law fun p : Bl (P.α i) × (F (i, β)).Ideal true × (F (i, β + 1)).Ideal false =>
        ((p.1 : Table X), Factors.ideal p.2.1, Factors.ideal p.2.2) := by
  have sum (φ : F2 → Table X) : ∑ t, φ t = φ β + φ (β + 1) := by
    rcases F2.eq_zero_or_one β with rfl | rfl
    exacts [F2.sum_univ φ, (F2.sum_univ φ).trans (add_comm _ _)]
  let b := P.right d (P.orgA i)
  -- Fix the coins of the branch `β` and replace the other branch. Its row F turns uniform and absorbs the rest of the
  -- post.
  have second : (law fun c : (F (i, β)).Coins × (F (i, β + 1)).Coins => (d.1 i + (Factors.post c.1 + Factors.post c.2),
      Factors.prods c.1 b true, Factors.prods c.2 b false)) ≈[s, ε]
      law fun p : (F (i, β)).Coins × Bl (P.α i) × (F (i, β + 1)).Ideal false =>
        ((p.2.1 : Table X), Factors.prods p.1 b true, Factors.ideal p.2.2) := Indist.law_prod fun c => by
    let δ : Bl (P.α i) := ⟨d.1 i + Factors.post c, add_mem (hd.1 i) (Factors.post_mem c good)⟩
    rw [← law_comp_fst fun _ => law_add_left δ]
    simp only [← add_assoc]
    exact ((h (i, β + 1)).prods_false (b := b)).map_shift
      (f := fun y => (d.1 i + Factors.post c + y.1, Factors.prods c b true, y.2)) (by fun_prop)
  -- The post no longer involves the branch `β`, so its shares can be replaced too.
  have first : (law fun p : (F (i, β)).Coins × Bl (P.α i) × (F (i, β + 1)).Ideal false =>
        ((p.2.1 : Table X), Factors.prods p.1 b true, Factors.ideal p.2.2)) ≈[s, ε]
      law fun p : (F (i, β)).Ideal true × Bl (P.α i) × (F (i, β + 1)).Ideal false =>
        ((p.2.1 : Table X), Factors.ideal p.1, Factors.ideal p.2.2) := Indist.law_prod' fun q =>
    ((h (i, β)).prods_true (right_mem good hd (i, β))).map_proj
      (f := fun y => ((q.1 : Table X), y, Factors.ideal q.2)) (by fun_prop)
  -- Chain the two hybrids.
  rw [two_mul, law_left_comm]
  simp only [sum]
  have both := second.trans first
  rw [law, ← law_pair_bit (C := fun t => (F (i, t)).Coins) β, law_map] at both
  exact both

/-- Puts the shares that the observer sees at their indices, and zero elsewhere. For each left component, `w` gives
those with the sign + and those with the sign −. -/
noncomputable def place (β : P.O → F2) (w : P.A → (Name ⊕ Col × a.T.Node → Fin 2 → Table X) ×
    (Name ⊕ Col × a.T.Node → Fin 2 → Table X)) : a.layer.J → Fin 2 → Table X :=
  a.layer.live β fun x => if (a.index x).2.1 then (w (a.index x).1.1).1 (a.index x).2.2
    else (w (a.index x).1.1).2 (a.index x).2.2

omit [Fintype X] in
/-- The shares on the side `β` are those with the sign + in the branch `β` and those with the sign − in the branch
`β + 1`. -/
theorem place_eq (β : P.O → F2) (u : (P.A × F2) → Bool → Name ⊕ Col × a.T.Node → Fin 2 → Table X) :
    place β (fun i => (u (i, β (P.orgA i)) true, u (i, β (P.orgA i) + 1) false)) =
      a.layer.live β fun x => u (a.index x).1 (a.index x).2.1 (a.index x).2.2 := by
  funext x
  simp only [place, Layer.live, layer_side, layer_org]
  obtain ⟨⟨i, t⟩, e, y⟩ := a.index x
  refine if_ctx_congr .rfl (fun live => ?_) fun _ => rfl
  cases e
  · obtain rfl : t = β (P.orgA i) + 1 := by rw [← live]; exact (add_add_cancel_right t 1).symm
    rfl
  · obtain rfl : t = β (P.orgA i) := (add_zero t).symm.trans live
    rfl

/-- Putting the shares in place is a projection, so it costs nothing. -/
theorem isProj_place (β : P.O → F2) : IsProj (place (a := a) β) := by
  unfold place Layer.live
  fun_prop

/-- The simulated shares of the whole step, for the sides `β`. -/
noncomputable def idealProd (β : P.O → F2)
    (ξ : ∀ i, (F (i, β (P.orgA i))).Ideal true × (F (i, β (P.orgA i) + 1)).Ideal false) : a.layer.J → Fin 2 → Table X :=
  place β fun i => (Factors.ideal (ξ i).1, Factors.ideal (ξ i).2)

omit [Fintype X] in
/-- The simulated shares are blind to the same windows as the real ones. -/
theorem idealProd_mem (β : P.O → F2) (ξ x n) : idealProd (F := F) β ξ x n ∈ Bl (a.layer.win x n) := by
  -- Extend the coins to both signs in every branch, so that `place_eq` applies.
  let q (g) : ∀ e, (F g).Ideal e
    | true => Function.update (β := fun t => (F (g.1, t)).Ideal true) (Classical.arbitrary _) _ (ξ g.1).1 g.2
    | false => Function.update (β := fun t => (F (g.1, t)).Ideal false) (Classical.arbitrary _) _ (ξ g.1).2 g.2
  have eq := place_eq β fun g e => Factors.ideal (q g e)
  simp only [q, Function.update_self] at eq
  rw [idealProd, eq, Layer.live]
  split_ifs
  exacts [prods_mem x _ (fun y => ((q _ _).2 y).2) n, zero_mem _]

/-- (Layer-private) for a step. The left components have independent coins, so Lemma 20.4(c) combines `hides_component`
over all of them. -/
theorem hides (good : a.Good) (h : ∀ g, (F g).Hide s ε) (cls : P.O → Cl) (β : P.O → F2) {d : P.Data}
    (hd : P.Valid d) : (law fun ω : Coins F => (P.classSum cls (post ω d), a.layer.live β (prod ω d)))
      ≈[s, 2 * Fintype.card P.A * ε] law fun p : (∀ c, P.classSpace cls c) × _ =>
        (fun c => (p.1 c : Table X), a.layer.live β (idealProd (F := F) β p.2)) := by
  -- Combine the left components by Lemma 20.4(c), and put the shares at their indices.
  have sums := Pairs.indist_classSum (cls := cls) (K := fun i => ∀ t, (F (i, t)).Coins)
    (K' := fun i => (F (i, β (P.orgA i))).Ideal true × (F (i, β (P.orgA i) + 1)).Ideal false)
    (v := fun i c => d.1 i + ∑ t, Factors.post (c t))
    (w := fun i c => (Factors.prods (c (β (P.orgA i))) (P.right d (P.orgA i)) true,
      Factors.prods (c (β (P.orgA i) + 1)) (P.right d (P.orgA i)) false))
    (w' := fun i p => (Factors.ideal p.1, Factors.ideal p.2)) fun i => hides_component good h hd i (β (P.orgA i))
  have main := sums.map_proj (f := fun y => (y.1, place β y.2))
    (.prodMk IsProj.id.fst ((isProj_place β).comp IsProj.id.snd))
  -- The two results are the ideal view and the real view.
  have live (ξ) : a.layer.live β (idealProd (F := F) β ξ) = idealProd β ξ := funext fun x => by
    simp +contextual only [idealProd, place, Layer.live, ite_eq_left]
  have real (ω : Coins F) : a.layer.live β (prod ω d) = _ :=
    (place_eq β fun g e => Factors.prods (ω g.1 g.2) (P.right d (P.orgA g.1)) e).symm
  simp only [law_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm _ (2 : ℝ)] at main
  simp only [live, real]
  exact main

end Arrays

end Pke.IndependentFactors
