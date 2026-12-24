import ThreeXors.Pads.Splitting.SplittingWithMovingWindows
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps

/-! # Splitting a two-part form

The identities in the proof of Proposition 18.25. On six segments there are moving windows at two scales, such that
every array of two-part forms splits into products at prescribed cuts plus leftovers (`nodeSt`). -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Finset Function Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators Pke.LocalGenerators.Nd

/-- The players' part is first rewritten with fewer factors, which leaves a leftover on the segment 3, and is then split
on the segments 0, 1 and 2. The referee's part is split on the segments 4 and 5. -/
theorem nodeSt : Halving.SplitsAtAnyCut := by
  intro X Key A B L Pl _ _ _ _ _ _ _ _ _ g La₁ La₂ a t cost terms Y G K col D₀ S players hg hu hY hG hAB h₁ h₃ h₂
  classical
  let e₁ : Fin (2 + 1) → Fin 6 := fun i => ⟨i, by omega⟩
  let e₂ : Fin (1 + 1) → Fin 6 := fun i => ⟨i + 4, by omega⟩
  have m₁ : StrictMono e₁ := fun _ _ h => h
  have m₂ : StrictMono e₂ := fun _ _ h => Nat.add_lt_add_right h 4
  have dis {i j : Fin 6} (h : i ≠ j) : Disjoint (G i) (G j) := hG h
  -- Theorem 18.17 on the segments 0, 1 and 2 gives a rule H with few windows.
  obtain ⟨H, hH, node₁⟩ := nodeMv (A := A) (B := B) (Pl := Pl) (La := La₁ + terms) (a := a) (t := t)
    Y (G 0 ∪ G 1) (fun i => G (e₁ i)) (fun i => K (e₁ i)) (fun i => col (e₁ i)) D₀ (fun j => S (.inl j)) (by omega)
    (fun i => hY _) (fun i i' ne => hG (m₁.injective.ne ne)) hAB
    (fun i => le_trans (by have := sum_Iio_le e₁ m₁ (fun i => #(G i)) i; gcongr)
      (h₁ (e₁ i) (show i.1 ≤ 2 by omega)))
    (fun d => by rw [Fin.exists_fin_two, mem_union]; rfl)
    hu
  -- Theorem 18.17 on the segments 4 and 5 gives the rule Z for the referee's part.
  obtain ⟨Z, hZ, node₂⟩ := nodeMv (A := A) (B := B) (Pl := Fin 2) (La := La₂) (a := a) (t := t)
    Y (G 4) (fun i => G (e₂ i)) (fun i => K (e₂ i)) (fun i => col (e₂ i)) D₀ (fun j => S (.inr j)) (by omega)
    (fun i => hY _) (fun i i' ne => hG (m₂.injective.ne ne)) hAB
    (fun i => le_trans (by have := sum_Iio_le e₂ m₂ (fun i => #(G i)) i; gcongr)
      (h₂ (e₂ i) (show 4 ≤ i.1 + 4 by omega)))
    (fun d => by rw [Fin.exists_fin_one]; rfl) (by simpa using hg)
  replace hH : IsRule (G 0 ∪ G 1) (G 2) H := hH
  replace hZ : IsRule (G 4) (G 5) Z := hZ
  have hRG : Disjoint (G 0 ∪ G 1) (G 2) := disjoint_union_left.2 ⟨dis (by decide), dis (by decide)⟩
  have hRP : Disjoint (G 0 ∪ G 1) (G 3) := disjoint_union_left.2 ⟨dis (by decide), dis (by decide)⟩
  -- Proposition 18.20 gives a rule on the segment 3 for each position of the windows H. These glue to the rule D.
  choose D hD hM using fun w : ↥(G 0 ∪ G 1) → F2 => players X (G 2) (G 3) (K 3) t (col 3)
    (fun j => H j (BiasedNoise.Node.overwrite (G 0 ∪ G 1) w 0)) (fun j => hH.subset j _) (hH.disjoint _)
    (dis (by decide)) h₃
  refine ⟨_, Z, .glue hD, hZ, fun T hT => ?_⟩
  choose h E W hh hE hW eq using hT
  -- Rewrite each product of the players' part with few factors.
  choose γ hγ near using fun al be k ι (w : ↥(G 0 ∪ G 1) → F2) =>
    hM w (fun l x => h al be k ι l (BiasedNoise.Node.overwrite (G 0 ∪ G 1) w x))
    fun l => (hh al be k ι l).overwrite (fun w => (hD w).reads l) hRG w
  -- Split the two parts, and put their products side by side.
  choose P₁ Q₁ hP₁ hQ₁ r₁ using fun k => node₁ ((Fin La₁ → F2) × Fin (2 ^ terms))
    (by simp [pow_add]) (fun al be p j x => γ al be k p.1 ((G 0 ∪ G 1).restrict x) p.2 j x)
    fun al be p j => hH.free_glue hRG (l := j) (g := fun w => γ al be k p.1 w p.2 j) fun w => hγ al be k p.1 w p.2 j
  choose P₂ Q₂ hP₂ hQ₂ r₂ using fun k => node₂ (Fin La₂ → F2) (by simp)
    (fun al be c l => if l = 0 then E al be k c else W al be k c) fun al be c l => by
      fin_cases l
      · exact hE al be k c
      · exact hW al be k c
  refine ⟨fun j al k => j.elim (fun j => P₁ k j al) fun j => P₂ k j al,
    fun j be k => j.elim (fun j => Q₁ k j be) fun j => Q₂ k j be, ?_, ?_, fun al be k => ?_⟩
  · rintro (j | j) al k
    exacts [hP₁ k j al, hP₂ k j al]
  · rintro (j | j) be k
    exacts [hQ₁ k j be, hQ₂ k j be]
  -- The leftovers come from the two splittings and from the rewriting.
  have r₃ := thin_le D₀ G col t (fun _ : Unit => 3) (Keys.Node.comp_zeroOn_mem_thin
    (sum_mem fun ι (_ : ι ∈ univ) => glue_mem_thin hRP fun w => near al be k ι w) D₀)
  have key (a b c p q : F2) : a + b + (p + q) = c + p + (b + q) + (a + c) := by
    revert a b c p q
    decide
  convert add_mem (add_mem (thin_le D₀ G col t e₁ (r₁ k al be)) (thin_le D₀ G col t e₂ (r₂ k al be))) r₃ using 1
  funext x
  rw [eq al be k]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Pi.add_apply, Finset.sum_apply, Finset.prod_apply,
    Pi.mul_apply, overwrite_restrict, sum_add_distrib, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, ite_true,
    one_ne_zero, ite_false]
  exact key _ _ _ _ _

end Pke.Halving
