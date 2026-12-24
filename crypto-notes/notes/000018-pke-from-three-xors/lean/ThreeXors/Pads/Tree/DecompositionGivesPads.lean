import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.Pads.Tree.SplittingLookupsAtNodes
import ThreeXors.ThinTables.Tables.PointAlongCut
import ThreeXors.ThinTables.Windows.DimensionByCountingTerms

/-! # From the two-part decomposition to pads

A pseudorandom lookup matrix whose entries have a two-part decomposition gives pads (`padSt`, a form of
Theorem 18.27). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Halving
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Pke.WeakPrfs Pke.WeakPrfs.Lin

/-- At each inner node, an array read from the matrix splits. Its entries are distinct entries of the matrix, so it is
pseudorandom, and the hybrid argument over the at most `2 ^ n` nodes gives pads. -/
theorem padSt (NS : Halving.SplitsAtAnyCut) (GS : Halving.LookupsHaveTwoPartForm) : Halving.DecompositionGivesPads := by
  intro Lt Pl _ _ _ _ n g u cost terms t' K b La e B L L' pl g2 hu c2 c3 c1 l3 c4 c5 sc
    ⟨lam, ν, ptr, lab, Φ, Sd, hν, prf⟩ room τ floor ka k m h h6 hk
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  refine ⟨lam, fun {C} label col d hd => ?_⟩
  -- An index of the array has 8 ℓ ≤ n bits, so it fits into one half of a row.
  have short := h.short
  have uk : u ≤ k * u := Nat.le_mul_of_pos_left _ hk
  obtain ⟨ι⟩ : Nonempty (Fin (4 * (k * u)) ⊕ Fin (4 * (k * u)) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let addr (al be : V (4 * (k * u))) : V n := Function.extend ι (Sum.elim al be) 0
  -- Every inner node splits its array.
  have splits := Halving.lookups_split_at_node NS GS (u0 := u) (a := 8 * (k * u)) (t' := t') (K := K)
    (b := b) (La := La) (ν := ν) (e := e) (lam := lam) (Bq := B)
    floor label col h6.ge pl g2 hu h.wide c1 l3 c2 c3 c4 c5 hν (by omega) sc
    (A := V (4 * (k * u))) (B := V (4 * (k * u)))
    (by simp [← pow_add, show 4 * (k * u) + 4 * (k * u) = 8 * (k * u) by omega]) addr ptr lab Φ Sd
  -- Lemma 18.12 loses a factor of the number of nodes in the advantage.
  have inner : Fintype.card ((Shape.system floor label col).Inner d) ≤ 2 ^ n :=
    (Fintype.card_subtype_le _).trans (h.card_node.trans (pow (by omega)))
  refine ⟨_, (Keys.Fix.padTree_holds_of_isSplit (σ := Shape.system floor label col) (s := 2 ^ L') (ε := lv L')
    (size := Fintype.card (V lam) * (len (V lam) + 2 * len (Table (Fin n))))
    (A₀ := V (4 * (k * u))) (B₀ := V (4 * (k * u))) (fun ν₀ hν₀ D S => ?_) hd (by simp) (by simp)).mono le_rfl
      (pow (by omega))
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast inner) (by positivity)).trans (lossx (x := n) room))⟩
  obtain ⟨Z, P, Q, split⟩ := splits ν₀ hν₀ D S
  refine ⟨_, P, Q, ?_, split⟩
  -- The array is pseudorandom, since the row and the address determine its index and the point.
  have inj : Function.Injective fun q : (V (4 * (k * u)) × V (4 * (k * u))) × V n =>
      ((addr q.1.1 q.1.2, zeroOn (Z q.2) q.2), zeroOn (Z q.2)ᶜ q.2) := fun q q' h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have := Function.extend_injective ι.injective _ (congrArg Prod.fst h1)
    refine Prod.ext (Prod.ext (funext fun i => congrFun this (.inl i)) (funext fun i => congrFun this (.inr i))) ?_
    have h3 := congrArg Prod.snd h1
    dsimp only at h2 h3
    rw [← LocalGenerators.zeroOn_add_zeroOn_compl (Z q.2) q.2, h2, h3, LocalGenerators.zeroOn_add_zeroOn_compl]
  exact (prf.restrict inj).curry

end Pke.Halving
