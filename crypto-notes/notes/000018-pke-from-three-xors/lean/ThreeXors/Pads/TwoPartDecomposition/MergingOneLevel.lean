import ThreeXors.Pads.TwoPartDecomposition.ComposingMerges
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.Pads.TwoPartDecomposition.SeparatingTwoStrings

/-! # One digest for several teams

Lemma 17.14 (`level`). Maps for a referee and one team (`IsFRef`) give a digest for 2^j lists, each with a team of its
own. Its length grows only linearly with j. -/

open scoped Classical

noncomputable section
namespace Pke.Halving.Mg
open Finset Function Pke.NormalForm Pke.LocalGenerators Pke.LookupMatrices

/-- Lemma 17.14. The digest has the sum of the outputs of `B` for all teams, so that each team is masked by the others,
and `j + 1` weighted sums of outputs of `B'` for each place in a team. The coefficients are the monomials in `sm` and
`sm'`. -/
theorem level {I J K L L' : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    {B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)} {B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)} {ρ : ℕ}
    (hB : IsFRef ρ B B') (sm : Finset (Finset I)) (hs : ∀ E, #E ≤ ρ → E ∈ sm) (sm' : Finset (Finset J))
    (hs' : ∀ E, #E ≤ ρ → E ∈ sm') (j : ℕ) :
    FMT (V j) I (V j × K) J (L ⊕ K × Option (Fin j) × L') (V j × sm) sm' := by
  classical
  obtain ⟨co, ev, own, other⟩ := exists_theta j
  -- ug y g is the team of the list g. By bilinearity, the output of B' for a player of that team is a sum of terms β,
  -- one for each team h. The digest lists their weighted sums Z.
  let ug (y : V j × K → J → F2) (g : V j) : K × J → F2 := fun q => y (g, q.1) q.2
  let arg (x : V j → I → F2) (y : V j × K → J → F2) (g h : V j) : I ⊕ L → F2 :=
    if g = h then Sum.elim (x g) 0 else Sum.elim 0 (B (x h) (ug y h))
  let β (x : V j → I → F2) (y : V j × K → J → F2) (g h : V j) (i : K) : L' → F2 := B' (y (g, i)) (arg x y g h)
  let Z (x : V j → I → F2) (y : V j × K → J → F2) (i : K) (o : Option (Fin j)) : L' → F2 :=
    ∑ g, ∑ h, co g h o • β x y g h i
  refine ⟨fun x y => Sum.elim (∑ h, B (x h) (ug y h)) fun q => Z x y q.1 q.2.1 q.2.2,
    fun r x _ => monom r.2.1 (x r.1), fun _ r v => monom r.1 v, fun c Φ => ?_⟩
  -- For the list c, the other teams supply the masking strings w and w'.
  let w (x : V j → I → F2) (y : V j × K → J → F2) : L → F2 := ∑ h ∈ univ.erase c, B (x h) (ug y h)
  let w' (x : V j → I → F2) (y : V j × K → J → F2) (i : K) : L' → F2 :=
    ∑ g ∈ univ.erase c, ∑ h ∈ univ.erase c, (∑ o, ev c o * co g h o) • β x y g h i
  -- With the other teams s fixed, Φ is shared out between the referee and the players of the team c.
  let s (y : V j × K → J → F2) : V j × K → J → F2 := fun q => if q.1 = c then 0 else y q
  choose Φ₀ Φ₁ z₀ z₁ eq using fun s : V j × K → J → F2 =>
    hB fun t u => Φ t fun q => if q.1 = c then fun r => u (q.2, r) else s q
  refine ⟨fun r v y => if r.1 = c then
      Φ₀ (s y) r.2.1 (ug y c) (fun l => v (.inl l)) fun i => ∑ o, ev c o • fun l => v (.inr (i, o, l)) else 0,
    fun q r x y => if q.1 = c then
      Φ₁ (s y) q.2 r.1 (x c) (w x y) (w' x y) fun p => if p.1 = q.2 then 0 else ug y c p else 0,
    ?_, fun x y => ?_⟩
  -- The masking strings do not depend on the team c, so a player's function ignores that player's block.
  · rintro ⟨g, i⟩ r x y y' e
    by_cases hg : g = c
    · subst hg
      have off (h : V j) (hh : h ≠ g) (i' : K) : y (h, i') = y' (h, i') := e _ fun q => hh (Prod.mk.inj q).1
      have hu (h : V j) (hh : h ≠ g) : ug y h = ug y' h := funext fun q => by simp only [ug, off h hh]
      have e₁ : s y = s y' := funext fun q => by
        by_cases hq : q.1 = g
        · simp only [s, ite_eq_left hq]
        · simp only [s, ite_eq_right hq]; exact off q.1 hq q.2
      have e₂ : w x y = w x y' := sum_congr rfl fun h hh => by rw [hu h (ne_of_mem_erase hh)]
      have e₃ : w' x y = w' x y' := funext fun i' => sum_congr rfl fun g' hg' => sum_congr rfl fun h hh => by
        simp only [β, arg, off g' (ne_of_mem_erase hg'), hu h (ne_of_mem_erase hh)]
      have e₄ : (fun p : K × J => if p.1 = i then 0 else ug y g p) = fun p => if p.1 = i then 0 else ug y' g p :=
          funext fun p => by
        by_cases hp : p.1 = i
        · simp only [ite_eq_left hp]
        · simp only [ite_eq_right hp, ug]; rw [e _ fun q => hp (Prod.mk.inj q).2]
      simp only [ite_true, e₁, e₂, e₃, e₄]
    · simp only [ite_eq_right hg]
  -- The masked outputs can be read off the digest. This is where the two properties of the weights are used.
  · have e := eq (s y) (x c) (ug y c) (w x y) (w' x y)
    have e₁ : (fun q : V j × K => if q.1 = c then fun r => ug y c (q.2, r) else s y q) = y := funext fun q => by
      by_cases hq : q.1 = c
      · rw [ite_eq_left hq]; obtain ⟨g, i⟩ := q; cases hq; rfl
      · simp only [s, ite_eq_right hq]
    have e₂ : w x y + B (x c) (ug y c) = ∑ h, B (x h) (ug y h) := sum_erase_add _ _ (mem_univ c)
    have e₄ : ∑ h, arg x y c h = Sum.elim (x c) (w x y) := by
      rw [← sum_erase_add _ _ (mem_univ c)]
      have : ∑ h ∈ univ.erase c, arg x y c h = ∑ h ∈ univ.erase c, (Sum.elim 0 (B (x h) (ug y h)) : I ⊕ L → F2) :=
        sum_congr rfl fun h hh => ite_eq_right (ne_of_mem_erase hh).symm
      rw [this]
      funext q
      cases q <;> simp [arg, w, Finset.sum_apply]
    have e₃ (i : K) : w' x y i + B' (fun r => ug y c (i, r)) (Sum.elim (x c) (w x y)) = ∑ o, ev c o • Z x y i o := by
      have a : ∑ o, ev c o • Z x y i o = ∑ g, ∑ h, (∑ o, ev c o * co g h o) • β x y g h i := by
        simp only [Z, smul_sum, sum_smul, smul_smul]
        rw [sum_comm]
        exact sum_congr rfl fun g _ => sum_comm
      rw [a, ← sum_erase_add _ _ (mem_univ c)]
      refine congrArg₂ (· + ·) (sum_congr rfl fun g hg => ?_) ?_
      · rw [← sum_erase_add _ _ (mem_univ c), other c g (ne_of_mem_erase hg), zero_smul, add_zero]
      · simp only [own, one_smul, β]
        rw [← map_sum, e₄]
    beta_reduce at e ⊢
    rw [e₁, e₂, funext e₃] at e
    rw [e]
    -- In both sums only the terms of the list c are nonzero.
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_prod_type]
      refine ((sum_eq_single c (fun g _ hg => sum_eq_zero fun r _ => by simp only [ite_eq_right hg, mul_zero])
        (fun h => absurd (mem_univ c) h)).trans ?_).symm
      refine (sum_congr rfl fun r _ => by rw [ite_eq_left rfl]).trans ?_
      exact sum_small hs
        (fun E => monom E (x c) * Φ₀ (s y) E (ug y c) (∑ h, B (x h) (ug y h)) fun i => ∑ o, ev c o • Z x y i o)
        fun E hE => by rw [z₀ _ E hE]; exact mul_zero _
    · rw [Fintype.sum_prod_type]
      refine ((sum_eq_single c
        (fun g _ hg => sum_eq_zero fun i _ => sum_eq_zero fun r _ => by simp only [ite_eq_right hg, mul_zero])
        (fun h => absurd (mem_univ c) h)).trans ?_).symm
      refine sum_congr rfl fun i _ => (sum_congr rfl fun r _ => by rw [ite_eq_left rfl]).trans ?_
      exact sum_small hs'
        (fun E => monom E (y (c, i)) * Φ₁ (s y) i E (x c) (w x y) (w' x y) fun p => if p.1 = i then 0 else ug y c p)
        fun E hE => by rw [z₁ _ i E hE]; exact mul_zero _

end Pke.Halving.Mg
