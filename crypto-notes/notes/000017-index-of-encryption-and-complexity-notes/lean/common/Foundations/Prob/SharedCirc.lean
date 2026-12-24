import Foundations.Prob.Hiding

/-! Independent samples given with a shared key, in the case that a single circuit computes all of them from
the key. -/

noncomputable section

namespace Pke

/-- Indistinguishability of a key together with many samples on independent coins; every sample except one is
computed by the reduction. -/
theorem Indist.sharedKey_circ {ι Ω PK K K' A : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] [Bits PK] [Finite K]
    [Nonempty K] [Finite K'] [Nonempty K'] [Bits A] {key : Ω → PK} {X : ι → PK → K → A} {Y : ι → PK → K' → A}
    {s s' t : ℕ} {ε : ℝ}
    (h : ∀ i, (law fun ω : Ω × K => (key ω.1, X i (key ω.1) ω.2)) ≈[s, ε]
      law fun ω : Ω × K' => (key ω.1, Y i (key ω.1) ω.2))
    (hX : ∀ i k, HasCirc (fun p => X i p k) t) (hY : ∀ i k, HasCirc (fun p => Y i p k) t)
    (hs : s' + Fintype.card ι * t ≤ s) :
    (law fun ω : Ω × (ι → K) => (key ω.1, fun i => X i (key ω.1) (ω.2 i))) ≈[s', Fintype.card ι * ε]
      law fun ω : Ω × (ι → K') => (key ω.1, fun i => Y i (key ω.1) (ω.2 i)) := by
  classical
  -- in hybrid `U`, the samples indexed by `U` are of the first kind
  let W (U : Finset ι) (ξ : ι → K × K') (p : PK) (i : ι) : A := if i ∈ U then X i p (ξ i).1 else Y i p (ξ i).2
  let view (U : Finset ι) (q : (ι → K × K') × Ω) : PK × (ι → A) := (key q.2, W U q.1 (key q.2))
  have step (i U) (hi : i ∉ U) : law (view (insert i U)) ≈[s', ε] law (view U) := by
    -- the remaining coins serve as advice
    rw [(isPart_update i).law_prod_eq, (isPart_update i).law_prod_eq (view U)]
    refine Indist.bind _ fun ξ => ?_
    have others : HasCirc (W U ξ) (Fintype.card ι * t) := .pi_const fun j => by
      unfold W
      split_ifs
      exacts [hX _ _, hY _ _]
    have place : IsProj fun q : (PK × A) × (ι → A) => (q.1.1, Function.update q.2 i q.1.2) := by fun_prop
    convert (h i).map ((others.comp_proj IsProj.id.fst).share (place.hasCirc (s := 0))) hs using 1
    · rw [law_map, Pke.law_prod', Pke.law_prod]
      refine Law.bind_congr _ fun ω => Eq.trans ?_ (law_fst (Ξ := K') _)
      refine law_congr fun k => Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j = i <;> simp [view, W, hj]
    · rw [law_map, Pke.law_prod', Pke.law_prod]
      refine Law.bind_congr _ fun ω => Eq.trans ?_ (law_snd (Ξ := K) _)
      refine law_congr fun k => Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j = i <;> simp [view, W, hj, hi]
  convert Indist.chain_insert 0 (H := fun U => law (view U)) (fun i U hi _ => step i U hi) Finset.univ using 1
  · simp
  · rw [Pke.law_prod, Pke.law_prod']
    refine Law.bind_congr _ fun ω => ?_
    rw [← law_comp (law_pi_unif fun _ => law_fst (Ξ := K') fun k => k)]
    simp [view, W]
  · rw [Pke.law_prod, Pke.law_prod']
    refine Law.bind_congr _ fun ω => ?_
    rw [← law_comp (law_pi_unif fun _ => law_snd (Ξ := K) fun k => k)]
    simp [view, W]

end Pke
