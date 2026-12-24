import ThreeXors.AnyPredicate.NoisyParities.CircuitForOneLevel

/-! # One level of composition is pseudorandom

One level applies the predicate bit by bit to key words of h bits, and feeds each result to the sampler. If the noisy
samples are pseudorandom with advantage ε, then the output words are pseudorandom with advantage hε (`levelSt`).

This belongs to step 2 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- Hybrid t stops every walk after t steps. The reduction takes the unknown key as bit t of the key words, and feeds
the challenge to step t. Uniform bits give hybrid t, and noisy samples give hybrid t + 1. -/
theorem levelSt : WalkGivesWordSampler := by
  intro a b h h' z ⟨Θ, _, _, draw, big, D, d0, loc, fair, noisy, err⟩
  refine ⟨Θ, inferInstance, inferInstance, draw h, D, err, ?_⟩
  intro k u P W I _ _ _ _ place s s' c τ ε cP hI hu hk hh hh' hs smp
  -- The noiseless outputs are `wd`, and the hybrids are `H`. The first hybrid is uniform.
  let wd (w : W) (x : V u → V h) (sh : V h) (i : I) : V h := mix P sh fun j => x (place w i j)
  let H (t : ℕ) (ω : W × (V u → V h) × V h × (I → Θ)) : W × (I → V h') :=
    (ω.1, fun i => draw t (wd ω.1 ω.2.1 ω.2.2.1 i) (ω.2.2.2 i))
  have h0 : law (H 0) = unif _ := law_pair_unif (X := fun w : W => w)
    (Y := fun w (p : (V u → V h) × V h × (I → Θ)) i => draw 0 (wd w p.1 p.2.1 i) (p.2.2 i)) law_id fun w =>
      law_prod_const fun x => law_prod_const (X := fun (p : V h × (I → Θ)) i => draw 0 (wd w x p.1 i) (p.2 i)) fun sh =>
        law_pi_unif (X := fun i => draw 0 (wd w x sh i)) fun i => d0 _
  have step (n : ℕ) (hn : n < h) : law (H n) ≈[s', ε] law (H (n + 1)) := by
    let t : Fin h := ⟨n, hn⟩
    -- The reduction `Φ` chooses key words of its own, and feeds bit i of the challenge to step t of walk i.
    let Φ (ξ : (V u → V h) × V h × (I → Θ)) (q : W × (I → F2)) : W × (I → V h') :=
      (q.1, fun i => big t (wd q.1 ξ.1 ξ.2.1 i) (ξ.2.1 t + q.2 i) (ξ.2.2 i))
    have cΦ (ξ) : HasCirc (Φ ξ) (c + 2 ^ (8 * τ + 8)) := by
      have l := hasCirc_composition_level (α := W × (I → F2)) P ξ.2.1 (fun i v y => big t v (ξ.2.1 t + y) (ξ.2.2 i))
        ((IsProj.const ξ.1).hasCirc (s := 0)) (cP.comp_proj (f := fun q : W × (I → F2) => q.1) (by fun_prop))
        (IsProj.hasCirc (f := fun q : W × (I → F2) => q.2) (s := 0) (by fun_prop)) hI hu hk hh hh'
      have := Nat.pow_le_pow_right two_pos (show 4 * τ + 4 ≤ 8 * τ + 8 by omega)
      exact ((IsProj.hasCirc (f := fun q : W × (I → F2) => q.1) (s := 0) (by fun_prop)).prodMk l).mono (by omega)
    -- So its outputs on noisy samples and on uniform bits are indistinguishable.
    let X1 (p : ((V u → V h) × V h × (I → Θ)) × W × (V u → F2) × (I → Fin (b + 1))) :=
      Φ p.1 (p.2.1, lab P a (place p.2.1) p.2.2.1 p.2.2.2)
    let Y1 (p : ((V u → V h) × V h × (I → Θ)) × W × (I → F2)) := Φ p.1 p.2
    have st : law X1 ≈[s', ε] law Y1 :=
      Indist.law_prod fun ξ => Pseudorandom.coins_circ smp (X := Φ ξ) (cΦ ξ) (by omega)
    -- On uniform bits it gives hybrid t.
    let Y2 (ω : W × (V u → V h) × V h × (I → F2 × Θ)) : W × (I → V h') :=
      (ω.1, fun i => big t (wd ω.1 ω.2.1 ω.2.2.1 i) (ω.2.2.1 t + (ω.2.2.2 i).1) (ω.2.2.2 i).2)
    have e1 : law Y1 = law Y2 := law_equiv (⟨fun p => (p.2.1, p.1.1, p.1.2.1, fun i => (p.2.2 i, p.1.2.2 i)),
      fun ω => ((ω.2.1, ω.2.2.1, fun i => (ω.2.2.2 i).2), ω.1, fun i => (ω.2.2.2 i).1), fun _ => rfl, fun _ => rfl⟩ :
      (((V u → V h) × V h × (I → Θ)) × W × (I → F2)) ≃ (W × (V u → V h) × V h × (I → F2 × Θ))) Y2
    have e2 : law Y2 = law (H n) := lv_congr fun w x sh => law_comp_congr
      (law_pi_congr (X := fun i (q : F2 × Θ) => big t (wd w x sh i) (sh t + q.1) q.2)
        (Y := fun i => draw n (wd w x sh i)) fun i =>
        (law_comp_fst (e := fun (_ : Θ) (y : F2) => sh t + y) (fun _ => law_add_left _)
          fun q : F2 × Θ => big t (wd w x sh i) q.1 q.2).trans (fair t _))
      fun o => (w, o)
    -- Hybrid t + 1 feeds step t with bit t of the noiseless output, plus noise.
    let X3 (ω : W × (V u → V h) × V h × (I → Fin (b + 1) × Θ)) : W × (I → V h') :=
      (ω.1, fun i => big t (wd ω.1 ω.2.1 ω.2.2.1 i) (wd ω.1 ω.2.1 ω.2.2.1 i t + nz a (ω.2.2.2 i).1) (ω.2.2.2 i).2)
    have e3 : law X3 = law (H (n + 1)) := lv_congr fun w x sh => law_comp_congr
      (law_pi_congr (X := fun i (q : Fin (b + 1) × Θ) => big t (wd w x sh i) (wd w x sh i t + nz a q.1) q.2)
        (Y := fun i => draw (n + 1) (wd w x sh i)) fun i => noisy t _) fun o => (w, o)
    -- It does not change if bit t of the key words is drawn afresh, as the unknown key.
    let X2 (ω : W × ((V u → V h) × (V u → F2)) × V h × (I → Fin (b + 1) × Θ)) :=
      X3 (ω.1, lv_set t ω.2.1.1 ω.2.1.2, ω.2.2)
    have e4 : law X2 = law X3 := law_prod_congr fun w =>
      law_comp_fst (e := fun _ (p : (V u → V h) × (V u → F2)) => lv_set t p.1 p.2)
        (fun _ => lv_law_set t) fun ω => X3 (w, ω)
    -- That is the reduction's output on noisy samples, since step t reads only the earlier bits of the words.
    have e5 : law X1 = law X2 := by
      refine Eq.trans ?_ (law_equiv (⟨fun p => (p.2.1, (p.1.1, p.2.2.1), p.1.2.1, fun i => (p.2.2.2 i, p.1.2.2 i)),
        fun ω => ((ω.2.1.1, ω.2.2.1, fun i => (ω.2.2.2 i).2), ω.1, ω.2.1.2, fun i => (ω.2.2.2 i).1), fun _ => rfl,
        fun _ => rfl⟩ :
        (((V u → V h) × V h × (I → Θ)) × W × (V u → F2) × (I → Fin (b + 1))) ≃
          (W × ((V u → V h) × (V u → F2)) × V h × (I → Fin (b + 1) × Θ))) X2)
      refine law_congr fun p => Prod.ext rfl (funext fun i => ?_)
      show big t (wd p.2.1 p.1.1 p.1.2.1 i) (p.1.2.1 t + (P (fun j => p.2.2.1 (place p.2.1 i j)) + nz a (p.2.2.2 i)))
          (p.1.2.2 i) =
        big t (wd p.2.1 (lv_set t p.1.1 p.2.2.1) p.1.2.1 i)
          (wd p.2.1 (lv_set t p.1.1 p.2.2.1) p.1.2.1 i t + nz a (p.2.2.2 i)) (p.1.2.2 i)
      have f1 : big t (wd p.2.1 p.1.1 p.1.2.1 i) = big t (wd p.2.1 (lv_set t p.1.1 p.2.2.1) p.1.2.1 i) :=
        loc _ _ _ fun r hr => congrArg (fun w => p.1.2.1 r + P w)
          (funext fun j => (Function.update_of_ne (fun e => by rw [e] at hr; exact lt_irrefl _ hr) _ _).symm)
      have f2 : wd p.2.1 (lv_set t p.1.1 p.2.2.1) p.1.2.1 i t = p.1.2.1 t + P fun j => p.2.2.1 (place p.2.1 i j) :=
        congrArg (fun w => p.1.2.1 t + P w) (funext fun j => Function.update_self ..)
      rw [f1, f2, add_assoc]
    rw [e5, e4, e3, e1, e2] at st
    exact st.symm
  -- Add up the h steps.
  have all := Indist.chain (H := fun n => law (H n)) step
  have all' : law (H 0) ≈[s', h * ε] law (H h) := all
  rw [h0] at all'
  exact all'.symm

end NoisyParity
