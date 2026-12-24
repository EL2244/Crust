import LpnToLwe.Basic.Indistinguishable

/-!
# Each column is hidden by the ones before it

The hybrid argument of Lemma 8.6. Every gate makes its own block of the matrix pseudorandom, and adds some correlated
terms to earlier blocks. Once the earlier blocks have uniform summands, these absorb the extra terms, and the gate's own
block can be given a uniform summand too.
-/

noncomputable section
namespace LpnToLwe
open Finset

variable {G X X' Y Y' Ω : Type} [AddCommGroup G] [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
  {S : ℕ} {ε : ℝ}

/-- The vectors that can be added to a sample of `U` without changing its law. -/
def absorbed (U : Law G) : AddSubmonoid G where
  carrier := {c | U + Law.pure c = U}
  zero_mem' := add_zero U
  add_mem' {a b} (ha : U + _ = U) (hb : U + _ = U) :=
    show U + (Law.pure a + Law.pure b) = U by rw [← add_assoc, ha, hb]

theorem absorbed_le_add (U μ : Law G) : absorbed U ≤ absorbed (U + μ) := fun c (h : U + _ = U) =>
  show U + μ + Law.pure c = U + μ by rw [add_right_comm, h]

theorem mem_absorbed_law [Finite X] (f : X →+ G) (x : X) : f x ∈ absorbed (law f) :=
  law_add_of_mem_range f fun _ h => ⟨x, by simpa [eq_comm] using h⟩

/-- An independent summand absorbs these vectors even when they are correlated with the rest. -/
theorem absorb (U : Law G) (μ : Law Ω) (a b : Ω → G) (h : ∀ ω, a ω - b ω ∈ absorbed U) :
    U + μ.map a = U + μ.map b := by
  simp only [Law.map, add_bind_law]
  refine μ.bind_congr fun ω => ?_
  conv_rhs => rw [← show U + _ = U from h ω, add_assoc]
  exact congrArg (U + Law.pure ·) (sub_add_cancel _ _).symm

/-- An affine map that is onto preserves the uniform law. -/
theorem Affine.law_eq_unif [Finite X] [Finite Y] {f : X → Y} (hf : Affine f) (onto : Function.Surjective f) :
    law f = unif Y := by
  let g := hf.toAffineMap
  have linear := law_of_surjective g.linear.toAddMonoidHom (g.linear_surjective_iff.2 onto)
  exact (congrArg law g.decomp).trans ((law_comp linear (· + f 0)).trans (law_add_right _))

/-- A value is pseudorandom if a uniform summand can be added to it unnoticed. -/
theorem randomGiven_iff [Finite Y] {μ : Law (X × Y)} :
    RandomGiven S ε μ ↔ μ ≋[S, ε] μ + law (AddMonoidHom.inr X Y) := by
  suffices (μ.map Prod.fst).prod (unif Y) = μ + law (AddMonoidHom.inr X Y) by rw [RandomGiven, this]
  rw [Law.prod, Law.map_bind, add_law]
  exact μ.bind_congr fun ⟨x, y⟩ => by simpa using (law_comp (law_add_left y) (Prod.mk x)).symm

theorem RandomGiven.map [Finite Y] [Finite Y'] {μ : Law (X × Y)} (h : RandomGiven S ε μ) (f : X → X') (g : Y → Y')
    (hf : Affine f) (hg : Affine g) (onto : Function.Surjective g) :
    RandomGiven S ε (μ.map fun p => (f p.1, g p.2)) := by
  rw [RandomGiven, ← hg.law_eq_unif onto]
  exact AffIndist.map h (fun p => (f p.1, g p.2))

/-- Independent sources `w` each have a block that is pseudorandom given what the source leaks. If each source also
adds arbitrary terms to the blocks before its own, then all blocks together are still pseudorandom given the leaks. -/
theorem RandomGiven.triangular {W : Type} [Fintype W] [LinearOrder W] {Ω A B : W → Type} [∀ w, AddCommGroup (A w)]
    [∀ w, AddCommGroup (B w)] [∀ w, Finite (B w)] {μ : ∀ w, Law (Ω w)} {leak : ∀ w, Ω w → A w} {own : ∀ w, Ω w → B w}
    {ε : W → ℝ} (secure : ∀ w, RandomGiven S (ε w) ((μ w).map fun ω => (leak w ω, own w ω)))
    (extra : ∀ w, Ω w → ∀ v, B v) (earlier : ∀ w ω v, w ≤ v → extra w ω v = 0) :
    RandomGiven S (∑ w, ε w)
      ((Law.pi μ).map fun ω => (fun w => leak w (ω w), fun v => own v (ω v) + ∑ w, extra w (ω w) v)) := by
  let place (w) : A w × B w →+ (∀ w, A w) × ∀ w, B w := (AddMonoidHom.single A w).prodMap (AddMonoidHom.single B w)
  let real (w) := (μ w).map fun ω => place w (leak w ω, own w ω) + (0, extra w ω)
  let mask (w) := law ((place w).comp (AddMonoidHom.inr _ _))
  -- One step: the masks of the earlier blocks absorb the extra terms of `w`.
  have step (w) (s : Finset W) (hs : ∀ v < w, v ∈ s) :
      (∑ v ∈ s, mask v) + real w ≋[S, ε w] (∑ v ∈ s, mask v) + real w + mask w := by
    rw [absorb _ (μ w) _ (fun ω => place w (leak w ω, own w ω)) fun ω => ?_, add_assoc]
    · exact (((randomGiven_iff.1 (secure w)).map _ (.of_hom (place w))).congr rfl (map_add_law _ _ _)).add_left _
    have : ((0 : ∀ w, A w), extra w ω) = ∑ v, place v (0, extra w ω v) := by
      ext <;> simp [place, Prod.fst_sum, Prod.snd_sum]
    rw [add_sub_cancel_left, this]
    refine sum_mem fun v _ => (le_or_gt w v).elim (fun le => ?_) fun lt => ?_
    · rw [earlier w ω v le, Prod.mk_zero_zero, map_zero]; exact zero_mem _
    · rw [← add_sum_erase s mask (hs v lt)]
      exact absorbed_le_add _ _ (mem_absorbed_law ((place v).comp (AddMonoidHom.inr _ _)) _)
  -- Treat the sources in order.
  have hybrid (s : Finset W) : (∀ w ∈ s, ∀ v < w, v ∈ s) →
      (∑ w ∈ s, real w) ≋[S, ∑ w ∈ s, ε w] (∑ w ∈ s, real w) + ∑ w ∈ s, mask w := by
    refine Finset.induction_on_max s (fun _ => by simpa using .refl _) fun w s last ih lower => ?_
    have new : w ∉ s := fun h => (last w h).false
    have before := ih fun u hu v lt =>
      (mem_insert.1 (lower u (mem_insert_of_mem hu) v lt)).resolve_left (lt.trans (last u hu)).ne
    have next := step w s fun v lt => (mem_insert.1 (lower w (mem_insert_self w s) v lt)).resolve_left lt.ne
    simp only [sum_insert new]
    exact ((before.add_left (real w)).trans ((next.add_left (∑ w ∈ s, real w)).congr (by abel) (by abel))).le
      (add_comm _ _).le
  have total : ∑ w, real w = (Law.pi μ).map fun ω =>
      (fun w => leak w (ω w), fun v => own v (ω v) + ∑ w, extra w (ω w) v) :=
    (pi_map_sum μ _ univ).symm.trans <| Law.map_congr _ fun ω => by
      ext <;> simp [place, Prod.fst_sum, Prod.snd_sum, sum_add_distrib]
  have masks : ∑ w, mask w = law (AddMonoidHom.inr _ _) := (pi_map_sum _ _ univ).symm.trans <| by
    rw [← unif_pi]
    exact Law.map_congr _ fun b => by ext <;> simp [place, Prod.fst_sum, Prod.snd_sum]
  rw [randomGiven_iff, ← total, ← masks]
  exact hybrid univ fun _ _ _ _ => mem_univ _

end LpnToLwe
