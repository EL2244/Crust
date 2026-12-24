import FourSphere.Groups.Defs
import Shared.Complexity.Computability.PartrecTypes

/-!
# Quotients, free pairs and computable words
-/
namespace FourSphere

open Complexity Monoid Function
open Monoid.Coprod (inl inr)
open scoped Monoid.Coprod commutatorElement

variable {α G H K : Type} [Coded α] [Group G] [Group H] [Group K]

/-! ## Quotients -/

namespace IsQuotientBy

variable {f : G →* H} {s t : Set G}

theorem mk' (s : Set G) : IsQuotientBy (QuotientGroup.mk' (Subgroup.normalClosure s)) s :=
  ⟨QuotientGroup.mk_surjective, QuotientGroup.ker_mk' _⟩

theorem eq_one (h : IsQuotientBy f s) {r : G} (hr : r ∈ s) : f r = 1 :=
  h.ker.ge (Subgroup.subset_normalClosure hr)

/-- A homomorphism that kills the relators factors through the quotient. -/
theorem exists_lift (h : IsQuotientBy f s) (g : G →* K) (kills : ∀ r ∈ s, g r = 1) :
    ∃ k : H →* K, ∀ x, k (f x) = g x :=
  ⟨f.liftOfSurjective h.surjective ⟨g, h.ker ▸ Subgroup.normalClosure_le_normal kills⟩,
    f.liftOfRightInverse_comp_apply _ _ _⟩

/-- A surjection that kills the relators, and through which every such homomorphism factors, is the quotient. -/
theorem of_universal (onto : Surjective f) (kills : ∀ r ∈ s, f r = 1)
    (lift : ∀ (K : Type) [Group K] (g : G →* K), (∀ r ∈ s, g r = 1) → ∃ k : H →* K, ∀ x, k (f x) = g x) :
    IsQuotientBy f s := by
  refine ⟨onto, le_antisymm (fun x (hx : f x = 1) => ?_) (Subgroup.normalClosure_le_normal kills)⟩
  obtain ⟨k, hk⟩ := lift _ _ fun _ => (mk' s).eq_one
  exact (mk' s).ker.le (show _ = _ by rw [← hk, hx, map_one])

/-- Relators in one factor of a free product affect only that factor. -/
theorem coprod (h : IsQuotientBy f s) (A : Type) [Group A] :
    IsQuotientBy (Coprod.map (.id A) f) (inr '' s) := by
  refine of_universal (fun y => ?_) (by rintro _ ⟨r, hr, rfl⟩; simp [h.eq_one hr]) fun K _ g kills => ?_
  · induction y using Coprod.induction_on with
    | inl a => exact ⟨inl a, by simp⟩
    | inr b => obtain ⟨x, rfl⟩ := h.surjective b; exact ⟨inr x, by simp⟩
    | mul _ _ hx hy => obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro hx hy; exact ⟨x * y, map_mul ..⟩
  · obtain ⟨k, hk⟩ := h.exists_lift (g.comp inr) fun r hr => kills _ ⟨r, hr, rfl⟩
    exact ⟨Coprod.lift (g.comp inl) k, fun x => by induction x using Coprod.induction_on <;> simp_all⟩

/-- Exchanging the factors of a free product. -/
theorem swap {f : G ∗ H →* K} {r : G ∗ H} (h : IsQuotientBy f {r}) :
    IsQuotientBy (f.comp (Coprod.swap H G)) {Coprod.swap G H r} := by
  refine of_universal (h.surjective.comp Coprod.swap_surjective) (by simpa using h.eq_one rfl) fun L _ g kills => ?_
  obtain ⟨k, eq⟩ := h.exists_lift (g.comp (Coprod.swap G H)) (by simpa using kills)
  exact ⟨k, by simp [eq]⟩

end IsQuotientBy

/-! ## Free subgroups -/

theorem ContainsFreeGroup.of_mulEquiv (h : ContainsFreeGroup G) (e : G ≃* H) : ContainsFreeGroup H :=
  let ⟨f, hf⟩ := h
  ⟨e.toMonoidHom.comp f, e.injective.comp hf⟩

theorem ContainsFreeGroup.not_commutative (h : ContainsFreeGroup G) : ¬IsMulCommutative G := fun _ => by
  obtain ⟨f, hf⟩ := h
  have : (.of 0 * .of 1 : FreeGroup (Fin 2)) = .of 1 * .of 0 := hf (by rw [map_mul, map_mul, mul_comm'])
  exact absurd this (by decide)

theorem ContainsFreeGroup.nontrivial (h : ContainsFreeGroup G) : Nontrivial G :=
  let ⟨_, hf⟩ := h
  hf.nontrivial

theorem map_lift_pair (f : G →* H) (a b : G) : f ∘ FreeGroup.lift ![a, b] = FreeGroup.lift ![f a, f b] :=
  funext fun _ => FreeGroup.lift_unique (f.comp (FreeGroup.lift ![a, b])) fun i => by fin_cases i <;> simp

namespace FreePair

variable {a b : G}

theorem containsFreeGroup (h : FreePair a b) : ContainsFreeGroup G := ⟨_, h⟩

theorem map (h : FreePair a b) {f : G →* H} (hf : Injective f) : FreePair (f a) (f b) := by
  rw [FreePair, ← map_lift_pair]
  exact hf.comp h

theorem of_map (f : G →* H) (h : FreePair (f a) (f b)) : FreePair a b := by
  rw [FreePair, ← map_lift_pair] at h
  exact h.of_comp

theorem ne_one (h : FreePair a b) : a ≠ 1 := fun e => FreeGroup.of_ne_one 0 (h (by simp [e]))

end FreePair

/-! ## Computable words -/

open FreeGroup (evalWord invRev) in
/-- Substituting fixed words for the letters is computable. -/
theorem exists_computable_rewriting {k n : ℕ} (g : Fin k → G) (g' : Fin n → G)
    (mem : ∀ i, g i ∈ Subgroup.closure (Set.range g')) :
    ∃ c : Word k → Word n, TuringComputable c ∧ ∀ w, evalWord g' (c w) = evalWord g w := by
  have (l : Fin k × Bool) : ∃ w, evalWord g' w = cond l.2 (g l.1) (g l.1)⁻¹ :=
    FreeGroup.mem_closure_range_iff.1 (by cases l.2 <;> simp [mem])
  choose σ hσ using this
  exact ⟨fun w => w.flatMap fun l => σ l, by computable, fun w => by induction w <;> simp [*]⟩

namespace IsComputableWord

variable {u v : α → G}

theorem const (g : G) : IsComputableWord fun _ : α => g :=
  ⟨1, fun _ => g, fun _ => [(0, true)], by computable, by simp⟩

theorem map (h : IsComputableWord u) (f : G →* H) : IsComputableWord fun a => f (u a) :=
  let ⟨k, g, c, hc, eq⟩ := h
  ⟨k, fun i => f (g i), c, hc, fun a => by simp only [eq, FreeGroup.map_evalWord]⟩

theorem inv (h : IsComputableWord u) : IsComputableWord fun a => (u a)⁻¹ :=
  let ⟨k, g, c, hc, eq⟩ := h
  ⟨k, g, fun a => FreeGroup.invRev (c a), by unfold FreeGroup.invRev; computable, by simp [eq]⟩

theorem mul (hu : IsComputableWord u) (hv : IsComputableWord v) : IsComputableWord fun a => u a * v a := by
  obtain ⟨k, g, c, hc, eq⟩ := hu
  obtain ⟨k', g', c', hc', eq'⟩ := hv
  let both : Fin (k + k') → G := Fin.addCases g g'
  obtain ⟨σ, hσ, e⟩ := exists_computable_rewriting g both fun i =>
    Subgroup.subset_closure ⟨i.castAdd k', Fin.addCases_left i⟩
  obtain ⟨σ', hσ', e'⟩ := exists_computable_rewriting g' both fun i =>
    Subgroup.subset_closure ⟨i.natAdd k, Fin.addCases_right i⟩
  exact ⟨_, both, fun a => σ (c a) ++ σ' (c' a), by computable, by simp [*]⟩

theorem commutator (hu : IsComputableWord u) (hv : IsComputableWord v) : IsComputableWord fun a => ⁅u a, v a⁆ :=
  ((hu.mul hv).mul hu.inv).mul hv.inv

end IsComputableWord

/-! ## Unsolvable word problems -/

theorem HasUnsolvableWordProblem.of_mulEquiv (h : HasUnsolvableWordProblem G) (e : G ≃* H) :
    HasUnsolvableWordProblem H := by
  obtain ⟨n, g, top, no⟩ := h
  refine ⟨n, e.toMonoidHom ∘ g, ?_, fun dec => no (dec.of_eq fun w => ?_)⟩
  · rw [Set.range_comp, ← MonoidHom.map_closure, top, Subgroup.map_top_of_surjective _ e.surjective]
  · rw [comp_def, ← FreeGroup.map_lift]
    exact e.map_eq_one_iff

/-- The test element is trivial exactly when the word is. -/
theorem IsTest.eq_one_iff {n : ℕ} {relators : List (Word n)} {μ : G} {u : Word n → G} (test : IsTest relators μ u)
    (w : Word n) : u w = 1 ↔ w ∈ wordProblem relators :=
  ⟨fun e => by_contra fun no => (test.free w no).ne_one e, test.trivial w⟩

/-- A finitely generated group that tests an unsolvable word problem has an unsolvable word problem itself. -/
theorem IsTest.hasUnsolvableWordProblem [fg : Group.FG G] {n : ℕ} {relators : List (Word n)} {μ : G} {u : Word n → G}
    (test : IsTest relators μ u) (no : ¬IsDecidable (wordProblem relators)) : HasUnsolvableWordProblem G := by
  obtain ⟨k, g, top⟩ : ∃ (k : ℕ) (g : Fin k → G), Subgroup.closure (Set.range g) = ⊤ := by
    obtain ⟨s, top⟩ := fg.out
    exact ⟨_, s.toList.get, top ▸ congrArg _ (Set.ext fun _ => List.mem_iff_get.symm.trans Finset.mem_toList)⟩
  obtain ⟨_, g', c, hc, eq⟩ := test.computable
  obtain ⟨σ, hσ, e⟩ := exists_computable_rewriting g' g (by simp [top])
  refine ⟨k, g, top, computablePred_iff_isDecidable.not.2 ?_⟩
  exact not_isDecidable_of_reduction no (fun w => σ (c w)) (by computable) fun w => by
    rw [← test.eq_one_iff, eq, ← e]; rfl

/-! ## Dominoes fall -/

/-- Killing the meridian kills the whole group. -/
theorem Dominoes.eq_one {μ : G} (h : Dominoes G μ) (g : G →* K) (kills : g μ = 1) : g = 1 := by
  induction h with
  | block n =>
    have braid := congrArg g (PresentedGroup.one_of_mem (.inl rfl))
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · exact kills
    · simpa [show g (.of 0) = 1 from kills] using braid
  | @join G₁ G₂ G _ _ _ μ₁ μ₂ c f _ _ hc quot ih₁ ih₂ =>
    have first : g.comp f = ((g.comp f).comp inr).comp Coprod.snd :=
      Coprod.hom_ext ((ih₁ ((g.comp f).comp inl) kills).trans (by ext; simp)) rfl
    have second := ih₂ ((g.comp f).comp inr) <| by
      have e : g (f c) = 1 := by simpa [hc] using DFunLike.congr_fun first c
      simpa [e] using congrArg g (quot.eq_one rfl)
    rw [second] at first
    exact MonoidHom.ext (quot.surjective.forall.2 (DFunLike.congr_fun first))

/-- The conjugates of the meridian generate the group. -/
theorem Dominoes.normalClosure_eq_top {μ : G} (h : Dominoes G μ) : Subgroup.normalClosure {μ} = ⊤ := by
  rw [← (IsQuotientBy.mk' {μ}).ker, h.eq_one _ ((IsQuotientBy.mk' {μ}).eq_one rfl), MonoidHom.ker_one]

end FourSphere
