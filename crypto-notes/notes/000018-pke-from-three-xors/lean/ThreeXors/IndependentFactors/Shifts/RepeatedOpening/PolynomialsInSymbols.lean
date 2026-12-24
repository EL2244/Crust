import Mathlib
import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds

/-! # Polynomials in symbols

Definition 23.1 and Lemma 23.2. The reduction for the noise computes with polynomials whose coefficients are tables and
whose variables are symbols for tables. To rewrite a remainder again, it has to know a triple for each monomial: a
window F common to all its factors, a further set G to which its coefficient is blind, and its multidegree, the multiset
of the classes of its symbols. `Symbols.Mon` and `Symbols.span` record these triples.

This folder follows Sections 23.1 to 23.5. Where the paper has a congruence modulo relations and aggregates, we have an
equation under every ring homomorphism `φ` to the bits that sends them to zero, such as `evalAt` at a common zero. Where
the paper says that a polynomial reads only the symbols in A, we have Mathlib's `supported`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Pointwise

/-- Polynomials in the symbols `N` whose coefficients are tables. -/
abbrev Poly (X N : Type) : Type := MvPolynomial N (Table X)

/-- The value of a polynomial at the point `x`, when the symbols stand for the tables `val`. -/
noncomputable def evalAt {X N : Type} (val : N → Table X) (x : X → F2) : Poly X N →+* F2 :=
  (Pi.evalRingHom _ x).comp (eval val)

theorem evalAt_apply {X N : Type} (val : N → Table X) (x : X → F2) (f : Poly X N) : evalAt val x f = eval val f x :=
  rfl

/-- The value of a polynomial depends only on the values of the symbols that it reads (Lemma 23.2(e)). -/
theorem eval_congr_of_mem_supported {X N : Type} {A : Set N} {f : Poly X N} (hf : f ∈ supported (Table X) A)
    {val val' : N → Table X} (h : ∀ ν ∈ A, val ν = val' ν) : eval val f = eval val' f :=
  hom_congr_vars (by ext; simp) (fun ν hν _ => by simpa using h ν (mem_supported.1 hf hν)) rfl

/-- **Definition 23.1,** a set of symbols. The table for a symbol has to be blind to its window, and the class of a
symbol controls how it is opened. -/
structure Symbols (X N Cl : Type) : Type where
  win : N → Finset X
  cl : N → Cl

namespace Symbols
variable {X N N' Cl : Type} [DecidableEq X] (S : Symbols X N Cl)

/-- The multidegree of a monomial is the multiset of the classes of its symbols. -/
noncomputable def type (m : N →₀ ℕ) : Multiset Cl := m.toMultiset.map S.cl

/-- The space Mon(F, G, T) of **Definition 23.1.** In each monomial, the windows of all symbols contain `F`, the
coefficient is blind to `F ∪ G`, and the multidegree lies in `T`. With `G = univ` the coefficients are constants. -/
noncomputable def Mon (F G : Finset X) (T : Set (Multiset Cl)) : Submodule F2 (Poly X N) where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → (∀ ν ∈ m.support, F ⊆ S.win ν) ∧ f.coeff m ∈ Bl (F ∪ G) ∧ S.type m ∈ T}
  add_mem' {f g} hf hg m h := by
    have mem {f : Poly X N} (h : f.coeff m ≠ 0 → f.coeff m ∈ Bl (F ∪ G)) : f.coeff m ∈ Bl (F ∪ G) :=
      (eq_or_ne (f.coeff m) 0).elim (· ▸ zero_mem _) h
    have : f.coeff m ≠ 0 ∨ g.coeff m ≠ 0 := by
      by_contra! e
      simp [e] at h
    exact ⟨this.elim (hf m · |>.1) (hg m · |>.1), add_mem (mem (hf m · |>.2.1)) (mem (hg m · |>.2.1)),
      this.elim (hf m · |>.2.2) (hg m · |>.2.2)⟩
  zero_mem' := fun _ h => (h rfl).elim
  smul_mem' c f hf := by
    obtain rfl | rfl := F2.eq_zero_or_one c
    · simp
    · rwa [one_smul]

/-- The sums on the triples that satisfy `p`, that is, the sums of polynomials each of which lies in `Mon F G {t}` for
such a triple. -/
noncomputable def span (p : Finset X → Finset X → Multiset Cl → Prop) : Submodule F2 (Poly X N) :=
  ⨆ (F) (G) (t) (_ : p F G t), S.Mon F G {t}

/-- The value of each symbol is blind to its window. -/
def Valid (val : N → Table X) : Prop := ∀ ν, val ν ∈ Bl (S.win ν)

variable {S} {F F' G G' : Finset X} {T T' : Set (Multiset Cl)} {f g : Poly X N}

omit [DecidableEq X] in
theorem mem_type {m : N →₀ ℕ} {c : Cl} : c ∈ S.type m ↔ ∃ ν ∈ m.support, S.cl ν = c := by
  simp only [type, Multiset.mem_map, Finsupp.mem_toMultiset]

/-- The three conditions for a single monomial. -/
theorem monomial_mem_Mon {m : N →₀ ℕ} {a : Table X} (win : ∀ ν ∈ m.support, F ⊆ S.win ν) (ha : a ∈ Bl (F ∪ G))
    (hT : S.type m ∈ T) : monomial m a ∈ S.Mon F G T := fun m' h => by
  classical
  obtain rfl : m = m' := by_contra fun e => h (by rw [coeff_monomial, ite_eq_right e])
  exact ⟨win, by rwa [coeff_monomial, ite_eq_left rfl], hT⟩

/-- To prove something additive about the members of `Mon`, it suffices to consider monomials. -/
@[elab_as_elim] theorem Mon_induction {P : Poly X N → Prop} (hf : f ∈ S.Mon F G T) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (mono : ∀ m a, (∀ ν ∈ m.support, F ⊆ S.win ν) → a ∈ Bl (F ∪ G) → S.type m ∈ T → P (monomial m a)) : P f :=
  f.as_sum ▸ Finset.sum_induction _ P add zero fun m hm =>
    let ⟨win, ha, hT⟩ := hf m (mem_support_iff.1 hm)
    mono m _ win ha hT

/-- **Lemma 23.2(b).** The windows can be made smaller and the set of multidegrees larger. -/
theorem Mon_mono (hF : F' ⊆ F) (hG : F' ∪ G' ⊆ F ∪ G) (hT : T ⊆ T') : S.Mon F G T ≤ S.Mon F' G' T' := fun _ hf m h =>
  let ⟨win, ha, hm⟩ := hf m h
  ⟨fun ν hν => hF.trans (win ν hν), Bl.mono ha hG, hT hm⟩

/-- **Lemma 23.2(c).** In a product, the windows intersect and the multidegrees add. -/
theorem mul_mem_Mon (hf : f ∈ S.Mon F G T) (hg : g ∈ S.Mon F' G' T') :
    f * g ∈ S.Mon (F ∩ F') ((F ∪ G) ∩ (F' ∪ G')) (T + T') := by
  classical
  refine Mon_induction hf (by simp) (fun _ _ h h' => by simpa [add_mul] using add_mem h h') fun m a win ha hT => ?_
  refine Mon_induction hg (by simp) (fun _ _ h h' => by simpa [mul_add] using add_mem h h') fun m' a' win' ha' hT' => ?_
  rw [monomial_mul_monomial]
  refine monomial_mem_Mon (fun ν hν => ?_) (Bl.mono (Bl.mul_inter ha ha') (by grind))
    ⟨_, hT, _, hT', by simp [type]⟩
  exact (Finset.mem_union.1 (Finsupp.support_add hν)).elim (Finset.inter_subset_left.trans <| win ν ·)
    (Finset.inter_subset_right.trans <| win' ν ·)

/-- A symbol has its own window, a constant coefficient, and its class as multidegree (Lemma 23.2(d)). -/
theorem X_mem_Mon [Fintype X] (ν : N) : (MvPolynomial.X ν : Poly X N) ∈ S.Mon (S.win ν) Finset.univ {{S.cl ν}} :=
  monomial_mem_Mon (by simp) one_mem_Bl (by simp [type])

/-- A table has the empty multidegree (Lemma 23.2(d)). -/
theorem C_mem_Mon {a : Table X} (h : a ∈ Bl (F ∪ G)) : (C a : Poly X N) ∈ S.Mon F G {0} :=
  monomial_mem_Mon (by simp) h (by simp [type])

/-- **Lemma 23.2(e).** The value of a polynomial is blind to the window common to all its factors. -/
theorem eval_mem_Bl {val : N → Table X} (hval : S.Valid val) (hf : f ∈ S.Mon F G T) : eval val f ∈ Bl F := by
  refine Mon_induction hf (by simp) (fun _ _ h h' => by simpa using add_mem h h') fun m a win ha _ => ?_
  rw [eval_monomial]
  exact Bl.mul (Bl.mono ha Finset.subset_union_left) (Bl.prod fun ν hν x x' e => by
    simp only [Pi.pow_apply, Bl.mono (hval ν) (win ν hν) x x' e])

/-- A member of `Mon` is a sum on its triples, one for each multidegree (Lemma 23.2(a)). -/
theorem Mon_le_span {p : Finset X → Finset X → Multiset Cl → Prop} (h : ∀ t ∈ T, p F G t) :
    S.Mon F G T ≤ S.span p := fun _ hf =>
  Mon_induction hf (zero_mem _) (fun _ _ => add_mem) fun m _ win ha hT =>
    (le_iSup₂_of_le F G (le_iSup₂_of_le _ (h _ hT) le_rfl) : S.Mon F G {S.type m} ≤ S.span p)
      (monomial_mem_Mon win ha rfl)

/-- A space contains the sums on a set of triples if it contains the polynomials on each triple. -/
theorem span_le {p : Finset X → Finset X → Multiset Cl → Prop} {V : Submodule F2 (Poly X N)}
    (h : ∀ F G t, p F G t → S.Mon F G {t} ≤ V) : S.span p ≤ V :=
  iSup₂_le fun F G => iSup₂_le (h F G)

/-- A polynomial on one of the triples is a sum on them. -/
theorem Mon_le_span_of {p : Finset X → Finset X → Multiset Cl → Prop} {t : Multiset Cl} (h : p F G t) :
    S.Mon F G {t} ≤ S.span p := Mon_le_span fun _ e => e ▸ h

/-- To prove something additive about sums on triples, it suffices to consider one triple at a time. -/
@[elab_as_elim] theorem span_induction {p : Finset X → Finset X → Multiset Cl → Prop} {P : Poly X N → Prop}
    (hf : f ∈ S.span p) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (mem : ∀ F G t, p F G t → ∀ f ∈ S.Mon F G {t}, P f) : P f :=
  span_le (V := ⟨⟨⟨{f | P f}, add _ _⟩, zero⟩, fun c f h => by
    obtain rfl | rfl := F2.eq_zero_or_one c
    · rwa [zero_smul]
    · rwa [one_smul]⟩) mem hf

/-- Each triple can be replaced by one with smaller windows and the same multidegree. -/
theorem span_le_span {p q : Finset X → Finset X → Multiset Cl → Prop}
    (h : ∀ F G t, p F G t → ∃ F' G', q F' G' t ∧ F' ⊆ F ∧ F' ∪ G' ⊆ F ∪ G) : S.span p ≤ S.span q :=
  span_le fun F G t hp =>
    let ⟨_, _, hq, hF, hG⟩ := h F G t hp
    (Mon_mono hF hG subset_rfl).trans (Mon_le_span_of hq)

/-- Lemma 23.2(c) extends to sums on triples by distributivity. -/
theorem mul_mem_span {p q r : Finset X → Finset X → Multiset Cl → Prop} (hf : f ∈ S.span p) (hg : g ∈ S.span q)
    (h : ∀ F G t F' G' t', p F G t → q F' G' t' → r (F ∩ F') ((F ∪ G) ∩ (F' ∪ G')) (t + t')) :
    f * g ∈ S.span r := by
  refine span_induction hf (by simp) (fun _ _ h h' => by simpa [add_mul] using add_mem h h') fun F G t hp f hf => ?_
  refine span_induction hg (by simp) (fun _ _ h h' => by simpa [mul_add] using add_mem h h') fun F' G' t' hq g hg => ?_
  exact Mon_le_span_of (h F G t F' G' t' hp hq) (by simpa using mul_mem_Mon hf hg)

/-- The value of a sum on triples lies on the first windows of these triples. -/
theorem eval_mem_of_mem_span {p : Finset X → Finset X → Multiset Cl → Prop} {val : N → Table X} (hval : S.Valid val)
    (hf : f ∈ S.span p) {V : Keys.Sub X} (h : ∀ F G t, p F G t → Bl F ≤ V) : eval val f ∈ V :=
  span_induction hf (by simp) (fun _ _ h h' => by simpa using add_mem h h')
    fun F G t hp _ hf => h F G t hp (eval_mem_Bl hval hf)

/-- **Lemma 23.2(f).** Substitute for each symbol a polynomial with its window and with constant coefficients. Then the
windows stay, and each class `c` in a multidegree is replaced by a member of `U c`. -/
theorem aeval_mem_Mon [Fintype X] {Cl' : Type} {S' : Symbols X N' Cl'} {φ : N → Poly X N'}
    {U : Cl → Set (Multiset Cl')} (h : ∀ ν, φ ν ∈ S'.Mon (S.win ν) .univ (U (S.cl ν))) (hf : f ∈ S.Mon F G T) :
    aeval φ f ∈ S'.Mon F G (⋃ t ∈ T, (t.map U).sum) := by
  classical
  -- A product of symbols is handled by the rule for products, one factor at a time.
  have prod (s : Multiset N) (win : ∀ ν ∈ s, F ⊆ S.win ν) :
      (s.map φ).prod ∈ S'.Mon F .univ ((s.map S.cl).map U).sum := by
    induction s using Multiset.induction_on with
    | empty => exact C_mem_Mon one_mem_Bl
    | cons ν s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.forall_mem_cons] at win ⊢
      exact Mon_mono (Finset.subset_inter win.1 subset_rfl) (by grind) subset_rfl (mul_mem_Mon (h ν) (ih win.2))
  -- A monomial is such a product times its coefficient.
  refine Mon_induction hf (by simp) (fun _ _ h h' => by simpa using add_mem h h') fun m a win ha hT => ?_
  have := mul_mem_Mon (C_mem_Mon ha) (prod m.toMultiset (by simpa using win))
  rw [Finset.prod_multiset_map_count, Set.singleton_zero, zero_add] at this
  simpa [bind₁_monomial] using
    Mon_mono (F' := F) (G' := G) (by simp) (by simp +contextual [Finset.subset_iff])
      (Set.subset_biUnion_of_mem (u := fun t => (t.map U).sum) hT) this

end Symbols

end Pke.IndependentFactors
