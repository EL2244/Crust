import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.ExpansionInDescendants

/-! # Posting one factor

Lemma 23.12. To replace the factor a of a product ab by z, post a + z. The posts are sorted into a few buckets by a map
`cls`, and an aggregate is the sum of the posts in a bucket. Where it vanishes, ab = zb + Φb, with Φ the sum of the
other posts in the bucket (`Post.identity`). Usually z is a sum of roots of a forest, so that it can be opened. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Classical

/-- A set of triples, each of which describes monomials by a window for all factors, a further window for the
coefficient, and a multidegree. -/
abbrev Triples (X Cl : Type) : Type := Finset X → Finset X → Multiset Cl → Prop

/-- The rule for a product of sums on triples, combined with passing to smaller windows. -/
theorem Symbols.mul_mem_span_of_subset {X N Cl : Type} [DecidableEq X] {S : Symbols X N Cl} {p q r : Triples X Cl}
    {f g : Poly X N} (hf : f ∈ S.span p) (hg : g ∈ S.span q) (h : ∀ F G t F' G' t', p F G t → q F' G' t' →
      ∃ W V, r W V (t + t') ∧ W ⊆ F ∩ F' ∧ W ∪ V ⊆ (F ∪ G) ∩ (F' ∪ G')) : f * g ∈ S.span r :=
  span_le_span (p := fun F G t => ∃ W V, r W V t ∧ W ⊆ F ∧ W ∪ V ⊆ F ∪ G) (fun _ _ _ => id) <|
    mul_mem_span hf hg fun F G t F' G' t' hp hq =>
      let ⟨W, V, hr, hW, hV⟩ := h F G t F' G' t' hp hq
      ⟨W, V, hr, hW, hV.trans Finset.subset_union_right⟩

namespace Post
variable {X N Cl O Lt : Type} [Fintype O] (cls : O → Lt)

/-- The aggregate of the bucket `l` is the sum of its posts. -/
noncomputable def letter (post : O → Poly X N) (l : Lt) : Poly X N := ∑ o with cls o = l, post o

/-- The foreign part Φ of an origin is the sum of the other posts in its bucket. -/
noncomputable def foreign (post : O → Poly X N) (o : O) : Poly X N := ∑ o' with o' ≠ o ∧ cls o' = cls o, post o'

variable {cls} {a z z' post : O → Poly X N} {φ : Poly X N →+* F2} {o : O}

theorem foreign_add (f g : O → Poly X N) (o : O) : foreign cls (f + g) o = foreign cls f o + foreign cls g o :=
  Finset.sum_add_distrib

/-- An aggregate consists of the post of one origin and its foreign part. -/
theorem letter_eq_add_foreign (post : O → Poly X N) (o : O) :
    letter cls post (cls o) = post o + foreign cls post o := by
  rw [letter, foreign, ← Finset.add_sum_erase _ _ (a := o) (by simp)]
  congr 2 with o'
  simp

/-- **Lemma 23.12.** Where the aggregate of the posts a + z vanishes, the factor a can be replaced by z, at the price of
a remainder from the foreign part. Here `z'` is any other way of writing `z`, such as its opened form. -/
theorem identity (h : φ (letter cls (a + z) (cls o)) = 0) (hz : ∀ o, φ (z o) = φ (z' o)) (b : Poly X N) :
    φ (a o * b) = φ (z' o * b + foreign cls (a + z') o * b) := by
  have e : φ (foreign cls z o) = φ (foreign cls z' o) := by simp only [foreign, map_sum, hz]
  simp only [letter_eq_add_foreign, foreign_add, map_add, map_mul, Pi.add_apply, add_assoc, hz, e] at h ⊢
  rw [CharTwo.add_eq_zero.1 h]
  ring

/-- The foreign part reads only what the posts read. -/
theorem foreign_mem_supported {A : Set N} (h : ∀ o, post o ∈ supported (Table X) A) (o : O) :
    foreign cls post o ∈ supported (Table X) A := sum_mem fun o _ => h o

variable [DecidableEq X] {S : Symbols X N Cl} {p : O → Triples X Cl} {q r : Triples X Cl}

/-- The triples of the remainder Φb come from those of `b` and of the other posts in the bucket. -/
theorem foreign_mul_mem (h : ∀ o, post o ∈ S.span (p o)) {b : Poly X N} (hb : b ∈ S.span q)
    (e : ∀ o', o' ≠ o → cls o' = cls o → ∀ F G t F' G' t', p o' F G t → q F' G' t' →
      ∃ W V, r W V (t + t') ∧ W ⊆ F ∩ F' ∧ W ∪ V ⊆ (F ∪ G) ∩ (F' ∪ G')) :
    foreign cls post o * b ∈ S.span r := by
  rw [foreign, Finset.sum_mul]
  exact sum_mem fun o' ho' => Symbols.mul_mem_span_of_subset (h o') hb (e o' (by simp_all) (by simp_all))

end Post

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}

namespace Forest
variable {L : CutLaw σ Src Ty Cmp} {Rt Rc : Type} (F : Forest L Rt Rc) {H : Type} [Fintype H] (r : H → Rt)

/-- As a vertex, a root has the window that was prescribed for it. -/
theorem win_root (r : Rt) : F.win (r, []) = F.rootWin r := by simp [win]

/-- The sum of a family of roots, which serves as the mask z of a post. -/
noncomputable def roots : Poly X F.Node := ∑ h, MvPolynomial.X (r h, [])

variable [Fintype Ty] [Fintype Cmp]

/-- The same sum with every root opened once. -/
noncomputable def rootsOpened : Poly X F.Node := ∑ h, F.opened (r h, [])

/-- Each monomial of the opened sum has the window of one of the roots, and a multidegree of its opened form. -/
theorem rootsOpened_mem : F.rootsOpened r ∈ F.symbols.span fun W G t =>
    ∃ h, W = F.rootWin (r h) ∧ G = .univ ∧ t ∈ NodeClass.opened (F.cls (r h), []) :=
  sum_mem fun h _ => Symbols.Mon_le_span (F := F.rootWin (r h)) (fun _ ht => ⟨h, rfl, rfl, ht⟩)
    (F.win_root (r h) ▸ F.opened_mem (r h, []))

/-- The opened sum reads only children of the roots. -/
theorem rootsOpened_mem_supported :
    F.rootsOpened r ∈ supported (Table X) {ν | ∃ h c, ν = F.child (r h, []) c} :=
  sum_mem fun h _ => supported_mono (Set.range_subset_iff.2 fun c => by exact ⟨h, c, rfl⟩)
    (F.opened_mem_supported (r h, []))

variable {F r} in
/-- Where the relations of the roots hold, opening them does not change their sum. -/
theorem map_roots {φ : Poly X F.Node →+* F2} (h : ∀ h, F.OpensAt φ (r h, [])) :
    φ (F.roots r) = φ (F.rootsOpened r) := by
  simp only [roots, rootsOpened, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i

end Forest

end Pke.IndependentFactors
