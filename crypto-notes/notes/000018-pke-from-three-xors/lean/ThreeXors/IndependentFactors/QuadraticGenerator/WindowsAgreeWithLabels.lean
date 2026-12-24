import ThreeXors.IndependentFactors.QuadraticGenerator.ShortTermsInWindows

/-! # All windows of the generator are large

Theorem 21.32(a) (`all_short`). For Y₀ and the cofactors this holds by definition, and for the sectors it is part of
Lemma 21.30. What remains are the windows of the posts, which we check for each of the four constituents. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Quad.Frame

open Pke.Keys Finset Classical

variable {Nd J V Jx X : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X]
  {C : Codes} {b : ℕ} (Φ : Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ)

/-- The windows of the posts of the opening are large at the labels of their aggregates. -/
private theorem opening_posts_short (l) :
    (Φ.aggregateWindows lam Λ (.inl l)).All (Φ.Short σ (some (.inr (.inl l), 0))) := by
  rcases l with ⟨k, _⟩ | ⟨k, _⟩
  · exact fun i => .of_holds ((Φ.along_good lam Λ k).inside_win i.1.1.1 i.1.1.2.parent i.1.2 0).holds
  · exact fun i => .of_holds ((Φ.along_good lam Λ k).inside_win i.1.1.1 i.1.1.2.parent i.1.2 1).holds

/-- The windows of the posts of the unknown terms are large at the labels of their aggregates. -/
private theorem unknown_posts_short (l) :
    (Φ.aggregateWindows lam Λ (.inr (.inl l))).All (Φ.Short σ (some (.inr (.inr (.inl l)), 0))) := by
  rcases l with (k | k) | k | k <;> have good := Φ.joining_good lam Λ k
  · rintro ⟨⟨d, be, c⟩, rfl⟩
    exact .of_holds ((Φ.inside_known lam Λ d be 0).holds.trans_holds (good.inside_left (d, be, c)).holds)
  · exact fun j => .of_holds (good.pairs.pair j.1.1.1 j.1.1.2 j.1.2 1).holds
  · exact fun i => .of_holds (good.inside_next i.1.1 i.1.2 0).holds
  · exact fun j => .of_holds (good.inside_next j.1.1 j.1.2 1).holds

variable (top : Λ.B = b + 1)
include top

/-- The windows of the posts of the sharing are large at the labels of their aggregates. -/
private theorem sharing_posts_short (t) :
    (Φ.aggregateWindows lam Λ (.inr (.inr (.inl t)))).All (Φ.Short σ (some (.inr (.inr (.inr (.inl t))), 0))) := by
  rintro ⟨q, hq⟩
  have mark : (Φ.share lam Λ).mark ((Φ.share lam Λ).letter q) = Letters.mark b t := hq ▸ mark_letters ..
  have cover := Φ.share_windows_large lam Λ top (sg := fun _ => true) rfl
  refine .of_holds (c := 12) ?_
  simp only [label, useSign, stageSign]
  rcases e : Letters.mark b t with c | κ
  · obtain ⟨i, -, hi⟩ := cover.post_class q c (mark.trans e)
    exact (Φ.inside_side lam Λ (u := .input) (a := 0) (by simp) _ _).holds.mono le_rfl (by omega) subset_rfl hi.ge
  · simpa using! (cover.post q κ (mark.trans e)).holds

/-- The windows of the posts that copy the shares are large at the labels of their aggregates. -/
private theorem share_copy_posts_short (l) :
    (Φ.aggregateWindows lam Λ (.inr (.inr (.inr l)))).All (Φ.Short σ (some (.inr (.inr (.inr (.inr l))), 0))) := by
  have cover := Φ.share_windows_large lam Λ top (sg := fun _ => true) rfl
  rcases l with c | c <;> rintro ⟨j, rfl⟩
  exacts [.of_holds (cover.win_zero j).holds, .of_holds (cover.win_one j).holds]

/-- **Theorem 21.32(a).** Every window of the generator contains the set of a consistent term of at most 40 literals.
For a factor, the label of the factor satisfies the term. -/
theorem all_short (o : Option (Ty b × Fin 2)) : (Φ.lists lam Λ o).All (Φ.Short σ o) := by
  rcases o with _ | ⟨(_ | a') | t, a⟩
  · exact Listing.all_terms
  · rintro ⟨i, rfl⟩
    exact .of_holds (Φ.inside_item lam Λ i rfl).holds
  · rintro ⟨x, rfl⟩
    exact .of_holds (Φ.inside_gateBox lam Λ x.1 x.2 rfl rfl).holds
  · fin_cases a
    · rcases t with l | l | l | l
      exacts [Φ.opening_posts_short lam Λ l, Φ.unknown_posts_short lam Λ l, Φ.sharing_posts_short lam Λ top l,
        Φ.share_copy_posts_short lam Λ top l]
    · exact Listing.all_terms

end Pke.IndependentFactors.Quad.Frame
