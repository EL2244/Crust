import ShiftConjugacy.Reduction.RelatedHubs
/-!
# From a shift equivalence to a closed word (in place of Section 10)

The satellite matrices W and P W Q of the matched hubs are joined in two ways: by the given words P and Q, which go
negative, and by safe steps. Pairs that fix W remove the word Q. What acts on the left, followed by the safe way back,
is then a closed word. Of the three factors in Proposition 10.2, the one that realizes the multiplier is not needed,
because W is invertible over 𝒪.

So a single closed word leads from the class of A to the class of B (`ClosedRoute`). If no period is missing, every
closed word keeps the class, and Theorem 1.2 follows.

The choices are made in this order: the hubs, the radius r, the safety constant c, the number of isolated vertices, and
last the weight and the degree in `loops_can_be_filled`.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter WordGroups Signed Walks
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {o : ℕ → ℕ} {q : ℕ}

/-! ## Closing the loop -/

/-- **The given pair of words has the same effect on Y as one closed word.** -/
theorem close_the_words [Radius] [ThreeIndices ι] {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {W P Q : SeriesMatrix ι}
    {c : ℝ} {z : ι} (hY : KeptBySafeSteps c W Y) (hc : 0 < c) (hW : Frame W) (polynomial : MatrixIn polys W)
    (hz : IsolatedVertex W z) (hP : Word polys P) (hQ : Word polys Q) (graph : Plain (P * W * Q))
    (walk : SafeWalk c W (P * W * Q)) : ∃ U, Closed U ∧ (OnTerms Y U 1 ↔ Y P Q) := by
  have hW' : Frame (P * W * Q) := ⟨graph.polys.to𝒪, graph.nonneg, graph.acyclic, hW.inv.inv_of_words hP hQ⟩
  obtain ⟨P', wordP, limP, termsP⟩ := word_const hP
  obtain ⟨Q', wordQ, limQ, termsQ⟩ := word_const hQ
  -- The pair (P₀, Q₀) fixes W and keeps Y, and Q₀ undoes Q in the limit. So P P₀ alone leads to P W Q.
  obtain ⟨P₀, Q₀, fixing, null⟩ := stabilizer hY hW polynomial hz wordQ
  have out := wordP.mul fixing.left
  have arrives : (P' * P₀).map 𝒮.lim * W = P * W * Q := calc
    _ = (P' * P₀).map 𝒮.lim * W * (Q₀ * Q').map 𝒮.lim := by rw [null_lim null, mul_one]
    _ = P * (P₀.map 𝒮.lim * W * Q₀.map 𝒮.lim) * Q := by simp only [Matrix.map_mul, limP, limQ, mul_assoc]
    _ = _ := by rw [fixing.eq]
  -- T is the safe way back from P W Q to W, so T P P₀ is closed.
  obtain ⟨T, back⟩ := safe_walk_lifts hY hW walk.symm
  refine ⟨T * (P' * P₀), hW.closed_of_fixes (back.word.mul out) ?_, ?_⟩
  · rw [Matrix.map_mul, mul_assoc, arrives, back.eq]
  calc OnTerms Y (T * (P' * P₀)) 1
    _ ↔ OnTerms Y (P' * P₀) 1 := back.keep _ out arrives
    _ ↔ OnTerms Y (P' * P₀) (Q₀ * Q') := by
      rw [← null_words_on_right hY hW hc out (by rwa [arrives]) null .one, one_mul]
    _ ↔ OnTerms Y P' Q' := fixing.keep _ _ wordP wordQ
    _ ↔ Y P Q := by simp only [OnTerms, termsP, termsQ, Filter.eventually_const]

/-- If safe steps join the satellites of two related hubs, a closed word takes the class χ of one to that of the
other. -/
theorem HubRelated.exists_closed_word [Radius] [ThreeIndices ι] {D E : Hub ι} {m m' : Matrix τ (Option ι) Series}
    {f : Series} {z : ι} (h : HubRelated D m E m') (room : Room f) (hD : AdmissibleHub f D m) (hE : Plain E.W)
    (hz : IsolatedVertex D.W z) (walk : SafeWalk room.c D.W E.W) :
    ∃ U, Closed U ∧ ∀ᶠ n in atTop, signedClass room (D.act (U.map (𝒮.term n)) 1) m = signedClass room E m' := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, related, marks⟩ := h
  have words : E.W = P * D.W * Q := by simp only [related, Hub.hubMove, Hub.act]
  have arrives : signedClass room (D.act P Q) (m * onSatellites Q) = signedClass room E m' := by
    rw [← class_congr room marks, related, class_hubMove room _ _ hx hy]
  rw [words] at hE walk
  obtain ⟨U, closed, same⟩ :=
    close_the_words (hD.kept room (signedClass room E m')) room.c_pos hD.frame hD.plain.polys hz hP hQ hE walk
  exact ⟨U, closed, by simpa only [OnTerms, map_one_matrix, onSatellites_one, Matrix.mul_one] using same.2 arrives⟩

/-- A marked hub with room around it whose class is `start`, and a closed word that takes it to the class `finish`. The
orbits that `o` counts are within reach among the satellites. -/
structure ClosedRoute [Radius] (ι : Type) [Fintype ι] [DecidableEq ι] (start finish : Set (Marked τ)) (o : ℕ → ℕ)
    (q : ℕ) where
  hub : Hub ι
  mark : Matrix τ (Option ι) Series
  word : Matrix ι ι 𝒮
  {f : Series}
  room : Room f
  admissible : AdmissibleHub f hub mark
  reach : OrbitsWithinReach room.c hub.W o q
  closed : Closed word
  starts : signedClass room hub mark = start
  arrives : ∀ᶠ n in atTop, signedClass room (hub.act (word.map (𝒮.term n)) 1) mark = finish

/-- There is such a route, for some radius and some set of at least three satellites. -/
def HasClosedRoute (start finish : Set (Marked τ)) (o : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ (_ : Radius) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
    ThreeIndices ι ∧ Nonempty ι ∧ Nonempty (ClosedRoute ι start finish o q)

/-- **A closed word leads from one of two matched rich hubs to the other.** -/
theorem closedRoute_of_matched {D : Hub ι} {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series}
    (hD : RichHub D) (hE : RichHub E) (matched : Matched D m E m') (hm : MatrixIn polys (offHub m))
    (holds : HoldsOrbits D.W o q) :
    HasClosedRoute (chainClass D.mat (offHub m)) (chainClass E.mat (offHub m')) o q := by
  -- One radius and one room serve both hubs. With any isolated satellites added, χ is the class of each graph.
  obtain ⟨_, converges, large⟩ := exists_radius hD
  obtain ⟨room⟩ := exists_room hD.firstReturns_nonneg hD.firstReturns_const hD.firstReturns large
  have returnsE := matched.same_firstReturns hD.W hE.W
  have convergesE := matched.paths_converge hD.W hE.W converges
  -- Add the isolated satellites that make the hubs related, and then those that make space for the walks.
  obtain ⟨_, _, _, e, e', related⟩ := matched
  rw [← padCols_offHub, ← padCols_offHub] at related
  have admissible := AdmissibleHub.enlarge ⟨rfl, hD.isPolynomial, hm, hD.W, converges⟩ e
  have plainE : Plain (E.pad e').W := by rw [Hub.pad_W]; exact hE.W.pad e'
  obtain ⟨ν, _, _, g, z, three, isolated, walk, reach⟩ := related.exists_space (o := o) (q := q) admissible plainE
    room.c_pos (by rw [Hub.pad_W]; exact holds.pad hD.W.acyclic e)
  obtain ⟨U, closed, arrives⟩ := (related.enlarge g).exists_closed_word room (admissible.enlarge g)
    (by rw [Hub.pad_W]; exact plainE.pad g) isolated walk
  refine ⟨_, ν, _, _, three, ⟨z⟩,
    ⟨⟨_, _, U, room, admissible.enlarge g, reach, closed, ?_, arrives.mono fun n h => ?_⟩⟩⟩
  · rw [Hub.pad_pad, padCols_optionMap_twice, class_of_richHub room _ hD rfl converges]
  · rw [h, Hub.pad_pad, padCols_optionMap_twice, class_of_richHub room _ hE returnsE convergesE]

variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}

/-- **An order isomorphism between mixing shifts is the effect of a closed word.** -/
theorem exists_closedRoute (hA : Mixing A) (hB : Mixing B) (hR : IsPositiveEquivalence A B R) (q : ℕ) :
    HasClosedRoute (chainClass (presentationOf A) 1) (chainClass (presentationOf B) (toSeries R)) (orbits A) q := by
  obtain ⟨_, _, _, _, _, _, D, E, m, m', hD, hE, chainA, chainB, matched, holds⟩ := matched_hubs hA hB hR q
  rw [chainA.class_eq, chainB.class_eq]
  exact closedRoute_of_matched hD hE matched (chainA.matrixIn.1 .one) holds

/-! ## The closed words that keep the class -/

namespace ClosedRoute
variable [Radius] {start finish : Set (Marked τ)} (ρ : ClosedRoute ι start finish o q) {d : ℕ}

/-- The closed words that keep the class: the paper's 𝒦_left. -/
def Harmless : Matrix ι ι 𝒮 → Prop :=
  Preserves (fun P Q => signedClass ρ.room (ρ.hub.act P Q) (ρ.mark * onSatellites Q) = finish) ρ.hub.W ρ.hub.W ρ.hub.W

theorem small_loops : ContainsSmallLoops ρ.Harmless :=
  small_loops_preserve (ρ.admissible.kept _ finish) ρ.admissible.frame ρ.room.c_pos

theorem rotates [ThreeIndices ι] (hd : 2 ≤ d) (h : 0 < o d) : Rotates ρ.Harmless d :=
  rotation_preserves (ρ.admissible.kept _ finish) ρ.admissible.frame ρ.room.c_pos hd (ρ.reach.one d (by omega) h)

theorem exchanges [ThreeIndices ι] (hd : 1 ≤ d) (hq : d ≤ q) (h : 2 ≤ o d) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ρ.Harmless (exchange i j l d) :=
  exchange_preserves (ρ.admissible.kept _ finish) ρ.admissible.frame ρ.room.c_pos hd (ρ.reach.two d hd hq h)

/-- If the word of the route is harmless, the two classes are the same. -/
theorem start_eq_finish (h : ρ.Harmless ρ.word) : start = finish := by
  have same := Preserves.keep h 1 .one (by rw [map_one_matrix, one_mul])
  simp only [OnTerms, Matrix.mul_one, map_one_matrix, onSatellites_one, Hub.act_one, ρ.starts,
    Filter.eventually_const] at same
  exact same.1 ρ.arrives

end ClosedRoute

/-- **If no period is missing, every order isomorphism between mixing shifts is realizable.** This is Theorem 1.2
for matrices. -/
theorem realizable_of_all_periods (hA : Mixing A) (hB : Mixing B) (hR : IsPositiveEquivalence A B R)
    (periods : ∀ k, 2 ≤ k → 0 < orbits A k) : RealizableBySteps A B R := by
  obtain ⟨_, ν, _, _, _, _, ⟨route⟩⟩ := exists_closedRoute hA hB hR 0
  have harmless := route.small_loops.all_closed (fun d hd => route.rotates hd (periods d hd)) route.closed
  exact realizable_of_chain hA.nonneg hB.nonneg hR.isEquivalence.AR
    (chain_of_class_eq (plain_presentationOf hB.nonneg).presentation (route.start_eq_finish harmless))

end ShiftConjugacy
