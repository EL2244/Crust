import AnyHardCode.Exponential.Cycle.Pivot

/-! # A lost option forces many images (Lemmas 13.9 to 13.12)

Let `b` be an option of an outer cell. Some symmetry that fixes `B + s` exchanges it with the pivot, and takes `p` to some
`p'`. The count for the pivot then applies to `b`. To save work, we make that count once for each `p'`, and not once for
each `b` as well. -/

noncomputable section
namespace AnyHardCode.Setting
open Complexity Equiv Equiv.Perm Finset

variable {c : ℕ} (S : Setting c) (B : Finset S.P) (p : S.P)

/-- The options of the outer cell of batch `m`. -/
abbrev Outer (m : Fin S.h) : Type := S.Opt ((false, m), .inr (true, true))

/-- The exchange of `b` with the pivot takes `p` to `p'`, and the pivot is kept when both are fixed. -/
@[efficient] abbrev exchanged (b : S.W) (s p' : S.P) : Line F2 :=
  S.claim (swap (S.anchor .pivot) b) S.real (insert (p, p') (insert s B).diag) ⋏
    S.kept (some true) (S.anchor .pivot) (insert p' (insert p B))

/-- **Lemma 13.9.** If the image of `p` keeps `b` and not the pivot, we use the inverse of the exchange. -/
@[efficient] def exchange (m : Fin S.h) (b : S.Outer m) (s : S.P) :
    (⋀ t, S.kept (some true) (S.anchor .pivot) (insert t (insert p B)) ⋎ S.kept (some true) b.1 (insert t (insert p B))) ⋏
      S.claim (swap (S.anchor .pivot) b.1) S.real (insert s B).diag ⊢ ⋁ p', S.exchanged B p b.1 s p' :=
  let σ := swap (S.anchor .pivot) b.1
  have involution (w) (hw : w ∈ S.real) : σ w ∈ S.real ∧ σ (σ w) = w := ⟨swap_mem (by simp) (by simp) hw, by simp [σ]⟩
  derive eitherKept & exchange => (S.extend p ⟮exchange⟯).lookUp eitherKept fun p' exchange kept =>
    kept.elim (fun pivot => .intro p' (exchange & pivot)) fun option =>
      have inverse : S.claim σ S.real (insert (p', p) (insert s B).diag) := S.invert involution ⟮exchange⟯
      (S.extend p ⟮inverse⟯).map fun p'' inverse =>
        have again : S.claim σ S.real (insert (p'', p) (insert (p, p') B.diag)) := S.invert involution ⟮inverse⟯
        S.widen (fun _ h => ⟨h, rfl⟩) ⟮inverse⟯ &
          S.pullKept (some true) (by simp [σ, swap_apply_of_ne_of_ne]) ⟮again, option⟯

/-! ## One formula for all the options and points -/

/-- Each outer cell has a good option `b` for which `A m b s` holds at every point `s`. -/
@[efficient] abbrev outer (A : ∀ m, S.Outer m → S.P → Line F2) : Line F2 :=
  ⋀ m, ⋁ b : S.Outer m, S.good b.1 B ⋏ ⋀ s, A m b s

section
variable {B} {A A' : ∀ m, S.Outer m → S.P → Line F2}

/-- A disjunct that is common to all these places is brought to the top. -/
@[efficient] def outOfOuter (Y : Line F2) (d : ∀ m b s, A m b s ⊢ A' m b s ⋎ Y) : S.outer B A ⊢ S.outer B A' ⋎ Y :=
  derive cells =>
    have cells : ⋀ m, (⋁ b : S.Outer m, S.good b.1 B ⋏ ⋀ s, A' m b s) ⋎ Y :=
      cells.map fun m cell => cell.cases fun b => assume good & places =>
        have places := places.map fun s place => d m b s ⟮place⟯
        (pullAll (A' m b) Y (2 * S.logH) S.some_points (S.h_mul_h ▸ S.few_points.le) ⟮places⟯).elim
          (fun places => .inl (.intro b (good & places))) .inr
    pullAll _ Y S.logH (by simpa using S.h_pos) (by simp [S.h_eq]) ⟮cells⟯

/-- A fact about each point `s` is sent down to its places. -/
@[efficient] def intoOuter {I : S.P → Line F2} (d : ∀ m b s, I s ⋏ A m b s ⊢ A' m b s) :
    (⋀ s, I s) ⋏ S.outer B A ⊢ S.outer B A' :=
  derive facts & cells => cells.map fun m cell => cell.map fun b => assume good & places =>
    good & (facts.zip places).map fun s place => d m b s ⟮place⟯

end

/-- Either `b` is kept when `s` is fixed, or `s` has `h` images under symmetries that fix all the outer cells. -/
@[efficient] abbrev orbit (b : S.W) (s : S.P) : Line F2 :=
  S.images S.h 1 (S.still (S.side false)) s B (S.kept none b (insert s B))

/-- The count has been made if the image `p'` is in `T`. -/
@[efficient] abbrev counted (T : Finset S.P) (b : S.W) (s : S.P) : Line F2 :=
  S.orbit (insert p B) b s ⋎ ⋁ p' : {p' // p' ∉ T}, S.exchanged B p b s p'.1

/-- The same at all places. This is the paper's `Φ`. -/
@[efficient] abbrev allCounted (T : Finset S.P) : Line F2 := S.outer (insert p B) fun _ b s => S.counted B p T b.1 s

/-- At the start no count has been made. We apply Lemma 13.9 at all places, side by side. -/
@[efficient] def exchanges :
    S.background (insert p B) ⋏ (⋀ s, S.good (S.anchor .pivot) (insert s B)) ⋏
      (⋀ m, ⋁ b : S.Outer m, ⋀ s, S.good b.1 (insert s B)) ⊢ S.allCounted B p ∅ :=
  derive background & pivot & cells => cells.map fun m cell => cell.map fun b option =>
    have eitherKept := S.eitherKept (some true) (insert p B) (S.anchor .pivot) b.1 ⟮background, pivot.at p, option.at p⟯
    option.at p & (pivot.zip option).map fun s good =>
      have exchanged := S.exchange B p m b s ⟮eitherKept, S.swapGood (by simp) ⟮good⟯⟯
      .inr (scatter (fun p' => ⟨p', notMem_empty _⟩) (fun p' => .refl (S.exchanged B p b.1 s p')) ⟮exchanged⟯)

/-! ## One count for each image of `p` -/

/-- Setting the case `p'` apart. -/
@[efficient] def setApart (T : Finset S.P) (p' : S.P) (b : S.W) (s : S.P) :
    S.counted B p T b s ⊢ S.counted B p (insert p' T) b s ⋎ S.exchanged B p b s p' :=
  derive place => place.elim (fun orbit => .inl (.inl orbit)) fun cases =>
    (setAside (S.exchanged B p b s) T p' ⟮cases⟯).elim (fun others => .inl (.inr others)) .inr

/-- **Lemma 13.10(b).** In that case, the count for the pivot applies to `b`. -/
@[efficient] def useCount (T : Finset S.P) (p' : S.P) (m : Fin S.h) (b : S.Outer m) (s : S.P) :
    S.images S.h 1 (S.still (S.side false)) s (insert p B) (S.kept none (S.anchor .pivot) (insert s (insert p' B))) ⋏
      S.counted B p T b.1 s ⊢ S.counted B p (insert p' T) b.1 s :=
  derive images & place => (S.setApart B p T p' b.1 s ⟮place⟯).elim id <| assume exchange & _ => .inl <|
    images.inside (fun _ => id) fun pivot => S.pullKept none (by simp [swap_apply_of_ne_of_ne]) ⟮exchange, pivot⟯

/-- The count for one `p'`. Either no place needs it, or some place supplies its premise. -/
@[efficient] def countOnce (T : Finset S.P) (p' : S.P) :
    S.background (insert p B) ⋏ S.allCounted B p T ⊢ S.allCounted B p (insert p' T) :=
  let supply (m) (b : S.Outer m) (s) : S.counted B p T b.1 s ⊢ S.counted B p (insert p' T) b.1 s ⋎ S.detour B p p' :=
    derive place => (S.setApart B p T p' b.1 s ⟮place⟯).elim .inl <| assume exchange & pivot =>
      .inr (S.widen (fun _ h => ⟨real_of_still h, swap_still (S.batchOf_option b) (by simp) h⟩) ⟮exchange⟯ & pivot)
  derive background & places => (S.outOfOuter _ supply ⟮places⟯).elim id fun detour =>
    S.intoOuter (S.useCount B p T p') ⟮S.manyImages B p p' ⟮background, detour⟯, places⟯

/-- **Lemma 13.11.** The counts, one `p'` after another. -/
@[efficient] def orbits :
    S.background (insert p B) ⋏ S.allCounted B p ∅ ⊢ S.background (insert p B) ⋏ S.allCounted B p univ :=
  .induct (fun T => S.background (insert p B) ⋏ S.allCounted B p T) univ fun T p' _ => both left (S.countOnce B p T p'.1)

/-- In the end no case is left. -/
@[efficient] def noCaseLeft (b : S.W) (s : S.P) : S.counted B p univ b s ⊢ S.orbit (insert p B) b s :=
  either (.refl _) <| absent _ _ _ fun _ _ sum =>
    (Gate.shares_any.1 sum).symm.trans (sum_eq_zero fun t _ => (t.2 (mem_univ _)).elim)

/-- **Lemma 13.12: the pivot is not lost.** Otherwise it could be moved to `h` kept options, with `h` images of `s` for
each. -/
@[efficient] def pivotKept (s : S.P) :
    S.background (insert p B) ⋏ S.allCounted B p univ ⊢ S.kept none (S.anchor .pivot) (insert s (insert p B)) :=
  let Ψ := S.kept none (S.anchor .pivot) (insert s (insert p B))
  let family (m) := ⋁ b : S.Outer m, S.kept none b.1 (insert s (insert p B)) ⋏ S.images S.h (swap (S.anchor .pivot) b.1)
    (insert (S.anchor .pivot) (S.still ((S.side false).erase (false, m)))) s (insert p B) Ψ
  derive background & cells =>
    have anchors := background.left.left
    have families : ⋀ m, family m ⋎ Ψ := cells.map fun _ cell => cell.cases fun b => assume good & places =>
      have eitherKept := S.eitherKept none _ (S.anchor .pivot) b.1 ⟮background, S.goodAnchor .pivot ⟮anchors⟯, good⟯
      have orbits := places.map fun t place => S.noCaseLeft B p b.1 t ⟮place⟯
      (eitherKept.at s).elim .inr fun kept => .inl <| .intro b <| kept &
        S.shift (forall_mem_insert .. |>.2 ⟨by simp [mem_still_iff (S.batchOf_option b)], fun w h => by
            rw [swap_still (S.batchOf_option b) (notMem_erase _ _) h]
            exact ⟨real_of_still h, still_mono (erase_subset _ _) h, rfl⟩⟩)
          (fun _ => S.pullKept none (by simp [swap_apply_of_ne_of_ne])) ⟮S.swapAnchor .pivot ⟮anchors, good⟯, orbits⟯
    (pullAll family Ψ S.logH (by simpa using S.h_pos) (by simp [S.h_eq]) ⟮families⟯).elim (g := id) fun families =>
      S.tooMany rfl ⟮S.countKept (I := S.Outer) false (S.side false) ∅ (fun _ b => b.1) ⟨S.h_pos, rfl⟩ (fun _ _ => by simp)
        (by simp) ⟨subset_rfl, subset_rfl⟩ ⟮families⟯⟯

end AnyHardCode.Setting
