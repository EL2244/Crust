import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.TermsInRowWindows

/-! # The windows of the sharing are large

Lemma 23.32, by induction on the height of a split mask, and from it the claims of Theorem 23.35 on large windows
(`covered`). The windows `F` of all factors are large for the pool of the staircase data. The windows `G` of the
coefficients are base-large: they need only nodes and the part of the stage 0. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Stair

open Pke.Keys Finset Fall

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} {F : Stair σ}
  {Cl : Type} {n b : ℕ} {w be : Finset X}

variable (F n) in
/-- The hypotheses (i) to (iii) of Lemma 23.32 on the mask window `w` and the cofactor window `be` of a split mask of
height `b`. -/
private structure Given (b : ℕ) (w be : Finset X) : Prop where
  le : b ≤ n
  win : Inside σ ⊥ 2 (F.Λ.low b)ᶜ w
  off : F.Off 2 be
  cof : Inside σ (F.Signed rightSign {i | b ≤ i.1 ∧ i.1 ≤ n}) 5 univ be

variable (F n) in
/-- The conclusions (a) to (c) of Lemma 23.32 for a split mask `D`, whose shares have the kinds `kd` and the names
`nm`. -/
private structure Drawn {Sy J Cp : Type} (b : ℕ) (w : Finset X) (D : Draw X Cl Sy J Cp) (kd : J → Fin 3)
    (nm : J → C.Area → C.Chunk) : Prop where
  /-- The pieces are large in any set `T` whose part in the staircase and in `low b` lies in the mask window. -/
  maskF : ∀ T, T ∩ F.staircase ∩ F.Λ.low b ⊆ w → ∀ c, Inside σ F.Cells 5 T (D.maskF c)
  maskG : ∀ c, F.Off 2 (D.maskG c)
  fstG : ∀ j c, F.Off 4 (D.fstG j c)
  snd : ∀ j, F.Off 2 (D.snd j)
  /-- The two factors of a share have first and second windows of one stage. -/
  prod : ∀ j, ∃ m ≤ n, (∀ c, F.First n m (kd j) (nm j) univ (D.fstF j c)) ∧ F.Second m (kd j) (nm j) (D.snd j)
  rest : ∀ W G, D.rest W G → Inside σ (F.Own n) 20 univ W ∧ F.Off 2 G

omit [Fintype Nd] in
/-- The heart of Claim 1 in the proof of Lemma 23.32, and the reason for the shape of the staircase. In the part of the
stage `b` a coordinate lies either in both the staircase and `low b`, or in neither, and then four nodes put it into `w
∩ be`. -/
private theorem Given.core (h : F.Given n b w be) (sound : F.Sound n) :
    Inside σ F.Cells 5 univ (w ∩ be ∪ F.staircase ∩ F.Λ.low b) := by
  refine (((inside_step b).nodes h.win.union).nodes h.off.union).mono le_rfl le_rfl subset_rfl ?_
  have := sound.step_inter_low h.le
  have := sound.step_inter_staircase h.le
  grind

/-- Lemma 23.28 for the two schemes of a step. -/
private theorem largeWindows_twin (hd : F.Distinct (b + 1)) (nm e) :
    F.LargeWindows b ((F.twin b w be nm).G e) (F.room b w be e) ((F.twin b w be nm).S e) kind fun x => nm (e, x) := by
  rw [twin_G]
  exact largeWindows_law hd (room_subset_staircase e)

/-- The submasks inherit the hypotheses. -/
private theorem Given.child (h : F.Given n (b + 1) w be) (sound : F.Sound n) (nm) (c : F.Child b) :
    F.Given n b ((F.twin b w be nm).rowWin c.1 ∪ F.maskNodes b c.2 \ F.Λ.low (b + 1))
      ((F.twin b w be nm).rowCof c.1) := by
  obtain ⟨r, m⟩ := c
  have le := h.le
  have law := largeWindows_twin (w := w) (be := be) (sound.distinct.mono (by omega)) nm
  refine ⟨by omega, ?_, ?_, ?_⟩
  -- (i): outside `low b`, the mask window of a submask contains the set of the nodes of its mask
  · have start : Inside σ ⊥ 0 (F.Λ.low b)ᶜ (F.Λ.low b)ᶜ := .self _
    have : Inside σ ⊥ 2 (F.Λ.low b)ᶜ ((F.Λ.low b)ᶜ ∩ F.maskNodes b m) := by
      obtain ⟨f, _ | i⟩ := m
      · simpa [maskNodes] using (start.node f.1).node f.1
      · simpa [maskNodes, inter_assoc] using (start.node f.1).node i.2.1
    refine this.mono le_rfl le_rfl subset_rfl (.trans ?_ subset_union_right)
    have := maskNodes_inter_low m
    grind [mem_compl]
  -- (ii) and (iii): its cofactor window is `be` or a common window
  · rcases r with _ | ⟨e, y⟩
    exacts [h.off, (law e).common y]
  · rcases r with _ | ⟨e, y⟩
    · exact h.cof.mono (Signed.mono (fun _ hi => ⟨(Nat.le_succ b).trans hi.1, hi.2⟩) fun _ _ => rfl) le_rfl subset_rfl
        subset_rfl
    · exact ((law e).signed y).mono (Signed.mono (fun _ hi => ⟨hi.ge, hi.trans_le (Nat.le_of_succ_le le)⟩)
        fun _ _ => rfl) le_rfl subset_rfl subset_rfl

omit [Fintype Nd] in
/-- Lemma 23.32 for the height 0. -/
private theorem Drawn.base (h : F.Given n 0 w be) (c : Cl) (kd nm) : F.Drawn n 0 w (.base w be c) kd nm := by
  have win : Inside σ ⊥ 2 univ w := by simpa [F.Λ.low_zero] using h.win
  refine ⟨fun T _ _ => win.mono bot_le (by omega) (subset_univ T) subset_rfl, fun _ => .univ, nofun, nofun, nofun, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨(h.cof.nodes win).mono (signed_le_own.trans (own_le_own fun _ hi => Nat.lt_succ_of_le hi.2)) (by omega)
    subset_rfl (inter_comm ..).subset, h.off⟩

omit [Fintype Nd] in
private theorem Drawn.mono {Sy J Cp : Type} {D : Draw X Cl Sy J Cp} {kd nm w'} (h : F.Drawn n b w D kd nm)
    (hw : w' ⊆ w) : F.Drawn n b w' D kd nm :=
  { h with maskF T hT := h.maskF T (hT.trans hw) }

/-- The induction step of Lemma 23.32. -/
private theorem Drawn.step {Name Col Mask Sy J Cp : Type} [Inhabited Cp] (h : F.Given n (b + 1) w be)
    (sound : F.Sound n) {κ : DrawRole → Cl} {A : Set Cl} {D : DrawChild Name Col Mask → Draw X Cl Sy J Cp}
    {kd : DrawProd Name Col F.full.Node ⊕ DrawChild Name Col Mask × J → Fin 3}
    {nm : DrawProd Name Col F.full.Node ⊕ DrawChild Name Col Mask × J → C.Area → C.Chunk}
    {a : Twin F.full Name Col Mask} (law : ∀ e, F.LargeWindows b (a.G e) (F.room b w be e) (a.S e)
      (fun x => kd (.inl (e, x))) fun x => nm (.inl (e, x)))
    (base : ∀ r, w ∩ be ⊆ a.rowWin r) (left : w ∩ F.Λ.low (b + 1) ⊆ a.E) (off : F.Off 2 a.cof)
    (ih : ∀ c, F.Drawn n b (a.rowWin c.1) (D c) (fun j => kd (.inr (c, j))) fun j => nm (.inr (c, j))) :
    F.Drawn n (b + 1) w (.step a κ A D) kd nm := by
  have le := h.le
  have hd : F.Distinct (b + 1) := sound.distinct.mono (by omega)
  -- Claim 1: the pieces of a row are large in `T`, if its window contains what `T` has of the staircase below `b + 1`
  have rowF (r T) (hT : T ∩ F.staircase ∩ F.Λ.low (b + 1) ⊆ a.rowWin r) (c) :
      Inside σ F.Cells 5 T (a.pieceWin D r c) := by
    have : Inside σ F.Cells 5 T (a.rowWin r) := (h.core sound).within (subset_univ T) (by have := base r; grind)
    rcases c with _ | ⟨_ | m, c⟩
    exacts [this, this, (ih (r, m)).maskF T ((inter_subset_inter_left (F.Λ.low_subset_succ b)).trans hT) c]
  -- the windows of their coefficients are outer
  have rowG (r c) : F.Off 2 (a.pieceCoefWin D r c) := by
    rcases c with (_ | z) | ⟨_ | m, c⟩
    exacts [off, (law _).common z, .univ, (ih (r, m)).maskG c]
  -- Claim 2: for a row (e, y) it is enough that its window contains the part of `U` in the support. Apply Claim 1 to
  -- the intersection of `U`, the cofactor window and the set that separates the schemes.
  have row {e y k c₀ T U} (hU : F.Uses b (leftSign (b, some (k, e))) {none} c₀ T U)
      (own : U ∩ F.room b w be e ⊆ (a.G e).own y) (c) :
      Inside σ (F.Cells ⊔ F.Signed (leftSign (b, some (k, e))) (firstSources n b)) (c₀ + 11) T
        (a.pieceWin D (some (e, y)) c ∩ U) := by
    have split : Inside σ (F.Signed _ (firstSources n b)) _ _ _ := (hU.coded hd e 0 fun _ => F.tag false).mono
      (Signed.mono (by rintro ⟨_, r⟩ ⟨rfl, hr⟩; exact ⟨by omega, by simpa [or_comm] using hr⟩) fun _ _ => rfl)
      le_rfl subset_rfl subset_rfl
    have cof : Inside σ (F.Signed (leftSign (b, some (k, e))) (firstSources n b)) 5 T be :=
      h.cof.mono (Signed.mono (fun _ hi => ⟨hi.2, .inl hi.1⟩) fun _ hi => (ite_eq_right (Nat.ne_of_gt hi.1)).symm)
        le_rfl (subset_univ T) subset_rfl
    refine ((split.inter cof
      (sound.distinct.apart_signed firstSources_subset firstSources_subset fun _ _ _ => rfl)).trans
      ((rowF (some (e, y)) _ ?_ c).within subset_rfl ?_)
      (apart_cells.mono le_rfl (sup_le signed_le_own signed_le_own)).symm).mono (by simp) (by omega) subset_rfl
      subset_rfl
    · have := base (some (e, y))
      change _ ⊆ (a.G e).own y at this ⊢
      simp only [room, Stair.split] at own
      grind
    · grind
  -- the pieces of the mask are those of the row ∗, and the submasks are covered by induction
  refine ⟨fun T hT => rowF none T ((subset_inter hT inter_subset_right).trans left), rowG none, ?_, ?_, ?_, ?_⟩
  · rintro (⟨e, x⟩ | x) c
    exacts [(rowG ..).inter ((law e).firstBaseWin_outer x), (ih _).fstG ..]
  · rintro (⟨e, x⟩ | x)
    exacts [(law e).second_outer x, (ih _).snd _]
  · rintro (⟨e, x⟩ | x)
    -- a new share: Claim 2 for the set U_ξ
    · refine ⟨b, by omega, fun c => ?_, (law e).second x⟩
      obtain ⟨U, hU, own, first⟩ := (law e).first x e
      exact ⟨e, (row hU own c).mono le_rfl le_rfl inter_subset_right (inter_subset_inter_left first)⟩
    · exact ((ih _).prod _).imp fun _ h => ⟨h.1, fun _ => h.2.1 _, h.2.2⟩
  · rintro _ _ (⟨e, v, f, c, rfl, rfl⟩ | ⟨c, hc⟩)
    -- a row times a mask ζ: Claim 2 for one side of the bipartition, and the node of the leaf
    · have one := (Uses.start (F := F.toFall) (b := b) (leftSign (b, some (2, e))) univ).sign hd true
      rw [insert_empty] at one
      refine ⟨((row (e := e) (k := 2) (y := .inr v) one ?_ c).node f.1).mono
        (sup_le cells_le_own (signed_le_own.trans (own_le_own firstSources_subset))) (by omega) subset_rfl ?_, rowG ..⟩
      · have := (law e).col v
        grind
      · have := la_subset_leaf f
        grind
    · exact (ih c).rest _ _ hc

/-- Lemma 23.32: the windows of a split mask are large. -/
private theorem Given.drawn (h : F.Given n b w be) (sound : F.Sound n) (κ : ℕ × DrawRole → Cl) (nm) :
    F.Drawn n b w (F.draw κ b w be nm) (F.shareKind b) nm := by
  induction b generalizing w be with
  | zero => exact .base h ..
  | succ b ih =>
    have le := h.le
    exact Drawn.step (kd := F.shareKind (b + 1)) (nm := nm) h sound
      (largeWindows_twin (sound.distinct.mono (by omega)) fun x => nm (.inl x))
      base_subset_rowWin subset_union_right h.off
      fun c => (ih (h.child sound (fun x => nm (.inl x)) c) fun j => nm (.inr (c, j))).mono subset_union_left

/-- The windows of the sharing are large, for abstract schemes and split masks. The rows of the left components count as
the stage `n`, so their products and posts have first and second windows as in (23.3), and the cross terms are large by
`First.cross`. -/
private theorem covered_top (sound : F.Sound n) {O I I' Name Col Mask Sy J Cp : Type}
    {a : Top F.full O I I' Name Col Mask} {kind : Name ⊕ Col × F.full.Node → Fin 3}
    {nt : O × I × (Name ⊕ Col × F.full.Node) → C.Area → C.Chunk} (ht : Function.Injective nt)
    (law : ∀ o i, F.LargeWindows n (a.G o i) F.staircase (a.S o i) kind fun x => nt (o, i, x))
    (mask : ∀ o i m, F.Off 2 ((a.G o i).mask m)) {D : O → TopTask I I' Name Col F.full.Node → Draw X Cl Sy J Cp}
    {kd : TopTask I I' Name Col F.full.Node × J → Fin 3}
    {nm : O × TopTask I I' Name Col F.full.Node × J → C.Area → C.Chunk} (hm : Function.Injective nm)
    (drawn : ∀ o c, F.Given n n (a.first o c.1 ∩ a.β o c.2.1) (a.second o c.1) →
      F.Drawn n n (a.first o c.1 ∩ a.β o c.2.1) (D o c) (fun j => kd (c, j)) fun j => nm (o, c, j))
    (κ : DrawRole → Cl) (A : Set Cl) :
    (a.share D κ A kind).Covered kd (Inside σ (F.Own n) 20) (Inside σ (· = F.step 0) 9 univ) := by
  have distinct := sound.distinct
  have firstG (o x) : F.Off 2 (a.firstCoefWin o x) := (law o x.1).firstBaseWin_outer x.2
  have secondG (o x) : F.Off 2 (a.second o x) := (law o x.1).second_outer x.2
  have second (o x) : F.Second n (kind x.2) (nt (o, x)) (a.second o x) := (law o x.1).second x.2
  have level : {i : ℕ × Option (Fin 4) | i.1 = n ∧ i.2 ∈ ({none} : Finset _)} ⊆ firstSources n n := by
    rintro ⟨_, r⟩ ⟨rfl, hr⟩
    exact ⟨le_rfl, .inr (.inl (by simpa using hr))⟩
  -- a criterion for the first windows in (23.3), by way of the set U_ξ
  have first (o x T W) (h : ∀ U, U ∩ F.staircase ⊆ a.first o x ∩ T → Inside σ F.Cells 5 U W) :
      F.First n n (kind x.2) (nt (o, x)) T W := by
    obtain ⟨U, hU, own, fst⟩ := (law o x.1).first x.2 true
    refine ⟨true, ((hU.within inter_subset_right (inter_subset_inter_right inter_subset_left)).trans (h (T ∩ U) ?_)
      (apart_cells.mono le_rfl signed_le_own).symm).mono
      (sup_le (le_sup_of_le_right (Signed.mono level fun _ _ => rfl)) le_sup_left) (by omega) subset_rfl subset_rfl⟩
    rw [Top.first]
    grind
  -- Lemma 23.32 applies to the split masks, since the set of the root lies in `low n`
  replace drawn (o c) := drawn o c ⟨le_rfl, ((Inside.self _).node σ.root).mono le_rfl (by omega) subset_rfl
    (by have := sound.root_subset; grind [mem_compl]), secondG o c.1, ((second o c.1).signed distinct).mono
      (Signed.mono (fun _ hi => ⟨hi.ge, hi.le⟩) fun _ _ => rfl) le_rfl subset_rfl subset_rfl⟩
  have post (o c i) := first o _ _ _ fun U hU => (drawn o c).maskF U (inter_subset_left.trans hU) i
  constructor
  -- the shares, and the products of opposite factors of two of them
  · exact fun o j c => let ⟨_, le, h, _⟩ := (drawn o j.1).prod j.2; (h c).short distinct le
  · exact fun o j c => ((drawn o j.1).fstG j.2 c).last sound
  · exact fun o j => let ⟨_, le, _, h⟩ := (drawn o j.1).prod j.2
      ⟨h.short distinct le, ((drawn o j.1).snd j.2).last sound⟩
  · intro o j o' j' c ne eq
    obtain ⟨_, le', h', -⟩ := (drawn o' j'.1).prod j'.2
    obtain ⟨_, le, -, h⟩ := (drawn o j.1).prod j.2
    exact ⟨(h' c).cross (eq ▸ h) distinct le' le (hm.ne ne),
      (((drawn o' j'.1).fstG j'.2 c).inter ((drawn o j.1).snd j.2)).last sound⟩
  -- the posts, and the coefficients in the masks of the left factors
  · exact fun o c => (post o c.1 c.2).short distinct le_rfl
  · exact fun o c => ((drawn o c.1).maskG c.2).last sound
  · rintro o i _ (rfl | ⟨y, rfl⟩)
    exacts [(Off.univ (c := 0)).last sound, ((law o i).common y).last sound]
  -- the monomials with a right factor: times a mask of a row, times R ζ, or times f and another product's g
  · rintro o o' j _ _ (⟨rfl, rfl, i, ⟨m, rfl⟩ | ⟨v, f, rfl⟩⟩ | ⟨x', x, ne, eq, rfl, rfl⟩)
    · exact ⟨(((mask _ i m).short sound).mono le_rfl (by omega) subset_rfl subset_rfl).within (subset_univ _)
        ((inter_comm ..).subset.trans (inter_subset_inter_right subset_union_left)), (Off.univ (c := 0)).last sound⟩
    · refine ⟨?_, (Off.univ (c := 0)).last sound⟩
      have := ((sound.staircase_large.inter ((Uses.start (fun _ => true) univ).sign distinct true rfl)
        (apart_cells.mono le_rfl signed_le_own)).node f.1).mono (own' := F.Own n) (c' := 20)
        (sup_le cells_le_own
          (signed_le_own.trans (own_le_own (by rw [insert_empty]; exact level.trans firstSources_subset))))
        (by omega) subset_rfl subset_rfl
      refine this.within (subset_univ _) ?_
      have := la_subset_leaf f
      have := (law o' i).col v
      change a.β o' j ∩ _ ⊆ _
      grind
    · refine ⟨?_, ((firstG ..).inter (secondG ..)).last sound⟩
      exact (first o' x' (a.β o' j) _ fun U hU => (sound.staircase_large.mono le_rfl (by omega) subset_rfl
        subset_rfl).within (subset_univ U) hU).cross (eq ▸ second o x) distinct le_rfl le_rfl (ht.ne ne)
  -- the monomials without data: the remainder of a split mask, or a split mask times another product's g
  · rintro o o' _ _ (⟨rfl, c, hc⟩ | ⟨c, i, x, ne, eq, rfl, rfl⟩)
    · exact ((drawn _ c).rest _ _ hc).imp .inl (·.last sound)
    · exact ⟨.inr ⟨c.2.1, (post o' c i).cross (eq ▸ second o x) distinct le_rfl le_rfl (ht.ne ne)⟩,
        (((drawn o' c).maskG i).inter (secondG ..)).last sound⟩

variable (F n) in
/-- The claims on large and base-large windows in Theorem 23.35(b), (c) and (Remainder form), for injective names. -/
theorem covered (κ : ℕ × DrawRole → Cl) {O I I' : Type} (α : O → I → Finset X) (β : O → I' → Finset X)
    (nt : O × F.TopProd I → C.Area → C.Chunk) (nm : O × F.Out n I I' → C.Area → C.Chunk) (top : F.Λ.B = n + 1)
    (distinct : F.Distinct (n + 1)) (cells : Set.InjOn F.cell {k | k ≤ n}) (ht : Function.Injective nt)
    (hm : Function.Injective nm) :
    (F.share κ n α β nt nm).Covered (F.outKind n) (Inside σ (F.Own n) 20) (Inside σ (· = F.step 0) 9 univ) := by
  have sound : F.Sound n := ⟨top, distinct, cells⟩
  unfold share
  refine covered_top sound (a := F.top n α β nt) ht (fun o i => ?_) (fun o i m => ?_) hm (fun o c h => ?_) _ _
  · rw [top_G]
    exact largeWindows_law distinct subset_rfl
  · rw [top_G]
    exact mask_outer m
  · exact h.drawn sound κ _

end Pke.IndependentFactors.Stair
