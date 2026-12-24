import ThreeXors.IndependentFactors.Share.IntersectionsInOneRound
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.InclusionsOfRowWindows

/-! # The windows of one row scheme are large

Lemma 23.25, Definition 23.26 and Lemmas 23.27 and 23.28. A window is large if it contains the set of a term, that is,
of a few literals that do not conflict: `Inside σ own c T W` says that `W` is (own, c)-large in `T`. The windows of
coefficients are outer (`Off`), so they need only nodes and one fixed literal. The factors of the shares have first and
second windows, and two of these with different names have a large intersection (`First.cross`). `LargeWindows` collects
what holds for each scheme of the construction. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X}

/-- If two pools do not conflict with a third, then neither does their union. -/
theorem Apart.sup {o o' own : Lit Nd C → Prop} (h : Apart o own) (h' : Apart o' own) : Apart (o ⊔ o') own :=
  fun l l' hl => hl.elim (h l l') (h' l l')

/-- A large set can be intersected with a set described by nodes, since nodes conflict with nothing. -/
theorem Inside.nodes {own : Lit Nd C → Prop} {c c' : ℕ} {T W W' : Finset X} (h : Inside σ own c T W)
    (h' : Inside σ ⊥ c' T W') : Inside σ own (c + c') T (W ∩ W') :=
  (h.inter h' fun _ _ _ => nofun).mono (sup_le le_rfl bot_le) le_rfl subset_rfl subset_rfl

/-- Largeness passes to a smaller ambient set, and to any set that contains the given one there. -/
theorem Inside.within {own : Lit Nd C → Prop} {c : ℕ} {T T' W W' : Finset X} (h : Inside σ own c T W)
    (hT : T' ⊆ T) (hW : T' ∩ W ⊆ W') : Inside σ own c T' W' :=
  let ⟨L, hL, sub⟩ := h
  ⟨L, hL, (subset_inter inter_subset_left ((inter_subset_inter_right hT).trans sub)).trans hW⟩

/-- A set that is large outside `T` becomes large when `T` is added. -/
theorem Inside.union {own : Lit Nd C → Prop} {c : ℕ} {T W : Finset X} (h : Inside σ own c Tᶜ W) :
    Inside σ own c univ (W ∪ T) :=
  let ⟨L, hL, sub⟩ := h
  ⟨L, hL, by grind [mem_compl]⟩

namespace Fall
variable {F : Fall σ} {sg sg' : ℕ × Option (Fin 4) → Bool} {S S' : Set (ℕ × Option (Fin 4))} {b : ℕ}

/-- Lemma 23.25(c): two signed pools do not conflict if their sign patterns agree on their common sources. -/
theorem Distinct.apart_signed (h : F.Distinct b) (hS : S ⊆ {i | i.1 < b}) (hS' : S' ⊆ {i | i.1 < b})
    (e : ∀ i ∈ S, i ∈ S' → sg i = sg' i) : Apart (F.Signed sg S) (F.Signed sg' S') := by
  rintro _ _ ⟨i, hi, a, rfl⟩ ⟨i', hi', a', rfl⟩ clash
  obtain rfl : i = i' := h (hS hi) (hS' hi')
    (by simpa only [source_lit, Option.some.injEq] using source_eq_of_clash clash)
  rw [← e i hi hi'] at clash
  obtain ⟨_, _ | _⟩ := i <;> simp [lit, Lit.Clash] at clash

/-- Lemma 23.25(c): the set of a name contains that of one literal of the signed pool. -/
theorem inside_coded (sg : ℕ × Option (Fin 4) → Bool) (r y) {s} (hs : sg (b, some r) = s) (T : Finset X) :
    Inside σ (F.Signed sg {(b, some r)}) 1 T (T ∩ σ.coded s (F.code b r) y) :=
  ⟨_, .singleton ⟨_, rfl, y F.area₀, rfl⟩, hs ▸ inter_subset_inter_left (meet_reg_subset_coded ..)⟩

/-- The sets of two different names in one code, with any signs, have a large intersection: take the two literals at a
region where the names differ. -/
theorem inside_pair (s s' r) {y y'} (ne : y ≠ y') (T : Finset X) :
    Inside σ (F.Own {(b, some r)}) 2 T (T ∩ (σ.coded s (F.code b r) y ∩ σ.coded s' (F.code b r) y')) :=
  let ⟨_, clash, sub⟩ := exists_pair_subset_coded (σ := σ) s s' (F.code b r) ne
  ⟨_, ⟨clash, card_le_two, by simp [Own, source, src]⟩, inter_subset_inter_left sub⟩

/-- The set of a name in a code that is not yet used costs one more literal. -/
theorem Uses.coded {S : Finset (Option (Fin 4))} {c : ℕ} {T W : Finset X} (h : F.Uses b sg S c T W)
    (hd : F.Distinct (b + 1)) (s : Bool) (r : Fin 4) (y : C.Area → C.Chunk)
    (hs : sg (b, some r) = s := by simp [leftSign, rightSign]) (hr : some r ∉ S := by decide) :
    F.Uses b sg (insert (some r) S) (c + 1) T (W ∩ σ.coded s (F.code b r) y) :=
  hs ▸ h.lit hd hr _ (meet_reg_subset_coded _ (F.code b r) y F.area₀)

/-- `Uses` is monotone in the sources, the number of literals and the set. -/
theorem Uses.weaken {S S' : Finset (Option (Fin 4))} {c c' : ℕ} {T W W' : Finset X} (h : F.Uses b sg S c T W)
    (hW : T ∩ W ⊆ W') (hS : S ⊆ S' := by decide) (hc : c ≤ c' := by omega) : F.Uses b sg S' c' T W' :=
  (h.within subset_rfl hW).mono (Signed.mono (fun _ hi => ⟨hi.1, hS hi.2⟩) fun _ _ => rfl) hc subset_rfl subset_rfl

end Fall

namespace Stair
open Fall

variable [Fintype Nd] (F : Stair σ) (n : ℕ)

/-- The conditions on staircase data of height `n` (Definition 23.24): the filtration has length `n + 1`, and the stages
have different sources and different parts. -/
structure Sound : Prop where
  top : F.Λ.B = n + 1
  distinct : F.Distinct (n + 1)
  cells : Set.InjOn F.cell {k | k ≤ n}

/-- The pool of the literals of the parts of the stages. -/
def Cells (l : Lit Nd C) : Prop := ∃ k, l = F.step k

/-- `W` is `c`-outer (Definition 23.24): outside the staircase it contains the set of at most `c` nodes. -/
def Off (c : ℕ) (W : Finset X) : Prop := Inside σ ⊥ c F.staircaseᶜ W

/-- The sources that a first window of the stage `m` may use besides the code of its name: those of the later stages,
and the bipartition and the code that separates the two schemes of its own stage. -/
def firstSources (n m : ℕ) : Set (ℕ × Option (Fin 4)) := {i | i.1 ≤ n ∧ (m < i.1 ∨ i = (m, none) ∨ i = (m, some 0))}

/-- The sources of its stage that a second window of each kind may use besides the code of its name. -/
def secondSources : Fin 3 → Finset (Option (Fin 4)) := ![{none}, {none, some 1}, ∅]

/-- `W` is a first window inside `T`, of the stage `m`, the kind `k` and the name `y` (Definition 23.26). -/
def First (m : ℕ) (k : Fin 3) (y : C.Area → C.Chunk) (T W : Finset X) : Prop :=
  ∃ e, Inside σ (F.Cells ⊔ F.Signed (leftSign (m, some (k, e))) (firstSources n m)) 13
    (T ∩ σ.coded (k ≠ 2) (F.code m k.succ) y) W

/-- `W` is a second window of the stage `m`, the kind `k` and the name `y` (Definition 23.26). It is large on the other
side of the cut of its name than a first window. -/
def Second (m : ℕ) (k : Fin 3) (y : C.Area → C.Chunk) (W : Finset X) : Prop :=
  F.Uses m rightSign (secondSources k) 4 (σ.coded (k = 2) (F.code m k.succ) y) W

variable {F n} {m m' c c' : ℕ} {k : Fin 3} {y y' : C.Area → C.Chunk} {T W W' : Finset X}

section
omit [Fintype Nd]

/-- Lemma 23.25(c): the literals of the parts do not conflict with those of the stages. -/
theorem apart_cells {S} : Apart F.Cells (F.toFall.Own S) :=
  apart_of_source <| by rintro _ _ ⟨k, rfl⟩ ⟨⟨_, _ | _⟩, -, h⟩ <;> rw [h] <;> simp [step, source, src]

theorem cells_le_own : F.Cells ≤ F.Own n := fun _ => .inr

theorem own_le_own {S} (h : S ⊆ {i | i.1 < n + 1}) : F.toFall.Own S ≤ F.Own n := fun l hl => .inl (Own.mono h l hl)

theorem firstSources_subset : firstSources n m ⊆ {i | i.1 < n + 1} := fun _ hi => Nat.lt_succ_of_le hi.1

/-- Lemma 23.25(a): inside the part of the stage `m`, the staircase contains `low m`. -/
theorem Sound.step_inter_low (h : F.Sound n) (hm : m ≤ n) : σ.real (F.step m) ∩ F.Λ.low m ⊆ F.staircase :=
  subset_biUnion_of_mem (fun k => σ.real (F.step k) ∩ F.Λ.low k) (mem_range.2 (by have := h.top; omega))

/-- Lemma 23.25(a): inside the part of the stage `m`, the staircase lies in `low m`, because the parts are disjoint. -/
theorem Sound.step_inter_staircase (h : F.Sound n) (hm : m ≤ n) : σ.real (F.step m) ∩ F.staircase ⊆ F.Λ.low m := by
  intro x hx
  obtain ⟨hx, hz⟩ := mem_inter.1 hx
  obtain ⟨k, hk, hz⟩ := mem_biUnion.1 hz
  obtain ⟨hx', hz⟩ := mem_inter.1 hz
  have := h.top
  have := mem_range.1 hk
  rwa [h.cells hm (show k ≤ n by omega) (Option.some.inj
    (((System.mem_real_part.1 hx).2 rfl).symm.trans ((System.mem_real_part.1 hx').2 rfl)))]

/-- The set of the root lies in `low n`. -/
theorem Sound.root_subset (h : F.Sound n) : σ.la σ.root ⊆ F.Λ.low n := by
  simpa [← h.top, F.Λ.low_top] using F.Λ.start n σ.root (by rw [← h.top, F.Λ.dep_top, σ.depth_root])

/-- The part of a stage is the set of one literal. -/
theorem inside_step (m : ℕ) : Inside σ F.Cells 1 univ (σ.real (F.step m)) := ⟨_, .singleton ⟨m, rfl⟩, by simp⟩

/-- Lemma 23.25(a): the staircase is large, since it contains the intersection of the last part and the root. -/
theorem Sound.staircase_large (h : F.Sound n) : Inside σ F.Cells 2 univ F.staircase :=
  ((inside_step n).node σ.root).mono le_rfl le_rfl subset_rfl
    ((inter_subset_inter_left h.root_subset).trans (h.step_inter_low le_rfl))

theorem Off.univ : F.Off c univ := ⟨∅, .empty, subset_univ _⟩

theorem Off.mono (h : F.Off c W) (hW : W ⊆ W') (hc : c ≤ c' := by omega) : F.Off c' W' :=
  Inside.mono h le_rfl hc subset_rfl hW

/-- Lemma 23.25(b): an intersection of outer sets is outer. -/
theorem Off.inter (h : F.Off c W) (h' : F.Off c' W') : F.Off (c + c') (W ∩ W') := h.nodes h'

/-- Lemma 23.25(b): an outer set is base-large, because the part of the stage 0 is disjoint from the staircase. -/
theorem Off.last (h : F.Off c W) (sound : F.Sound n) (hc : c ≤ 8 := by omega) :
    Inside σ (· = F.step 0) 9 .univ W := by
  have : Inside σ (· = F.step 0) 1 .univ F.staircaseᶜ := ⟨_, .singleton rfl, fun x hx => mem_compl.2 fun hz => by
    simpa [F.Λ.low_zero] using sound.step_inter_staircase n.zero_le (mem_inter.2 ⟨by simpa using hx, hz⟩)⟩
  exact (this.trans h fun _ _ _ => nofun).mono (sup_le le_rfl bot_le) (by omega) subset_rfl subset_rfl

/-- Lemma 23.25(b): an outer set is large. -/
theorem Off.short (h : F.Off c W) (sound : F.Sound n) (hc : c ≤ 8 := by omega) : Inside σ (F.Own n) 9 .univ W :=
  (h.last sound hc).mono (fun _ hl => .inr ⟨0, hl⟩) le_rfl subset_rfl subset_rfl

/-- With a literal for its name, a first window is large in `T` for the parts and one left sign pattern. -/
theorem First.signed (h : F.First n m k y T W) (hd : F.Distinct (n + 1)) (hm : m ≤ n) :
    ∃ e, Inside σ (F.Cells ⊔ F.Signed (leftSign (m, some (k, e))) {i | i.1 < n + 1}) 14 T W := by
  refine h.imp fun e h => (((inside_coded (leftSign (m, some (k, e))) k.succ y ?_ T).trans h ?_).mono
    (sup_le (le_sup_of_le_right (Signed.mono (by simpa [Nat.lt_succ_iff]) fun _ _ => rfl))
      (sup_le_sup_left (Signed.mono firstSources_subset fun _ _ => rfl) _)) le_rfl subset_rfl subset_rfl)
  · fin_cases k <;> simp [leftSign]
  · exact ((apart_cells.mono le_rfl signed_le_own).sup
      (hd.apart_signed firstSources_subset (by simpa [Nat.lt_succ_iff]) fun _ _ _ => rfl)).symm

/-- A first window inside `T` is large in `T`. -/
theorem First.short (h : F.First n m k y T W) (hd : F.Distinct (n + 1)) (hm : m ≤ n) :
    Inside σ (F.Own n) 20 T W :=
  let ⟨_, h⟩ := h.signed hd hm
  h.mono (sup_le cells_le_own (signed_le_own.trans (own_le_own subset_rfl))) (by omega) subset_rfl subset_rfl

/-- The first claim of Lemma 23.27: a second window is large for the right sign pattern at its own stage. -/
theorem Second.signed (h : F.Second m k y W) (hd : F.Distinct (m + 1)) :
    Inside σ (F.Signed rightSign {i | i.1 = m}) 5 univ W := by
  refine (((inside_coded rightSign k.succ y ?_ univ).trans (h.mono le_rfl le_rfl inter_subset_right subset_rfl)
    (hd.apart_signed (by simp) (fun _ hi => hi.1.trans_lt m.lt_succ_self) fun _ _ _ => rfl)).mono
      (sup_le (Signed.mono (by simp) fun _ _ => rfl) (Signed.mono (fun _ hi => hi.1) fun _ _ => rfl)) le_rfl
      subset_rfl subset_rfl)
  fin_cases k <;> simp [rightSign]

/-- A second window is large. -/
theorem Second.short (h : F.Second m k y W) (hd : F.Distinct (n + 1)) (hm : m ≤ n) : Inside σ (F.Own n) 20 univ W :=
  (h.signed (hd.mono (by omega))).mono
    (signed_le_own.trans (own_le_own fun _ hi => hi.trans_lt (Nat.lt_succ_of_le hm))) (by omega) subset_rfl subset_rfl

/-- Lemma 23.27: a first and a second window of the same kind and with different names have a large intersection. At
different stages their sign patterns agree, and at the same stage a region tells the two names apart. -/
theorem First.cross (h' : F.First n m' k y' T W') (h : F.Second m k y W) (hd : F.Distinct (n + 1)) (hm' : m' ≤ n)
    (hm : m ≤ n) (ne : y' ≠ y) : Inside σ (F.Own n) 20 T (W' ∩ W) := by
  have level : {i : ℕ × Option (Fin 4) | i.1 = m} ⊆ {i | i.1 < n + 1} := fun _ hi => hi.trans_lt (Nat.lt_succ_of_le hm)
  obtain rfl | hne := eq_or_ne m' m
  -- the same stage: take both terms and two literals that tell the names apart
  · obtain ⟨e, h'⟩ := h'
    have low : {i : ℕ × Option (Fin 4) | i.1 = m' ∧ i.2 ∈ secondSources k} ⊆ {i | i.1 < n + 1} := fun _ hi => level hi.1
    have name : {(m', some k.succ)} ⊆ {i : ℕ × Option (Fin 4) | i.1 < n + 1} := by simpa [Nat.lt_succ_iff]
    refine ((inside_pair (k ≠ 2) (k = 2) k.succ ne T).trans
      ((h'.mono le_rfl le_rfl (inter_subset_inter_left inter_subset_left) subset_rfl).inter
        (h.mono le_rfl le_rfl (inter_subset_right.trans inter_subset_right) subset_rfl)
        ((apart_cells.mono le_rfl signed_le_own).sup (hd.apart_signed firstSources_subset low ?_)))
      ((apart_cells.sup ((hd.apart firstSources_subset name ?_).mono signed_le_own le_rfl)).sup
        ((hd.apart low name ?_).mono signed_le_own le_rfl)).symm).mono
      (sup_le (own_le_own name) (sup_le (sup_le cells_le_own (signed_le_own.trans (own_le_own firstSources_subset)))
        (signed_le_own.trans (own_le_own low)))) (by omega) subset_rfl subset_rfl
    -- the two terms can share only the bipartition, where their signs agree
    · rintro ⟨_, r⟩ ⟨-, hi | hi | hi⟩ ⟨rfl, hr⟩
      · exact absurd hi (lt_irrefl _)
      all_goals cases hi; fin_cases k <;> simp_all [secondSources, leftSign, rightSign]
    -- neither of them uses the code of the names
    · simp [firstSources]
    · fin_cases k <;> simp [secondSources]
  -- different stages: the left pattern of `m'` is the right pattern at the stage `m`
  · obtain ⟨e, h'⟩ := h'.signed hd hm'
    exact (h'.inter ((h.signed (hd.mono (by omega))).mono le_rfl le_rfl (subset_univ T) subset_rfl)
      ((apart_cells.mono le_rfl signed_le_own).sup (hd.apart_signed subset_rfl level fun i _ hi =>
        ite_eq_right (hi.trans_ne hne.symm)))).mono (sup_le (sup_le cells_le_own (signed_le_own.trans
          (own_le_own subset_rfl))) (signed_le_own.trans (own_le_own level))) (by omega) subset_rfl subset_rfl

end

section LargeWindows
variable {Name Col Mask : Type}

variable (F) in
/-- What Lemma 23.28 says of a row scheme of the stage `b` with the support `R`, the cuts `S` for its pads, and the
kinds `kd` and names `nm` of its products. The common windows are outer and large, the second factors have second
windows, and each product has the paper's set U_ξ for its first factor. -/
structure LargeWindows (b : ℕ) (G : Rows X Name Col Mask) (R : Finset X) (S : Col → F.full.Node → Finset X)
    (kd : Name ⊕ Col × F.full.Node → Fin 3) (nm : Name ⊕ Col × F.full.Node → C.Area → C.Chunk) : Prop where
  /-- The common windows are 2-outer. -/
  common : ∀ y, F.Off 2 (G.common y)
  /-- They are also large for the right sign pattern. -/
  signed : ∀ y, Inside σ (F.Signed rightSign {i | i.1 = b}) 5 univ (G.common y)
  /-- The second factor of a product has a second window. -/
  second : ∀ x, F.Second b (kd x) (nm x) (G.second F.full S x)
  /-- The set U_ξ is large inside the set of its name. It lies in the window of P_ξ, and inside the support also in the
  own window. -/
  first : ∀ x e, ∃ U, F.Uses b (leftSign (b, some (kd x, e))) {none} 2
    (σ.coded (kd x ≠ 2) (F.code b (kd x).succ) (nm x)) U ∧ U ∩ R ⊆ G.own (Rows.row x) ∧ U ⊆ G.firstWin F.full S x
  /-- The own window of a column contains one side of the bipartition, inside the support. -/
  col : ∀ w, R ∩ F.sign b true ⊆ G.own (.inr w)

variable {b : ℕ} {G : Rows X Name Col Mask} {R : Finset X} {S : Col → F.full.Node → Finset X}
  {kd : Name ⊕ Col × F.full.Node → Fin 3} {nm : Name ⊕ Col × F.full.Node → C.Area → C.Chunk}

/-- The window of the coefficient P_ξ is 2-outer. -/
theorem LargeWindows.firstBaseWin_outer (h : F.LargeWindows b G R S kd nm) (x) : F.Off 2 (G.firstBaseWin F.full x) := by
  rcases x with y | x
  exacts [.univ, h.common _]

/-- The window of Q_ξ is 2-outer. -/
theorem LargeWindows.second_outer (h : F.LargeWindows b G R S kd nm) (x) : F.Off 2 (G.second F.full S x) := by
  rcases x with y | x
  exacts [h.common _, (h.common _).mono subset_union_left]

end LargeWindows

section Law
variable {b d : ℕ} {D R : Finset X}
  {nm : RowName (σ.padTree F.J d F.lam) F.V F.Jx ⊕ RowCol (σ.padTree F.J d F.lam) F.V F.Jx × F.full.Node →
    C.Area → C.Chunk}

/-- Lemma 23.28(b): if the support lies in the staircase, then the common windows are 2-outer. -/
theorem common_outer (hR : R ⊆ F.staircase) (y) : F.Off 2 ((F.law b _ D R nm).common y) := by
  have start : Inside σ ⊥ 0 F.staircaseᶜ F.staircaseᶜ := .self _
  have sub : F.staircaseᶜ ∩ commonNodes y ⊆ (F.law b _ D R nm).common y :=
    .trans (by grind [mem_compl]) (commonNodes_sdiff_subset y)
  rcases y with (i | g) | _ | g
  · exact (start.node i.2.1).mono le_rfl (by omega) subset_rfl sub
  · exact ((start.node g.1.1.2.1).node g.2.1).mono le_rfl le_rfl subset_rfl ((inter_assoc ..).subset.trans sub)
  · exact start.mono le_rfl (by omega) subset_rfl (.trans (by simp [commonNodes]) sub)
  · exact (start.node g.1.2.1).mono le_rfl (by omega) subset_rfl sub

/-- Lemma 23.28(b): on the whole tree the mask windows are 2-outer too. -/
theorem mask_outer {nm} (m) : F.Off 2 ((F.law b F.full D F.staircase nm).mask m) := by
  have start : Inside σ ⊥ 0 F.staircaseᶜ F.staircaseᶜ := .self _
  have sub := sdiff_subset_mask (b := b) (D := D) (R := F.staircase) (nm := nm) m
  have := la_subset_leaf m.1
  obtain ⟨f, _ | i⟩ := m
  · exact (start.node f.1).mono le_rfl (by omega) subset_rfl (.trans (by grind [mem_compl]) sub)
  · refine ((start.node f.1).node i.2.1).mono le_rfl le_rfl subset_rfl (.trans ?_ sub)
    change _ ∩ F.full.lam i.2 ⊆ _
    grind [mem_compl]

variable (hd : F.Distinct (b + 1))
include hd

/-- Lemma 23.28(c): the second factor of a product has a second window. -/
theorem law_second_window (x) : F.Second b (kind x) (nm x)
    ((F.law b _ D R nm).second F.full (fun w ν => σ.coded true (F.code b 3) (nm (.inr (w, ν)))) x) := by
  have start := Uses.start (F := F.toFall) (b := b) rightSign
  rcases x with (i | g) | ⟨w, ν⟩
  · refine (((start (σ.coded false (F.code b 1) (nm (.inl (.inl i))))).node i.2.1).sign hd false).weaken
      (S' := secondSources 0) (c' := 4) (hS := by intro a; simp [secondSources]) (.trans ?_ (subset_common_input i))
    change _ ⊆ σ.la i.2.1 ∩ _ ∩ _
    grind
  · refine (((((start (σ.coded false (F.code b 2) (nm (.inl (.inr g))))).node g.1.1.2.1).node g.2.1).sign hd
      false).coded hd false 1 (nm (.inl (.inl g.1.1)))).weaken (S' := secondSources 1) (c' := 4)
      (hS := by intro a; simp [secondSources]; tauto) (.trans ?_ (subset_common_gate g))
    change _ ⊆ σ.la g.1.1.2.1 ∩ σ.la g.2.1 ∩ _ ∩ _ ∩ _
    grind
  · refine ((start (σ.coded true (F.code b 3) (nm (.inr (w, ν))))).node ν.1).weaken (S' := secondSources 2) (c' := 4)
      (.trans ?_ subset_union_right)
    change _ ⊆ σ.la ν.1 ∩ σ.coded true (F.code b 3) (nm (.inr (w, ν)))
    grind

/-- Lemma 23.28(c): the common windows are large for the right sign pattern. -/
theorem common_large (y) : Inside σ (F.Signed rightSign {i | i.1 = b}) 5 univ ((F.law b _ D R nm).common y) := by
  have start := Uses.start (F := F.toFall) (b := b) rightSign univ
  rcases y with y | v | g
  · exact (law_second_window hd (.inl y)).signed hd
  · exact (start.sign hd false).signed (inter_subset_right.trans (subset_common_wire v))
  · refine (((start.node g.1.2.1).sign hd false).coded hd false 1 (nm (.inl (.inl g.1)))).signed
      (.trans ?_ (subset_common_gateCol g))
    rw [univ_inter]
    exact subset_rfl

/-- Lemma 23.28(d): the set U_ξ, given by the name and the node of a product and one side of the bipartition, lies in
the window of P_ξ, and inside the support also in the own window. -/
theorem law_exists_first_set (x e) : ∃ U, F.Uses b (leftSign (b, some (kind x, e))) {none} 2
      (σ.coded (kind x ≠ 2) (F.code b (kind x).succ) (nm x)) U ∧ U ∩ R ⊆ (F.law b _ D R nm).own (Rows.row x) ∧
    U ⊆ (F.law b _ D R nm).firstWin F.full (fun w ν => σ.coded true (F.code b 3) (nm (.inr (w, ν)))) x := by
  have start (k : Fin 3) := Uses.start (F := F.toFall) (b := b) (leftSign (b, some (k, e)))
    (σ.coded (k ≠ 2) (F.code b k.succ) (nm x))
  have one {sg c T W} (h : F.Uses b sg (insert none ∅) c T W) : F.Uses b sg {none} c T W := by
    rwa [insert_empty] at h
  rcases x with y | ⟨w, ν⟩
  · have own := own_row (b := b) (D := D) (R := R) (nm := nm) y
    rcases y with i | g
    · refine ⟨_, one (((start 0).node i.2.1).sign hd false), .trans ?_ own.ge, subset_univ _⟩
      change σ.coded true (F.code b 1) _ ∩ _ ∩ _ ∩ _ ⊆ D ∪ σ.la i.2.1 ∩ (_ ∩ σ.coded true (F.code b 1) _)
      grind
    · refine ⟨_, one (((start 1).node g.2.1).sign hd false), .trans ?_ own.ge, subset_univ _⟩
      change σ.coded true (F.code b 2) _ ∩ _ ∩ _ ∩ _ ⊆ D ∪ σ.la g.2.1 ∩ (_ ∩ σ.coded true (F.code b 2) _)
      grind
  · refine ⟨_, one (((start 2).node ν.1).sign hd true), .trans ?_ (own_col w).ge, .trans ?_ subset_union_right⟩
    · grind
    · change σ.coded false (F.code b 3) _ ∩ _ ∩ _ ⊆ σ.la ν.1 \ σ.coded true (F.code b 3) (nm (.inr (w, ν)))
      grind [mem_coded_false]

/-- Lemma 23.28, for every scheme whose support lies in the staircase. -/
theorem largeWindows_law (hR : R ⊆ F.staircase) : F.LargeWindows b (F.law b _ D R nm) R
    (fun w ν => σ.coded true (F.code b 3) (nm (.inr (w, ν)))) kind nm where
  common := common_outer hR
  signed := common_large hd
  second := law_second_window hd
  first := law_exists_first_set hd
  col w := subset_union_right.trans (own_col w).ge

end Law

end Stair

end Pke.IndependentFactors
