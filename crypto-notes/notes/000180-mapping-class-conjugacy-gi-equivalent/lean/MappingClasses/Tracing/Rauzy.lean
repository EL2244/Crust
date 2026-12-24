import MappingClasses.Words.Operations

/-!
# A Euclidean algorithm for interval exchanges

A *strip* translates an interval of integers, and carries a word. Think of it as a bundle of parallel strands. Suppose
that some strips together permute the points `0, …, M - 1`. We want the word that is read along the orbit of `0`.

Remove the *top* strip, which is the one that leaves from the highest points, and prolong through it the strips that
arrive there. If it overlaps itself they go through it many times, which is a division with remainder. Just one other
strip has to be split. Then reverse all strips, and repeat. This is an accelerated form of Rauzy induction.

The lower part of the strip that was split is the next top strip. Its width, times the product of `2 w²` over the
non-zero widths `w` of the other strips, is at least halved in every round. So there are only polynomially many rounds.
The proof of Lemma A.1 of note 000179 on braids is similar, but compares two bands at a time.
-/

noncomputable section

namespace MappingClasses

open Complexity

/-- The strip takes `source + k` to `target + k` for `k < width`. -/
structure Strip (β : Type) where
  source : ℕ
  target : ℕ
  width : ℕ
  word : Word β

namespace Strip

variable {β : Type} {M : ℕ} {b top j : Strip β} {l rest : List (Strip β)} {back : Bool}

/-- The same strip in the other direction. Its word is left as it is. -/
def reverse (b : Strip β) : Strip β := ⟨b.target, b.source, b.width, b.word⟩

/-- The indicator function of the interval `[a, a + n)`. -/
def cover (a n x : ℕ) : ℕ := if a ≤ x ∧ x < a + n then 1 else 0

/-- The sources of the strips tile `[0, M)`, and so do the targets. -/
structure Tile (l : List (Strip β)) (M : ℕ) : Prop where
  source : ∀ x, (l.map fun b => cover b.source b.width x).sum = cover 0 M x
  target : ∀ x, (l.map fun b => cover b.target b.width x).sum = cover 0 M x

theorem Tile.reverse (h : Tile l M) : Tile (l.map reverse) M :=
  ⟨fun x => by rw [List.map_map]; exact h.target x, fun x => by rw [List.map_map]; exact h.source x⟩

theorem Tile.perm (h : Tile l M) (p : l.Perm rest) : Tile rest M :=
  ⟨fun x => (p.map _).sum_eq.symm.trans (h.source x), fun x => (p.map _).sum_eq.symm.trans (h.target x)⟩

theorem Tile.target_le (h : Tile l M) (hb : b ∈ l) : b.width = 0 ∨ b.target + b.width ≤ M := by
  have := (List.le_sum_of_mem (List.mem_map_of_mem hb)).trans_eq (h.target (b.target + b.width - 1))
  grind [cover]

theorem Tile.disjoint (h : Tile (top :: l) M) (pos : 0 < top.width) (hb : b ∈ l) :
    b.width = 0 ∨ b.target + b.width ≤ top.target ∨ top.target + top.width ≤ b.target := by
  have one := h.target (max b.target top.target)
  have le := List.le_sum_of_mem <|
    List.mem_map_of_mem (f := fun c => cover c.target c.width (max b.target top.target)) hb
  rw [List.map_cons, List.sum_cons] at one
  generalize (l.map (_ : Strip β → ℕ)).sum = n at one le
  grind [cover]

theorem Tile.exists_target (h : Tile l M) {x : ℕ} (lt : x < M) : ∃ b ∈ l, b.target ≤ x ∧ x < b.target + b.width := by
  obtain ⟨_, mem, pos⟩ := List.sum_pos_iff_exists_pos_nat.1
    ((h.target x).symm ▸ (by simp [cover, lt] : 0 < cover 0 M x))
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 mem
  exact ⟨b, hb, by grind [cover]⟩

/-! ## One round -/

/-- How far the top strip moves points down. -/
def shift (top : Strip β) : ℕ := top.source - top.target

/-- A strand that arrives above the target of the top strip goes through it this many times, or once more. -/
def laps (top : Strip β) : ℕ := top.width / top.shift

/-- Strands that arrive at this point or above it go through the top strip once more. -/
def cut (top : Strip β) : ℕ := top.source + top.laps * top.shift

/-- How often a strand that arrives at `x` goes through the top strip. -/
def passes (top : Strip β) (x : ℕ) : ℕ := if top.cut ≤ x then top.laps + 1 else if top.target ≤ x then top.laps else 0

/-- One word and then another, along strips that may have been reversed. -/
def join (back : Bool) (u v : Word β) : Word β := if back then v ++ u else u ++ v

/-- The strip `b`, prolonged through the top strip. -/
def prolong (back : Bool) (top b : Strip β) : Strip β :=
  ⟨b.source, b.target - top.passes b.target * top.shift, b.width, join back b.word (top.word.pow (top.passes b.target))⟩

/-- The part of the strip that arrives below `c`. -/
def below (b : Strip β) (c : ℕ) : Strip β := ⟨b.source, b.target, c - b.target, b.word⟩

/-- The other part. -/
def above (b : Strip β) (c : ℕ) : Strip β := ⟨b.source + (c - b.target), c, b.target + b.width - c, b.word⟩

/-- The strips, with the top one set apart. The flag `back` says whether they have been reversed. -/
structure State (β : Type) where
  back : Bool
  top : Strip β
  rest : List (Strip β)

/-- Split the strip `j`, prolong its parts and the other strips, and reverse them. -/
def remove (back : Bool) (top j : Strip β) (rest : List (Strip β)) : State β :=
  ⟨!back, (prolong back top (j.below top.cut)).reverse, ((j.above top.cut :: rest).map (prolong back top)).map reverse⟩

open Classical in
/-- One round. Nothing happens once all strips but the top one are empty. -/
def State.step (s : State β) : State β :=
  match s.rest.find? fun j => j.target < s.top.cut ∧ s.top.cut ≤ j.target + j.width with
  | some j => remove s.back s.top j (s.rest.erase j)
  | none => s

/-- The strips still permute an initial interval. -/
structure State.Valid (s : State β) : Prop where
  pos : 0 < s.top.width
  tile : Tile (s.top :: s.rest) (s.top.source + s.top.width)

private theorem laps_spec (top : Strip β) : top.laps * top.shift ≤ top.width ∧
    (top.shift = 0 ∧ top.laps * top.shift = 0 ∨ top.width < top.laps * top.shift + top.shift) ∧
    (top.laps * top.shift = 0 ∨ top.shift ≤ top.laps * top.shift) := by
  refine ⟨Nat.div_mul_le_self _ _, ?_, ?_⟩
  · rcases top.shift.eq_zero_or_pos with zero | pos
    exacts [.inl (by simp [zero]), .inr (Nat.lt_div_mul_add pos)]
  · rcases top.laps.eq_zero_or_pos with zero | pos
    exacts [.inl (by simp [zero]), .inr (Nat.le_mul_of_pos_left _ pos)]

private theorem passes_mul (top : Strip β) (x : ℕ) : top.passes x * top.shift =
    if top.cut ≤ x then top.laps * top.shift + top.shift else if top.target ≤ x then top.laps * top.shift else 0 := by
  unfold passes
  split_ifs <;> simp [Nat.add_mul]

/-- Either we have finished, or some strip `j` arrives just below the cut and is split there. -/
theorem State.step_cases (s : State β) : s.step = s ∧ (s.Valid → s.top.source = 0) ∨ ∃ j rest, s.rest.Perm (j :: rest) ∧
    j.target < s.top.cut ∧ s.top.cut ≤ j.target + j.width ∧ s.step = remove s.back s.top j rest := by
  classical
  unfold step
  split
  next j found =>
    have holds := List.find?_some found
    rw [decide_eq_true_eq] at holds
    exact .inr ⟨j, _, List.perm_cons_erase (List.mem_of_find?_eq_some found), holds.1, holds.2, rfl⟩
  next nothing =>
    refine .inl ⟨rfl, fun valid => by_contra fun ne => ?_⟩
    have spec := laps_spec s.top
    obtain ⟨j, mem, holds⟩ := valid.tile.exists_target (x := s.top.cut - 1) (by unfold cut; omega)
    have := valid.tile.target_le List.mem_cons_self
    have : s.top.cut = s.top.source + s.top.laps * s.top.shift := rfl
    have : s.top.shift = s.top.source - s.top.target := rfl
    rcases List.mem_cons.1 mem with rfl | mem
    · omega
    · exact List.find?_eq_none.1 nothing j mem (decide_eq_true (by omega))

theorem Tile.split {c : ℕ} (h : Tile (top :: j :: rest) M) (lt : j.target < c) (le : c ≤ j.target + j.width) :
    Tile (top :: j.below c :: j.above c :: rest) M := by
  constructor <;> intro x
  · rw [← h.source x]
    simp only [List.map_cons, List.sum_cons]
    generalize (rest.map (_ : Strip β → ℕ)).sum = n
    grind [cover, below, above]
  · rw [← h.target x]
    simp only [List.map_cons, List.sum_cons]
    generalize (rest.map (_ : Strip β → ℕ)).sum = n
    grind [cover, below, above]

/-- All strands of `b` go through the top strip equally often. -/
def Fits (top b : Strip β) : Prop := b.width = 0 ∨ b.target + b.width ≤ top.source + top.width ∧
  (b.target + b.width ≤ top.target ∨ top.target + top.width ≤ b.target) ∧
  (b.target + b.width ≤ top.cut ∨ top.cut ≤ b.target)

/-- After the split, no strip straddles the cut. -/
theorem Tile.fits (h : Tile (top :: j.below top.cut :: rest) (top.source + top.width)) (pos : 0 < top.width)
    (lt : j.target < top.cut) (hb : b ∈ j.below top.cut :: rest) : top.Fits b := by
  have := h.target_le (List.mem_cons_of_mem _ hb)
  have := h.disjoint pos hb
  rcases List.mem_cons.1 hb with rfl | hb
  · grind [Fits, below]
  · have := (h.perm (.swap ..)).disjoint (by simpa [below] using lt) (List.mem_cons_of_mem _ hb)
    grind [Fits, below]

/-- The prolonged strips permute the points below the top strip. -/
theorem Tile.prolong (h : Tile (top :: l) (top.source + top.width)) (pos : 0 < top.width) (fits : ∀ b ∈ l, top.Fits b) :
    Tile (l.map (prolong back top)) top.source := by
  have spec := laps_spec top
  have le := h.target_le List.mem_cons_self
  have cut : top.cut = top.source + top.laps * top.shift := rfl
  have shift : top.shift = top.source - top.target := rfl
  constructor <;> intro x
  · have := h.source x
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Strip.prolong] at this ⊢
    generalize (l.map (_ : Strip β → ℕ)).sum = n at this
    grind [cover]
  -- The strand that now arrives at `x` used to arrive at `y`.
  obtain ⟨y, hy⟩ : ∃ y, y = if top.source ≤ x then top.source + top.width else if x < top.target then x else
    if x + top.laps * top.shift < top.target + top.width then x + top.laps * top.shift + top.shift else
      x + top.laps * top.shift := ⟨_, rfl⟩
  have := h.target y
  rw [List.map_cons, List.sum_cons] at this
  rw [List.map_map, List.map_congr_left (g := fun b => cover b.target b.width y) fun b hb => ?_]
  · generalize (l.map (_ : Strip β → ℕ)).sum = n at this
    generalize top.laps * top.shift = q at *
    unfold cover at this ⊢
    split_ifs at hy this ⊢ <;> omega
  · have fit := fits b hb
    simp only [Function.comp, Strip.prolong, passes_mul, cover, Fits] at fit ⊢
    generalize top.laps * top.shift = q at *
    refine if_congr ?_ rfl rfl
    split_ifs at hy ⊢ <;> omega

theorem State.Valid.step {s : State β} (h : s.Valid) : s.step.Valid := by
  obtain ⟨same, -⟩ | ⟨j, rest, perm, lt, le, eq⟩ := s.step_cases
  · rwa [same]
  have split := (h.tile.perm (perm.cons _)).split lt le
  rw [eq]
  refine ⟨Nat.sub_pos_of_lt lt, ?_⟩
  have top : (remove s.back s.top j rest).top.source + (remove s.back s.top j rest).top.width = s.top.source := by
    have fit := split.fits h.pos lt List.mem_cons_self
    have := laps_spec s.top
    have := h.tile.target_le List.mem_cons_self
    have := h.pos
    have : s.top.cut = s.top.source + s.top.laps * s.top.shift := rfl
    have : s.top.shift = s.top.source - s.top.target := rfl
    simp only [remove, reverse, prolong, below, passes_mul, Fits] at fit ⊢
    split_ifs <;> omega
  exact top ▸ (split.prolong (back := s.back) h.pos fun _ => split.fits h.pos lt).reverse

/-! ## The number of rounds -/

/-- What a strip other than the top one contributes to the potential. -/
def mass (b : Strip β) : ℕ := max 1 (2 * b.width ^ 2)

/-- A positive integer that is halved in every round. -/
def State.potential (s : State β) : ℕ := s.top.width * (s.rest.map mass).prod

theorem State.Valid.potential_pos {s : State β} (h : s.Valid) : 0 < s.potential :=
  Nat.mul_pos h.pos (List.prod_pos (List.forall_mem_map.2 fun _ _ => le_max_left 1 _))

/-- A round halves the potential, unless we have finished. This comes down to `2 x y ≤ (x + y)²` for the widths of the
two parts of the strip that is split. -/
theorem State.Valid.halves {s : State β} (h : s.Valid) :
    s.step = s ∧ s.top.source = 0 ∨ 2 * s.step.potential ≤ s.potential := by
  obtain ⟨same, done⟩ | ⟨j, rest, perm, lt, le, eq⟩ := s.step_cases
  · exact .inl ⟨same, done h⟩
  have inside := h.tile.target_le (List.mem_cons_of_mem _ (perm.mem_iff.2 List.mem_cons_self))
  have key (x y : ℕ) (hy : y ≤ s.top.width) : 2 * (x * max 1 (2 * y ^ 2)) ≤ s.top.width * (2 * (x + y) ^ 2) := by
    rcases y.eq_zero_or_pos with rfl | pos
    · exact le_trans (by simpa [sq] using Nat.le_mul_self x) (Nat.le_mul_of_pos_left _ h.pos)
    rw [max_eq_right (Nat.mul_pos two_pos (Nat.pow_pos pos))]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hy)
    linarith [Nat.zero_le (y * (x ^ 2 + y ^ 2))]
  have := key (s.top.cut - j.target) (j.target + j.width - s.top.cut) (by unfold cut; omega)
  rw [show s.top.cut - j.target + (j.target + j.width - s.top.cut) = j.width by omega] at this
  have := Nat.mul_le_mul_right (rest.map mass).prod (this.trans (Nat.mul_le_mul_left _ (le_max_right 1 _)))
  rw [eq, potential, potential, (perm.map _).prod_eq]
  simp only [remove, List.map_map, List.map_cons, List.prod_cons, Nat.mul_assoc] at this ⊢
  exact .inr this

theorem State.Valid.iterate {s : State β} (h : s.Valid) (n : ℕ) : (State.step^[n] s).Valid :=
  Function.Iterate.rec Valid h (fun _ => .step) n

theorem State.Valid.source_eq_zero {s : State β} (h : s.Valid) {n : ℕ} (lt : s.potential < 2 ^ n) :
    (State.step^[n] s).top.source = 0 := by
  induction n generalizing s with
  | zero => exact absurd h.potential_pos (by omega)
  | succ n ih =>
    obtain ⟨same, done⟩ | le := h.halves
    · rwa [Function.iterate_fixed same]
    · exact ih h.step (by omega)

/-! ## The words stay right -/

variable {Q : Word β → ℕ → Prop} {x y z : ℕ} {u v : Word β}

/-- Think of `Q u x` as saying that one reads `u` on the way from `0` to `x`. Then this says that one reads `w` on the
way from `x` to `y`. At `0` the journey begins afresh. -/
def Reads (Q : Word β → ℕ → Prop) (x : ℕ) (w : Word β) (y : ℕ) : Prop :=
  ∀ u, (if x = 0 then u = ⟨[]⟩ else Q u x) → Q (u ++ w) y

theorem Reads.append (h : Reads Q x u y) (ne : y ≠ 0) (h' : Reads Q y v z) : Reads Q x (u ++ v) z := fun w hw => by
  rw [show w ++ (u ++ v) = w ++ u ++ v from Word.ext (by simp)]
  exact h' _ (by rw [ite_eq_right ne]; exact h w hw)

/-- The word of the strip is the one that is read along each of its strands. -/
def Right (Q : Word β → ℕ → Prop) (back : Bool) (b : Strip β) : Prop :=
  ∀ k < b.width,
    if back then Reads Q (b.target + k) b.word (b.source + k) else Reads Q (b.source + k) b.word (b.target + k)

theorem Right.reverse (h : Right Q back b) : Right Q (!back) b.reverse := by
  cases back <;> exact h

theorem Right.prolong (h : Right Q back b) (htop : Right Q back top) (le : top.target ≤ top.source)
    (fits : top.Fits b) : Right Q back (prolong back top b) := by
  suffices ∀ i ≤ top.passes b.target,
      Right Q back ⟨b.source, b.target - i * top.shift, b.width, join back b.word (top.word.pow i)⟩ from this _ le_rfl
  intro i hi
  induction i with
  | zero =>
    rwa [show join back b.word (top.word.pow 0) = b.word by cases back <;> exact Word.ext (by simp [join]),
      Nat.zero_mul]
  | succ i ih =>
    intro k (hk : k < b.width)
    have : top.shift = top.source - top.target := rfl
    obtain ⟨m, lt, eq⟩ : ∃ m < top.width, b.target = top.source + i * top.shift + (m - k) ∧ k ≤ m := by
      have far := (Nat.mul_le_mul_right top.shift hi).trans_eq (passes_mul ..)
      have := laps_spec top
      have : top.cut = top.source + top.laps * top.shift := rfl
      have : top.shift = 0 → top.laps = 0 := fun zero => by simp [laps, zero]
      rw [Nat.add_mul] at far
      unfold Fits at fits
      unfold passes at hi
      exact ⟨b.target - top.source - i * top.shift + k, by split_ifs at far hi <;> omega⟩
    have first := ih (by omega) k hk
    have second := htop m lt
    dsimp only at first ⊢
    rw [show b.target - i * top.shift + k = top.source + m by omega] at first
    rw [show b.target - (i + 1) * top.shift + k = top.target + m by rw [Nat.add_mul]; omega]
    have ne : top.source + m ≠ 0 := by unfold Fits at fits; omega
    cases back
    · rw [show join false b.word (top.word.pow (i + 1)) = join false b.word (top.word.pow i) ++ top.word from
        Word.ext (by simp [join, List.replicate_succ'])]
      exact Reads.append first ne second
    · rw [show join true b.word (top.word.pow (i + 1)) = top.word ++ join true b.word (top.word.pow i) from
        Word.ext (by simp [join, List.replicate_succ])]
      exact Reads.append second ne first

theorem State.Valid.right_step {s : State β} (h : s.Valid) (right : ∀ b ∈ s.top :: s.rest, Right Q s.back b) :
    ∀ b ∈ s.step.top :: s.step.rest, Right Q s.step.back b := by
  obtain ⟨same, -⟩ | ⟨j, rest, perm, lt, le, eq⟩ := s.step_cases
  · rwa [same]
  have split := (h.tile.perm (perm.cons _)).split lt le
  have down : s.top.target ≤ s.top.source := by have := h.tile.target_le List.mem_cons_self; have := h.pos; omega
  simp only [List.forall_mem_cons, perm.mem_iff] at right
  have parts : ∀ b ∈ j.below s.top.cut :: j.above s.top.cut :: rest, Right Q s.back b := by
    refine List.forall_mem_cons.2 ⟨fun k hk => right.2.1 k ?_, List.forall_mem_cons.2 ⟨fun k hk => ?_, right.2.2⟩⟩
    · simp only [below] at hk
      omega
    · simp only [above] at hk ⊢
      rw [Nat.add_assoc, show s.top.cut + k = j.target + (s.top.cut - j.target + k) by omega]
      exact right.2.1 _ (by omega)
  rw [eq]
  show ∀ b ∈ ((j.below s.top.cut :: j.above s.top.cut :: rest).map (prolong s.back s.top)).map reverse, _
  rw [List.forall_mem_map, List.forall_mem_map]
  exact fun b hb => ((parts b hb).prolong right.1 down (split.fits h.pos lt hb)).reverse

/-- After as many rounds as the potential has bits, the top strip carries the word of the whole orbit of `0`. -/
theorem State.Valid.reads {s : State β} (h : s.Valid) (right : ∀ b ∈ s.top :: s.rest, Right Q s.back b) {n : ℕ}
    (lt : s.potential < 2 ^ n) : Reads Q 0 (State.step^[n] s).top.word 0 := by
  have last : Right Q (State.step^[n] s).back (State.step^[n] s).top := by
    clear lt
    induction n generalizing s with
    | zero => exact right _ List.mem_cons_self
    | succ n ih => exact ih h.step (h.right_step right)
  have source := h.source_eq_zero lt
  have pos := (h.iterate n).pos
  have target : (State.step^[n] s).top.target = 0 := by have := (h.iterate n).tile.target_le List.mem_cons_self; omega
  simpa [source, target] using last 0 pos

end Strip

end MappingClasses
