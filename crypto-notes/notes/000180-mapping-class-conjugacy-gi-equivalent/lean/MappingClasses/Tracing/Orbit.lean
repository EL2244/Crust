import MappingClasses.Tracing.Rauzy
import MappingClasses.Words.Size

/-!
# The word along an orbit

The rounds of `Tracing.Rauzy` take polynomial time, because each adds only a few powers and products to the words that
are already there. We apply them first to a permutation of an interval that is a translation between consecutive points
of a small set, its *breaks* (`reads_cycle`). Then we turn to strips that define only a partial injective map, and
follow a point until it can go no further (`journey_spec`). Such a map is made into a permutation by walking back along
a second copy of the interval whenever it comes to a dead end.
-/

noncomputable section

namespace MappingClasses

open Complexity

namespace Strip

variable {β : Type} [Coded β] {A : Type} {e : A → Tree} {M : ℕ}

/-- Positions and widths are written in binary. -/
instance : Coded (Strip β) :=
  .comap (fun b => (Binary.mk b.source, Binary.mk b.target, Binary.mk b.width, b.word))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

instance : Coded (State β) := .comap (fun s => (s.back, s.top, s.rest)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-! ## The running time -/

/-- The numbers in the strips have at most `H` bits, and their words together cost at most `n`. -/
structure Short (H n : ℕ) (l : List (Strip β)) : Prop where
  lt : ∀ b ∈ l, b.source + b.width < 2 ^ H ∧ b.target + b.width < 2 ^ H
  cheap : ∃ S, Cheap n S ∧ ∀ b ∈ l, b.word.toList ∈ S

theorem Short.prolong {H n : ℕ} {top : Strip β} {l : List (Strip β)} (h : Short H n (top :: l)) (back : Bool) :
    Short H (n + l.length * (H + 1)) ((l.map (prolong back top)).map reverse) := by
  obtain ⟨lt, S, cheap, mem⟩ := h
  rw [List.forall_mem_cons] at lt mem
  constructor <;> simp only [List.forall_mem_map, reverse, Strip.prolong]
  · exact fun b hb => by have := lt.2 b hb; omega
  have few (x : ℕ) : top.passes x ≤ 2 ^ H := by
    have : top.laps ≤ top.width := Nat.div_le_self ..
    unfold passes
    split_ifs <;> omega
  suffices ∃ S', Cheap (n + l.length * (H + 1)) S' ∧ S ⊆ S' ∧
    ∀ b ∈ l, (join back b.word (top.word.pow (top.passes b.target))).toList ∈ S' from this.imp fun _ h => ⟨h.1, h.2.2⟩
  clear lt
  induction l with
  | nil => exact ⟨S, by simpa using cheap, subset_rfl, by simp⟩
  | cons b l ih =>
    simp only [List.forall_mem_cons] at mem ⊢
    obtain ⟨S', cheap', sub, all⟩ := ih ⟨mem.1, mem.2.2⟩
    have power := cheap'.pow (sub mem.1) (few b.target)
    rw [show n + (b :: l).length * (H + 1) = n + l.length * (H + 1) + H + 1 by rw [List.length_cons]; ring]
    cases back
    · exact ⟨_, power.append (.inr (sub mem.2.1)) (.inl rfl), fun _ h => .inr (.inr (sub h)), .inl rfl,
        fun c hc => .inr (.inr (all c hc))⟩
    · exact ⟨_, power.append (.inl rfl) (.inr (sub mem.2.1)), fun _ h => .inr (.inr (sub h)), .inl rfl,
        fun c hc => .inr (.inr (all c hc))⟩

/-- A round keeps the number of strips, and adds to the cost one power and one product for each of them. -/
theorem Short.step {H n : ℕ} {s : State β} (h : Short H n (s.top :: s.rest)) :
    s.step.rest.length = s.rest.length ∧ Short H (n + (s.rest.length + 1) * (H + 1)) (s.step.top :: s.step.rest) := by
  obtain ⟨lt, S, cheap, mem⟩ := h
  obtain ⟨same, -⟩ | ⟨j, rest, perm, low, high, eq⟩ := s.step_cases
  · rw [same]
    exact ⟨rfl, lt, S, cheap.mono (Nat.le_add_right ..) subset_rfl, mem⟩
  simp only [List.forall_mem_cons, perm.mem_iff] at lt mem
  rw [eq, perm.length_eq]
  refine ⟨by simp [remove],
    Short.prolong (l := j.below s.top.cut :: j.above s.top.cut :: rest) ⟨?_, S, cheap, ?_⟩ _⟩ <;>
    simp only [List.forall_mem_cons, below, above]
  exacts [⟨lt.1, by omega, by omega, lt.2.2⟩, ⟨mem.1, mem.2.1, mem.2⟩]

theorem ptime_step {s : A → State β} (hs : PTime e s) : PTime e fun a => (s a).step := by
  have prolong : PolyTime fun p : Bool × Strip β × Strip β => prolong p.1 p.2.1 p.2.2 := by polytime
  unfold State.step
  polytime

/-- Polynomially many rounds take polynomial time. -/
theorem ptime_iterate_step {s : A → State β} {N : A → ℕ} (hs : PTime e s) (hN : PTime e N) :
    PTime e fun a => State.step^[N a] (s a) := by
  have all : PTime e fun a => (s a).top :: (s a).rest := by polytime
  obtain ⟨H, hH, lt⟩ := BTime.exists_length_of_mem (f := fun _ (b : Strip β) => b.source + b.target + b.width) all
    (by polytime)
  let cost (a : A) : ℕ := ((((s a).top :: (s a).rest).map word).map Word.cost).sum
  have short (a : A) (i : ℕ) : (State.step^[i] (s a)).rest.length = (s a).rest.length ∧
      Short (H a) (cost a + i * (((s a).rest.length + 1) * (H a + 1)))
        ((State.step^[i] (s a)).top :: (State.step^[i] (s a)).rest) := by
    induction i with
    | zero => exact ⟨rfl, fun b hb => by have := lt a b hb; omega, _,
        (Word.cheap_list _).mono (Nat.le_add_right ..) subset_rfl, fun b hb => List.mem_map_of_mem (f := word) hb⟩
    | succ i ih =>
      have := ih.2.step
      rwa [ih.1, Nat.add_assoc, ← Nat.succ_mul, ← Function.iterate_succ_apply' State.step] at this
  have length : PBound e fun a => (s a).rest.length := PTime.pbound (by polytime)
  have words := Word.smallIf_cheap (β := β) ((PTime.pbound (by polytime) : PBound e cost).add
    (hN.pbound.mul ((length.add (.const 1)).mul (hH.add (.const 1)))))
  have number := SmallIf.lt_two_pow hH
  obtain ⟨b, hb, strip⟩ := number.prod (number.prod (number.prod words))
  have small : SmallIf e fun a (c : Strip β) => (enc c).size ≤ b a := ⟨b, hb, fun _ _ h => h⟩
  obtain ⟨c, hc, state⟩ := (SmallIf.of_bounded (P := fun _ _ => True) (.const Bool)).prod
    (small.prod (small.list length))
  refine PTime.iterate_of_small (f := fun _ => State.step) (ptime_step (by polytime)) hN hs hc fun a i le => ?_
  obtain ⟨same, lt, S, cheap, mem⟩ := short a i
  generalize State.step^[i] (s a) = t at same lt mem
  have (x) (hx : x ∈ t.top :: t.rest) : (enc x).size ≤ b a := by
    have := lt x hx
    exact strip a (⟨x.source⟩, ⟨x.target⟩, ⟨x.width⟩, x.word) ⟨by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, cheap.mono (by gcongr) (Set.singleton_subset_iff.2 (mem x hx))⟩
  rw [List.forall_mem_cons] at this
  exact state a (t.back, t.top, t.rest) ⟨trivial, this.1, same.le, this.2⟩

/-! ## A permutation with few breaks -/

variable {B : Finset (Binary ℕ)} {f : ℕ → ℕ} {label : ℕ → Word β}

/-- The first break after `p`, or else `M`. -/
def nextBreak (B : Finset (Binary ℕ)) (M p : ℕ) : ℕ := M - B.sup fun c => if p < c.val then M - c.val else 0

theorem lt_nextBreak {p x : ℕ} : x < nextBreak B M p ↔ x < M ∧ ∀ c ∈ B, p < c.val → x < c.val := by
  have : (B.sup fun c => if p < c.val then M - c.val else 0) ≤ M - (x + 1) ↔ _ := Finset.sup_le_iff
  unfold nextBreak
  refine ⟨fun h => ⟨by omega, fun c hc lt => ?_⟩, fun h => ?_⟩
  · have := this.1 (by omega) c hc
    rw [ite_eq_left lt] at this
    omega
  · have := this.2 fun c hc => by have := h.2 c hc; split_ifs <;> omega
    omega

@[ptime] theorem btime_nextBreak {B : A → Finset (Binary ℕ)} {M p : A → ℕ} (hB : PTime e B) (hM : BTime e M)
    (hp : BTime e p) : BTime e fun a => nextBreak (B a) (M a) (p a) := by
  have le (B M p) : ∀ x, x ≤ nextBreak B M p ↔ x ≤ M ∧ ∀ c ∈ B, p < c.val → x ≤ c.val
    | 0 => by simp
    | _ + 1 => lt_nextBreak
  exact .of_pdec_le (by simp only [le]; polytime) hM fun _ => Nat.sub_le ..

/-- A strip for each stretch between two breaks, and one more, which is there only to be the first top strip. -/
def ofBreaks (B : Finset (Binary ℕ)) (M : ℕ) (f : ℕ → ℕ) (label : ℕ → Word β) : State β :=
  ⟨false, ⟨M, M, 1, ⟨[]⟩⟩, (sorted B).map fun p => ⟨p.val, f p.val, nextBreak B M p.val - p.val, label p.val⟩⟩

/-- The word along the orbit of `0`. -/
def State.cycle (s : State β) : Word β := (State.step^[s.potential.log2 + 1] s).top.word

theorem ptime_cycle {s : A → State β} (hs : PTime e s) : PTime e fun a => (s a).cycle :=
  (by polytime : PolyTime fun s : State β => s.top.word).call (ptime_iterate_step hs (by polytime))

omit [Coded β] in
/-- Let `f` permute `[0, M)`, and let it be a translation with a constant label between the breaks `B`. Then the
algorithm finds the labels along the orbit of `0`. -/
theorem reads_cycle {Q : Word β → ℕ → Prop} (pos : 0 < M) (zero : ⟨0⟩ ∈ B) (maps : ∀ x < M, f x < M)
    (injective : ∀ x < M, ∀ y < M, f x = f y → x = y)
    (smooth : ∀ x, ⟨x + 1⟩ ∉ B → f (x + 1) = f x + 1 ∧ label (x + 1) = label x)
    (reads : ∀ x < M, Reads Q x (label x) (f x)) : Reads Q 0 (ofBreaks B M f label).cycle 0 := by
  have stretch (p k : ℕ) (h : p + k < nextBreak B M p) : p + k < M ∧ f (p + k) = f p + k ∧ label (p + k) = label p := by
    refine ⟨(lt_nextBreak.1 h).1, ?_⟩
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have next := smooth (p + k) fun mem => lt_irrefl _ ((lt_nextBreak.1 h).2 _ mem (by dsimp only; omega))
      have := ih (by omega)
      exact ⟨next.1.trans (by omega), next.2.trans this.2⟩
  -- The stretches between the breaks tile the interval.
  have source (x : ℕ) : ∑ p ∈ B, cover p.val (nextBreak B M p.val - p.val) x = cover 0 M x := by
    obtain ⟨p, mem, last⟩ := Finset.exists_max_image (B.filter (·.val ≤ x)) Binary.val ⟨⟨0⟩, by simpa using zero⟩
    simp only [Finset.mem_filter] at mem last
    refine (Finset.sum_eq_single_of_mem p mem.1 fun c hc ne => ?_).trans ?_
    · refine ite_eq_right fun h => ne (Binary.ext ?_)
      have := (lt_nextBreak.1 (by omega : x < nextBreak B M c.val)).2 p mem.1
      have := last c ⟨hc, h.1⟩
      omega
    · have := (lt_nextBreak (M := M)).trans (and_iff_left fun c hc (lt : p.val < c.val) =>
        lt_of_not_ge fun le => (last c ⟨hc, le⟩).not_gt lt)
      exact if_congr (by omega) rfl rfl
  -- So do their images, since `f` is a permutation.
  have target (y : ℕ) : ∑ p ∈ B, cover (f p.val) (nextBreak B M p.val - p.val) y = cover 0 M y := by
    obtain ⟨x, hx⟩ : ∃ x, x < M ∧ y < M ∧ y = f x ∨ M ≤ x ∧ M ≤ y := by
      obtain le | lt := le_or_gt M y
      · exact ⟨y, .inr ⟨le, le⟩⟩
      obtain ⟨x, hx, eq⟩ := (((Set.finite_Iio M).injOn_iff_bijOn_of_mapsTo (f := f) maps).1 injective).surjOn lt
      exact ⟨x, .inl ⟨hx, lt, eq.symm⟩⟩
    rw [show cover 0 M y = cover 0 M x from if_congr (by omega) rfl rfl, ← source]
    refine Finset.sum_congr rfl fun ⟨p⟩ _ => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> dsimp only at h ⊢
    · obtain ⟨lt, eq, -⟩ := stretch p (y - f p) (by omega)
      have := maps _ lt
      have := injective _ lt x
      omega
    · obtain ⟨lt, eq, -⟩ := stretch p (x - p) (by omega)
      rw [Nat.add_sub_cancel' h.1] at lt eq
      omega
  have extra (x : ℕ) : cover M 1 x + cover 0 M x = cover 0 (M + 1) x := by grind [cover]
  refine State.Valid.reads ⟨one_pos, fun x => ?_, fun x => ?_⟩ (List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 ?_⟩)
    Nat.lt_log2_self
  · simp only [ofBreaks, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, sum_map_sorted, source, extra]
  · simp only [ofBreaks, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, sum_map_sorted, target, extra]
  · intro k _ u (hu : if M + k = 0 then _ else _)
    rw [ite_eq_right (by omega)] at hu
    exact (Word.ext (List.append_nil _) : u ++ ⟨[]⟩ = u).symm ▸ hu
  · intro p _ k (hk : k < _ - _)
    obtain ⟨lt, eq, same⟩ := stretch p.val k (by omega)
    have := reads _ lt
    rwa [eq, same] at this

/-! ## A partial map -/

variable {J : List (Strip β)} {x y z : ℕ} {w : Word β}

/-- A strip of `J` with the word `w` takes `x` to `y`. -/
def Moves (J : List (Strip β)) (x : ℕ) (w : Word β) (y : ℕ) : Prop :=
  ∃ b ∈ J, (b.source ≤ x ∧ x < b.source + b.width) ∧ w = b.word ∧ y = b.target + (x - b.source)

/-- The strips lead from `0` to `x`, and their words spell `u`. -/
inductive Reaches (J : List (Strip β)) : Word β → ℕ → Prop
  | nil : Reaches J ⟨[]⟩ 0
  | snoc {u x w y} : Reaches J u x → Moves J x w y → Reaches J (u ++ w) y

/-- The strip that leaves from `x`. -/
def leaving (J : List (Strip β)) (x : ℕ) : Option (Strip β) := J.find? fun b => b.source ≤ x ∧ x < b.source + b.width

/-- Go forwards on `[0, M)` and backwards on `[M, 2M)`, and turn round at a dead end. -/
def bounce (J : List (Strip β)) (M x : ℕ) : ℕ :=
  if x < M then (leaving J x).elim (M + x) fun b => b.target + (x - b.source)
  else (leaving (J.map reverse) (x - M)).elim (x - M) fun b => M + (b.target + (x - M - b.source))

/-- The points at which `bounce` may jump. -/
def breaks (J : List (Strip β)) (M : ℕ) : Finset (Binary ℕ) :=
  (⟨0⟩ :: ⟨M⟩ :: J.flatMap fun b =>
    [⟨b.source⟩, ⟨b.source + b.width⟩, ⟨M + b.target⟩, ⟨M + b.target + b.width⟩]).toFinset

/-- A bound on all points that the strips touch. -/
def extent (J : List (Strip β)) : ℕ := (J.map fun b => b.source + b.target + b.width).sum + 1

/-- The word that is read from `0` up to the first dead end. -/
def journey (J : List (Strip β)) : Word β :=
  (ofBreaks (breaks J (extent J)) (2 * extent J) (bounce J (extent J)) fun x => (leaving J x).elim ⟨[]⟩ word).cycle

@[ptime] theorem ptime_journey {J : A → List (Strip β)} (hJ : PTime e J) : PTime e fun a => journey (J a) :=
  ptime_cycle (by polytime)

omit [Coded β]

private theorem leaving_cases (J : List (Strip β)) (x : ℕ) : leaving J x = none ∧ (∀ w y, ¬ Moves J x w y) ∨
    ∃ b, leaving J x = some b ∧ b.source ≤ x ∧ Moves J x b.word (b.target + (x - b.source)) := by
  cases h : leaving J x with
  | none => exact .inl ⟨rfl, fun w y ⟨b, mem, holds, _⟩ => List.find?_eq_none.1 h b mem (decide_eq_true holds)⟩
  | some b =>
    have holds := of_decide_eq_true (List.find?_some h :)
    exact .inr ⟨b, rfl, holds.1, b, List.mem_of_find?_eq_some h, holds, rfl, rfl⟩

private theorem leaving_succ (h : ∀ b ∈ J, x + 1 ≠ b.source ∧ x + 1 ≠ b.source + b.width) :
    leaving J (x + 1) = leaving J x := by
  simp only [leaving, ← List.head?_filter]
  rw [List.filter_congr fun b hb =>
    decide_eq_decide.2 (by have := h b hb; omega : _ ↔ b.source ≤ x ∧ x < b.source + b.width)]

private theorem moves_reverse : Moves (J.map reverse) y w x ↔ Moves J x w y := by
  simp only [Moves, List.mem_map, exists_exists_and_eq_and, reverse]
  exact exists_congr fun b => by grind

private theorem bounce_succ (h : ⟨x + 1⟩ ∉ breaks J M) :
    bounce J M (x + 1) = bounce J M x + 1 ∧ leaving J (x + 1) = leaving J x := by
  simp only [breaks, List.mem_toFinset, List.mem_cons, List.mem_flatMap, Binary.mk.injEq, not_or, not_exists,
    not_and] at h
  have same := leaving_succ fun b hb => ⟨(h.2.2 b hb).1, (h.2.2 b hb).2.1⟩
  refine ⟨?_, same⟩
  by_cases lt : x < M
  · rw [bounce, bounce, ite_eq_left lt, ite_eq_left (by omega), same]
    obtain ⟨eq, -⟩ | ⟨b, eq, le, -⟩ := leaving_cases J x <;> simp only [eq, Option.elim] <;> omega
  · rw [bounce, bounce, ite_eq_right lt, ite_eq_right (by omega), show x + 1 - M = x - M + 1 by omega,
      leaving_succ (List.forall_mem_map.2 fun b hb => by have := h.2.2 b hb; simp only [reverse]; omega)]
    obtain ⟨eq, -⟩ | ⟨b, eq, le, -⟩ := leaving_cases (J.map reverse) (x - M) <;> simp only [eq, Option.elim] <;> omega

/-- The point `x` follows a strip, turns round at the end of its path, turns round at the beginning, or retraces a
strip. Only in the first case is anything read. -/
private theorem bounce_cases (inside : ∀ {x w y}, Moves J x w y → x < M ∧ y < M) (x : ℕ) :
    Moves J x ((leaving J x).elim ⟨[]⟩ word) (bounce J M x) ∨ (leaving J x).elim ⟨[]⟩ word = ⟨[]⟩ ∧
      (x < M ∧ bounce J M x = M + x ∧ (∀ w y, ¬ Moves J x w y) ∨
        M ≤ x ∧ bounce J M x = x - M ∧ (∀ w y, ¬ Moves J y w (x - M)) ∨
        ∃ y w, M ≤ x ∧ bounce J M x = M + y ∧ Moves J y w (x - M)) := by
  obtain ⟨eq, dead⟩ | ⟨b, eq, -, moves⟩ := leaving_cases J x
  · refine .inr ⟨by rw [eq]; rfl, ?_⟩
    obtain lt | le := lt_or_ge x M
    · exact .inl ⟨lt, by simp [bounce, lt, eq], dead⟩
    obtain ⟨eq, dead⟩ | ⟨b, eq, -, moves⟩ := leaving_cases (J.map reverse) (x - M)
    · exact .inr (.inl ⟨le, by simp [bounce, le.not_gt, eq], fun w y h => dead w y (moves_reverse.2 h)⟩)
    · exact .inr (.inr ⟨_, _, le, by simp [bounce, le.not_gt, eq], moves_reverse.1 moves⟩)
  · exact .inl (by simpa [bounce, (inside moves).1, eq] using moves)

private theorem bounce_injective (inside : ∀ {x w y}, Moves J x w y → x < M ∧ y < M)
    (injective : ∀ {x w y x' w' y'}, Moves J x w y → Moves J x' w' y' → (x = x' ↔ y = y'))
    (hx : x < 2 * M) (hy : y < 2 * M) (same : bounce J M x = bounce J M y) : x = y := by
  have cases := bounce_cases inside
  obtain h | ⟨-, h | h | ⟨_, _, _, _, h⟩⟩ := cases x <;> obtain h' | ⟨-, h' | h' | ⟨_, _, _, _, h'⟩⟩ := cases y <;>
    (try have := inside h) <;> (try have := inside h') <;> (try have := injective h h') <;> try omega
  · exact (h'.2.2 _ _ (h'.2.1 ▸ same ▸ h)).elim
  · exact (h.2.2 _ _ (by rwa [show x = _ from Nat.add_left_cancel (h.2.1.symm.trans (same.trans ‹_›))])).elim
  · exact (h.2.2 _ _ (h.2.1 ▸ same ▸ h')).elim
  · exact (h'.2.2 _ _ (by rwa [show y = _ from Nat.add_left_cancel (h'.2.1.symm.trans (same.symm.trans ‹_›))])).elim

/-- If the strips define an injective partial map, and none of them arrives at `0`, then `journey` is the word that is
read from `0` up to a dead end. -/
theorem journey_spec (injective : ∀ {x w y x' w' y'}, Moves J x w y → Moves J x' w' y' → (x = x' ↔ y = y'))
    (start : ∀ x w, ¬ Moves J x w 0) : ∃ z, Reaches J (journey J) z ∧ ∀ w y, ¬ Moves J z w y := by
  have inside {x w y} (h : Moves J x w y) : x < extent J ∧ y < extent J := by
    obtain ⟨b, mem, h⟩ := h
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b => b.source + b.target + b.width) mem)
    unfold extent
    omega
  have pos : 0 < extent J := Nat.succ_pos _
  unfold journey
  generalize extent J = M at *
  have cases := bounce_cases inside
  -- On the way out we have read the word up to `x`. On the way back we have read all of it, and are retracing the path.
  let Done (u : Word β) : Prop := ∃ z, Reaches J u z ∧ ∀ w y, ¬ Moves J z w y
  let Q (u : Word β) (x : ℕ) : Prop := x ≠ 0 ∧ x < M ∧ Reaches J u x ∨ Done u ∧
    (x = 0 ∨ M ≤ x ∧ ∃ v, Reaches J v (x - M))
  refine ((reads_cycle (Q := Q) (by omega) (by simp [breaks]) (fun x lt => ?_) (fun x hx y hy same => ?_)
    (fun x h => ⟨(bounce_succ h).1, by rw [(bounce_succ h).2]⟩) (fun x _ u hu => ?_) ⟨[]⟩ rfl).resolve_left (·.1 rfl)).1
  · obtain h | ⟨-, h | h | ⟨y, w, -, eq, h⟩⟩ := cases x <;> (try have := inside h) <;> omega
  · exact bounce_injective inside injective hx hy same
  replace hu : x < M ∧ Reaches J u x ∨ Done u ∧ M ≤ x ∧ ∃ v, Reaches J v (x - M) := by
    split_ifs at hu with zero
    exacts [.inl ⟨by omega, hu ▸ zero ▸ .nil⟩, hu.imp And.right (.imp_right (·.resolve_left zero))]
  obtain h | ⟨silent, h⟩ := cases x
  · have := inside h
    exact .inl ⟨fun zero => start _ _ (zero ▸ h), this.2, (hu.resolve_right fun h => by omega).2.snoc h⟩
  rw [silent, show u ++ ⟨[]⟩ = u from Word.ext (List.append_nil _)]
  obtain ⟨lt, eq, dead⟩ | ⟨le, eq, dead⟩ | ⟨y, w, le, eq, h⟩ := h <;> rw [eq]
  · have reaches := (hu.resolve_right fun h => by omega).2
    exact .inr ⟨⟨x, reaches, dead⟩, .inr ⟨by omega, u, by rwa [Nat.add_sub_cancel_left]⟩⟩
  all_goals
    obtain ⟨done, -, v, reaches⟩ := hu.resolve_left fun h => by omega
    refine .inr ⟨done, ?_⟩
    generalize x - M = z at *
  · cases reaches with
    | nil => exact .inl rfl
    | snoc _ last => exact (dead _ _ last).elim
  · cases reaches with
    | nil => exact (start _ _ h).elim
    | snoc before last => exact .inr ⟨by omega, _, by rwa [Nat.add_sub_cancel_left, (injective h last).2 rfl]⟩

end Strip

end MappingClasses
