import MappingClasses.Compute.Promise
import MappingClasses.Words.Operations

/-!
# Sifting a compressed word by position

A path runs between the strands of a curve system. In each triangle it has to pass through a *gate*, an interval of
positions, and at one end of that interval it touches the central region. We want the turns that it takes in central
regions. There are exponentially many positions, so this is not the work of a finite automaton. But if a stretch of the
path could be moved one position to the left and also one to the right, then it touches no central region. So each
factor of the word has to be sifted for only two positions, and the result is again a short straight-line program.
-/

noncomputable section

namespace MappingClasses

open Complexity

/-- A turn that can be taken from the positions `low` to `high`, and adds `shift` to the position. -/
structure Gate where
  turn : Bool
  low : ℤ
  high : ℤ
  shift : ℤ

namespace Gate

instance : Coded Gate :=
  .comap (fun g => (g.turn, Binary.mk g.low, Binary.mk g.high, Binary.mk g.shift))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- The position of the central region. -/
def centre (g : Gate) : ℤ := if g.turn then g.high else g.low

/-- A path that starts at the given position passes through all the gates. -/
def Passes : ℤ → List Gate → Prop
  | _, [] => True
  | p, g :: u => g.low ≤ p ∧ p ≤ g.high ∧ Passes (p + g.shift) u

/-- The turns that the path takes in central regions. -/
def sieve : ℤ → List Gate → List Bool
  | _, [] => []
  | p, g :: u => (if p = g.centre then [g.turn] else []) ++ sieve (p + g.shift) u

/-- The total change of position. -/
def drift (u : List Gate) : ℤ := (u.map shift).sum

/-- The *window* of a word consists of the starting positions from which a path passes. This is its least and its
greatest member. -/
def window : List Gate → ℤ × ℤ
  | [] => (0, 0)
  | g :: u =>
    if u = [] then (g.low, g.high) else (max g.low ((window u).1 - g.shift), min g.high ((window u).2 - g.shift))

variable {p : ℤ} {g : Gate} {u v : List Gate}

@[simp] theorem drift_nil : drift [] = 0 := rfl

@[simp] theorem drift_cons : drift (g :: u) = g.shift + drift u := rfl

theorem passes_append : Passes p (u ++ v) ↔ Passes p u ∧ Passes (p + drift u) v := by
  induction u generalizing p <;> simp_all [Passes, and_assoc, add_assoc]

theorem sieve_append : sieve p (u ++ v) = sieve p u ++ sieve (p + drift u) v := by
  induction u generalizing p <;> simp_all [sieve, add_assoc]

theorem passes_iff (ne : u ≠ []) : Passes p u ↔ (window u).1 ≤ p ∧ p ≤ (window u).2 := by
  induction u generalizing p with
  | nil => contradiction
  | cons g u ih =>
    by_cases h : u = []
    · simp [h, Passes, window]
    · simp only [Passes, ih h, window, ite_eq_right h]
      omega

theorem window_append (hu : u ≠ []) (hv : v ≠ []) : window (u ++ v) =
    (max (window u).1 ((window v).1 - drift u), min (window u).2 ((window v).2 - drift u)) := by
  induction u with
  | nil => contradiction
  | cons g u ih =>
    by_cases h : u = []
    · simp [h, window, hv]
    · simp only [List.cons_append, window, List.append_eq_nil_iff, h, false_and, ite_false, ih h, drift_cons,
        Prod.mk.injEq]
      omega

/-- A path with room on both sides touches no central region. -/
theorem sieve_eq_nil {q r : ℤ} (left : Passes q u) (right : Passes r u) (hq : q < p) (hr : p < r) : sieve p u = [] := by
  induction u generalizing p q r with
  | nil => rfl
  | cons g u ih =>
    have ne : p ≠ g.centre := by have := left.1; have := right.2.1; unfold centre; split <;> omega
    simp [sieve, ne, ih left.2.2 right.2.2 (p := p + g.shift) (by omega) (by omega)]

/-- What is left of a word at the two ends of its window. -/
def extremes (u : List Gate) : Word Bool × Word Bool := (⟨sieve (window u).1 u⟩, ⟨sieve (window u).2 u⟩)

/-- Looks up the position `p`, given the window `W` and the extremes `s`. -/
def lookUp (p : ℤ) (W : ℤ × ℤ) (s : Word Bool × Word Bool) : Word Bool :=
  if p = W.1 then s.1 else if p = W.2 then s.2 else ⟨[]⟩

/-- The two extremes determine the result for every position. -/
theorem Passes.lookUp_eq (h : Passes p u) : lookUp p (window u) (extremes u) = ⟨sieve p u⟩ := by
  unfold lookUp
  split_ifs with first last
  · rw [first, extremes]
  · rw [last, extremes]
  by_cases ne : u = []
  · rw [ne, sieve]
  rw [passes_iff ne] at h
  rw [sieve_eq_nil (q := p - 1) (r := p + 1) ((passes_iff ne).2 (by omega)) ((passes_iff ne).2 (by omega))] <;> omega

/-- The window of a factor of a word that can be passed is not empty. -/
theorem Passes.window (h : Passes p v) (factor : u <:+: v) : Passes (window u).1 u ∧ Passes (window u).2 u := by
  by_cases ne : u = []
  · simp [ne, Passes]
  obtain ⟨s, t, rfl⟩ := factor
  simp only [passes_append, passes_iff ne] at h ⊢
  omega

/-! ## The running time -/

variable {A : Type} {e : A → Tree} {w : A → Word Gate} {start : A → ℤ}

/-- A bound on the numbers in a gate. -/
private def size (g : Gate) : ℤ := (g.low.natAbs + g.high.natAbs + g.shift.natAbs : ℕ)

private theorem natAbs_window_le (factor : u <:+: v) :
    (window u).1.natAbs ≤ (v.map size).sum ∧ (window u).2.natAbs ≤ (v.map size).sum := by
  have own (u : List Gate) : (window u).1.natAbs ≤ (u.map size).sum ∧ (window u).2.natAbs ≤ (u.map size).sum := by
    induction u with
    | nil => simp [window]
    | cons g u ih =>
      rw [window, List.map_cons, List.sum_cons, size]
      split <;> dsimp only <;> omega
  obtain ⟨s, t, rfl⟩ := factor
  have := own s; have := own t; have := own u
  simp only [List.map_append, List.sum_append]
  omega

/-- The window of a compressed word can be computed rule by rule. -/
theorem btime_window (hw : PTime e w) :
    BTime e (fun a => (window (w a).toList).1) ∧ BTime e fun a => (window (w a).toList).2 := by
  have small : SmallIf e fun a (x : Binary ℤ) => x.val.natAbs ≤ ((w a).sum size).toNat :=
    let ⟨b, hb, le⟩ := (SmallIf.of_bounded (e := e) (β := fun _ => Bool) (P := fun _ _ => True) (by polytime)).prod
      (.le_binary (n := fun a => ((w a).sum size).toNat) (by polytime))
    ⟨b, hb, fun a x h => le a (decide (x.val < 0), ⟨x.val.natAbs⟩) ⟨trivial, h⟩⟩
  have both := Word.ptime_recursion (w := w) (fun _ u => (Binary.mk (window u).1, Binary.mk (window u).2))
    (fun _ u v => (⟨max u.2.1.val (v.2.1.val - u.1.sum shift)⟩, ⟨min u.2.2.val (v.2.2.val - u.1.sum shift)⟩))
    (fun _ u v hu hv _ => by rw [window_append hu hv]; rfl) (small.prod small)
    (fun a u factor => by have := natAbs_window_le factor; simp only [Word.sum]; omega) hw (.const _)
    (by simp only [window, ite_true]; polytime) (by polytime)
  exact ⟨both.fst, both.snd⟩

@[ptime] theorem btime_window_fst (hw : PTime e w) : BTime e fun a => (window (w a).toList).1 := (btime_window hw).1

@[ptime] theorem btime_window_snd (hw : PTime e w) : BTime e fun a => (window (w a).toList).2 := (btime_window hw).2

/-- Sifts the product of two words, given their extremes. -/
def join (p : ℤ) (u v : Word Gate × Word Bool × Word Bool) : Word Bool :=
  lookUp p (window u.1.toList) u.2 ++ lookUp (p + u.1.sum shift) (window v.1.toList) v.2

theorem Passes.join_eq (h : Passes p (u ++ v)) : join p (⟨u⟩, extremes u) (⟨v⟩, extremes v) = ⟨sieve p (u ++ v)⟩ := by
  rw [passes_append] at h
  rw [sieve_append]
  exact congrArg₂ (· ++ ·) h.1.lookUp_eq h.2.lookUp_eq

/-- The extremes of all factors have short codes, since each rule of the program for the word needs two rules for
them. -/
theorem smallIf_extremes (hw : PTime e w) (passes : ∀ a, Passes (start a) (w a).toList) :
    SmallIf e fun a (x : Word Bool) => ∃ u, u <:+: (w a).toList ∧ x.toList ∈ {s | ∃ p, Passes p u ∧ s = sieve p u} := by
  obtain ⟨K, letters⟩ : ∃ K, Cheap K _ := ⟨_, Word.cheap_list [⟨[]⟩, ⟨[true]⟩, ⟨[false]⟩]⟩
  refine Word.smallIf_normalForm (K := fun _ => K + 4) _ (by polytime) hw
    (fun a u short _ => letters.mono (by omega) ?_) fun a u v factor n S cheap hu hv => ?_
  · rintro _ ⟨p, -, rfl⟩
    match u, short with
    | [], _ => simp [sieve]
    | [g], _ => by_cases h : p = g.centre <;> simp [sieve, h]
  have add {m S' p} (cheap : Cheap m S') (sub : S ⊆ S') (h : Passes p (u ++ v)) :
      Cheap (m + 2) (insert (sieve p (u ++ v)) S') := by
    rw [passes_append] at h
    simpa [sieve_append] using cheap.flatten [sieve p u, sieve (p + drift u) v] (List.forall_mem_cons.2
      ⟨⟨_, sub (hu ⟨_, h.1, rfl⟩), List.infix_rfl⟩,
        List.forall_mem_singleton.2 ⟨_, sub (hv ⟨_, h.2, rfl⟩), List.infix_rfl⟩⟩)
  obtain ⟨first, last⟩ := (passes a).window factor
  refine ((add (add cheap .rfl first) (Set.subset_insert ..) last).flatten [] nofun).mono
    (by rw [List.length_nil]; omega) ?_
  rintro s (⟨p, h, rfl⟩ | old)
  · rw [← show _ = sieve p (u ++ v) from congrArg Word.toList h.lookUp_eq, lookUp]
    split_ifs <;> simp [extremes]
  · simp [old]

/-- A compressed word can be sifted in polynomial time, for a path that passes all its gates. -/
theorem ptime_sieve (hw : PTime e w) (hp : BTime e start) (passes : ∀ a, Passes (start a) (w a).toList) :
    PTime e fun a => Word.mk (sieve (start a) (w a).toList) := by
  have small := smallIf_extremes hw passes
  have : PTime e fun a => extremes (w a).toList := Word.ptime_recursion (fun _ => extremes)
    (fun _ u v => (join (window (u.1 ++ v.1).toList).1 u v, join (window (u.1 ++ v.1).toList).2 u v))
    (fun a u v _ _ factor => let h := (passes a).window factor; (congrArg₂ Prod.mk h.1.join_eq h.2.join_eq).symm)
    (small.prod small)
    (fun a u factor => let h := (passes a).window factor; ⟨⟨u, factor, _, h.1, rfl⟩, u, factor, _, h.2, rfl⟩) hw
    (.const _) (by simp only [extremes, window, sieve, ite_true]; polytime) (by polytime)
  exact .congr (f := fun a => lookUp (start a) (window (w a).toList) (extremes (w a).toList)) (by polytime)
    fun a => (passes a).lookUp_eq.symm

@[ptime] theorem pdec_passes (hp : BTime e start) (hw : PTime e w) : PDec e fun a => Passes (start a) (w a).toList :=
  .congr (p := fun a => (w a).length = 0 ∨ (window (w a).toList).1 ≤ start a ∧ start a ≤ (window (w a).toList).2)
    (by polytime) fun a => by by_cases h : (w a).toList = [] <;> simp [Word.length, h, passes_iff, Passes]

/-- One can find how many gates a path passes, and the turns that it takes in central regions until then. -/
theorem canFind_sieve : CanFind (fun _ : Binary ℤ × Word Gate => True) fun (p, w) ((k, s) : Binary ℕ × Word Bool) =>
    Passes p.val (w.toList.take k.val) ∧ (k.val < w.toList.length → ¬ Passes p.val (w.toList.take (k.val + 1))) ∧
      s.toList = sieve p.val (w.toList.take k.val) := by
  let good (a : Binary ℤ × Word Gate) (k : ℕ) : Prop := k ≤ a.2.length ∧ Passes a.1.val (a.2.take k).toList
  have spec (a) :=
    bisect_spec (p := good a) (N := a.2.length + 1) ⟨Nat.zero_le _, trivial⟩ fun h => by have := h.1; omega
  have fast : BTime enc fun a => bisect (good a) (a.2.length + 1) := by simp only [good]; polytime
  generalize hk : (fun a => bisect (good a) (a.2.length + 1)) = k at fast
  simp only [congrFun hk] at spec
  exact ⟨_, (PTime.pair fast (ptime_sieve (w := fun a => a.2.take (k a)) (start := fun a => a.1.val) (by polytime)
    (by polytime) fun a => (spec a).2.1.2)).polyTime,
      fun a _ => ⟨(spec a).2.1.2, fun lt h => (spec a).2.2 ⟨lt, h⟩, rfl⟩⟩

end Gate

end MappingClasses
