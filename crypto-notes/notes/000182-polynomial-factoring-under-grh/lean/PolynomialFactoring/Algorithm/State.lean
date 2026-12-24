import PolynomialFactoring.Algorithm.Subproblem

/-!
# The states of the algorithm

One call of the procedure holds a family, a bound `d` on the size of its fibers, and a coloring of its tuples. A
recursive call has the bound `d ^ (q / (q + 1))`, and at most `d ^ (2 w + 1)` times as many points. So the number of
points times `d ^ ((2 w + 1) (q + 1))` never grows, and its first value `N` bounds every set that occurs.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Lagrange Classical

/-- The numbers that stay fixed during a run. -/
structure Bounds (K : Type) [Field K] where
  /-- The width. -/
  w : ℕ
  /-- The degree of the first call. -/
  n : ℕ
  /-- A bound on the size of all sets. -/
  N : ℕ
  pos : 0 < w
  large : CountsTo K (N ^ 3)

/-- The state of one call. The number `q` is about `1 / η`. -/
structure State {K : Type} [Field K] (q : ℕ) (b : Bounds K) where
  /-- The family whose points are to be split. -/
  family : Family K
  /-- A bound on the size of its fibers. -/
  degree : ℕ
  /-- The number of colors in use. -/
  classes : ℕ
  /-- The coloring of its tuples. -/
  color : List K → ℕ
  nonempty : family.points.Nonempty
  hasDegree : family.HasDegree degree
  degree_le : degree ≤ b.n
  base_le : family.base.natDegree ≤ b.N
  size_le : #family.points * (degree ^ (q + 1)) ^ (2 * b.w + 1) ≤ b.N
  colors : (family.tuples (2 * b.w)).image color = range classes
  outside : ∀ u ∉ family.tuples (2 * b.w), color u = 0

namespace State

section Steps

variable {K : Type} [Field K] {q : ℕ} {b : Bounds K} (s : State q b)

/-- The tuples that are colored. -/
abbrev tuples : Finset (List K) := s.family.tuples (2 * b.w)

theorem two_le : 2 ≤ s.degree :=
  let ⟨x, hx⟩ := s.nonempty
  (s.hasDegree x hx).1.trans (s.hasDegree x hx).2

theorem exists_separates : ∃ g, Separates g s.family.points := by
  obtain ⟨z, hz⟩ := s.nonempty
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.1 ((s.hasDegree z hz).1.trans (card_filter_le ..))
  exact ⟨X - C x, ⟨x, hx, by simp⟩, y, hy, by simpa [sub_eq_zero] using ne.symm⟩

theorem tuples_mul_le : #s.tuples * (s.degree ^ q) ^ (2 * b.w + 1) ≤ b.N :=
  (Nat.mul_le_mul_right _ (Family.card_tuples_le s.hasDegree)).trans <|
    le_of_eq_of_le (by rw [mul_assoc, ← mul_pow, ← pow_succ']) s.size_le

theorem tuples_le : #s.tuples ≤ b.N :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (Nat.zero_lt_of_lt s.two_le)))).trans s.tuples_mul_le

theorem classes_le : s.classes ≤ #s.tuples := by simpa [s.colors] using card_image_le (s := s.tuples) (f := s.color)

theorem color_lt {u : List K} (hu : u ∈ s.tuples) : s.color u < s.classes :=
  mem_range.1 (s.colors ▸ mem_image_of_mem _ hu)

/-- A call begins with all tuples in one class. -/
def start (F : Family K) (d : ℕ) (nonempty : F.points.Nonempty) (hasDegree : F.HasDegree d) (degree_le : d ≤ b.n)
    (base_le : F.base.natDegree ≤ b.N) (size_le : #F.points * (d ^ (q + 1)) ^ (2 * b.w + 1) ≤ b.N) : State q b :=
  { family := F, degree := d, classes := 1, color _ := 0, nonempty, hasDegree, degree_le, base_le, size_le
    colors := let ⟨_, hx⟩ := nonempty; image_const ⟨_, Family.singleton_mem_tuples (Nat.mul_pos two_pos b.pos) hx⟩ 0
    outside _ _ := rfl }

/-- The set `P` cuts through the class of color `k`. -/
def Cuts (P : List K → Prop) (k : ℕ) : Prop :=
  (∃ u ∈ s.tuples, s.color u = k ∧ P u) ∧ ∃ u ∈ s.tuples, s.color u = k ∧ ¬P u

/-- If it does, the part of that class inside `P` gets a new color. -/
def cut (P : List K → Prop) (k : ℕ) : State q b :=
  { s with
    classes := if s.Cuts P k then s.classes + 1 else s.classes
    color u := if (s.Cuts P k ∧ s.color u = k ∧ P u) ∧ u ∈ s.tuples then s.classes else s.color u
    outside u out := (ite_eq_right fun h => out h.2).trans (s.outside u out)
    colors := by
      by_cases cuts : s.Cuts P k
      swap
      · simpa [cuts] using s.colors
      have old (i : ℕ) : (∃ u ∈ s.tuples, s.color u = i) ↔ i < s.classes := by rw [← mem_image, s.colors, mem_range]
      ext i
      simp only [cuts, true_and, ite_true, mem_image, mem_range]
      obtain ⟨⟨x, hx, kx, yes⟩, y, hy, ky, no⟩ := cuts
      refine ⟨fun ⟨u, hu, eq⟩ => by have := s.color_lt hu; split_ifs at eq <;> omega, fun lt => ?_⟩
      obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
      · obtain ⟨u, hu, rfl⟩ := (old i).2 lt
        by_cases ku : s.color u = k
        · exact ⟨y, hy, by simp [no, ky, ku]⟩
        · exact ⟨u, hu, by simp [ku]⟩
      · exact ⟨x, hx, ite_eq_left ⟨⟨kx, yes⟩, hx⟩⟩ }

/-- The state `t` comes from `s` by cutting one class in two. -/
def Refines (t s : State q b) : Prop := ∃ P k, s.Cuts P k ∧ t = s.cut P k

/-- The bound on the degree in a recursive call. -/
def nextDegree : ℕ := Nat.nthRoot (q + 1) (s.degree ^ q)

theorem le_nextDegree {i : ℕ} : i ≤ s.nextDegree ↔ i ^ (q + 1) ≤ s.degree ^ q := Nat.le_nthRoot_iff q.succ_ne_zero

/-- The recursive call on a subproblem. -/
def call {G : Family K} {name : List K → K} (h : G.IsSubproblem s.nextDegree s.tuples s.color name)
    (nonempty : G.points.Nonempty) : State q b :=
  have le := s.le_nextDegree.1 le_rfl
  start G s.nextDegree nonempty h.degree
    (((Nat.pow_le_pow_iff_left q.succ_ne_zero).1
      (le.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt s.two_le) q.le_succ))).trans s.degree_le)
    (h.base.trans s.tuples_le) ((Nat.mul_le_mul h.card_le (Nat.pow_le_pow_left le _)).trans s.tuples_mul_le)

/-- The machine holds two numbers and three polynomials. -/
def data : ℕ × ℕ × K[X] × K[X] × K[X] :=
  (s.degree, s.classes, vanishing s.family.points, s.family.base,
    interpolate s.tuples (s.family.key (2 * b.w)) fun u => (s.color u : K))

/-- They determine the state. -/
theorem data_injective : (data : State q b → _).Injective := by
  intro s t eq
  simp only [data, Prod.mk.injEq] at eq
  obtain ⟨degree, classes, points, base, color⟩ := eq
  have family : s.family = t.family := congrArg₂ Family.mk
    (Finset.ext fun x => by rw [← eval_vanishing_eq_zero, points, eval_vanishing_eq_zero]) base
  have large := b.large.mono (Nat.pow_le_pow_left s.tuples_le 3)
  have : s.color = t.color := funext fun u => by
    by_cases hu : u ∈ s.tuples
    · have hu' : u ∈ t.tuples := by rwa [tuples, ← family]
      have := congrArg (eval (s.family.key (2 * b.w) u)) color
      simp only [tuples, ← family, eval_interpolate_at_node _ (Family.injOn_key large) hu] at this
      exact ((b.large.mono (Nat.le_self_pow (by omega) _)).cast_inj
        ((s.color_lt hu).le.trans (s.classes_le.trans s.tuples_le))
        ((t.color_lt hu').le.trans (t.classes_le.trans t.tuples_le))).1 this
    · rw [s.outside u hu, t.outside u (family ▸ hu)]
  cases s
  cases t
  congr

instance [Coded K] : Coded (State q b) := .comap data data_injective

end Steps

/-! ## The steps take polynomial time -/

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {q : ℕ} {b : ∀ a, Bounds (K a)}
  {s : ∀ a, State q (b a)}

theorem ptime_iff : PTime e s ↔ PTime e fun a => (s a).data := Iff.rfl

/-- Every state has a code of length polynomial in `N`. -/
theorem bounded (hK : Effective e K) (hN : PTime e fun a => (b a).N) : Bounded e fun a => State q (b a) := by
  have number := SmallIf.le hN.pbound
  have polynomial := SmallIf.natDegree_le hK hN.pbound
  obtain ⟨B, hB, le⟩ := number.prod (number.prod (polynomial.prod (polynomial.prod polynomial)))
  refine ⟨B, hB, fun a s => le a s.data ⟨?_, s.classes_le.trans s.tuples_le, ?_, s.base_le,
    (natDegree_interpolate_le _).trans ((Nat.sub_le ..).trans s.tuples_le)⟩⟩
  · exact ((Nat.le_self_pow (by omega) _).trans (Nat.le_self_pow (by omega) _)).trans
      ((Nat.le_mul_of_pos_left _ (card_pos.2 s.nonempty)).trans s.size_le)
  · exact (natDegree_vanishing _).trans_le ((Family.card_points_le (Nat.mul_pos two_pos (b a).pos)).trans s.tuples_le)

/-- The machine can compute with the coloring of the state. -/
abbrev Implicit (e : α → Tree) (s : ∀ a, State q (b a)) : Prop :=
  ImplicitColoring e (fun a => (s a).family) (fun a => 2 * (b a).w) fun a => (s a).color

theorem implicit (hK : Effective e K) (hw : PTime e fun a => (b a).w) (hN : PTime e fun a => (b a).N) (hs : PTime e s) :
    Implicit e s :=
  have polynomials := (ptime_iff.1 hs).snd.snd
  have family : ImplicitFamily e (fun a => (s a).family) fun a => 2 * (b a).w :=
    ⟨hK, (PTime.const 2).mulNat hw, polynomials.fst, polynomials.snd.fst, fun a => Nat.mul_pos two_pos (b a).pos,
      fun a => (s a).nonempty, _, hN, fun a => (b a).large, fun a => (s a).tuples_le⟩
  ⟨family, ⟨family.tuples, _, polynomials.snd.snd, fun a _ => eval_interpolate_at_node _ (family.tuples.injOn a)⟩,
    fun a _ hu => ((s a).color_lt hu).trans_le (s a).classes_le⟩

theorem ptime_start {F : ∀ a, Family (K a)} {d : α → ℕ} {h₁ : ∀ a, (F a).points.Nonempty}
    {h₂ : ∀ a, (F a).HasDegree (d a)} {h₃ : ∀ a, d a ≤ (b a).n} {h₄ : ∀ a, (F a).base.natDegree ≤ (b a).N}
    {h₅ : ∀ a, #(F a).points * (d a ^ (q + 1)) ^ (2 * (b a).w + 1) ≤ (b a).N} (hK : Effective e K) (hd : PTime e d)
    (points : PTime e fun a => vanishing (F a).points) (base : PTime e fun a => (F a).base) :
    PTime e fun a => start (q := q) (b := b a) (F a) (d a) (h₁ a) (h₂ a) (h₃ a) (h₄ a) (h₅ a) :=
  ptime_iff.2 <| (hd.pair ((PTime.const 1).pair (points.pair (base.pair (PTime.zeroPolynomial hK))))).congr fun a => by
    simp [data, start, interpolate_apply]

/-- Given a set that is not a union of classes, the machine finds a class that it cuts, and makes the cut. -/
theorem exists_cut {P : ∀ a, List (K a) → Prop} (hs : PTime e s) (h : Implicit e s)
    (hP : TuplePred e (fun a => (s a).family) (fun a => 2 * (b a).w) P) :
    ∃ t : ∀ a, State q (b a), PTime e t ∧ ∀ a, ¬Determines (s a).tuples (s a).color (P a) → (t a).Refines (s a) := by
  obtain ⟨k, hk, found⟩ := exists_ptime_search (P := fun a => (s a).Cuts (P a)) h.card
    (h.weaken.decide_cuts hP.weaken PTime.var)
  have cuts : PDec e fun a => (s a).Cuts (P a) (k a) := h.decide_cuts hP hk
  have data := ptime_iff.1 hs
  have classes : PTime e fun a => (s a).classes := data.snd.fst
  have color : TupleFun e (fun a => (s a).family) (fun a => 2 * (b a).w) fun a u =>
      (((s a).cut (P a) (k a)).color u : K a) :=
    (((hP.set.test cuts).and ((h.color_eq hk).and hP)).ite (hP.set.natCast classes) h.color).congr fun a u hu => by
      simp only [cut, show u ∈ (s a).tuples from hu, and_true, apply_ite (Nat.cast : ℕ → K a)]
  exact ⟨fun a => (s a).cut (P a) (k a), ptime_iff.2 (data.fst.pair ((PTime.ite cuts classes.succ classes).pair
    (h.family.polynomial.pair (h.family.base.pair color.interpolate)))),
    fun a split => let ⟨j, lt, hj⟩ := h.not_determines_iff.1 split; ⟨_, _, found a j lt hj, rfl⟩⟩

end State

end PolynomialFactoring
