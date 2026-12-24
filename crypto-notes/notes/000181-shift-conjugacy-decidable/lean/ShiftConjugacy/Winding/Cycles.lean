import ShiftConjugacy.Winding.Locality
/-!
# Renumbering disjoint cycles

This is the one place where the sign-gyration numbers are worked out from their definition. The graph consists of
disjoint cycles of length d, and the step (I, A) only renumbers its vertices. The base point of a cycle is its vertex
with the least number. So the gyration is the distance by which these vertices move, and the sign counts the pairs of
cycles that change their order.
-/
namespace ShiftConjugacy.SignGyration
open Finset SymbolicDynamics.FullShift
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- A point that begins with its least symbol is a base point. -/
theorem Period.start_eq_zero {L : Type} [LinearOrder L] {y : ℤ → L} {j : ℕ} (p : Period y j)
    (h : ∀ i : ℤ, ¬ (j : ℤ) ∣ i → y 0 < y i) : start j y = 0 := by
  refine Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 (not_not.1 fun ne => ?_)) (start_spec p.pos y).1
  exact p.not_lt_necklace 0 (word_lt_of_head p.pos (by simpa using h _ ne))

/-- Words with different first symbols are ordered by them. -/
theorem word_lt_iff_of_heads {σ L : Type} [LinearOrder L] {d : ℕ} (pos : 0 < d) {c : σ → ℕ} {y : σ → ℤ → L}
    (inj : Function.Injective c) (head : ∀ x x', c x < c x' → y x 0 < y x' 0) (x x' : σ) :
    word d (y x) < word d (y x') ↔ c x < c x' := by
  refine ⟨fun l => ?_, fun l => word_lt_of_head pos (head _ _ l)⟩
  rcases lt_trichotomy (c x) (c x') with l' | e | l'
  exacts [l', absurd (inj e ▸ l) (lt_irrefl _), absurd l (lt_asymm (word_lt_of_head pos (head _ _ l')))]

/-- The graph of `A` has one cycle of length `d` for each `x`, which is at the vertex `vertex x s` at time `s`. -/
structure IsCycles (d : ℕ) (A : Matrix ι ι ℕ) (vertex : σ → ℤ → ι) : Prop where
  pos : 0 < d
  eq_iff : ∀ {x y s t}, vertex x s = vertex y t ↔ x = y ∧ (d : ℤ) ∣ s - t
  onto : ∀ i, ∃ x s, i = vertex x s
  edges : ∀ x s j, A (vertex x s) j = if vertex x (s + 1) = j then 1 else 0

/-- The path around one of the cycles, in the step (I, A). -/
def around (a b : ι ↪ ℕ) (u : ℤ → ι) : ℤ → Edge ℕ × Edge ℕ :=
  fun s => (⟨a (u s), b (u s), 0⟩, ⟨b (u s), a (u (s + 1)), 0⟩)

namespace IsCycles
variable {d j : ℕ} {A : Matrix ι ι ℕ} {vertex : σ → ℤ → ι} {a b : ι ↪ ℕ} (h : IsCycles d A vertex)
include h

omit [Fintype ι] [Fintype σ] in
theorem around_eq_iff {x y s t} : around a b (vertex x) s = around a b (vertex y) t ↔ vertex x s = vertex y t := by
  refine ⟨fun e => a.injective (congrArg (·.1.src) e), fun e => ?_⟩
  rw [around, around, e, show vertex x (s + 1) = vertex y (t + 1) by simpa [h.eq_iff] using e]

omit [Fintype ι] [Fintype σ] in
theorem period (x : σ) : Period (around a b (vertex x)) d :=
  .of_fixed h.pos fun i => by simp [funext_iff, h.around_eq_iff, h.eq_iff]

omit [Fintype σ] in
/-- The periodic points are the paths around the cycles. -/
theorem mem_cycles {y} : y ∈ cycles (concat (graph a b 1) (graph b a A)) j ↔
    j = d ∧ ∃ x i, y = shift i (around a b (vertex x)) := by
  rw [SignGyration.mem_cycles]
  constructor
  · rintro ⟨path, p⟩
    have edge s : ∃ x t, y s = around a b (vertex x) t := by
      obtain ⟨first, second, meet⟩ := mem_concat.1 (path s).1
      obtain ⟨i, j, hi, hj, lt⟩ := mem_graph.1 first
      obtain ⟨j', i', hj', hi', lt'⟩ := mem_graph.1 second
      obtain rfl := b.injective (hj.symm.trans (meet.trans hj'))
      obtain ⟨x, t, rfl⟩ := h.onto j
      rw [Matrix.one_apply] at lt
      rw [h.edges] at lt'
      split_ifs at lt lt' with e e' <;> try omega
      subst e e'
      exact ⟨x, t, Prod.ext (Edge.ext hi hj (Nat.lt_one_iff.1 lt)) (Edge.ext hj' hi' (Nat.lt_one_iff.1 lt'))⟩
    choose x t e using edge
    have next s : x s = x (s + 1) ∧ (d : ℤ) ∣ t s + 1 - t (s + 1) := by
      have := (path s).2
      rw [e, e] at this
      exact h.eq_iff.1 (a.injective this)
    have : y = shift (t 0) (around a b (vertex (x 0))) := funext fun s => by
      rw [e, shift, h.around_eq_iff, h.eq_iff]
      induction s using Int.induction_on with
      | zero => simp
      | succ s ih => exact ⟨(next s).1.symm.trans ih.1, (dvd_sub ih.2 (next s).2).trans (dvd_of_eq (by ring))⟩
      | pred s ih =>
        have := next (-s - 1)
        rw [sub_add_cancel] at this
        exact ⟨this.1.trans ih.1, (dvd_add ih.2 this.2).trans (dvd_of_eq (by ring))⟩
    exact ⟨p.unique (this ▸ (h.period _).shift _), _, _, this⟩
  · rintro ⟨rfl, x, i, rfl⟩
    exact ⟨IsPath.shift (fun s => ⟨mem_concat.2 ⟨mem_graph.2 ⟨_, _, rfl, rfl, by simp [around]⟩,
      mem_graph.2 ⟨_, _, rfl, rfl, by simp [around, h.edges]⟩, rfl⟩, rfl⟩) i, (h.period x).shift i⟩

omit [Fintype σ] in
theorem around_mem (x : σ) : around a b (vertex x) ∈ cycles (concat (graph a b 1) (graph b a A)) d :=
  h.mem_cycles.2 ⟨rfl, x, 0, by simp⟩

variable {r : ℤ} (ha : ∀ x s, a (vertex x 0) ≤ a (vertex x s)) (hb : ∀ x s, b (vertex x r) ≤ b (vertex x s))

omit [Fintype σ] in
include ha in
/-- In the first reading a cycle starts where `a` is least. -/
theorem start_first (x : σ) : start d (reading name (around a b (vertex x))) = 0 :=
  ((reads_reading label_injective.injOn d).period_apply (h.around_mem (a := a) (b := b) x)).start_eq_zero fun i ne =>
    List.cons_lt_cons_iff.2 (.inl ((ha x i).lt_of_ne fun e => ne (by simpa [h.eq_iff] using e)))

omit [Fintype σ] in
theorem period_second (x : σ) : Period ((reading name ∘ regroup) (around a b (vertex x))) d :=
  ((recodes_regroup (graph a b 1) (graph b a A)).reads d).period_apply (h.around_mem x)

omit [Fintype σ] in
include hb in
/-- In the second reading it starts where `b` is least. -/
theorem start_second (x : σ) : (start d ((reading name ∘ regroup) (around a b (vertex x))) : ZMod d) = r :=
  (h.period_second x).start_shift_eq_zero.1 <| ((h.period_second x).shift r).start_eq_zero fun i ne =>
    List.cons_lt_cons_iff.2 <| .inl <| show b (vertex x (r + 0)) < b (vertex x (r + i)) by
      rw [add_zero]; exact (hb x _).lt_of_ne fun e => ne (by simpa [h.eq_iff] using e)

include ha in
/-- There is one base point on each cycle. -/
theorem sum_bases {k : ℕ} (φ : (ℤ → Edge ℕ × Edge ℕ) → ZMod k) :
    ∑ y ∈ bases d (cycles (concat (graph a b 1) (graph b a A)) d) (reading name), φ y =
      ∑ x, φ (around a b (vertex x)) := by
  have reads := reads_reading (G := concat (graph a b 1) (graph b a A)) label_injective.injOn d
  have base x := mem_bases.2 ⟨h.around_mem (b := b) x, h.start_first ha x⟩
  refine (sum_nbij _ (fun x _ => base x) (fun x _ y _ e => (h.eq_iff.1 (h.around_eq_iff.1 (congrFun e 0))).1)
    (fun y hy => ?_) fun _ _ => rfl).symm
  obtain ⟨-, x, i, rfl⟩ := h.mem_cycles.1 (mem_of_mem_bases hy)
  exact ⟨x, mem_univ x, (reads.base_shift (base x) i).symm.trans (base_of_mem hy)⟩

include ha in
/-- The cycles are ordered by their least numbers, in the first reading … -/
theorem order_first (x y : σ) :
    necklace d (reading name (around a b (vertex x))) < necklace d (reading name (around a b (vertex y))) ↔
      a (vertex x 0) < a (vertex y 0) := by
  simp only [necklace, h.start_first ha, Nat.cast_zero, shift_zero]
  exact word_lt_iff_of_heads h.pos (c := fun x => a (vertex x 0)) (y := fun x => reading name (around a b (vertex x)))
    (fun _ _ e => (h.eq_iff.1 (a.injective e)).1) (fun _ _ l => List.cons_lt_cons_iff.2 (.inl l)) x y

include hb in
/-- … and in the second. -/
theorem order_second (x y : σ) :
    necklace d ((reading name ∘ regroup) (around a b (vertex x))) <
      necklace d ((reading name ∘ regroup) (around a b (vertex y))) ↔ b (vertex x r) < b (vertex y r) := by
  have turned x := (h.period_second (a := a) (b := b) x).shift_eq_iff.2
    ((Int.cast_natCast _).trans (h.start_second (a := a) hb x))
  simp only [necklace, turned]
  exact word_lt_iff_of_heads h.pos (c := fun x => b (vertex x r))
    (y := fun x => shift r (reading name (regroup (around a b (vertex x)))))
    (fun _ _ e => (h.eq_iff.1 (b.injective e)).1)
    (fun x y l => List.cons_lt_cons_iff.2 (.inl (show b (vertex x (r + 0)) < b (vertex y (r + 0)) by rwa [add_zero])))
    x y

include ha hb in
/-- **If the least number on each cycle moves from time 0 to time r, each cycle contributes r**, and each pair of cycles
that change their order contributes the half turns. -/
theorem natClass_eq (k : ℕ) :
    natClass k a b 1 A = (if k = d then Fintype.card σ • (r : ZMod k) else 0) +
      ∑ x, ∑ y, if a (vertex x 0) < a (vertex y 0) ∧ b (vertex y r) < b (vertex x r) then halfTurns d k else 0 := by
  have sum := h.sum_bases (b := b) (k := k) ha
  have none {j} (ne : j ≠ d) : bases j (cycles (concat (graph a b 1) (graph b a A)) j) (reading name) = ∅ :=
    eq_empty_of_forall_notMem fun y hy => ne (h.mem_cycles.1 (mem_of_mem_bases hy)).1
  rw [natClass, graphClass, recodingClass]
  generalize concat (graph a b 1) (graph b a A) = G at sum none
  rw [signGyration]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs with e
    · subst e; simp only [gyration, sum, h.start_second hb, sum_const, card_univ]
    · rw [gyration, none e, sum_empty]
  rw [sum_eq_single d (fun j _ ne => by rw [sign, none ne, sum_empty])
    fun out => by rw [halfTurns_eq_zero (by rw [mem_range] at out; omega)]; exact sign_eq_zero fun _ => rfl]
  rw [sign_eq, sum]
  exact sum_congr rfl fun x _ => (sum _).trans <| sum_congr rfl fun y _ =>
    if_congr (and_congr (h.order_first ha x y) (h.order_second hb y x)) rfl rfl

end IsCycles
end ShiftConjugacy.SignGyration
