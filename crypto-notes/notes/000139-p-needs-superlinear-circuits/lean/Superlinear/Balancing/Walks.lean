import Mathlib

/-! # Short walks through a wire (the first half of Lemma 12.3)

A graph is given by its rotation map `rot`, which sends a vertex and a port to the vertex and port at the other end of
the wire. The load of that wire is `load`. A walker carries a string of `R` ports. At time `t` it leaves through port
number `t`, and overwrites that letter with the port by which it arrives, so that every step can be undone.

The result of this file is `many_good`: a random walk through a given wire meets, apart from that wire, only about
average loads. -/

noncomputable section
namespace Superlinear.Walks
open Finset Function
variable {V Port : Type} {R : ℕ} (rot : V × Port → V × Port) (load : V × Port → ℕ)

/-- A vertex and a string of ports. -/
abbrev State (V Port : Type) (R : ℕ) : Type := V × (Fin R → Port)

/-- The step at time `t`. -/
def step (t : Fin R) (x : State V Port R) : State V Port R :=
  ((rot (x.1, x.2 t)).1, update x.2 t (rot (x.1, x.2 t)).2)

/-- The steps at the given times, one after the other. -/
def walk : List (Fin R) → State V Port R → State V Port R
  | [], x => x
  | t :: ts, x => walk ts (step rot t x)

/-- The total load of the wires on a walk. -/
def walkLoad : List (Fin R) → State V Port R → ℕ
  | [], _ => 0
  | t :: ts, x => load (x.1, x.2 t) + walkLoad ts (step rot t x)

/-- The times before `t`. -/
def before (t : Fin R) : List (Fin R) := (List.finRange R).take t

/-- The times after `t`. -/
def after (t : Fin R) : List (Fin R) := (List.finRange R).drop (t + 1)

/-- The first state of the walk that leaves through `h` at time `t`, if its other letters are then those of `η`. -/
def start (h : V × Port) (t : Fin R) (η : Fin R → Port) : State V Port R :=
  walk rot (before t).reverse (h.1, update η t h.2)

/-- The times and strings for which the walk through `h` is *good*: its load is at most four times that of `R` average
wires, where a vertex has load `M`. -/
def good [Fintype Port] (R M : ℕ) (h : V × Port) : Finset (Fin R × (Fin R → Port)) :=
  univ.filter fun p => Fintype.card Port * walkLoad rot load (List.finRange R) (start rot h p.1 p.2) ≤ 4 * (R * M)

/-! ## Walks in pieces -/

theorem times_split (t : Fin R) : List.finRange R = before t ++ t :: after t := by
  conv_lhs => rw [← List.take_append_drop t (List.finRange R), List.drop_eq_getElem_cons (by simp)]
  simp [before, after]

theorem nodup_times (t : Fin R) : (before t ++ t :: after t).Nodup := times_split t ▸ List.nodup_finRange R

theorem nodup_before (t : Fin R) : (before t).reverse.Nodup :=
  List.nodup_reverse.2 (List.nodup_append.1 (nodup_times t)).1

theorem nodup_after (t : Fin R) : (after t).Nodup := (List.nodup_cons.1 (List.nodup_append.1 (nodup_times t)).2.1).2

theorem notMem_before (t : Fin R) : t ∉ (before t).reverse := fun h =>
  (List.nodup_append.1 (nodup_times t)).2.2 t (List.mem_reverse.1 h) t (by simp) rfl

theorem notMem_after (t : Fin R) : t ∉ after t := (List.nodup_cons.1 (List.nodup_append.1 (nodup_times t)).2.1).1

theorem walk_append (ts us : List (Fin R)) (x) : walk rot (ts ++ us) x = walk rot us (walk rot ts x) := by
  induction ts generalizing x <;> simp [walk, *]

theorem walkLoad_append (ts us : List (Fin R)) (x) :
    walkLoad rot load (ts ++ us) x = walkLoad rot load ts x + walkLoad rot load us (walk rot ts x) := by
  induction ts generalizing x <;> simp [walk, walkLoad, Nat.add_assoc, *]

/-- A letter matters only at its own time. -/
theorem walk_update {t : Fin R} {ts : List (Fin R)} (other : t ∉ ts) (v : V) (η : Fin R → Port) (p : Port) :
    (walk rot ts (v, update η t p)).1 = (walk rot ts (v, η)).1 ∧
      walkLoad rot load ts (v, update η t p) = walkLoad rot load ts (v, η) := by
  induction ts generalizing v η with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ts ih =>
    have ne : t ≠ s := List.ne_of_not_mem_cons other
    simp only [walk, walkLoad, step, update_of_ne ne.symm, update_comm ne,
      ih (List.not_mem_of_not_mem_cons other), and_self]

/-- A symmetry of the graph takes walks to walks. -/
theorem walk_map {f : V → V} (symmetry : ∀ v p, rot (f v, p) = (f (rot (v, p)).1, (rot (v, p)).2))
    (ts : List (Fin R)) (v : V) (η) :
    walk rot ts (f v, η) = (f (walk rot ts (v, η)).1, (walk rot ts (v, η)).2) ∧
      walkLoad rot load ts (f v, η) = walkLoad rot (fun h => load (f h.1, h.2)) ts (v, η) := by
  induction ts generalizing v η with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ts ih => simp only [walk, walkLoad, step, symmetry, ih, and_self]

/-- The load of a walk is the sum of the loads of its steps. -/
theorem walkLoad_eq_sum (x : State V Port R) :
    walkLoad rot load (List.finRange R) x = ∑ t, load ((walk rot (before t) x).1, (walk rot (before t) x).2 t) := by
  have general (ts : List (Fin R)) : ∀ (x) (n) (h : ts.length = n), walkLoad rot load ts x =
      ∑ i : Fin n, load ((walk rot (ts.take i) x).1, (walk rot (ts.take i) x).2 (ts[i.val]'(h ▸ i.2))) := by
    induction ts with
    | nil => rintro x _ rfl; simp [walkLoad]
    | cons t ts ih =>
      rintro x _ rfl
      exact (congrArg (load (x.1, x.2 t) + ·) (ih _ _ rfl)).trans (Eq.symm (Fin.sum_univ_succ _))
  simpa [before] using general (List.finRange R) x R (by simp)

/-! ## Walking backwards -/

variable {rot load} (twice : Involutive rot)
include twice

theorem step_step (t : Fin R) (x) : step rot t (step rot t x) = x := by simp [step, twice _]

theorem walk_reverse (ts : List (Fin R)) (x) : walk rot ts.reverse (walk rot ts x) = x := by
  induction ts generalizing x <;> simp [walk, walk_append, step_step twice, *]

theorem walkLoad_reverse (symmetric : ∀ h, load (rot h) = load h) (ts : List (Fin R)) (x) :
    walkLoad rot load ts.reverse (walk rot ts x) = walkLoad rot load ts x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    rw [List.reverse_cons, walkLoad_append, walk, ih, walk_reverse twice, Nat.add_comm]
    simp [walkLoad, step, symmetric]

/-- The walk from `start` does leave through `h` at time `t`. -/
theorem walk_start (h : V × Port) (t : Fin R) (η) :
    walk rot (before t) (start rot h t η) = (h.1, update η t h.2) := by
  simpa [start] using walk_reverse twice (before t).reverse (h.1, update η t h.2)

/-- The walk ends where the later steps lead from the other end of the wire. -/
theorem finish_eq (h : V × Port) (t : Fin R) (η) :
    (walk rot (List.finRange R) (start rot h t η)).1 = (walk rot (after t) ((rot h).1, η)).1 := by
  rw [times_split t, walk_append, walk_start twice]
  simp only [walk, step, update_self, update_idem]
  exact (walk_update rot 0 (notMem_after t) ..).1

/-- The load of a walk through a wire is that of the steps before the wire, of the wire, and of the steps after it. -/
theorem walkLoad_start (symmetric : ∀ h, load (rot h) = load h) (h : V × Port) (t : Fin R) (η) :
    walkLoad rot load (List.finRange R) (start rot h t η) =
      walkLoad rot load (before t).reverse (h.1, η) + (load h + walkLoad rot load (after t) ((rot h).1, η)) := by
  have back := walkLoad_reverse twice symmetric (before t).reverse (h.1, update η t h.2)
  rw [List.reverse_reverse, (walk_update rot load (notMem_before t) ..).2] at back
  rw [times_split t, walkLoad_append, walk_start twice, start, back]
  simp only [walkLoad, step, update_self, update_idem, (walk_update rot load (notMem_after t) ..).2]

omit twice

/-! ## The load of a random walk -/

/-- Markov's inequality: at least half of the values are at most twice a bound `B` on their mean. -/
theorem card_le_twice_card_small {ι : Type} [Fintype ι] {f : ι → ℕ} {B : ℕ} (mean : ∑ i, f i ≤ Fintype.card ι * B) :
    Fintype.card ι ≤ 2 * (univ.filter fun i => f i ≤ 2 * B).card := by
  have all := card_filter_add_card_filter_not (s := univ) fun i => f i ≤ 2 * B
  have large : (univ.filter fun i => ¬f i ≤ 2 * B).card * (2 * B + 1) ≤ ∑ i, f i :=
    (card_nsmul_le_sum _ f _ fun i hi => Nat.lt_of_not_le (mem_filter.1 hi).2).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [card_univ] at all
  generalize (univ.filter fun i => ¬f i ≤ 2 * B).card = bad at all large
  have : 2 * bad ≤ Fintype.card ι :=
    Nat.le_of_mul_le_mul_right (c := 2 * B + 1) (by linarith [Nat.zero_le (Fintype.card ι)]) (by omega)
  omega

variable [Fintype Port]

/-- One letter of a uniform string may be drawn again. -/
theorem sum_resample (t : Fin R) (f : (Fin R → Port) → ℕ) :
    Fintype.card Port * ∑ η, f η = ∑ p, ∑ η : Fin R → Port, f (update η t p) := by
  have swap : Involutive fun x : Port × (Fin R → Port) => (x.2 t, update x.2 t x.1) := fun x => by simp
  have resampled := Equiv.sum_comp (swap.toPerm _) fun x => f x.2
  change ∑ x : Port × (Fin R → Port), f (update x.2 t x.1) = _ at resampled
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at resampled
  simpa only [sum_const, card_univ, smul_eq_mul] using resampled.symm

variable {M : ℕ} (light : ∀ v, ∑ p, load (v, p) ≤ M)
include light

/-- Let every vertex have load at most `M`. Each step leaves through a uniform port, whatever happened before. So its
mean load is at most `M` divided by the number of ports. -/
theorem mean_walkLoad {ts : List (Fin R)} (distinct : ts.Nodup) (v : V) :
    Fintype.card Port * ∑ η, walkLoad rot load ts (v, η) ≤ ts.length * (Fintype.card Port ^ R * M) := by
  induction ts generalizing v with
  | nil => simp [walkLoad]
  | cons t ts ih =>
    rcases (Fintype.card Port).eq_zero_or_pos with noPorts | ports
    · simp [noPorts]
    rw [List.nodup_cons] at distinct
    rw [sum_resample t]
    simp only [walkLoad, step, update_self, update_idem, (walk_update rot load distinct.1 ..).2, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine Nat.add_le_add (Nat.le_of_mul_le_mul_left ?_ ports) (Nat.mul_le_mul_left _ (light v))
    rw [mul_sum]
    exact sum_le_card_nsmul _ _ _ fun p _ => ih distinct.2 _

/-- **At least half of the walks through a wire are good**, if this wire alone is no heavier than an average walk. -/
theorem many_good (twice : Involutive rot) (symmetric : ∀ h, load (rot h) = load h) {h : V × Port}
    (thin : Fintype.card Port * load h ≤ R * M) : R * Fintype.card Port ^ R ≤ 2 * (good rot load R M h).card := by
  let scaledLoad (p : Fin R × (Fin R → Port)) :=
    Fintype.card Port * walkLoad rot load (List.finRange R) (start rot h p.1 p.2)
  -- Seen from the wire, the steps before it and the steps after it are two random walks.
  have mean (t : Fin R) : ∑ η, scaledLoad (t, η) ≤ Fintype.card Port ^ R * (2 * (R * M)) := by
    have back := mean_walkLoad (rot := rot) light (nodup_before t) h.1
    have forth := mean_walkLoad (rot := rot) light (nodup_after t) (rot h).1
    have length : (before t).reverse.length + (after t).length ≤ R := by simp [before, after]; omega
    simp only [scaledLoad, walkLoad_start twice symmetric, ← mul_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    linarith [Nat.mul_le_mul_left (Fintype.card Port ^ R) thin,
      Nat.mul_le_mul_right (Fintype.card Port ^ R * M) length]
  have markov := card_le_twice_card_small (f := scaledLoad) (B := 2 * (R * M)) <| by
    rw [Fintype.sum_prod_type]
    exact (sum_le_card_nsmul _ _ _ fun t _ => mean t).trans (by simp [Nat.mul_assoc])
  rw [← Nat.mul_assoc 2 2] at markov
  exact le_trans (by simp) markov

end Superlinear.Walks
