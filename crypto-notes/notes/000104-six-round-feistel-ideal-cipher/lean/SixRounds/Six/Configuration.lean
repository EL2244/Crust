import SixRounds.Six.Variables

/-!
# Configurations

Let `Ω` consist of the used points and some that have been computed from them. If there is no coincidence, then each perturbation
shifts the words of `Ω` in a way that respects all their short relations. It follows that the good order of the used points
continues on `Ω`.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] (F : Point K W → W) (T : Set (Point K W)) (C : Set (Side K W))
  (Ω : Set (Point K W)) (shift : (Point K W → F2) → W → F2)

/-- The word 0 and the inputs and outputs of `Ω`. -/
def words : Set W := {w | w = 0 ∨ ∃ p ∈ Ω, w = p.input ∨ w = F p}

/-- `shift δ w` is the change of the word `w` under the perturbation `δ`. The last condition says that `shift δ` respects every
relation `a + b = c + d` among the words (compare Definition 13.9). -/
structure Tracks : Prop where
  used_subset : used F T C ⊆ Ω
  zero : ∀ {δ}, Perturbs F T C δ → shift δ 0 = 0
  output : ∀ {δ p}, Perturbs F T C δ → p ∈ Ω → shift δ (F p) = δ p
  table : ∀ {δ p}, Perturbs F T C δ → p ∈ T → shift δ p.input = 0
  chain : ∀ {δ c}, Perturbs F T C δ → c ∈ C → ∀ j, 1 ≤ j ∧ j ≤ 6 → shift δ (c.word F j) = c.drift F δ j
  freiman : ∀ {δ}, Perturbs F T C δ → IsAddFreimanHom 2 (words F Ω) Set.univ (shift δ)

/-- The input of a new point depends only on the outputs of new points of lower rank, as in a lazy extension (Lemma 13.4). -/
def Lazy (rank : Point K W → ℕ) : Prop :=
  ∀ p ∈ Ω, ∀ q ∈ Ω, p ∉ used F T C → q ∉ used F T C → rank q ≤ rank p → shift (only p) q.input = 0

/-- The invariant holds, and `Ω` is sampled in a good order in which the used points come first. This is Definition 13.5, for
a closed table. -/
structure Configuration (time : Point K W → ℕ) : Prop extends Invariant F T C, Tracks F T C Ω shift where
  good : GoodOrder F Ω time
  fromAnEnd : FromAnEnd F T C time
  earlier : ∀ {p q}, p ∈ used F T C → time q ≤ time p → q ∈ used F T C
  lazy : ∀ {p q}, p ∈ Ω → q ∈ Ω → p ∉ used F T C → time q ≤ time p → shift (only p) q.input = 0

variable {F T C Ω shift} {c c' : Side K W} {δ : Point K W → F2} {p q : Point K W} {rank time : Point K W → ℕ}

theorem input_mem_words (h : p ∈ Ω) : p.input ∈ words F Ω := .inr ⟨p, h, .inl rfl⟩
theorem output_mem_words (h : p ∈ Ω) : F p ∈ words F Ω := .inr ⟨p, h, .inr rfl⟩

theorem Tracks.two (tr : Tracks F T C Ω shift) (hδ : Perturbs F T C δ) {u v w} (hu : u ∈ Ω) (hv : v ∈ Ω) (hw : w ∈ Ω)
    (h : F u = v.input + w.input) : δ u = shift δ v.input + shift δ w.input := by
  have := (tr.freiman hδ).add_eq_add (output_mem_words hu) (.inl rfl) (input_mem_words hv) (input_mem_words hw)
    (by rwa [add_zero])
  rwa [tr.zero hδ, add_zero, tr.output hδ hu] at this

/-- No used input depends on a value that has not been used. -/
theorem Tracks.shift_only (tr : Tracks F T C Ω shift) (hp : p ∉ used F T C) (hq : q ∈ used F T C) :
    shift (only p) q.input = 0 := by
  rcases hq with hq | ⟨c, hc, j, hj, rfl⟩
  · exact tr.table (perturbs_only hp) hq
  · exact (tr.chain (perturbs_only hp) hc j hj).trans (Side.drift_eq_zero fun i _ _ => only_eq_zero hp (point_mem_used hc i))

/-- The good order of the used points continues with the new points, in the order of their ranks. -/
theorem Invariant.configuration (inv : Invariant F T C) (tr : Tracks F T C Ω shift) (lz : Lazy F T C Ω shift rank) :
    ∃ time now, Configuration F T C Ω shift time ∧ (∀ p ∈ used F T C, time p < now) ∧
      ∀ p ∉ used F T C, time p = now + rank p := by
  classical
  obtain ⟨old, now, before, good, fromAnEnd⟩ := inv.ordered
  obtain ⟨time, same, after⟩ : ∃ time : Point K W → ℕ, (∀ p ∈ used F T C, time p = old p) ∧
      ∀ p ∉ used F T C, time p = now + rank p :=
    ⟨fun p => if p ∈ used F T C then old p else now + rank p, fun _ => (ite_eq_left ·), fun _ => (ite_eq_right ·)⟩
  have earlier {p q} (hp : p ∈ used F T C) (h : time q ≤ time p) : q ∈ used F T C :=
    by_contra fun n => by have := same p hp; have := after q n; have := before p hp; omega
  have earlier' {p q} (hp : p ∈ used F T C) (h : time q ≤ time p) : old q ≤ old p := by
    rwa [← same p hp, ← same q (earlier hp h)]
  have lazy {p q} (hp : p ∈ Ω) (hq : q ∈ Ω) (new : p ∉ used F T C) (h : time q ≤ time p) : shift (only p) q.input = 0 := by
    by_cases n : q ∈ used F T C
    · exact tr.shift_only new n
    · exact lz p hp q hq new n (by have := after p new; have := after q n; omega)
  refine ⟨time, now, ⟨inv, tr, ⟨?_, ?_⟩, ?_, earlier, lazy⟩, fun p hp => same p hp ▸ before p hp, after⟩
  · intro u v w hu hv hw tv tw h
    by_cases n : u ∈ used F T C
    · exact good.two n (earlier n tv) (earlier n tw) (earlier' n tv) (earlier' n tw) h
    · have := tr.two (perturbs_only n) hu hv hw h
      rw [lazy hu hv n tv, lazy hu hw n tw] at this
      simp at this
  · intro u u' v w hu hu' hv hw tu tv tw h
    by_cases n : u ∈ used F T C
    · exact good.three n (earlier n tu) (earlier n tv) (earlier n tw) (earlier' n tu) (earlier' n tv) (earlier' n tw) h
    · have hδ := perturbs_only n
      have := (tr.freiman hδ).add_eq_add (output_mem_words hu) (output_mem_words hu') (input_mem_words hv) (input_mem_words hw) h
      rw [lazy hu hv n tv, lazy hu hw n tw, tr.output hδ hu, tr.output hδ hu'] at this
      by_contra ne
      simp [ne] at this
  · intro c hc j h
    have := h.bounds
    rw [same _ (point_mem_used hc j), same _ (point_mem_used hc (j + 1)), same _ (point_mem_used hc (j + 2))]
    exact fromAnEnd c hc j h

theorem GoodOrder.ordered [Finite K] [Finite W] (good : GoodOrder F Ω time) (sub : used F T C ⊆ Ω)
    (h : FromAnEnd F T C time) : Ordered F T C :=
  have ⟨last, le⟩ := Finite.exists_le time
  ⟨time, last + 1, fun p _ => Nat.lt_succ_of_le (le p),
    ⟨fun u v w => good.two (sub u) (sub v) (sub w), fun u u' v w => good.three (sub u) (sub u') (sub v) (sub w)⟩, h⟩

variable [Module F2 W]

theorem Side.output_eq (F : Point K W → W) (c : Side K W) (j : ℕ) : F (c.point F (j + 1)) = c.word F j + c.word F (j + 2) := by
  rw [c.word_step, add_add_cancel_left]

/-- The changes of the words of a chain obey the Feistel recurrence. -/
theorem Tracks.step (tr : Tracks F T C Ω shift) (hδ : Perturbs F T C δ) (hc : c.LiesIn F Ω) (j : ℕ)
    (hj : 1 ≤ j ∧ j ≤ 4 := by omega) : shift δ (c.word F (j + 2)) = shift δ (c.word F j) + δ (c.point F (j + 1)) := by
  rw [tr.two hδ (hc (j + 1) (by omega)) (hc j (by omega)) (hc (j + 2) (by omega)) (c.output_eq F j)]
  exact (add_add_cancel_left _ _).symm

/-! ## Good orders along a chain -/

/-- **Every chain is a valley** (Lemma 10.9(a)): no value is sampled after both of its neighbours. -/
theorem GoodOrder.no_peak (good : GoodOrder F Ω time) (hc : c.LiesIn F Ω) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 4 := by omega) :
    time (c.point F (j + 1)) < time (c.point F j) ∨ time (c.point F (j + 1)) < time (c.point F (j + 2)) := by
  by_contra h
  exact good.two (hc (j + 1) (by omega)) (hc j (by omega)) (hc (j + 2) (by omega)) (by omega) (by omega) (c.output_eq F j)

/-- Two chains do not merge just beyond round 4, if that round has the latest of the four points that lead them there (Lemma
10.9(c)). -/
theorem GoodOrder.no_merge (good : GoodOrder F Ω time) (hc : c.LiesIn F Ω) (hc' : c'.LiesIn F Ω) (i : ℕ) {j : ℕ}
    (h : c'.point F j = c.point F j) (t : time (c.point F i) ≤ time (c.point F 4))
    (t' : time (c'.point F i) ≤ max (time (c.point F 4)) (time (c'.point F 4)))
    (hij : i = 3 ∧ j = 5 ∨ i = 5 ∧ j = 3 := by omega) : c' = c := by
  have sum : F (c.point F 4) + F (c'.point F 4) = c.word F i + c'.word F i := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> xor [c.output_eq F 3, c'.output_eq F 3, Side.word_eq h]
  have same : c'.point F 4 = c.point F 4 := by
    rcases le_total (time (c'.point F 4)) (time (c.point F 4)) with le | le
    · exact good.three (hc 4 (by omega)) (hc' 4 (by omega)) (hc i (by omega)) (hc' i (by omega)) le t (by omega) sum
    · exact (good.three (hc' 4 (by omega)) (hc 4 (by omega)) (hc i (by omega)) (hc' i (by omega)) le (by omega) (by omega)
        ((add_comm _ _).trans sum)).symm
  rcases hij with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [Side.eq_of_points 4 same h, Side.eq_of_points 3 h same]

end SixRounds.Six
