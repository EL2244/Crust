import AverageThreeSum.Method.Listing
import AverageThreeSum.Method.Shearer
import AverageThreeSum.Sums.Triples
import MerklePuzzles.Sums.Triples

/-!
# Getting every zero out of the solver (Section 2.4 and Lemma 6.7)

A table has three arrays whose places are numbered by a group `G`, and a hyperedge of `triples G` takes one place from
each, such that the three places add up to zero. The solver wants a list. It gets a sample of `n` positions, each
written together with its entry as one element of `G × V`.

A sample that contains a given zero looks almost like a uniform list with a target, so the solver has its usual chance
of finding that zero. The sample is a small part of the table, so by Lemma 6.4 this is true for almost every table.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Function
open scoped BigOperators Classical

variable {E G V : Type} [AddCommGroup G] [AddCommGroup V] {n : ℕ}

/-- A list of `n` positions of a table. -/
abbrev Sample (n : ℕ) (G : Type) : Type := Fin n → Fin 3 × G

/-- The entries at the sampled positions `e`. A position that is drawn again gets a fresh value. -/
def refresh (e : Fin n → E) (entry fresh : Fin n → V) (u : Fin n) : V := if ∀ v < u, e v ≠ e u then entry u else fresh u

/-- Write each value after its place, and shift each of the three arrays. -/
def shifted (e : Sample n G) (value : Fin n → V) (shift : Fin 3 → G × V) (u : Fin n) : G × V :=
  ((e u).2, value u) + shift (e u).1

variable [Fintype G] [Finite V] (A : (Fin n → G × V) × G × V → Law (Set (Triple n)))

/-- Call the solver on a sample. After the shifts, every zero of the table has their sum as its target. -/
def askSolver (e : Sample n G) (entry : Fin n → V) : Law (Set (Triple n)) :=
  (unif ((Fin 3 → G × V) × (Fin n → V))).bind fun ω => A (shifted e (refresh e entry ω.2) ω.1, ∑ t, ω.1 t)

/-- Sample `n` positions, and list the hyperedges that the solver's triples point to. -/
def sampleTrial (W : Table (Fin 3) G V) : Law (Set (G × G)) :=
  (unif (Sample n G)).bind fun e =>
    (askSolver A e fun u => W (e u)).map (Set.image fun I => ((e (I.val 0)).2, (e (I.val 1)).2))

/-! ## A sample of a uniform table is a uniform list -/

theorem law_refresh [Finite E] (e : Fin n → E) :
    (law fun p : (E → V) × (Fin n → V) => refresh e (fun u => p.1 (e u)) p.2) = unif (Fin n → V) := by
  -- The map is additive, and it is onto because no entry of the table is used twice.
  refine law_of_surjective (AddMonoidHom.mk' (fun p : (E → V) × (Fin n → V) => refresh e (fun u => p.1 (e u)) p.2)
    fun _ _ => funext fun u => by simp only [refresh, Pi.add_apply]; split_ifs <;> rfl) fun y => ?_
  have once : Injective fun u : {u // ∀ v < u, e v ≠ e u} => e u := fun u v same =>
    Subtype.ext (le_antisymm (not_lt.1 fun lt => u.2 v lt same.symm) (not_lt.1 fun lt => v.2 u lt same))
  exact ⟨(extend (fun u : {u // ∀ v < u, e v ≠ e u} => e u) (fun u => y u) 0, y),
    funext fun u => ite_eq_right_iff.2 fun first => once.extend_apply (fun u => y u) 0 ⟨u, first⟩⟩

theorem law_shifted (shift : Fin 3 → G × V) :
    (law fun p : Sample n G × (Fin n → V) => shifted p.1 p.2 shift) = unif (Fin n → G × V) := by
  refine law_pi_pair_unif (X := fun _ (p : (Fin 3 × G) × V) => (p.1.2, p.2) + shift p.1.1) fun _ => Law.ext' fun φ => ?_
  have each (t : Fin 3) : ((unif G).ex fun z => (unif V).ex fun v => φ ((z, v) + shift t)) = (unif (G × V)).ex φ :=
    (ex_unif_pair fun y => φ (y + shift t)).symm.trans (ex_unif_comp (law_add_right _) φ)
  rw [ex_law, ex_unif_pair, ex_unif_pair]
  simp only [each, Law.ex_const]

/-! ## Samples that contain a given zero -/

variable (j : G × G) (I : Triple n)

/-- The three positions of the hyperedge `j`. -/
def spot (t : Fin 3) : Fin 3 × G := (t, (triples G).place t j)

/-- The sample `e` has none of the positions of `j`. -/
def Avoids (e : Sample n G) : Prop := ∀ t u, e u ≠ spot j t

/-- Put the positions of `j` into the sample `e`, at `I`. -/
def containing (e : Sample n G) : Sample n G := extend I.val (spot j) e

/-- The three entries `a` on `j`, each written after its place. -/
def zeroPoints (a : Fin 3 → V) (t : Fin 3) : G × V := ((triples G).place t j, a t)

omit [Fintype G] in
theorem containing_eq_spot {e : Sample n G} (avoids : Avoids j e) (u : Fin n) (t : Fin 3) :
    containing j I e u = spot j t ↔ u = I.val t := by
  refine ⟨fun eq => ?_, fun eq => eq ▸ I.injective.extend_apply ..⟩
  by_cases inside : ∃ s, I.val s = u
  · obtain ⟨s, rfl⟩ := inside
    rw [containing, I.injective.extend_apply] at eq
    exact congrArg I.val (congrArg Prod.fst eq)
  · exact (avoids t u ((extend_apply' _ _ _ inside).symm.trans eq)).elim

omit [Fintype G] [Finite V] in
/-- The solver's list has the shifted points of `j` at `I`. Its other elements do not depend on the entries on `j`. -/
theorem shifted_containing {e : Sample n G} (avoids : Avoids j e) (a : Fin 3 → V) (W : Table (Fin 3) G V)
    (fresh : Fin n → V) (shift : Fin 3 → G × V) :
    letI e' := containing j I e
    shifted e' (refresh e' (fun u => (triples G).plant j a W (e' u)) fresh) shift =
      extend I.val (zeroPoints j a + shift) (shifted e (refresh e' (fun u => W (e' u)) fresh) shift) := by
  funext u
  by_cases inside : ∃ t, I.val t = u
  · obtain ⟨t, rfl⟩ := inside
    have here := (containing_eq_spot j I avoids _ t).2 rfl
    rw [I.injective.extend_apply, shifted, refresh,
      ite_eq_left fun v lt same => lt.ne ((containing_eq_spot j I avoids v t).1 (same.trans here))]
    simp [here, spot, Hypergraph.plant, zeroPoints]
  · have here : containing j I e u = e u := extend_apply' _ _ _ inside
    have elsewhere : (e u).2 ≠ (triples G).place (e u).1 j := fun eq => avoids (e u).1 u (Prod.ext rfl eq)
    simp only [extend_apply' _ _ _ inside, shifted, refresh, here, Hypergraph.plant, elsewhere, ite_false]

/-- The chance that the solver finds `j` at `I`, in a table that has the entries `a` on `j`. A sample with a position of
`j` elsewhere is counted as a failure. -/
def findsAt (a : Fin 3 → V) (e : Sample n G) (W : Table (Fin 3) G V) : ℝ :=
  if Avoids j e then (askSolver A (containing j I e) fun u => (triples G).plant j a W (containing j I e u)).pr (I ∈ ·)
  else 0

/-- **A sample that contains a zero is as good as a uniform list with a target.** -/
theorem listsTarget_le_findsAt {a : Fin 3 → V} (zero : ∑ t, a t = 0) :
    listsTarget Subtype.val A I - (unif (Sample n G)).pr (¬ Avoids j ·) ≤
      (unif (Sample n G)).ex fun e => (unif (Table (Fin 3) G V)).ex (findsAt A j I a e) := by
  let found (shift : Fin 3 → G × V) (h : Fin n → G × V) : ℝ :=
    (A (extend I.val (zeroPoints j a + shift) h, ∑ t, shift t)).pr (I ∈ ·)
  -- The shifts make the three elements at `I` uniform, and the target is their sum.
  have ideal : ((unif (Fin 3 → G × V)).ex fun shift => (unif (Fin n → G × V)).ex (found shift)) =
      listsTarget Subtype.val A I := by
    have balanced : ∑ t, zeroPoints j a t = 0 :=
      Prod.ext (by simp [Fin.sum_univ_three, zeroPoints, triples]) (Prod.snd_sum.trans zero)
    rw [listsTarget, ← ex_unif_comp (law_extend I.injective), ex_unif_pair, Law.ex_comm]
    refine Law.ex_congr _ fun h => .trans ?_ (ex_unif_comp (law_add_left (zeroPoints j a)) _)
    simp only [found, I.injective.extend_apply, Pi.add_apply, Finset.sum_add_distrib, balanced, zero_add]
  -- The other elements are a sample of a uniform table.
  have real (e : Sample n G) :
      ((unif (Fin 3 → G × V)).ex fun shift => (unif (Fin n → V)).ex fun value => found shift (shifted e value shift)) -
        (if ¬ Avoids j e then 1 else 0) ≤ (unif (Table (Fin 3) G V)).ex (findsAt A j I a e) := by
    unfold findsAt
    by_cases avoids : Avoids j e
    · simp only [avoids, not_true, ite_true, ite_false, sub_zero, askSolver, Law.pr_bind, ex_unif_pair,
        shifted_containing j I avoids]
      rw [Law.ex_comm (unif (Table (Fin 3) G V))]
      exact Law.ex_mono _ fun shift =>
        ((ex_unif_comp (law_refresh (containing j I e)) _).symm.trans (ex_unif_pair _)).le
    · simp only [avoids, not_false_iff, ite_true, ite_false, Law.ex_const, sub_nonpos]
      exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..
  refine le_of_eq_of_le ?_ (Law.ex_mono _ real)
  rw [Law.ex_sub, ← Law.pr_eq, ← ideal, Law.ex_comm (unif (Sample n G))]
  exact congrArg (· - _) (Law.ex_congr _ fun shift => (ex_unif_comp (law_shifted shift) _).symm.trans (ex_unif_pair _))

/-- A sample can contain `j` at any triple `I`, and these possibilities exclude each other. -/
theorem sum_containing_le {φ : Sample n G → ℝ} (nonneg : ∀ e, 0 ≤ φ e) :
    (∑ I : Triple n, (unif (Sample n G)).ex fun e => if Avoids j e then φ (containing j I e) else 0) ≤
      (3 * Fintype.card G) ^ 3 * (unif (Sample n G)).ex φ := by
  let part (I : Triple n) (e : Sample n G) : ℝ := if ∀ u t, e u = spot j t ↔ u = I.val t then φ e else 0
  have part_nonneg (I e) : 0 ≤ part I e := ite_nonneg (nonneg e) le_rfl
  have disjoint (e : Sample n G) : ∑ I, part I e ≤ φ e := by
    by_cases some : ∃ I : Triple n, ∀ u t, e u = spot j t ↔ u = I.val t
    · obtain ⟨I, here⟩ := some
      have only (I' : Triple n) (other : I' ≠ I) : part I' e = 0 :=
        ite_eq_right fun there => other (Subtype.ext (funext fun t => (here _ t).1 ((there _ t).2 rfl)))
      exact ((Fintype.sum_eq_single I only).trans (ite_eq_left here)).le
    · exact (Finset.sum_eq_zero fun I _ => ite_eq_right (not_exists.1 some I)).trans_le (nonneg e)
  have pos : (0 : ℝ) < (3 * Fintype.card G) ^ 3 := pow_pos (mul_pos three_pos (Nat.cast_pos.2 Fintype.card_pos)) 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Law.ex_mono _ disjoint) pos.le)
  rw [Law.ex_sum, Finset.mul_sum]
  -- The three positions at `I` are those of `j` with probability `1 / (3 |G|)³`.
  refine Finset.sum_le_sum fun I _ => (div_le_iff₀' pos).1 ?_
  rw [← ex_unif_comp (law_extend I.injective) (part I), ex_unif_pair, ← Law.ex_div_const]
  refine Law.ex_mono _ fun e => le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => part_nonneg ..) (spot j))
  split_ifs with avoids
  · rw [show part I (extend I.val (spot j) e) = φ (containing j I e) from ite_eq_left (containing_eq_spot j I avoids)]
    simp [mass_unif, div_eq_inv_mul]
  · exact (zero_div _).trans_le (mul_nonneg (Law.mass_nonneg ..) (part_nonneg ..))

theorem sum_findsAt_le (a : Fin 3 → V) (W : Table (Fin 3) G V) :
    ∑ I : Triple n, (unif (Sample n G)).ex (findsAt A j I a · W) ≤
      (3 * Fintype.card G) ^ 3 * (sampleTrial A ((triples G).plant j a W)).pr (j ∈ ·) := by
  rw [sampleTrial, Law.pr_bind]
  refine le_trans (Finset.sum_le_sum fun I _ => Law.ex_mono _ fun e => ?_)
    (sum_containing_le j fun _ => Law.pr_nonneg ..)
  unfold findsAt
  split_ifs
  · rw [Law.pr_map]
    exact Law.pr_mono _ fun S mem => ⟨I, mem, by simp [containing, I.injective.extend_apply, spot, triples]⟩
  · exact le_rfl

/-! ## A sample is a small part of the table

From here on, the arrays are `m` times as long as the solver's lists. -/

variable {m : ℕ} (long : m * n ≤ Fintype.card G)
include long

theorem pr_sampled (x : Fin 3 × G) : m * ((unif (Sample n G)).pr fun e => ∃ u, e u = x) ≤ 1 / 3 := by
  have places : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have long : (m * n : ℝ) ≤ Fintype.card G := by exact_mod_cast long
  refine (mul_le_mul_of_nonneg_left (Law.pr_exists_le_card_mul_const _ fun u : Fin n =>
    (pr_eq_of_unif (law_apply (K := fun _ => Fin 3 × G) u) x).le) m.cast_nonneg).trans ?_
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, mul_one_div, div_le_iff₀ (by linarith)]
  linarith

theorem pr_not_avoids : m * (unif (Sample n G)).pr (¬ Avoids j ·) ≤ 1 := by
  have union : (unif (Sample n G)).pr (¬ Avoids j ·) ≤ ∑ t, (unif (Sample n G)).pr fun e => ∃ u, e u = spot j t :=
    (Law.pr_mono _ fun e h => by simpa [Avoids] using h).trans
      (Law.pr_exists_le _ fun t (e : Sample n G) => ∃ u, e u = spot j t)
  rw [Fin.sum_univ_three] at union
  linarith [mul_le_mul_of_nonneg_left union m.cast_nonneg, pr_sampled long (spot j 0), pr_sampled long (spot j 1),
    pr_sampled long (spot j 2)]

theorem readsRarely_findsAt [Nonempty (Triple n)] (a : Fin 3 → V) :
    ReadsRarely (unif (Triple n × Sample n G)) (fun ω => findsAt A j ω.1 a ω.2) m where
  nonneg _ _ := ite_nonneg (Law.pr_nonneg ..) le_rfl
  le_one _ _ := by
    unfold findsAt
    split_ifs
    exacts [Law.pr_le_one .., zero_le_one]
  reads := by
    refine ⟨fun ω => Set.range ω.2, fun x => ?_, fun ⟨I, e⟩ W W' same => ?_⟩
    · rw [pr_unif_snd fun e : Sample n G => x ∈ Set.range e]
      exact (pr_sampled long x).trans (by norm_num)
    suffices ∀ u, (triples G).plant j a W (containing j I e u) = (triples G).plant j a W' (containing j I e u) by
      simp only [findsAt, this]
    intro u
    by_cases inside : ∃ t, I.val t = u
    · obtain ⟨t, rfl⟩ := inside
      simp [containing, I.injective.extend_apply, spot, Hypergraph.plant]
    · rw [containing, extend_apply' _ _ _ inside, Hypergraph.plant, Hypergraph.plant, same (e u) ⟨u, rfl⟩]

/-- **Lemma 6.7.** Let the solver succeed with probability about `a / m`. Make so many trials that a given zero is in
about `m` of the samples. Then it is missed with probability at most `exp (-a / 2)`. -/
theorem samples_miss {t : ℕ} {a : ℝ} (three : 3 ≤ n) (success : a + 1 ≤ m * 𝔼 I, listsTarget Subtype.val A I)
    (many : m * (3 * Fintype.card G) ^ 3 ≤ t * Fintype.card (Triple n)) :
    MissesAtMost (triples G) (fun W => collect fun _ : Fin t => sampleTrial A W) (Real.exp (-(a / 2))) := by
  have := nonempty_triple three
  refine missesAtMost_collect _ (Real.exp_pos _).le fun j entries zero =>
    (readsRarely_findsAt A j long entries).all_fail_le (fun _ => Law.pr_le_one ..) (fun W => ?contained) ?found
  case contained =>
    have many : (m * (3 * Fintype.card G) ^ 3 : ℝ) ≤ t * Fintype.card (Triple n) := by exact_mod_cast many
    rw [ex_unif_pair, ex_unif (Triple n), ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith [mul_le_mul_of_nonneg_left (sum_findsAt_le A j entries W) m.cast_nonneg,
      mul_le_mul_of_nonneg_right many ((sampleTrial A ((triples G).plant j entries W)).pr_nonneg (j ∈ ·))]
  case found =>
    have usual := (unif (Triple n)).ex_mono fun I => listsTarget_le_findsAt A j I zero
    rw [Law.ex_sub, Law.ex_const, ← expect_eq_ex] at usual
    rw [ex_unif_pair]
    linarith [mul_le_mul_of_nonneg_left usual m.cast_nonneg, pr_not_avoids j long]

end AverageThreeSum
