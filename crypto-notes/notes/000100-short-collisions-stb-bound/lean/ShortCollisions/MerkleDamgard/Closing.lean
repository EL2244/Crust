import ShortCollisions.MerkleDamgard.TwoWalks
import ShortCollisions.MerkleDamgard.Typical
import Shared.LinearAlgebra.Logb

/-!
# Without funnels there are few ready-made collisions

Both uses of reordering end in the same place: after a few edges `X` have been deleted, each vertex has few ancestors. Then an
offline edge closes a pair of walks only if its head lands in a small set, which the earlier edges and `X` determine. So few edges
do, even though `X` is chosen with hindsight. A vertex is good unless it leads to one of these edges or to a deleted edge, or has
very many descendants.
-/

noncomputable section
namespace ShortCollisions.MD
open Real Fintype

variable {V Block α : Type} [Fintype V] {S T B : ℕ} {A K : ℝ}

/-- An edge from `w` to `y` would close two walks from a vertex that has few descendants. -/
def Closable (H : V × Block → V) (G : V × Block → Prop) (B T : ℕ) (w y : V) : Prop :=
  ∃ u, count (Reaches H G (2 * B) u) ≤ 2 * T ∧ Closes H G B u w y

/-- The graph has no funnels, in the two senses that matter here. Each vertex has at most `A` ancestors among those `concerned`, and in
every subgraph a new edge from a given vertex has at most `K` heads with which it would close two walks. -/
structure Tame (H : V × Block → V) (G : V × Block → Prop) (B T : ℕ) (concerned : V → Prop) (A K : ℝ) : Prop where
  ancestors : ∀ v, (count fun u => concerned u ∧ Reaches H G (3 * B) u v) ≤ A
  closable : ∀ G' : V × Block → Prop, (∀ x, G' x → G x) → ∀ w, count (Closable H G' B T w) ≤ K

variable [Fintype Block] {H : V × Block → V} {concerned : V → Prop}

/-- If every vertex has few ancestors, then few vertices have many descendants. -/
theorem Tame.count_prolific {G : V × Block → Prop} (tame : Tame H G B T concerned A K) :
    (count fun u => concerned u ∧ 2 * T < count (Reaches H G (3 * B) u)) * T ≤ count G * A := by
  rcases T.eq_zero_or_pos with rfl | hT
  · rw [Nat.cast_zero, mul_zero, count, Finset.sum_mul]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (ind_nonneg _) ((count_nonneg _).trans (tame.ancestors e.1))
  -- Count in two ways the pairs of a vertex and an edge whose head is below it.
  calc _ ≤ ∑ u, count fun e => G e ∧ concerned u ∧ Reaches H G (3 * B) u (H e) := by
        rw [count, Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ => (ind_mul_le_ind_mul fun ⟨hu, many⟩ => ?_).trans (ind_mul_le _ (count_nonneg _))
        have split : count (Reaches H G (3 * B) u) ≤ count (· = u) +
            count fun v => ∃ e, (G e ∧ concerned u ∧ Reaches H G (3 * B) u (H e)) ∧ v = H e := count_le_add fun v reach =>
          reach.eq_or_head.imp Eq.symm fun ⟨e, edge, head⟩ => ⟨e, ⟨edge, hu, head ▸ reach⟩, head.symm⟩
        have heads := count_le_of_surj (q := fun e => G e ∧ concerned u ∧ Reaches H G (3 * B) u (H e)) H fun _ h => h
        have : (1 : ℝ) ≤ T := by exact_mod_cast hT
        linarith [count_eq u]
    _ ≤ count G * A := by
        rw [sum_count_comm, count, Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : G e
        · simpa [he] using tame.ancestors (H e)
        · simp [he]

variable [Nonempty V]

namespace Closing
variable (runs : Fin S → Strategy (V × Block) V α) (T B : ℕ) (K : ℝ) (X : V × Block → Prop) (H : V × Block → V)

/-- The edges of the first `n` offline queries that have not been deleted. -/
def earlier (n : ℕ) (x : V × Block) : Prop :=
  ¬X x ∧ ∃ j, (offlineQueries runs T).rank j < n ∧ (offlineQueries runs T).query H j = x

/-- The answers with which the query at position `i` would close two walks, provided that there are few. -/
def target (i : Fin S × Fin T) (y : V) : Prop :=
  let C := Closable H (earlier runs T X H ((offlineQueries runs T).rank i)) B T ((offlineQueries runs T).query H i).1
  count C ≤ K ∧ C y

/-- The edge at position `i` is a closing edge. -/
def At (i : Fin S × Fin T) : Prop :=
  (offlineQueries runs T).New H i ∧ target runs T B K X H i ((offlineQueries runs T).answer H i)

/-- Each offline edge is a closing edge with probability at most `K / N`. -/
theorem tail (hK : 0 ≤ K) : ExpTail fun H => count (At runs T B K X H) - 4 * (S * T * (K / card V)) := by
  refine ((offlineQueries runs T).hits (by simp) (target := target runs T B K X) (p := K / card V) (fun H H' i same => ?_)
    fun H i => ?_).mono fun H => le_of_eq (by simp only [card_prod, card_fin, Nat.cast_mul]; rfl)
  · have graph : earlier runs T X H' ((offlineQueries runs T).rank i) = earlier runs T X H ((offlineQueries runs T).rank i) :=
      funext fun x => propext (and_congr_right' (exists_congr fun j => and_congr_right fun lt => by rw [same.query_eq lt.le]))
    have reach := reaches_congr (H := H) (H' := H') (G := earlier runs T X H ((offlineQueries runs T).rank i))
      fun x ⟨_, j, lt, e⟩ => e ▸ same j lt
    unfold target Closable Closes
    rw [graph, reach, same.query_eq le_rfl]
  · rw [pr_unif_eq_count]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    by_cases some : ∃ y, target runs T B K X H i y
    · exact (count_mono fun _ h => h.2).trans some.choose_spec.1
    · exact (count_eq_zero fun y h => some ⟨y, h⟩).le.trans hK

variable {runs T B K X H}

theorem kept_of_earlier {n : ℕ} (x : V × Block) : earlier runs T X H n x → edges runs T H x ∧ ¬X x :=
  fun ⟨kept, j, _, e⟩ => ⟨⟨j.1, j.2, j.2.2, e⟩, kept⟩

/-- A vertex with few descendants, which leads to no deleted edge and to no closing edge, is the top of a tree. -/
theorem treeAt {G : V × Block → Prop} (hG : ∀ x, edges runs T H x ∧ ¬X x → G x) (tame : Tame H G B T concerned A K) {y : V}
    (small : count (Reaches H G (3 * B) y) ≤ 2 * T) (undeleted : ∀ x, Reaches H G B y x.1 → ¬X x)
    (unclosed : ∀ i, Reaches H G B y ((offlineQueries runs T).query H i).1 → ¬At runs T B K X H i) :
    TreeAt H (edges runs T H) B y := by
  -- Add the edges below `y` in the order of their queries. None of them closes two walks, so they go on forming trees.
  let near (n : ℕ) (x : V × Block) : Prop := earlier runs T X H n x ∧ Reaches H G B y x.1
  have sub (n x) (h : earlier runs T X H n x) : G x := hG x (kept_of_earlier x h)
  have trees (n : ℕ) : ∀ u, TreeAt H (near n) B u := by
    induction n with
    | zero => exact fun u => treeAt_of_no_edges fun x ⟨⟨_, _, lt, _⟩, _⟩ => Nat.not_lt_zero _ lt
    | succ n ih =>
      by_cases grows : ∃ x, near (n + 1) x ∧ ¬near n x
      swap
      · exact fun u => (ih u).subgraph fun x h => not_not.1 fun h' => grows ⟨x, h, h'⟩
      obtain ⟨_, ⟨⟨kept, i, lt, rfl⟩, reach⟩, fresh⟩ := grows
      obtain rfl : (offlineQueries runs T).rank i = n :=
        (Nat.lt_succ_iff_lt_or_eq.1 lt).resolve_left fun lt => fresh ⟨⟨kept, i, lt, rfl⟩, reach⟩
      refine treeAt_add_edge (e := (offlineQueries runs T).query H i) ih (fun x ⟨⟨kept, j, lt, e⟩, reach⟩ => ?_) fun u closes => ?_
      · exact (Nat.lt_succ_iff_lt_or_eq.1 lt).imp (fun lt => ⟨⟨kept, j, lt, e⟩, reach⟩)
          fun same => by rw [← e, (offlineQueries runs T).rank_injective same]
      have below : Reaches H G B y u := by
        obtain ⟨_ | ⟨b, m⟩, -, walk, ends⟩ := closes.1
        exacts [(show u = _ from ends) ▸ reach, walk.1.2]
      refine unclosed i reach ⟨fun j lt same => fresh ⟨⟨kept, j, lt, ((Model.sameEdge_function _ _ _).1 same).symm⟩, reach⟩,
        tame.closable _ (sub _) _, u, le_trans (count_mono fun v h => ?_) small, closes.mono fun _ h => h.1⟩
      exact (below.trans (h.mono (sub _))).of_le (by omega)
  -- Every short walk from `y` uses only those edges.
  have stays (m : List Block) (short : m.length ≤ B) (walk : IsWalk H (edges runs T H) y m) :
      IsWalk H (near (∑ j, (offlineQueries runs T).rank j + 1)) y m := by
    refine (isWalk_or_leaves H _ y m).resolve_right ?_
    rintro ⟨m₁, b, m₂, rfl, before, leaves⟩
    have reach : Reaches H G B y (mdHash H y m₁) := ⟨m₁, by simp at short; omega, before.mono fun x h => sub _ x h.1, rfl⟩
    obtain ⟨ρ, t, lt, e⟩ := (isWalk_append.1 walk).2.1
    exact leaves ⟨⟨undeleted _ reach, (ρ, ⟨t, lt⟩), Exploration.rank_lt_sum _ _, e⟩, reach⟩
  exact fun m m' short short' walk walk' => trees _ y m m' short short' (stays m short walk) (stays m' short' walk')

/-- At most `A S` vertices have many descendants, and each deleted or closing edge spoils at most `A` more. The rest are good. -/
theorem hasTrees (hT : 1 ≤ T) (tame : Tame H (fun x => edges runs T H x ∧ ¬X x) B T concerned A K) {n : ℝ}
    (few : S + count X + count (At runs T B K X H) ≤ n) : HasTrees H (edges runs T H) B concerned A (A * n) := by
  let G (x : V × Block) : Prop := edges runs T H x ∧ ¬X x
  have ancestors (v : V) : (count fun u => concerned u ∧ Reaches H G B u v) ≤ A :=
    (count_mono fun u h => ⟨h.1, h.2.of_le (by omega)⟩).trans (tame.ancestors v)
  have hA : 0 ≤ A := (count_nonneg _).trans (ancestors (Classical.arbitrary V))
  let prolific (u : V) : Prop := concerned u ∧ 2 * T < count (Reaches H G (3 * B) u)
  let deleted (u : V) : Prop := ∃ x, X x ∧ concerned u ∧ Reaches H G B u x.1
  let closed (u : V) : Prop := ∃ i, At runs T B K X H i ∧ concerned u ∧ Reaches H G B u ((offlineQueries runs T).query H i).1
  refine ⟨fun u => concerned u ∧ ¬(prolific u ∨ deleted u ∨ closed u), fun u ⟨hu, good⟩ => ?_, fun v => ?_, ?_⟩
  · exact treeAt (fun _ h => h) tame (not_lt.1 fun h => good (.inl ⟨hu, h⟩)) (fun x reach h => good (.inr (.inl ⟨x, h, hu, reach⟩)))
      fun i reach h => good (.inr (.inr ⟨i, h, hu, reach⟩))
  · refine le_trans (count_mono fun u ⟨⟨hu, good⟩, reach⟩ => ⟨hu, (reach.or_first_outside G).resolve_right ?_⟩) (ancestors v)
    exact fun ⟨x, edge, outside, reach⟩ => outside ⟨edge, fun h => good (.inr (.inl ⟨x, h, hu, reach⟩))⟩
  · have h₁ : count prolific ≤ S * A := le_of_mul_le_mul_right (tame.count_prolific.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((count_mono fun _ h => h.1).trans (count_edges_le runs T H)) hA)) (by exact_mod_cast hT)
    have h₂ : count deleted ≤ count X * A := count_le_mul (fun _ h => h) fun x _ => ancestors x.1
    have h₃ : count closed ≤ count (At runs T B K X H) * A := count_le_mul (fun _ h => h) fun _ _ => ancestors _
    refine (count_le_add (q := prolific) (r := fun u => deleted u ∨ closed u) fun u h => not_not.1 fun h' => h.2 ⟨h.1, h'⟩).trans ?_
    linarith [count_le_add (q := deleted) (r := closed) fun _ h => h, mul_le_mul_of_nonneg_left few hA]

theorem pow_le_exp (k : ℕ) : (card V : ℝ) ^ k ≤ exp (k * lg (card V)) := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ pos.le ((exp_log pos).ge.trans (exp_le_exp.2 (log_le_logb_two (Nat.one_le_cast.2 card_pos)))) k

theorem exp_le_pow (k : ℕ) : exp (-(k * lg (card V))) ≤ (card V : ℝ)⁻¹ ^ k := by
  rw [exp_neg, inv_pow]
  exact inv_anti₀ (pow_pos (Nat.cast_pos.2 card_pos) k) (pow_le_exp k)

/-- An edge is named by `3 lg N` bits. -/
theorem card_edges_le (blocks : card Block ≤ card V ^ 2) : card (V × Block) ≤ exp (3 * lg (card V)) := by
  have : card (V × Block) ≤ card V ^ 3 := by rw [card_prod, pow_succ']; exact Nat.mul_le_mul_left _ blocks
  exact le_trans (by exact_mod_cast this) (by simpa using pow_le_exp (V := V) 3 : (card V : ℝ) ^ 3 ≤ _)

end Closing

theorem Overwhelmingly.imp {P P' : (V × Block → V) → (V × Block → Prop) → Prop} (h : Overwhelmingly V Block S T P)
    (imp : ∀ H G, P H G → P' H G) : Overwhelmingly V Block S T P' := fun α runs =>
  le_trans (Law.pr_mono _ fun _ h => ⟨h.1, mt (imp _ _) h.2⟩) (h α runs)

/-- **If deleting `x` edges removes the funnels, then all but about `A (S + x + S T K / N)` vertices are good.** -/
theorem trees_of_tame {concerned : (V × Block → V) → (V × Block → Prop) → V → Prop} {x n : ℝ} (hN : 2 ≤ card V)
    (blocks : card Block ≤ card V ^ 2) (hS : 1 ≤ S) (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hn : 7 * lg (card V) * (S + x) + 4 * (S * T * (K / card V)) ≤ n)
    (tame : Overwhelmingly V Block S T fun H G => ∃ X, count X ≤ x ∧ Tame H (fun e => G e ∧ ¬X e) B T (concerned H G) A K) :
    Typically V Block S T fun H G => HasTrees H G B (concerned H G) A (A * n) := by
  intro α runs
  have two : (2 : ℝ) ≤ card V := by exact_mod_cast hN
  have hℓ : 1 ≤ lg (card V) := one_le_logb one_lt_two two
  -- There are few closing edges for all sets `X` at once, at the price of the bits that describe `X`.
  have closing := (ExpTail.pr_exists_hint (fun X => Closing.tail runs T B K X hK) (Closing.card_edges_le blocks) _).trans
    (Closing.exp_le_pow (V := V) (5 * S))
  have both : (card V : ℝ)⁻¹ ^ (5 * S) + (card V : ℝ)⁻¹ ^ (5 * S) ≤ (card V : ℝ)⁻¹ ^ (4 * S) := by
    have half : (card V : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos two
    have : (card V : ℝ)⁻¹ ^ S ≤ 2⁻¹ := (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans half
    rw [show 5 * S = 4 * S + S by ring, pow_add]
    linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (card V : ℝ)⁻¹ ^ (4 * S))]
  refine (Law.pr_le_add _ fun H ⟨light, bad⟩ => ?_).trans ((add_le_add (tame α runs) closing).trans both)
  refine or_iff_not_imp_right.2 fun few => ⟨light, fun ⟨X, small, tame⟩ => bad (Closing.hasTrees hT tame ?_)⟩
  have few := not_le.1 fun h => few ⟨X, h⟩
  have hS : (1 : ℝ) ≤ S := by exact_mod_cast hS
  push_cast at few
  nlinarith only [count_nonneg X, few, hS, small, hℓ, hn]

end ShortCollisions.MD
