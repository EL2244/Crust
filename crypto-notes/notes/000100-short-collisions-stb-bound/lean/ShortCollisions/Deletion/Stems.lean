import ShortCollisions.Deletion.Narrow
import ShortCollisions.Deletion.MergeTrees
import ShortCollisions.MerkleDamgard.Typical

/-!
# Stems

Going backwards, a path follows the queries of one run until it changes to an edge of another. The *stem* of a probe is the part
of its own run that leads to it, and an edge *merges* into the probe if it lands on the stem. Each offline edge is named by the
position of the first query to it. The first few runs are *old*, and their vertices are dealt with separately.
-/

noncomputable section
namespace ShortCollisions.Deletion
open MD

variable {V Block α : Type} {S T : ℕ}

/-- A run, and a time in it. -/
abbrev Pos (S T : ℕ) : Type := Fin S × Fin T

/-- The number of queries before a position. -/
def rank (p : Pos S T) : ℕ := p.1 * T + p.2

/-- The number of answers after which the vertex of a probe is known. -/
def appears (b : Pos S T × Bool) : ℕ := rank b.1 + b.2.toNat

/-- The same, within its own run. -/
def appearsInRun (b : Pos S T × Bool) : ℕ := b.1.2 + b.2.toNat

theorem rank_lt_iff {p p' : Pos S T} : rank p < rank p' ↔ (p.1 : ℕ) < p'.1 ∨ (p.1 : ℕ) = p'.1 ∧ (p.2 : ℕ) < p'.2 :=
  Exploration.position_lt_iff _ _

theorem rank_eq (p : Pos S T) : rank p = finProdFinEquiv p := by simp [rank, add_comm, mul_comm]

theorem rank_injective : (rank (S := S) (T := T)).Injective := fun p p' e =>
  finProdFinEquiv.injective (Fin.ext (by rwa [← rank_eq, ← rank_eq]))

theorem rank_lt (p : Pos S T) : rank p < S * T := (rank_eq p).trans_lt (finProdFinEquiv p).2

theorem appearsInRun_le (b : Pos S T × Bool) : appearsInRun b ≤ T := by
  have := b.1.2.2
  have := b.2.toNat_le
  rw [appearsInRun]; omega

/-- The offline runs, how many of them are old, and how far a stem goes back. -/
structure Setting (V Block α : Type) (S T : ℕ) where
  runs : Fin S → Strategy (V × Block) V α
  old : ℕ
  depth : ℕ

namespace Setting
variable (s : Setting V Block α S T) (H H' : V × Block → V)

/-- The edge that is queried at position `p`. -/
def edge (p : Pos S T) : V × Block := (s.runs p.1).query H p.2

/-- The answer at position `p`. -/
def head (p : Pos S T) : V := H (s.edge H p)

/-- The run `ρ` queries the edge at position `p`. -/
def Asks (ρ : Fin S) (p : Pos S T) : Prop := (s.runs ρ).Asks H T (s.edge H p)

/-- An old run visits `v`. -/
def Old (v : V) : Prop := ∃ ρ : Fin S, ρ < s.old ∧ Visits s.runs T H ρ v

/-- `p` is the first query to its edge. -/
def First (p : Pos S T) : Prop := ∀ p', rank p' < rank p → s.edge H p ≠ s.edge H p'

/-- `p` is the first query to an edge whose head is not old. -/
def Recent (p : Pos S T) : Prop := s.First H p ∧ ¬s.Old H (s.head H p)

/-- Only old vertices are shared by more than `ν` runs. -/
def Sparse (ν : ℝ) : Prop := ∀ v, ¬s.Old H v → (count fun ρ => Visits s.runs T H ρ v) ≤ ν

/-- `x` is the edge by which the run of the probe first arrived at the head of `x`. -/
def Parent (b : Pos S T × Bool) (x : V × Block) : Prop :=
  ∃ t < appearsInRun b, (s.runs b.1.1).query H t = x ∧ ∀ i < t, H ((s.runs b.1.1).query H i) ≠ H ((s.runs b.1.1).query H t)

/-- The vertex of a probe: the head or the tail of its edge. -/
def vertex (b : Pos S T × Bool) : V := if b.2 then s.head H b.1 else (s.edge H b.1).1

/-- `v` is on the stem of the probe: a short walk of parent edges leads from `v` to it. -/
def Stem (b : Pos S T × Bool) (v : V) : Prop := Reaches H (s.Parent H b) s.depth v (s.vertex H b)

/-- The recent edge `d` lands on the stem of the probe, and is not a parent edge in the probe's run. -/
def Merges (d : Pos S T) (b : Pos S T × Bool) : Prop := s.Recent H d ∧ s.Stem H b (s.head H d) ∧ ¬s.Parent H b (s.edge H d)

/-- `v` lies on one of the stems that the search from `b` reaches through the edges `ok`. -/
def Covers (ok : Pos S T → Prop) (b : Pos S T × Bool) (v : V) : Prop := ∃ b', Node (s.Merges H) ok b b' ∧ s.Stem H b' v

/-- The run of `p` has met `v` before it receives the answer at `p`. -/
def SeenInRun (p : Pos S T) (v : V) : Prop :=
  ∃ i ≤ (p.2 : ℕ), ((s.runs p.1).query H i).1 = v ∨ i < p.2 ∧ H ((s.runs p.1).query H i) = v

/-- `d` is an accident within some run. These edges are the paper's `X₂`. -/
def OwnAccident (d : Pos S T) : Prop :=
  s.Recent H d ∧ ∃ p, s.edge H p = s.edge H d ∧ ¬(s.runs p.1).Asks H p.2 (s.edge H p) ∧ s.SeenInRun H p (s.head H p)

/-- The two oracles give the same first `n` answers. -/
def Until (n : ℕ) : Prop := ∀ p, rank p < n → H' (s.edge H p) = H (s.edge H p)

/-- They give the same answers to the run of the probe, until the probe appears. -/
def Knows (b : Pos S T × Bool) : Prop := (s.runs b.1.1).view H' (appearsInRun b) = (s.runs b.1.1).view H (appearsInRun b)

variable {s H H'} {p d : Pos S T} {b : Pos S T × Bool} {ρ : Fin S} {v : V} {n : ℕ} {ok : Pos S T → Prop}

theorem asks_self (p : Pos S T) : s.Asks H p.1 p := ⟨p.2, p.2.2, rfl⟩

theorem Asks.visits (h : s.Asks H ρ p) : Visits s.runs T H ρ (s.head H p) := ⟨_, h, .inr rfl⟩

theorem Recent.old_le (h : s.Recent H p) : s.old ≤ p.1 := Nat.not_lt.1 fun lt => h.2 ⟨p.1, lt, (asks_self p).visits⟩

theorem First.eq (hp : s.First H p) (hd : s.First H d) (e : s.edge H p = s.edge H d) : p = d :=
  rank_injective (le_antisymm (Nat.not_lt.1 (hp d · e)) (Nat.not_lt.1 (hd p · e.symm)))

theorem exists_first {x : V × Block} (h : edges s.runs T H x) : ∃ p, s.First H p ∧ s.edge H p = x := by
  obtain ⟨ρ, t, lt, e⟩ := h
  obtain ⟨p, least⟩ := exists_minimalFor_of_wellFoundedLT (s.edge H · = x) rank ⟨(ρ, ⟨t, lt⟩), e⟩
  exact ⟨p, fun p' lt e => least.not_lt (e.symm.trans least.prop) lt, least.prop⟩

theorem Stem.seen (h : s.Stem H b v) : ∃ i < T, i ≤ appearsInRun b ∧
    (((s.runs b.1.1).query H i).1 = v ∨ i < appearsInRun b ∧ H ((s.runs b.1.1).query H i) = v) := by
  obtain ⟨_ | ⟨x, m⟩, -, walk, meet⟩ := h
  · refine ⟨b.1.2, b.1.2.2, Nat.le_add_right _ _, ?_⟩
    obtain ⟨p, _ | _⟩ := b
    exacts [.inl meet.symm, .inr ⟨Nat.lt_succ_self _, meet.symm⟩]
  · obtain ⟨t, lt, e, -⟩ := walk.1
    exact ⟨t, lt.trans_le (appearsInRun_le b), lt.le, .inl (congrArg Prod.fst e)⟩

theorem Stem.visits (h : s.Stem H b v) : Visits s.runs T H b.1.1 v :=
  h.seen.elim fun i ⟨lt, _, seen⟩ => ⟨_, ⟨i, lt, rfl⟩, seen.imp_right (·.2)⟩

/-- (Merging) An edge that merges into a run that queries it is an accident of that run. -/
theorem Merges.ownAccident (merges : s.Merges H d b) (asks : s.Asks H b.1.1 d) : s.OwnAccident H d := by
  obtain ⟨t, lt, e, first⟩ := Strategy.Asks.first asks
  have same : H ((s.runs b.1.1).query H t) = s.head H d := congrArg H e
  refine ⟨merges.1, (b.1.1, ⟨t, lt⟩), e, fun h => first (e ▸ h), ?_⟩
  by_contra unseen
  rcases Nat.lt_or_ge t (appearsInRun b) with early | late
  · exact merges.2.2 ⟨t, early, e, fun i hi again => unseen ⟨i, hi.le, .inr ⟨hi, again⟩⟩⟩
  · obtain ⟨i, -, le, seen⟩ := merges.2.1.seen
    rw [← same] at seen
    exact unseen ⟨i, le.trans late, seen.imp_right fun h => ⟨h.1.trans_le late, h.2⟩⟩

/-! ## What is known when -/

theorem visits_congr (view : (s.runs ρ).view H' T = (s.runs ρ).view H T) : Visits s.runs T H' ρ = Visits s.runs T H ρ := by
  ext v
  simp only [Visits, Strategy.asks_eq view]
  exact exists_congr fun x => and_congr_right fun hx => by rw [Strategy.view_eq_iff_asks.1 view x hx]

theorem Knows.parent_eq (h : s.Knows H H' b) : s.Parent H' b = s.Parent H b := by
  ext x
  refine exists_congr fun t => and_congr_right fun lt => ?_
  rw [Strategy.answer_eq h lt, Strategy.query_eq h lt.le]
  exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [Strategy.answer_eq h (hi.trans lt)]

theorem Knows.stem_eq (h : s.Knows H H' b) : s.Stem H' b = s.Stem H b := by
  have vertex : s.vertex H' b = s.vertex H b := by
    obtain ⟨p, _ | _⟩ := b
    exacts [congrArg Prod.fst (Strategy.query_eq h (i := p.2) le_rfl), Strategy.answer_eq h (i := p.2) (Nat.lt_succ_self _)]
  ext v
  rw [Stem, Stem, h.parent_eq, vertex, reaches_congr (H := H) (H' := H')]
  rintro _ ⟨t, lt, rfl, -⟩
  exact Strategy.view_eq_iff.1 h t lt

namespace Until

theorem mono (h : s.Until H H' n) {k : ℕ} (le : k ≤ n) : s.Until H H' k := fun p lt => h p (lt.trans_le le)

theorem view_eq (h : s.Until H H' n) (ρ : Fin S) {t : ℕ} (ht : t ≤ T) (le : ρ * T + t ≤ n) :
    (s.runs ρ).view H' t = (s.runs ρ).view H t :=
  Strategy.view_eq_iff.2 fun i lt => h (ρ, ⟨i, lt.trans_le ht⟩) ((Nat.add_lt_add_left lt _).trans_le le)

theorem knows (h : s.Until H H' n) (le : appears b ≤ n) : s.Knows H H' b :=
  h.view_eq _ (appearsInRun_le b) ((Nat.add_assoc _ _ _).ge.trans le)

theorem edge_eq (h : s.Until H H' n) (le : rank p ≤ n) : s.edge H' p = s.edge H p :=
  Strategy.query_eq (h.view_eq p.1 p.2.2.le le) le_rfl

theorem head_eq (h : s.Until H H' n) (lt : rank p < n) : s.head H' p = s.head H p := by
  rw [head, h.edge_eq lt.le]; exact h p lt

theorem old_eq (h : s.Until H H' (rank p)) (recent : s.old ≤ p.1) : s.Old H' = s.Old H := by
  ext v
  refine exists_congr fun ρ => and_congr_right fun lt => ?_
  rw [visits_congr (Strategy.view_eq_iff.2 fun i hi => h (ρ, ⟨i, hi⟩) (rank_lt_iff.2 (.inl (lt.trans_le recent))))]

theorem recent_iff (h : s.Until H H' n) (lt : rank p < n) : s.Recent H' p ↔ s.Recent H p := by
  by_cases recent : s.old ≤ p.1
  · rw [Recent, (h.mono lt.le).old_eq recent, h.head_eq lt]
    exact and_congr_left fun _ => forall₂_congr fun p' lt' => by rw [h.edge_eq lt.le, h.edge_eq (lt'.trans lt).le]
  · exact iff_of_false (recent ·.old_le) (recent ·.old_le)

theorem merges_iff (h : s.Until H H' n) (knows : s.Knows H H' b) (lt : rank d < n) : s.Merges H' d b ↔ s.Merges H d b := by
  rw [Merges, Merges, h.recent_iff lt, knows.stem_eq, knows.parent_eq, h.head_eq lt, h.edge_eq lt.le]

variable (h : s.Until H H' n) (knows : s.Knows H H' b) (early : ∀ d, ok d → rank d < n)
include h knows early

theorem knows_node {merges b'} (node : Node merges ok b b') : s.Knows H H' b' := by
  obtain rfl | ⟨d, hd, rfl⟩ := node.cases
  exacts [knows, h.knows (early d hd.1).le]

theorem node_iff {b'} : Node (s.Merges H') ok b b' ↔ Node (s.Merges H) ok b b' :=
  ⟨(·.transfer fun d _ node hd m => ⟨hd, (h.merges_iff (h.knows_node knows early node) (early d hd)).1 m⟩),
    (·.transfer fun d _ node hd m => ⟨hd, (h.merges_iff (h.knows_node knows early node) (early d hd)).2 m⟩)⟩

theorem hangs_iff (lt : rank d < n) : Hangs (s.Merges H') ok b d ↔ Hangs (s.Merges H) ok b d := exists_congr fun _ => by
  rw [h.node_iff knows early]
  exact and_congr_right fun node => h.merges_iff (h.knows_node knows early node) lt

theorem covers_eq : s.Covers H' ok b = s.Covers H ok b := funext fun _ => propext <| exists_congr fun _ => by
  rw [h.node_iff knows early]
  exact and_congr_right fun node => by rw [(h.knows_node knows early node).stem_eq]

end Until

/-! ## Sizes -/

variable [Fintype V]

/-- A run visits at most `2 T` vertices. -/
theorem count_visits (s : Setting V Block α S T) (H : V × Block → V) (ρ : Fin S) : count (Visits s.runs T H ρ) ≤ 2 * T := by
  refine (count_le_card_of_surj (fun x : Bool × Fin T => s.vertex H ((ρ, x.2), x.1)) ?_).trans (by simp)
  rintro v ⟨_, ⟨t, lt, rfl⟩, e | e⟩
  exacts [⟨(false, ⟨t, lt⟩), e.symm⟩, ⟨(true, ⟨t, lt⟩), e.symm⟩]

omit [Fintype V] in
theorem parent_unbranched : Unbranched H (s.Parent H b) := by
  rintro _ ⟨t, -, rfl, first⟩ _ ⟨t', -, rfl, first'⟩ e
  rw [le_antisymm (Nat.not_lt.1 (first t' · e.symm)) (Nat.not_lt.1 (first' t · e))]

/-- A search that finds at most `h` edges covers at most `h + 1` stems. -/
theorem count_covers {h : ℝ} (few : (count fun d => ok d ∧ Hangs (s.Merges H) ok b d) ≤ h) :
    count (s.Covers H ok b) ≤ (h + 1) * (s.depth + 1) := by
  refine (count_le_mul (q := Node (s.Merges H) ok b) (r := s.Stem H) (fun _ h => h)
    fun _ _ => parent_unbranched.count_ancestors _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (count_le_add fun _ node => node.cases.symm).trans
    (add_le_add ((count_le_of_surj (fun d => (d, false)) fun _ h => h).trans few) (count_eq b).le)

theorem new_iff_first [Nonempty V] [Finite Block] : (offlineQueries s.runs T).New H p ↔ s.First H p :=
  forall₂_congr fun _ _ => not_congr (Model.sameEdge_function _ _ _)

end Setting
end ShortCollisions.Deletion
