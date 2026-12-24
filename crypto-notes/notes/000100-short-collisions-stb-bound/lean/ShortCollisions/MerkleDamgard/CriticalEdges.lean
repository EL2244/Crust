import ShortCollisions.MerkleDamgard.Online
import ShortCollisions.Planting.Lemma

/-!
# Critical edges

We now suppose the worst, that no offline answer is good, and ask only that most roots are. An online edge that ends at an offline
answer is *critical*. Outside four unlikely events a winning run has a critical edge on one of its walks, and a selector that has
notes on the trees can follow the walk that far.
-/

noncomputable section
namespace ShortCollisions.MD
open Real Fintype

variable {V Block α : Type} [Fintype V] [Nonempty V] [Fintype Block] {S T B : ℕ} {L overlap n : ℝ}
  {off : Offline (randomFunction (V × Block) V) S T L}

/-- For a function, every offline answer is an answer of the extended sequence. -/
theorem no_critical_roots : off.FewCriticalRoots (fun H _ _ v => ¬IsRoot H (off.runs.Reveals H) v) 0 := by
  intro I _ _ samples hint a view _
  have L0 : 0 ≤ 2 ^ 10 * L * off.law.ex fun F => count (hint F) := by
    rcases isEmpty_or_nonempty I with empty | some
    · simp [count]
    · have : 0 ≤ L := one_le_exp_iff.1 ((Nat.one_le_cast.2 card_pos).trans ‹(card I : ℝ) ≤ exp L›)
      exact mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => count_nonneg _)
  refine (Law.ex_le_const _ fun H => (count_eq_zero ?_).le).trans (by linarith)
  rintro v ⟨answer, root⟩
  refine answer fun x ⟨i, same⟩ e => root ?_
  obtain ⟨j, -, new, same'⟩ := ((samples (hint H)).append off.runs).exists_new H (.inr i)
  exact ⟨j, new, (congrArg H ((Model.sameEdge_function _ _ _).1 (same'.trans same))).symm.trans e⟩

namespace GoodVertices
variable (g : GoodVertices off B overlap)

/-- `w` lies in the tree of the good vertex `v`. -/
def InTree (H : V × Block → V) (v w : V) : Prop := g.good H v ∧ Reaches H (off.runs.Reveals H) B v w

theorem determines_inTree : off.runs.Determines g.InTree := fun H H' same => by
  unfold InTree; rw [g.determined H H' same, of_graph reaches_congr same]

/-- The notes on `v` list the other vertices of its tree, and the offline edges that leave `v` or its tree. Any other query from there
is safe. -/
def guide : Guide off.runs (V ⊕ (V × Block)) where
  notes H v := Sum.elim (fun w => w ≠ v ∧ g.InTree H v w) fun x => off.runs.Reveals H x ∧ (x.1 = v ∨ g.InTree H v x.1)
  Safe v notes x := (x.1 = v ∨ notes (.inl x.1)) ∧ ¬notes (.inr x)
  determined H H' same := by simp only [g.determines_inTree H H' same, same.reveals_iff]
  sound _ _ _ safe old := safe.2 ⟨old, safe.1.imp_right And.right⟩

/-- The trees have about `S T` edges in all. -/
theorem sum_count_notes_le (thick : 1 ≤ overlap) {H : V × Block → V} (lucky : off.Lucky H) :
    ∑ v, count (g.guide.notes H v) ≤ 3 * overlap * (S * T) := by
  have vertex (w : V) : count (g.guide.notes H · (.inl w)) ≤ ind (¬IsRoot H (off.runs.Reveals H) w) * overlap := by
    by_cases root : IsRoot H (off.runs.Reveals H) w
    · rw [ind_of_not (not_not.2 root), zero_mul]
      exact (count_eq_zero fun v (h : w ≠ v ∧ g.InTree H v w) => h.2.2.eq_or_not_isRoot.elim (h.1 ·.symm) (· root)).le
    · rw [ind_of root, one_mul]; exact (count_mono fun v (h : w ≠ v ∧ g.InTree H v w) => h.2).trans (g.thin H lucky w)
  have edge (x : V × Block) : count (g.guide.notes H · (.inr x)) ≤ ind (off.runs.Reveals H x) * (1 + overlap) := by
    by_cases old : off.runs.Reveals H x
    · rw [ind_of old, one_mul]
      exact (count_le_add fun v (h : _ ∧ _) => h.2.imp_left Eq.symm).trans (add_le_add (count_eq x.1).le (g.thin H lucky x.1))
    · simp [guide, old]
  rw [sum_count_comm, Fintype.sum_sum_type]
  refine (add_le_add (Finset.sum_le_sum fun w _ => vertex w) (Finset.sum_le_sum fun x _ => edge x)).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← count, ← count]
  nlinarith [count_not_isRoot_le (H := H) (D := off.runs.Reveals H), count_reveals_le off H, count_nonneg (off.runs.Reveals H)]

/-- The tree of an online head contains a vertex from which the run has already made a query. -/
def Backwards (A : Strategy (V × Block) V α) : (V × Block → V) → Prop :=
  Lands off A fun H t v => ∃ s : Fin (t + 1), g.InTree H v (A.query H s).1

theorem pr_backwards_le (nonneg : 0 ≤ overlap) (A : Strategy (V × Block) V α) :
    off.law.pr (g.Backwards A) ≤ T * (2 * (T * overlap / card V)) := by
  refine pr_lands_le off A (fun t H H' same view => ?_) fun t lt => Law.ex_le_const_support _ fun H hH => ?_
  · simp only [g.determines_inTree H H' same, fun s : Fin (t + 1) => Strategy.query_eq view (Nat.le_of_lt_succ s.2)]
  · refine (count_le_sum fun _ h => h).trans ((Finset.sum_le_sum fun s _ => g.thin H (off.lucky_of_mem hH) _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 lt) nonneg

/-- A root that is not good. -/
def BadRoot (H : V × Block → V) (v : V) : Prop := IsRoot H (off.runs.Reveals H) v ∧ ¬g.good H v

/-- **A winning run has a critical edge that the selector can reach**, unless a bad event occurs. -/
theorem exists_critical (finder : Finder (V × Block) V V T B) {H : V × Block → V} {a : V} (lucky : off.Lucky H)
    (wins : finder.Wins (construction V Block) H a) (salt : g.good H a) (plain : ¬g.Birthday (finder.run a) a H)
    (roots : ¬Lands off (finder.run a) (fun H _ => g.BadRoot H) H) (forwards : ¬g.Backwards (finder.run a) H) :
    ∃ t, g.guide.Follows finder H a t ∧ ¬IsRoot H (off.runs.Reveals H) (H ((finder.run a).query H t)) := by
  obtain ⟨m, len, walk, bad⟩ := g.exists_not_good finder lucky wins salt plain
  by_contra none
  -- Go along the walk. It is at depth `j` in the tree of `v`, which is the salt or the head of an edge that the selector follows.
  suffices h : ∀ (m : List Block) (v u : V) (j : ℕ), (v = a ∨ ∃ s < T, g.guide.Follows finder H a s ∧
      off.runs.Online (finder.run a) H s ∧ H ((finder.run a).query H s) = v) → g.good H v → Reaches H (off.runs.Reveals H) j v u →
      j + m.length ≤ B → IsWalk H (· ∈ (finder.run a).result H T) u m →
      IsWalk H (fun x => off.runs.Reveals H x ∨ g.good H (H x)) u m from
    bad (h m a a 0 (.inl rfl) salt (.refl 0 a) (by omega) walk)
  intro m
  induction m with
  | nil => simp
  | cons b m ih =>
    intro v u j entry good reach len walk
    rw [List.length_cons] at len
    -- An offline edge stays in the tree. An online edge is safe, so the selector follows it.
    by_cases old : off.runs.Reveals H (u, b)
    · exact ⟨.inl old, ih v _ (j + 1) entry good (reach.trans (.edge old)) (by omega) walk.2⟩
    obtain ⟨t, lt, online, query⟩ := exists_online off (finder.asks a H _ walk.1) old
    have tree : g.InTree H v u := ⟨good, reach.of_le (by omega)⟩
    have safe : g.guide.Safe v (g.guide.notes H v) ((finder.run a).query H t) :=
      query ▸ ⟨(em (u = v)).imp_right (⟨·, tree⟩), fun h : _ ∧ _ => old h.1⟩
    have mem : (finder.run a).query H t ∈ (finder.run a).result H T := query ▸ walk.1
    have follows : g.guide.Follows finder H a t := by
      obtain rfl | ⟨s, hs, earlier, online', rfl⟩ := entry
      · exact .salt lt online.2 mem safe
      · exact .step earlier (not_le.1 fun le => forwards ⟨s, hs, online', ⟨t, Nat.lt_succ_of_le le⟩, by rwa [query]⟩)
          lt online.2 mem rfl safe
    -- If it is not critical, its head is a good root, and the walk goes on in the tree of that root.
    have good' : g.good H (H (u, b)) := query ▸ not_not.1 fun bad =>
      roots ⟨t, lt, online, not_not.1 fun critical => none ⟨t, follows, critical⟩, bad⟩
    exact ⟨.inr good', ih _ _ 0 (.inr ⟨t, lt, follows, online, congrArg H query⟩) good' (.refl 0 _) (by omega) walk.2⟩

/-- **If all but `n` roots are good**, the run has `T` tries at those, `B` tries at the offline answers, and the birthday attack. -/
theorem chance_le_of_roots (hard : (randomFunction (V × Block) V).HardToSelect S T L) (hL : 1 ≤ L) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (thick : 1 ≤ overlap) (hn : 0 ≤ n) (sparse : S * T ≤ card V) (birthday : T ^ 2 ≤ card V)
    (small : card V * card (V ⊕ (V × Block)) ≤ exp L) (few : ∀ H, off.Lucky H → count (g.BadRoot H) ≤ n)
    (finder : Finder (V × Block) V V T B) : off.law.ex (finder.chance (construction V Block)) ≤
      2 ^ 73 * overlap ^ 2 * L ^ 5 * ((S * T * B + T ^ 2) / card V) + 3 * (T * n / card V) := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  have nonneg : 0 ≤ overlap := by linarith
  -- The bad events: a salt that is not good, the birthday attack, a bad root, and a walk that is built out of order.
  have salt := pr_salt_le (off := off) (bad := fun H v => ¬g.good H v) (n := n + S * T) fun H lucky =>
    (count_le_add fun v bad => (em (IsRoot H (off.runs.Reveals H) v)).imp_left (⟨·, bad⟩)).trans
      (add_le_add (few H lucky) (count_not_isRoot_le.trans (count_reveals_le off H)))
  have clash := g.pr_birthday_le nonneg hT finder.run
  have root := pr_head_le finder.run (bad := g.BadRoot)
    (fun H H' same => by unfold BadRoot; rw [g.determined H H' same, of_graph isRoot_congr same]) few
  have backwards : (((unif V).prod off.law).pr fun p => g.Backwards (finder.run p.1) p.2) ≤ T * (2 * (T * overlap / card V)) :=
    (unif V).ex_le_const fun a => g.pr_backwards_le nonneg (finder.run a)
  -- The notes on `T` random vertices have about `S` items, so targets can be planted on the critical edges.
  have short : T * (off.law.ex fun H => (unif V).ex fun v => count (g.guide.notes H v)) ≤ 3 * overlap * S :=
    calc _ ≤ T * (3 * overlap * (S * T) / card V) := mul_le_mul_of_nonneg_left (Law.ex_le_const_support _ fun H hH =>
          (ex_unif _ _).le.trans (div_le_div_of_nonneg_right (g.sum_count_notes_le thick (off.lucky_of_mem hH)) pos.le)) T.cast_nonneg
      _ = 3 * overlap * S * (T ^ 2 / card V) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one pos).2 (by exact_mod_cast birthday))
  have critical := planting hard hL hB hT (by simp) small off finder g.guide short
    (fun H H' same => by simp only [of_graph isRoot_congr same]) no_critical_roots
  calc off.law.ex (finder.chance (construction V Block))
      ≤ ((unif V).prod off.law).pr fun p => ¬g.good p.2 p.1 ∨ g.Birthday (finder.run p.1) p.1 p.2 ∨
          Lands off (finder.run p.1) (fun H _ => g.BadRoot H) p.2 ∨ g.Backwards (finder.run p.1) p.2 ∨
          ∃ t, g.guide.Follows finder p.2 p.1 t ∧ ¬IsRoot p.2 (off.runs.Reveals p.2) (p.2 ((finder.run p.1).query p.2 t)) := by
        rw [chance_eq]
        refine Law.pr_mono_support _ fun p support wins => ?_
        simp only [or_iff_not_imp_left, not_not]
        exact g.exists_critical finder (off.lucky_of_mem (Law.mem_support_prod.1 support).2) wins
    _ ≤ _ := (Law.pr_or_le _ _ _).trans <| add_le_add salt <| (Law.pr_or_le _ _ _).trans <| add_le_add clash <|
          (Law.pr_or_le _ _ _).trans <| add_le_add root <| (Law.pr_or_le _ _ _).trans <| add_le_add backwards <|
          (Law.pr_prod' _ _ _).le.trans critical
    _ = (n + S * T + 6 * T ^ 2 * (1 + S * T / card V * overlap ^ 2) + 2 * T * n + 2 * T ^ 2 * overlap +
          2 ^ 70 * L ^ 5 * ((1 + 3 * overlap) * (S * T * B) + T ^ 2)) / card V := by ring
    _ ≤ (2 ^ 73 * overlap ^ 2 * L ^ 5 * (S * T * B + T ^ 2) + 3 * (T * n)) / card V := by
        refine div_le_div_of_nonneg_right ?_ pos.le
        have square : overlap ≤ overlap ^ 2 := by nlinarith
        have logs : 1 ≤ L ^ 5 := one_le_pow₀ hL
        have e₁ : S * T / card V * overlap ^ 2 ≤ overlap ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) ((div_le_one pos).2 (by exact_mod_cast sparse))
        have e₂ : n ≤ T * n := le_mul_of_one_le_left hn (Nat.one_le_cast.2 hT)
        have e₃ : (S * T : ℝ) ≤ S * T * B := le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 hB)
        have x0 : (0 : ℝ) ≤ S * T * B := by positivity
        have y0 : (0 : ℝ) ≤ T ^ 2 := by positivity
        have e₄ : S * T + 6 * T ^ 2 * (1 + S * T / card V * overlap ^ 2) + 2 * T ^ 2 * overlap ≤
            14 * (overlap ^ 2 * (S * T * B + T ^ 2)) := by nlinarith
        have e₅ : (1 + 3 * overlap) * (S * T * B) + T ^ 2 ≤ 4 * (overlap ^ 2 * (S * T * B + T ^ 2)) := by nlinarith
        have z0 : 0 ≤ overlap ^ 2 * (S * T * B + T ^ 2) := by positivity
        linarith [mul_le_mul_of_nonneg_left e₅ (zero_le_one.trans logs), mul_le_mul_of_nonneg_right logs z0]
    _ = _ := by ring

end GoodVertices
end ShortCollisions.MD
