import ShortCollisions.MerkleDamgard.Graph

/-!
# Among good vertices there is only the birthday attack

The online run enters the offline graph at its salt and at the heads of its online edges. If each of these is the top of a tree, and
the trees are disjoint, then the run's walks form a tree too and contain no collision.
-/

noncomputable section
namespace ShortCollisions.MD
open Fintype

variable {V Block α : Type} {S T B : ℕ} {L : ℝ}

/-- The two vertices have a common descendant. -/
def TreesMeet (H : V × Block → V) (D : V × Block → Prop) (B : ℕ) (u v : V) : Prop := ∃ w, Reaches H D B u w ∧ Reaches H D B v w

section
variable {H : V × Block → V} {D G : V × Block → Prop} {a : V}

/-- A walk stays in `D`, or has a last edge outside `D`. -/
theorem isWalk_or_last (H : V × Block → V) (D : V × Block → Prop) (a : V) (m : List Block) :
    IsWalk H D a m ∨ ∃ p b s, m = p ++ b :: s ∧ ¬D (mdHash H a p, b) ∧ IsWalk H D (H (mdHash H a p, b)) s := by
  induction m generalizing a with
  | nil => exact .inl trivial
  | cons b m ih =>
    obtain inside | ⟨p, b', s, rfl, h⟩ := ih (H (a, b))
    · exact (em (D (a, b))).imp (⟨·, inside⟩) fun h => ⟨[], b, m, rfl, h, inside⟩
    · exact .inr ⟨b :: p, b', s, rfl, h⟩

/-- **Disjoint trees that are joined by single edges form a tree.** -/
theorem treeAt_of_disjoint (salt : TreeAt H D B a) (heads : ∀ x, G x → ¬D x → TreeAt H D B (H x))
    (apart : ∀ x, G x → ¬D x → ¬TreesMeet H D B a (H x))
    (disjoint : ∀ x y, G x → ¬D x → G y → ¬D y → TreesMeet H D B (H x) (H y) → x = y) : TreeAt H G B a := by
  intro m
  induction h : m.length using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    subst h
    intro m' len len' walk walk' hash
    -- Two walks to the same vertex end in the same tree, so they last left `D` by the same edge, or never left it.
    obtain inside | ⟨p, b, s, rfl, new, inside⟩ := isWalk_or_last H D a m <;>
      obtain inside' | ⟨p', b', s', rfl, new', inside'⟩ := isWalk_or_last H D a m' <;>
      try simp only [List.length_append, List.length_cons, isWalk_append, isWalk_cons, mdHash_append, mdHash_cons] at *
    · exact salt m m' len len' inside inside' hash
    · exact (apart _ walk'.2.1 new' ⟨_, ⟨m, len, inside, hash⟩, s', by omega, inside', rfl⟩).elim
    · exact (apart _ walk.2.1 new ⟨_, ⟨m', len', inside', rfl⟩, s, by omega, inside, hash⟩).elim
    · obtain ⟨tail, rfl⟩ := Prod.mk.inj
        (disjoint _ _ walk.2.1 new walk'.2.1 new' ⟨_, ⟨s, by omega, inside, hash⟩, s', by omega, inside', rfl⟩)
      obtain rfl := ih p.length (by omega) p rfl p' (by omega) (by omega) walk.1 walk'.1 tail
      rw [heads _ walk.2.1 new s s' (by omega) (by omega) inside inside' hash]

theorem Reaches.eq_or_not_isRoot {j : ℕ} {u v : V} (h : Reaches H D j u v) : u = v ∨ ¬IsRoot H D v :=
  h.eq_or_head.imp_right fun ⟨x, edge, head⟩ root => root x edge head

variable [Fintype V] [Fintype Block]

theorem count_not_isRoot_le : (count fun v => ¬IsRoot H D v) ≤ count D :=
  count_le_of_surj H fun v h => by simpa [IsRoot, eq_comm] using h

end

variable [Fintype V] [Nonempty V] [Fintype Block] (off : Offline (randomFunction (V × Block) V) S T L)

theorem count_reveals_le (H : V × Block → V) : count (off.runs.Reveals H) ≤ S * T :=
  (count_le_card_of_surj (off.runs.query H) fun x h => by simpa only [Exploration.Reveals, Model.sameEdge_function] using h).trans
    (by simp)

/-- An edge that the run queries is an offline edge or an online edge. -/
theorem exists_online {A : Strategy (V × Block) V α} {H : V × Block → V} {x : V × Block} (asks : A.Asks H T x)
    (new : ¬off.runs.Reveals H x) : ∃ t < T, off.runs.Online A H t ∧ A.query H t = x := by
  obtain ⟨t, lt, rfl, first⟩ := asks.first
  exact ⟨t, lt, ⟨new, fun s hs same => first ⟨s, hs, ((Model.sameEdge_function _ _ _).1 same).symm⟩⟩, rfl⟩

/-- The head of some online edge lies in the set that is given for its time. -/
def Lands (A : Strategy (V × Block) V α) (target : (V × Block → V) → ℕ → V → Prop) (H : V × Block → V) : Prop :=
  ∃ t < T, off.runs.Online A H t ∧ target H t (H (A.query H t))

/-- **`T` tries at `n` values.** -/
theorem pr_lands_le (A : Strategy (V × Block) V α) {target : (V × Block → V) → ℕ → V → Prop} {n : ℝ}
    (known : ∀ t H H', off.runs.Same H H' → A.view H' t = A.view H t → target H' t = target H t)
    (small : ∀ t < T, (off.law.ex fun H => count (target H t)) ≤ n) : off.law.pr (Lands off A target) ≤ T * (2 * (n / card V)) := by
  refine (Law.pr_mono _ fun H ⟨t, lt, h⟩ => ⟨t, Finset.mem_range.2 lt, h⟩).trans ((Law.pr_exists_mem_le_card_mul _ (Finset.range T)
    (E := fun t H => off.runs.Online A H t ∧ target H t (H (A.query H t))) fun t ht => ?_).trans (by rw [Finset.card_range]))
  refine (off.pr_online_le (by simp) A (target · t) (known t)).trans ?_
  simp only [pr_unif_eq_count, Law.ex_div_const]
  gcongr
  exact small t (Finset.mem_range.1 ht)

/-- A choice of good vertices for every offline transcript. Each is the top of a tree of depth `B`, and no vertex lies in more than
`overlap` of these trees. -/
structure GoodVertices (B : ℕ) (overlap : ℝ) where
  good : (V × Block → V) → V → Prop
  determined : off.runs.Determines good
  tree : ∀ H, off.Lucky H → ∀ u, good H u → TreeAt H (off.runs.Reveals H) B u
  thin : ∀ H, off.Lucky H → ∀ v, (count fun u => good H u ∧ Reaches H (off.runs.Reveals H) B u v) ≤ overlap

variable {off}

/-- Whatever depends only on the graph is determined by the offline transcript. -/
theorem of_graph {β : Sort*} {f : (V × Block → V) → (V × Block → Prop) → β}
    (graph : ∀ {H G H'}, (∀ x, G x → H' x = H x) → f H' G = f H G) {H H' : V × Block → V} (same : off.runs.Same H H') :
    f H' (off.runs.Reveals H') = f H (off.runs.Reveals H) := by
  rw [show off.runs.Reveals H' = off.runs.Reveals H from funext fun q => propext (same.reveals_iff q)]
  exact graph fun _ => same.of_reveals

/-- The good vertices can be chosen as a function of the offline transcript. -/
theorem exists_goodVertices {concerned : (V × Block → V) → V → Prop} (known : off.runs.Determines concerned) {overlap n : ℝ}
    (trees : ∀ H, off.Lucky H → HasTrees H (off.runs.Reveals H) B (concerned H) overlap n) :
    ∃ g : GoodVertices off B overlap, ∀ H, off.Lucky H → (count fun u => concerned H u ∧ ¬g.good H u) ≤ n := by
  have spec (H) (lucky : off.Lucky H) := Classical.epsilon_spec (trees H lucky)
  refine ⟨⟨fun H => Classical.epsilon fun good : V → Prop => (∀ u, good u → TreeAt H (off.runs.Reveals H) B u) ∧
      (∀ v, (count fun u => good u ∧ Reaches H (off.runs.Reveals H) B u v) ≤ overlap) ∧ (count fun u => concerned H u ∧ ¬good u) ≤ n,
    fun H H' same => ?_, fun H lucky => (spec H lucky).1, fun H lucky => (spec H lucky).2.1⟩, fun H lucky => (spec H lucky).2.2⟩
  simp only [of_graph treeAt_congr same, of_graph reaches_congr same, known H H' same]

namespace GoodVertices
variable {overlap : ℝ} (g : GoodVertices off B overlap)

/-- Two good vertices whose trees meet. -/
def Clash (H : V × Block → V) (u v : V) : Prop := g.good H u ∧ g.good H v ∧ TreesMeet H (off.runs.Reveals H) B u v

/-- The birthday event: the tree of an online head meets that of the salt or of an earlier online head. -/
def Birthday (A : Strategy (V × Block) V α) (a : V) : (V × Block → V) → Prop :=
  Lands off A fun H t v => g.Clash H a v ∨ ∃ s : Fin t, off.runs.Online A H s ∧ g.Clash H (H (A.query H s)) v

/-- **A winning run has an online edge on one of its walks whose head is not good**, unless its salt is not good or it has the luck
of the birthday attack. -/
theorem exists_not_good (finder : Finder (V × Block) V V T B) {H : V × Block → V} {a : V} (lucky : off.Lucky H)
    (wins : finder.Wins (construction V Block) H a) (salt : g.good H a) (plain : ¬g.Birthday (finder.run a) a H) :
    ∃ m, m.length ≤ B ∧ IsWalk H (· ∈ (finder.run a).result H T) a m ∧
      ¬IsWalk H (fun x => off.runs.Reveals H x ∨ g.good H (H x)) a m := by
  obtain ⟨m, m', ⟨ne, len, len', hash⟩, sub, sub'⟩ := wins
  by_contra none
  -- Otherwise both walks lie in the graph `G`, which is made of disjoint trees and so has no collision.
  let G (x : V × Block) : Prop := x ∈ (finder.run a).result H T ∧ (off.runs.Reveals H x ∨ g.good H (H x))
  have walk {m} (len : m.length ≤ B) (sub : (construction V Block).walk H a m ⊆ (finder.run a).result H T) : IsWalk H G a m :=
    isWalk_iff.2 fun x hx => ⟨sub hx, isWalk_iff.1 (not_not.1 fun h => none ⟨m, len, isWalk_iff.2 fun _ h => sub h, h⟩) x hx⟩
  have online {x} (h : G x) (new : ¬off.runs.Reveals H x) := exists_online off (finder.asks a H x h.1) new
  refine ne (treeAt_of_disjoint (g.tree H lucky a salt) (fun x (h : G x) new => g.tree H lucky _ (h.2.resolve_left new))
    (fun x h new meet => ?_) (fun x y hx newx hy newy meet => ?_) m m' len.2 len'.2 (walk len.2 sub) (walk len'.2 sub') hash)
  · obtain ⟨t, lt, on, rfl⟩ := online h new
    exact plain ⟨t, lt, on, .inl ⟨salt, h.2.resolve_left new, meet⟩⟩
  · obtain ⟨s, hs, ons, rfl⟩ := online hx newx
    obtain ⟨t, ht, ont, rfl⟩ := online hy newy
    have goodx := hx.2.resolve_left newx
    have goody := hy.2.resolve_left newy
    rcases lt_trichotomy s t with lt | rfl | lt
    · exact (plain ⟨t, ht, ont, .inr ⟨⟨s, lt⟩, ons, goodx, goody, meet⟩⟩).elim
    · rfl
    · exact (plain ⟨s, hs, ons, .inr ⟨⟨t, lt⟩, ont, goody, goodx, meet.imp fun _ => And.symm⟩⟩).elim

/-- Two different trees can meet only at an offline answer. -/
theorem ex_count_clash_le (nonneg : 0 ≤ overlap) {H : V × Block → V} (lucky : off.Lucky H) :
    ((unif V).ex fun u => count (g.Clash H u)) ≤ 1 + S * T * overlap ^ 2 / card V := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  let above (w u : V) : Prop := g.good H u ∧ Reaches H (off.runs.Reveals H) B u w
  have pairs : (count fun p : V × V => ∃ w, ¬IsRoot H (off.runs.Reveals H) w ∧ above w p.1 ∧ above w p.2) ≤ S * T * overlap ^ 2 := by
    refine (count_le_mul (fun _ h => h) (k := overlap ^ 2) fun w _ => ?_).trans
      (mul_le_mul_of_nonneg_right (count_not_isRoot_le.trans (count_reveals_le off H)) (sq_nonneg _))
    rw [count_prod, sq]
    simp only [count, ind_and, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (g.thin H lucky w) (g.thin H lucky w) (count_nonneg _) nonneg
  rw [ex_unif, one_add_div pos.ne', ← count_prod fun p : V × V => g.Clash H p.1 p.2]
  refine div_le_div_of_nonneg_right ((count_le_add ?_).trans
    (add_le_add (count_le_card_of_surj (p := fun p : V × V => p.1 = p.2) (fun v => (v, v)) fun p e => ⟨p.2, Prod.ext e rfl⟩) pairs))
    pos.le
  rintro ⟨u, v⟩ ⟨hu, hv, w, uw, vw⟩
  by_cases root : IsRoot H (off.runs.Reveals H) w
  · exact .inl ((uw.eq_or_not_isRoot.resolve_right (· root)).trans (vw.eq_or_not_isRoot.resolve_right (· root)).symm)
  · exact .inr ⟨w, root, ⟨hu, uw⟩, hv, vw⟩

/-- The birthday event has probability about `T² / N`. -/
theorem pr_birthday_le (nonneg : 0 ≤ overlap) (hT : 1 ≤ T) (run : V → Strategy (V × Block) V α) :
    (((unif V).prod off.law).pr fun p => g.Birthday (run p.1) p.1 p.2) ≤
      6 * (T ^ 2 / card V * (1 + S * T * overlap ^ 2 / card V)) := by
  have c0 : 0 ≤ 1 + S * T * overlap ^ 2 / card V := by positivity
  have mean : (off.law.ex fun H => (unif V).ex fun u => count (g.Clash H u)) ≤ 1 + S * T * overlap ^ 2 / card V :=
    Law.ex_le_const_support _ fun H hH => g.ex_count_clash_le nonneg (off.lucky_of_mem hH)
  generalize 1 + S * T * overlap ^ 2 / card V = c at c0 mean
  have known {H H'} (same : off.runs.Same H H') : g.Clash H' = g.Clash H := by
    unfold Clash TreesMeet; rw [g.determined H H' same, of_graph reaches_congr same]
  -- Each online head must avoid what clashes with the salt, and about `c` vertices for each earlier head.
  have each (a : V) : off.law.pr (g.Birthday (run a) a) ≤
      T * (2 * (((off.law.ex fun H => count (g.Clash H a)) + T * (2 * c)) / card V)) := by
    refine pr_lands_le off _ (fun t H H' same view => ?_) fun t lt => ?_
    · simp only [known same, fun s : Fin t => same.online_iff view s.2.le, fun s : Fin t => Strategy.answer_eq view s.2]
    refine (Law.ex_mono _ fun H => (count_le_add fun _ h => h).trans (add_le_add le_rfl (count_le_sum fun _ h => h))).trans ?_
    rw [Law.ex_add, Law.ex_sum]
    refine add_le_add le_rfl ((Finset.sum_le_sum (g := fun _ => 2 * c) fun s _ => ?_).trans ?_)
    · simp only [count, ind_and, ← Finset.mul_sum]
      exact (off.ex_online_le (by simp) (run a) (fun H u => count (g.Clash H u)) (fun _ _ => count_nonneg _)
        fun H H' same _ => by simp only [known same]).trans (by linarith)
    · rw [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul]; gcongr
  refine ((unif V).ex_mono each).trans ?_
  simp only [Law.ex_const_mul, Law.ex_div_const, Law.ex_add, Law.ex_const]
  rw [Law.ex_comm]
  calc _ ≤ T * (2 * ((T * c + T * (2 * c)) / card V)) := by
        gcongr; exact mean.trans (le_mul_of_one_le_left c0 (Nat.one_le_cast.2 hT))
    _ = _ := by ring

end GoodVertices

/-- The chance of the online run is a probability over the salt and the function. -/
theorem chance_eq (finder : Finder (V × Block) V V T B) : off.law.ex (finder.chance (construction V Block)) =
    ((unif V).prod off.law).pr fun p => finder.Wins (construction V Block) p.2 p.1 := by rw [Law.pr_prod']; rfl

/-- The salt is one try at the bad vertices. -/
theorem pr_salt_le {bad : (V × Block → V) → V → Prop} {n : ℝ} (few : ∀ H, off.Lucky H → count (bad H) ≤ n) :
    (((unif V).prod off.law).pr fun p => bad p.2 p.1) ≤ n / card V := by
  rw [Law.pr_prod']
  exact Law.ex_le_const_support _ fun H hH =>
    (pr_unif_eq_count _).le.trans (div_le_div_of_nonneg_right (few H (off.lucky_of_mem hH)) (Nat.cast_nonneg _))

/-- The online heads are `T` tries at them. -/
theorem pr_head_le (run : V → Strategy (V × Block) V α) {bad : (V × Block → V) → V → Prop} (known : off.runs.Determines bad) {n : ℝ}
    (few : ∀ H, off.Lucky H → count (bad H) ≤ n) :
    (((unif V).prod off.law).pr fun p => Lands off (run p.1) (fun H _ => bad H) p.2) ≤ T * (2 * (n / card V)) :=
  (unif V).ex_le_const fun a => pr_lands_le off (run a) (fun _ H H' same _ => known H H' same)
    fun _ _ => Law.ex_le_const_support _ fun H hH => few H (off.lucky_of_mem hH)

/-- **If all but `n` vertices are good**, the run has `T` tries at them and the birthday attack, even if it knows the offline edges. -/
theorem GoodVertices.chance_le {overlap n : ℝ} (g : GoodVertices off B overlap) (nonneg : 0 ≤ overlap) (hT : 1 ≤ T)
    (few : ∀ H, off.Lucky H → (count fun u => ¬g.good H u) ≤ n) (finder : Finder (V × Block) V V T B) :
    off.law.ex (finder.chance (construction V Block)) ≤
      n / card V + (6 * (T ^ 2 / card V * (1 + S * T * overlap ^ 2 / card V)) + T * (2 * (n / card V))) := by
  rw [chance_eq]
  refine (Law.pr_mono_support _ ?_).trans ((Law.pr_or_le _ _ _).trans (add_le_add (pr_salt_le few)
    ((Law.pr_or_le _ _ _).trans (add_le_add (g.pr_birthday_le nonneg hT finder.run)
      (pr_head_le finder.run (fun H H' same => by simp only [g.determined H H' same]) few)))))
  rintro ⟨a, H⟩ support wins
  refine imp_iff_not_or.1 fun salt => or_iff_not_imp_left.2 fun plain => ?_
  obtain ⟨m, -, walk, bad⟩ := g.exists_not_good finder (off.lucky_of_mem (Law.mem_support_prod.1 support).2) wins salt plain
  simp only [isWalk_iff, not_forall, not_or] at bad
  obtain ⟨x, hx, new, bad⟩ := bad
  obtain ⟨t, lt, online, rfl⟩ := exists_online off (finder.asks a H x (isWalk_iff.1 walk x hx)) new
  exact ⟨t, lt, online, bad⟩

end ShortCollisions.MD
