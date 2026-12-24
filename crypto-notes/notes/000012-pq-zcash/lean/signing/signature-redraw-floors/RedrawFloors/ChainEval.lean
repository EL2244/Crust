import RedrawFloors.ChainTreeStatement
import RedrawFloors.TreeForgeryCases
/-! Evaluation of a set of positions, upward from honest values and downward from an honest root. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (Node pre)
variable {L h w c : ℕ} {K K' V Y M α : Type}

def kids : Pos L h w c K K' → Set (Pos L h w c K K')
  | .ch u s g i => Fin.cases ∅ (fun i => {.ch u s g i.castSucc}) i
  | .mt u i n => Fin.lastCases (Set.range fun g => .ch u n g (Fin.last w))
      (fun i => Set.range fun b => .mt u i.succ (Function.update n i b)) i
  | .fs _ _ _ => ∅
  | .fm idx g i n => Fin.lastCases {.fs idx g n}
      (fun i => Set.range fun b => .fm idx g i.succ (Function.update n i b)) i
  | .fr idx => Set.range fun g => .fm idx g 0 fun _ => false
def Sec : Pos L h w c K K' → Prop
  | .ch _ _ _ i => i = 0
  | .fs _ _ _ => True
  | _ => False

lemma inp_iff (z z' : V) (a b : Pos L h w c K K' → V) (p) :
    inp z a p = inp z' b p ↔ (Sec p → z = z') ∧ ∀ q ∈ kids p, a q = b q := by
  cases p with
  | ch u s g i => induction i using Fin.cases <;> simp [inp, kids, Sec]
  | mt u i n => induction i using Fin.lastCases <;> simp [inp, kids, Sec, funext_iff]
  | fs => simp [inp, kids, Sec]
  | fm idx g i n => induction i using Fin.lastCases <;> simp [inp, kids, Sec]
  | fr => simp [inp, kids, Sec, funext_iff]

lemma kids_rank {p q : Pos L h w c K K'} (hq : q ∈ kids p) : rank q < rank p := by
  cases p with
  | ch u s g i => induction i using Fin.cases <;> simp [kids] at hq; subst hq; simp [rank]
  | mt u i n =>
    induction i using Fin.lastCases with
    | last => simp only [kids, Fin.lastCases_last] at hq; obtain ⟨_, rfl⟩ := hq; simp [rank]
    | cast i =>
      simp only [kids, Fin.lastCases_castSucc] at hq; obtain ⟨_, rfl⟩ := hq
      have := i.2; simp [rank]; omega
  | fs => simp [kids] at hq
  | fm idx g i n =>
    induction i using Fin.lastCases with
    | last => simp only [kids, Fin.lastCases_last] at hq; obtain rfl := hq; simp [rank]
    | cast i =>
      simp only [kids, Fin.lastCases_castSucc] at hq; obtain ⟨_, rfl⟩ := hq
      have := i.2; simp [rank]; omega
  | fr => obtain ⟨_, rfl⟩ := hq; simp [rank]; omega

lemma rank_le (p : Pos L h w c K K') : rank p ≤ w + h + c + 2 := by
  cases p <;> simp only [rank] <;> omega

/-- The values after hashing at the positions of S. -/
def Sol (rV : Y → V) (z : V) (f : Cell L h w c K K' V M → Y) (S : Finset (Pos L h w c K K'))
    (a val : Pos L h w c K K' → V) : Prop :=
  (∀ p ∈ S, val p = rV (f (.node p (inp z val p)))) ∧ ∀ p ∉ S, val p = a p

lemma evL_spec (rV : Y → V) (z : V) (f : Cell L h w c K K' V M → Y) :
    ∀ (l : List (Pos L h w c K K')) (a), l.Nodup → l.Pairwise (fun p q => rank p ≤ rank q) →
    ∃ val, Sol rV z f l.toFinset a val ∧ ∀ k : _ → Q (Cell L h w c K K' V M) Y α,
      (evL rV z k l a).run f = (k val).run f ∧
      ∀ x, x ∈ (evL rV z k l a).calls f ↔ (∃ p ∈ l, x = .node p (inp z val p)) ∨ x ∈ (k val).calls f
  | [], a, _, _ => ⟨a, ⟨by simp, fun _ _ => rfl⟩, fun k => by simp [evL]⟩
  | p :: l, a, h1, h2 => by
      rw [List.nodup_cons] at h1
      rw [List.pairwise_cons] at h2
      obtain ⟨val, s, t⟩ := evL_spec rV z f l (Function.update a p (rV (f (.node p (inp z a p))))) h1.2 h2.2
      have e : inp z val p = inp z a p := (inp_iff ..).2 ⟨fun _ => rfl, fun q hq => by
        have r := kids_rank hq
        rw [s.2 q fun H => by have := h2.1 q (List.mem_toFinset.1 H); omega,
          Function.update_of_ne fun H => by rw [H] at r; omega]⟩
      refine ⟨val, ⟨fun q hq => ?_, fun q hq => ?_⟩, fun k => ⟨(t k).1, fun x => ?_⟩⟩
      · rcases List.mem_cons.1 (List.mem_toFinset.1 hq) with rfl | hq
        · rw [s.2 q (by simpa using h1.1), Function.update_self, e]
        · exact s.1 q (List.mem_toFinset.2 hq)
      · simp only [List.toFinset_cons, mem_insert, not_or] at hq
        rw [s.2 q hq.2, Function.update_of_ne hq.1]
      · simp only [evL, Q.calls, List.mem_cons, (t k).2, exists_eq_or_imp, e, or_assoc]

lemma ev_spec (rV : Y → V) (z : V) (f : Cell L h w c K K' V M → Y) (S : Finset (Pos L h w c K K')) (a) :
    ∃ val, Sol rV z f S a val ∧ ∀ k : _ → Q (Cell L h w c K K' V M) Y α,
      (ev rV z S a k).run f = (k val).run f ∧
      ∀ x, x ∈ (ev rV z S a k).calls f ↔ (∃ p ∈ S, x = .node p (inp z val p)) ∨ x ∈ (k val).calls f := by
  have p := List.mergeSort_perm S.toList fun p q => decide (rank p ≤ rank q)
  obtain ⟨val, s, t⟩ := evL_spec (α := α) rV z f _ a (p.nodup_iff.2 S.nodup_toList)
    ((List.pairwise_mergeSort (fun a b c => by simp only [decide_eq_true_eq]; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp of_decide_eq_true)
  rw [List.toFinset_eq_of_perm _ _ p, toList_toFinset] at s
  exact ⟨val, s, fun k => by simpa only [ev, p.mem_iff, mem_toList] using t k⟩

lemma evL_depth (rV : Y → V) (z : V) {k : _ → Q (Cell L h w c K K' V M) Y α} {n : ℕ}
    (hk : ∀ a, (k a).Depth n) : ∀ (l : List (Pos L h w c K K')) (a), (evL rV z k l a).Depth (l.length + n)
  | [], a => by simpa [evL] using hk a
  | p :: l, a => ⟨by simp; omega, fun y => (evL_depth rV z hk l _).mono (by simp)⟩
lemma ev_depth (rV : Y → V) (z : V) {k : _ → Q (Cell L h w c K K' V M) Y α} {n t : ℕ}
    {S : Finset (Pos L h w c K K')} (a) (hS : S.card ≤ t) (hk : ∀ a, (k a).Depth n) :
    (ev rV z S a k).Depth (t + n) :=
  (evL_depth rV z hk _ a).mono (by simpa using hS)

/-- From honest inputs, every computed value is honest. -/
lemma Sol.up {rV : Y → V} {z z0 : V} {f : Cell L h w c K K' V M → Y} {S a val H}
    (s : Sol rV z f S a val) (hH : ∀ p, rV (f (.node p (inp z0 H p))) = H p)
    (cl : ∀ p ∈ S, (Sec p → z = z0) ∧ ∀ q ∈ kids p, q ∉ S → a q = H q) :
    ∀ p ∈ S, val p = H p ∧ inp z val p = inp z0 H p := by
  have : ∀ n, ∀ p ∈ S, rank p < n → val p = H p ∧ inp z val p = inp z0 H p := by
    intro n
    induction n with
    | zero => intro p _ h; omega
    | succ n ih =>
      intro p hp hn
      have e : inp z val p = inp z0 H p := (inp_iff ..).2 ⟨(cl p hp).1, fun q hq => by
        by_cases hs : q ∈ S
        · exact (ih q hs (by have := kids_rank hq; omega)).1
        · rw [s.2 q hs, (cl p hp).2 q hq hs]⟩
      exact ⟨by rw [s.1 p hp, e, hH], e⟩
  exact fun p hp => this _ p hp (Nat.lt_succ_self _)

/-- Below an honest value, and without a collision, every input is honest. -/
lemma down {z z0 : V} {S : Finset (Pos L h w c K K')} {val H top}
    (cn : ∀ p ∈ S, p = top ∨ ∃ p' ∈ S, p ∈ kids p') (ht : val top = H top)
    (nc : ∀ p ∈ S, val p = H p → inp z val p = inp z0 H p) : ∀ p ∈ S, inp z val p = inp z0 H p := by
  have : ∀ n, ∀ p ∈ S, w + h + c + 2 - rank p < n → inp z val p = inp z0 H p := by
    intro n
    induction n with
    | zero => intro p _ h; omega
    | succ n ih =>
      intro p hp hn
      refine nc p hp ?_
      rcases cn p hp with rfl | ⟨p', h1, h2⟩
      · exact ht
      · exact ((inp_iff ..).1 (ih p' h1 (by have := kids_rank h2; have := rank_le p'; omega))).2 p h2
  exact fun p hp => this _ p hp (Nat.lt_succ_self _)

lemma cut_zero (s : Word h) : cut 0 s = fun _ => false := by funext j; simp [cut]
lemma cut_last (s : Word h) : cut h s = s := by funext j; simp [cut]
lemma cut_upd (i : Fin h) (s : Word h) (b) :
    Function.update (cut i s) i b = cut (i + 1) (Function.update s i b) := by
  funext j
  by_cases e : j = i
  · subst e; simp [cut]
  · have := Fin.val_ne_of_ne e
    simp only [Function.update_of_ne e, cut]
    congr 1; simp; omega
lemma cut_step (i : Fin h) (s : Word h) : Function.update (cut i s) i (s i) = cut (i + 1) s := by
  rw [cut_upd, Function.update_eq_self]
lemma upd_cases (i : Fin h) (s : Word h) (b) :
    Function.update (cut i s) i b = cut (i + 1) s ∨ Function.update (cut i s) i b = sib i s := by
  by_cases e : b = s i
  · exact Or.inl (e ▸ cut_step i s)
  · exact Or.inr (by rw [sib]; congr 1; cases b <;> simp_all)
lemma sib_ne (i : Fin h) (s : Word h) : sib i s ≠ cut (i + 1) s := fun e => by
  have := congrFun e i; simp [sib, cut] at this

lemma card_cut (h : ℕ) : (univ.image fun a : Fin (h + 1) × Word h => (a.1, cut a.1 a.2)).card ≤ 2 * 2 ^ h := by
  have e : 2 * 2 ^ h = (univ : Finset (Fin (h + 1) → Bool)).card := by simp [pow_succ, mul_comm]
  rw [e]
  refine card_le_card_of_injOn (fun a j => if j = a.1 then true else Fin.lastCases false a.2 j)
    (fun _ _ => mem_univ _) ?_
  intro a ha b hb e
  obtain ⟨⟨i, s⟩, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
  obtain ⟨⟨i', s'⟩, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  have key : ∀ (i i' : Fin (h + 1)) (s : Word h), i < i' →
      (Fin.lastCases false (cut i s) i' : Bool) = false := fun i i' s hi => by
    induction i' using Fin.lastCases with
    | last => simp
    | cast j => simp only [Fin.lastCases_castSucc, cut]; exact if_neg (by simp [Fin.lt_def] at hi; omega)
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hi | hi | hi
    · have := congrFun e i'; simp [hi.ne', key i i' s hi] at this
    · exact hi
    · have := congrFun e i; simp [hi.ne', key i' i s' hi] at this
  subst hi
  refine Prod.ext rfl (funext fun j => ?_)
  have := congrFun e j.castSucc
  by_cases hj : j.castSucc = i
  · simp [cut, ← hj]
  · simpa [hj] using this

variable [Fintype K] [Fintype K']
variable {u : Node L (Word h)} {s : Word h} {e : K → Fin (w + 1)} {idx : Idx L h} {d : K' → Word c}
  {p : Pos L h w c K K'}

lemma mem_tree : p ∈ tree u ↔ (∃ s g i, p = .ch u s g i) ∨ ∃ (i : Fin (h + 1)) (s : _), p = .mt u i (cut i s) := by
  simp [tree, eq_comm]
lemma mem_fors : p ∈ fors idx ↔ (∃ g n, p = .fs idx g n) ∨
    (∃ (g : _) (i : Fin (c + 1)) (n : _), p = .fm idx g i (cut i n)) ∨ p = .fr idx := by
  simp only [fors, mem_union, mem_image, mem_univ, true_and, mem_singleton, Prod.exists, or_assoc, eq_comm]
lemma mem_path : p ∈ path u s e ↔ (∃ g i, (e g).rev < i ∧ p = .ch u s g i) ∨
    ∃ i : Fin (h + 1), p = .mt u i (cut i s) := by
  simp [path, eq_comm]
lemma mem_fpath : p ∈ fpath idx d ↔
    (∃ (g : _) (i : Fin (c + 1)), p = .fm idx g i (cut i (d g))) ∨ p = .fr idx := by
  simp only [fpath, mem_union, mem_image, mem_univ, true_and, mem_singleton, Prod.exists, eq_comm]

lemma tree_closed (hp : p ∈ tree u) : ∀ q ∈ kids p, q ∈ tree u := by
  intro q hq
  rw [mem_tree] at *
  rcases hp with ⟨s, g, i, rfl⟩ | ⟨i, s, rfl⟩
  · induction i using Fin.cases <;> simp [kids] at hq; exact Or.inl ⟨_, _, _, hq⟩
  · induction i using Fin.lastCases with
    | last => simp only [kids, Fin.lastCases_last] at hq; obtain ⟨_, rfl⟩ := hq; exact Or.inl ⟨_, _, _, rfl⟩
    | cast i =>
      simp only [kids, Fin.lastCases_castSucc] at hq; obtain ⟨b, rfl⟩ := hq
      exact Or.inr ⟨i.succ, _, congrArg _ (cut_upd i s b)⟩
lemma fors_closed (hp : p ∈ fors idx) : ∀ q ∈ kids p, q ∈ fors idx := by
  intro q hq
  rw [mem_fors] at *
  rcases hp with ⟨g, n, rfl⟩ | ⟨g, i, s, rfl⟩ | rfl
  · simp [kids] at hq
  · induction i using Fin.lastCases with
    | last => simp only [kids, Fin.lastCases_last] at hq; exact Or.inl ⟨_, _, hq⟩
    | cast i =>
      simp only [kids, Fin.lastCases_castSucc] at hq; obtain ⟨b, rfl⟩ := hq
      exact Or.inr (Or.inl ⟨g, i.succ, _, congrArg _ (cut_upd i s b)⟩)
  · obtain ⟨g, rfl⟩ := hq
    exact Or.inr (Or.inl ⟨g, 0, fun _ => false, congrArg _ (cut_zero _).symm⟩)

/-- The inputs of a path are on the path or are opened. -/
lemma path_kids (hp : p ∈ path u s e) : ¬ Sec p ∧ ∀ q ∈ kids p, q ∈ path u s e ∨
    (∃ g, q = .ch u s g (e g).rev) ∨ ∃ i : Fin h, q = .mt u i.succ (sib i s) := by
  simp only [mem_path] at *
  rcases hp with ⟨g, i, hi, rfl⟩ | ⟨i, rfl⟩
  · induction i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      refine ⟨by simp [Sec], fun q hq => ?_⟩
      simp only [kids, Fin.cases_succ] at hq
      obtain rfl := hq
      rcases (Fin.le_castSucc_iff.2 hi).lt_or_eq with a | a
      · exact Or.inl (Or.inl ⟨_, _, a, rfl⟩)
      · exact Or.inr (Or.inl ⟨g, by rw [a]⟩)
  · refine ⟨id, fun q hq => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [kids, Fin.lastCases_last, Fin.val_last, cut_last] at hq; obtain ⟨g, rfl⟩ := hq
      rcases (Fin.le_last (e g).rev).lt_or_eq with a | a
      · exact Or.inl (Or.inl ⟨_, _, a, rfl⟩)
      · exact Or.inr (Or.inl ⟨g, by rw [a]⟩)
    | cast i =>
      simp only [kids, Fin.lastCases_castSucc] at hq; obtain ⟨b, rfl⟩ := hq
      rcases upd_cases i s b with a | a
      · exact Or.inl (Or.inr ⟨i.succ, congrArg _ a⟩)
      · exact Or.inr (Or.inr ⟨i, congrArg _ a⟩)
lemma fpath_kids (hp : p ∈ fpath idx d) : ¬ Sec p ∧ ∀ q ∈ kids p, q ∈ fpath idx d ∨
    (∃ g, q = .fs idx g (d g)) ∨ ∃ g, ∃ i : Fin c, q = .fm idx g i.succ (sib i (d g)) := by
  simp only [mem_fpath] at *
  rcases hp with ⟨g, i, rfl⟩ | rfl
  · refine ⟨id, fun q hq => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [kids, Fin.lastCases_last, Fin.val_last, cut_last] at hq
      exact Or.inr (Or.inl ⟨g, hq⟩)
    | cast i =>
      simp only [kids, Fin.lastCases_castSucc] at hq; obtain ⟨b, rfl⟩ := hq
      rcases upd_cases i (d g) b with a | a
      · exact Or.inl (Or.inl ⟨g, i.succ, congrArg _ a⟩)
      · exact Or.inr (Or.inr ⟨g, i, congrArg _ a⟩)
  · refine ⟨id, ?_⟩
    rintro q ⟨g, rfl⟩
    exact Or.inl (Or.inl ⟨g, 0, congrArg _ (cut_zero _).symm⟩)

lemma path_conn (hp : p ∈ path u s e) :
    p = .mt u 0 (fun _ => false) ∨ ∃ p' ∈ path u s e, p ∈ kids p' := by
  simp only [mem_path] at *
  rcases hp with ⟨g, i, hi, rfl⟩ | ⟨i, rfl⟩
  · right
    induction i using Fin.lastCases with
    | last => exact ⟨_, Or.inr ⟨Fin.last h, rfl⟩, by simp [kids, cut_last]⟩
    | cast i => exact ⟨_, Or.inl ⟨g, i.succ, hi.trans Fin.castSucc_lt_succ, rfl⟩, by simp [kids]⟩
  · induction i using Fin.cases with
    | zero => exact Or.inl (congrArg _ (cut_zero _))
    | succ i =>
      refine Or.inr ⟨_, Or.inr ⟨i.castSucc, rfl⟩, ?_⟩
      simp only [kids, Fin.lastCases_castSucc]
      exact ⟨s i, congrArg _ (cut_step i s)⟩
lemma fpath_conn (hp : p ∈ fpath idx d) : p = .fr idx ∨ ∃ p' ∈ fpath idx d, p ∈ kids p' := by
  simp only [mem_fpath] at *
  rcases hp with ⟨g, i, rfl⟩ | rfl
  · right
    induction i using Fin.cases with
    | zero => exact ⟨_, Or.inr rfl, g, congrArg _ (cut_zero _).symm⟩
    | succ i =>
      refine ⟨_, Or.inl ⟨g, i.castSucc, rfl⟩, ?_⟩
      simp only [kids, Fin.lastCases_castSucc]
      exact ⟨d g i, congrArg _ (cut_step i (d g))⟩
  · exact Or.inl rfl

lemma card_tree : (tree u : Finset (Pos L h w c K K')).card ≤ nodeCost h w (Fintype.card K) := by
  refine (card_union_le _ _).trans ((add_le_add card_image_le (?_ : _ ≤ 2 * 2 ^ h)).trans (le_of_eq ?_))
  · refine le_trans ?_ ((card_image_le (f := fun a => (Pos.mt u a.1 a.2 : Pos L h w c K K'))).trans (card_cut h))
    rw [image_image]; rfl
  · simp [nodeCost]; ring
lemma card_fors : (fors idx : Finset (Pos L h w c K K')).card ≤ keyCost c (Fintype.card K') := by
  refine (card_union_le _ _).trans ((add_le_add ((card_union_le _ _).trans
    (add_le_add card_image_le (?_ : _ ≤ Fintype.card K' * (2 * 2 ^ c)))) le_rfl).trans (le_of_eq ?_))
  · refine le_trans (card_le_card (t := (univ ×ˢ univ.image fun a : Fin (c + 1) × Word c =>
      (a.1, cut a.1 a.2)).image fun a => (Pos.fm idx a.1 a.2.1 a.2.2 : Pos L h w c K K')) fun p hp => ?_)
      (card_image_le.trans ?_)
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      exact mem_image.2 ⟨(a.1, a.2.1, cut a.2.1 a.2.2), by simp, rfl⟩
    · rw [card_product]; exact Nat.mul_le_mul_left _ (card_cut c)
  · simp [keyCost]; ring
lemma card_above (e : K → Fin (w + 1)) :
    (univ.filter fun a : K × Fin (w + 1) => (e a.1).rev < a.2).card = ∑ g, (e g : ℕ) := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  dsimp only
  rw [← card_filter, filter_lt_eq_Ioi, Fin.card_Ioi]
  have := (e g).2
  simp; omega
lemma card_path {D} (hD : ∑ g, (e g : ℕ) ≤ D) : (path u s e : Finset (Pos L h w c K K')).card ≤ D + h + 1 :=
  (card_union_le _ _).trans (add_le_add (b := D) (d := h + 1) (card_image_le.trans (by rwa [card_above]))
    (card_image_le.trans (by simp)))
lemma card_fpath : (fpath idx d : Finset (Pos L h w c K K')).card ≤ Fintype.card K' * (c + 1) + 1 :=
  (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) (by simp))
end Chain
end PlainSigFloors
