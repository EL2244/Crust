-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.ConditionalExpectation
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Orders, marks and replays: the elementary facts. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

section lists
variable {α : Type}
lemma rk_lt {x : α} : ∀ {l : List α} {n : ℕ}, x ∈ l.take n → rk l x < n
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | a :: l, n + 1, h => by
      unfold rk; split_ifs with e
      · omega
      · have := rk_lt (l := l) (n := n) (by simpa [Ne.symm e] using h); omega
lemma rk_spec {x : α} : ∀ {l : List α}, x ∈ l → l[rk l x]? = some x ∧ x ∉ l.take (rk l x)
  | [], h => by simp at h
  | a :: l, h => by
      unfold rk; split_ifs with e
      · simp [e]
      · have := rk_spec (l := l) (by simpa [Ne.symm e] using h)
        simpa [Ne.symm e] using this
lemma rk_append (x : α) (l' : List α) : ∀ l : List α,
    rk (l ++ l') x = if x ∈ l then rk l x else l.length + rk l' x
  | [] => by simp
  | a :: l => by
      simp only [List.cons_append, rk, rk_append x l' l, List.mem_cons, List.length_cons]
      by_cases e : a = x
      · simp [e]
      · simp only [e, Ne.symm e, false_or, if_false]; split_ifs <;> omega
lemma rk_lt_len {x : α} {l : List α} (h : x ∈ l) : rk l x < l.length := rk_lt (by simpa using h)

/-- k blocks that contain the first reads of xs keep the order of what comes before them -/
lemma exists_blocks : ∀ (bs : List (List α)) (k : ℕ) (xs : Finset α), xs.card ≤ k → k ≤ bs.length →
    (∀ x ∈ xs, x ∈ bs.flatten) → ∃ ts : List (List α), ts.Sublist bs ∧ ts.length = k ∧ ∀ x ∈ xs,
      x ∈ ts.flatten ∧ ∀ z, rk ts.flatten z < rk ts.flatten x → rk bs.flatten z < rk bs.flatten x
  | [], k, xs, _, h2, h3 => ⟨[], List.Sublist.refl _, by simpa [eq_comm] using h2, fun x hx => ⟨h3 x hx, fun _ => id⟩⟩
  | b :: bs, k, xs, h1, h2, h3 => by
      by_cases hk : k = bs.length + 1
      · exact ⟨_, List.Sublist.refl _, by simp [hk], fun x hx => ⟨h3 x hx, fun _ => id⟩⟩
      have h2' : k ≤ bs.length := by simp only [List.length_cons] at h2; omega
      have h4 : ∀ x ∈ xs, x ∉ b → x ∈ bs.flatten := fun x hx hb => by simpa [hb] using h3 x hx
      by_cases hb : ∃ x ∈ xs, x ∈ b
      · obtain ⟨x0, a1, a2⟩ := hb
        have c : (xs.filter (· ∉ b)).card < xs.card :=
          card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨x0, a1, by simp [a2]⟩)
        obtain ⟨ts, t1, t2, t3⟩ := exists_blocks bs (k - 1) (xs.filter (· ∉ b)) (by omega) (by omega)
          fun x hx => h4 x (mem_filter.1 hx).1 (mem_filter.1 hx).2
        refine ⟨b :: ts, t1.cons₂ _, by simp [t2]; omega, fun x hx => ?_⟩
        simp only [List.flatten_cons, List.mem_append, rk_append]
        by_cases e : x ∈ b
        · have := rk_lt_len e
          refine ⟨Or.inl e, fun z => ?_⟩
          simp only [e, if_true]; split_ifs <;> omega
        · obtain ⟨u1, u2⟩ := t3 x (mem_filter.2 ⟨hx, e⟩)
          refine ⟨Or.inr u1, fun z => ?_⟩
          have := u2 z
          simp only [e, if_false]; split_ifs with e'
          · have := rk_lt_len e'; omega
          · omega
      · obtain ⟨ts, t1, t2, t3⟩ := exists_blocks bs k xs h1 h2' fun x hx => h4 x hx fun e => hb ⟨x, hx, e⟩
        refine ⟨ts, t1.cons _, t2, fun x hx => ⟨(t3 x hx).1, fun z hz => ?_⟩⟩
        have := (t3 x hx).2 z hz
        simp only [List.flatten_cons, rk_append, if_neg fun e => hb ⟨x, hx, e⟩]
        split_ifs with e
        · have := rk_lt_len e; omega
        · omega

lemma mem_lsts {E : Finset α} : ∀ {n : ℕ} {l : List α}, l ∈ lsts E n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ E
  | 0, l => by cases l <;> simp [lsts]
  | n + 1, [] => by simp [lsts]
  | n + 1, a :: l => by
      simp only [lsts, mem_insert, reduceCtorEq, false_or, mem_image, mem_product, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp, mem_lsts (n := n)]
      constructor
      · rintro ⟨p, ⟨h1, h2, h3⟩, rfl, rfl⟩; exact ⟨by omega, h1, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨(a, l), ⟨h2, by simp only; omega, h3⟩, rfl, rfl⟩
lemma card_lsts (E : Finset α) : ∀ n, (lsts E n).card ≤ (E.card + 1) ^ n
  | 0 => by simp [lsts]
  | n + 1 => by
      have a := (card_insert_le [] _).trans (Nat.succ_le_succ (card_image_le
        (s := E ×ˢ lsts E n) (f := fun p => p.1 :: p.2)))
      have b := Nat.mul_le_mul_left E.card (card_lsts E n)
      have c : 1 ≤ (E.card + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      rw [card_product] at a
      rw [lsts, pow_succ]; nlinarith
lemma sum_lsts (E : Finset α) (φ : List α → ℝ) (φ0 : ∀ l, 0 ≤ φ l) {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ l, ∑ a ∈ E, φ (a :: l) ≤ c * φ l) : ∀ n, ∑ l ∈ lsts E n, φ l ≤ (n + 1) * c ^ n * φ []
  | 0 => by simp [lsts]
  | n + 1 => by
      have a := mul_le_mul_of_nonneg_left (sum_lsts E φ φ0 hc h n) (zero_le_one.trans hc)
      have b := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n + 1) hc) (φ0 [])
      rw [lsts, sum_insert (by simp), sum_image fun p _ p' _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2,
        sum_product_right]
      have d := (sum_le_sum fun l (_ : l ∈ lsts E n) => h l).trans_eq (mul_sum ..).symm
      rw [pow_succ] at b ⊢; push_cast; linarith

lemma pow_inv_le {L : ℕ} {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / L) : (1 + a) ^ L ≤ 3 := by
  rcases L.eq_zero_or_pos with rfl | hL
  · norm_num
  calc _ ≤ Real.exp (1 / L) ^ L := by gcongr; linarith [Real.add_one_le_exp (1 / L : ℝ)]
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
end lists

variable {X Y M R0 R SK PK S : Type}

lemma chainOf_union (o : List (Option X)) (W : Finset X) : (chainOf o W).biUnion id = W := by
  rw [chainOf, biUnion_insert, id, union_eq_left]
  refine biUnion_subset.2 fun P hP => ?_
  obtain ⟨y, -, rfl⟩ := mem_image.1 hP
  exact filter_subset _ _
lemma firstOf_sub (κ : Fam X) (Z : Finset X) : firstOf κ Z ⊆ Z := filter_subset _ _
lemma firstOf_ne (o : List (Option X)) {W Z : Finset X} (h : Z ⊆ W) (hZ : Z.Nonempty) :
    (firstOf (chainOf o W) Z).Nonempty := by
  obtain ⟨y, h1, h2⟩ := exists_min_image Z (fun y => rk o (some y)) hZ
  refine ⟨y, mem_filter.2 ⟨h1, fun z hz P hP hzP => ?_⟩⟩
  rcases mem_insert.1 hP with rfl | hP
  · exact h h1
  · obtain ⟨w, -, rfl⟩ := mem_image.1 hP
    exact mem_filter.2 ⟨h h1, (h2 z hz).trans_lt (mem_filter.1 hzP).2⟩
lemma firstOf_min {o : List (Option X)} {W Z : Finset X} (h : Z ⊆ W) {y z : X}
    (hy : y ∈ firstOf (chainOf o W) Z) (hz : z ∈ Z) : ¬ rk o (some z) < rk o (some y) := fun lt =>
  lt_irrefl _ (mem_filter.1 ((mem_filter.1 hy).2 z hz _ (mem_insert_of_mem
    (mem_image_of_mem _ (h (mem_filter.1 hy).1))) (mem_filter.2 ⟨h hz, lt⟩))).2

lemma Q.take_congr {α : Type} : ∀ (t : Q X Y α) (n : ℕ) {f g : X → Y},
    (∀ x ∈ (t.calls f).take n, g x = f x) → (t.calls g).take (n + 1) = (t.calls f).take (n + 1)
  | .ret _, _, _, _, _ => rfl
  | .ask _ _, 0, _, _, _ => by simp [Q.calls]
  | .ask x k, n + 1, f, g, h => by
      have hx : g x = f x := h x (by simp [Q.calls])
      have := Q.take_congr (k (f x)) n (f := f) (g := g) fun z hz => h z (by simp [Q.calls, hz])
      simp only [Q.calls, hx, List.take_succ_cons, this]

lemma NewAt.congr {D : Finset X} {cs cs' : List (Option X)} {n m : ℕ} {x : X} (hn : n < m)
    (e : cs'.take m = cs.take m) (h : NewAt D cs n x) : NewAt D cs' n x := by
  refine ⟨?_, h.2.1, ?_⟩
  · rw [← List.getElem?_take_of_lt hn, e, List.getElem?_take_of_lt hn]; exact h.1
  · have := congrArg (List.take n) e
    rw [List.take_take, List.take_take, min_eq_left hn.le] at this
    rw [this]; exact h.2.2
lemma Match.congr {D : Finset X} {cs cs' : List (Option X)} {m : ℕ} (e : cs'.take m = cs.take m) :
    ∀ {ms : List (Option X)}, ms.length ≤ m → Match D cs ms → Match D cs' ms
  | [], _, _ => trivial
  | _ :: _, hm, h => ⟨Match.congr e (Nat.le_of_succ_le hm) h.1, fun x hx => (h.2 x hx).congr hm e⟩

lemma marks_len (D A : Finset X) (cs : List (Option X)) : ∀ n, (marks D A cs n).length = n
  | 0 => rfl
  | n + 1 => by simp [marks, marks_len D A cs n]
lemma marks_match (D A : Finset X) (cs : List (Option X)) : ∀ n, Match D cs (marks D A cs n)
  | 0 => trivial
  | n + 1 => ⟨marks_match D A cs n, fun x hx => by
      rw [marks_len]
      split_ifs at hx with h
      exact Option.some.inj hx ▸ h.choose_spec.2⟩
lemma mem_marks {D A : Finset X} {cs : List (Option X)} {x : X} :
    ∀ {n}, some x ∈ marks D A cs n ↔ x ∈ A ∧ x ∉ D ∧ some x ∈ cs.take n
  | 0 => by simp [marks]
  | n + 1 => by
      rw [marks, List.mem_cons, mem_marks (n := n), List.take_add_one, List.mem_append]
      split_ifs with h
      · obtain ⟨a, b, c, d⟩ := h.choose_spec
        generalize h.choose = y at *
        simp only [b, Option.some.injEq, Option.toList_some, List.mem_singleton]
        constructor
        · rintro (rfl | H)
          exacts [⟨a, c, Or.inr rfl⟩, ⟨H.1, H.2.1, Or.inl H.2.2⟩]
        · tauto
      · simp only [reduceCtorEq, false_or, Option.mem_toList]
        refine and_congr_right fun a => and_congr_right fun b => ⟨Or.inl, fun H => ?_⟩
        by_contra c
        exact h ⟨x, a, H.resolve_left c, b, c⟩
lemma marks_at {D A : Finset X} {cs : List (Option X)} {n : ℕ} {y : X} (hy : y ∈ A) (h : NewAt D cs n y) :
    marks D A cs (n + 1) = some y :: marks D A cs n := by
  have ex : ∃ x ∈ A, NewAt D cs n x := ⟨y, hy, h⟩
  have := ex.choose_spec.2.1.symm.trans h.1
  rw [marks, dif_pos ex, Option.some.inj this]
lemma marks_add (D A : Finset X) (cs : List (Option X)) (n : ℕ) :
    ∀ m, ∃ seg, seg.length = m ∧ marks D A cs (n + m) = seg ++ marks D A cs n
  | 0 => ⟨[], rfl, rfl⟩
  | m + 1 => by
      obtain ⟨seg, a, b⟩ := marks_add D A cs n m
      exact ⟨_ :: seg, by simp [a], by rw [← add_assoc, marks, b]; rfl⟩

variable [Fintype X]
lemma mem_cellsOf {l : List (Option X)} {x : X} : x ∈ cellsOf l ↔ some x ∈ l := by simp [cellsOf]
lemma marks_count (D A : Finset X) (cs : List (Option X)) :
    ∀ n, (marks D A cs n).countP Option.isSome ≤ (cellsOf (marks D A cs n)).card
  | 0 => by simp [marks]
  | n + 1 => by
      have ih := marks_count D A cs n
      by_cases h : ∃ x ∈ A, NewAt D cs n x
      · obtain ⟨y, a, b⟩ := h
        have e : cellsOf (some y :: marks D A cs n) = insert y (cellsOf (marks D A cs n)) := by
          ext x; simp [mem_cellsOf]
        rw [marks_at a b, e, card_insert_of_notMem fun c => b.2.2 (mem_marks.1 (mem_cellsOf.1 c)).2.2]
        simpa using ih
      · have e : cellsOf (none :: marks D A cs n) = cellsOf (marks D A cs n) := by
          ext x; simp [mem_cellsOf]
        rw [marks, dif_neg h, e]; simpa using ih

variable [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma mem_RR {pk : PK} {x : X} : x ∈ sc.RR pk ↔ ∃ m s g, x ∈ (sc.Ver pk m s).calls g := by simp [RR]
lemma tryT_calls (sk : SK) (pk : PK) (ρ : M × R) (g : X → Y) : (sc.tryT sk pk ρ).calls g =
    (sc.Sign sk ρ.1 ρ.2).calls g ++ (sc.Ver pk ρ.1 ((sc.Sign sk ρ.1 ρ.2).run g)).calls g := by
  rw [tryT, Q.calls_bind, Q.calls_traceK]

def runsT (sk : SK) (pk : PK) : List (M × R) → Q X Y Unit
  | [] => .ret ()
  | ρ :: l => (sc.tryT sk pk ρ).bind fun _ => runsT sk pk l
lemma steps_runs (sk : SK) (pk : PK) (g : X → Y) : ∀ l, steps (l.map (sc.runReads sk pk g))
    = ((sc.runsT sk pk l).calls g).map fun x => if x ∈ sc.RR pk then some x else none
  | [] => rfl
  | ρ :: l => by
      have := steps_runs sk pk g l
      simp only [steps] at this
      simp only [steps, runsT, Q.calls_bind, List.map_cons, List.flatten_cons, List.map_append, this,
        runReads, mask, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp]; split_ifs <;> rfl

/-- Marks up to step n see the oracle only at cells outside RR and at the cells read before step n. -/
lemma match_oracle (sk : SK) (pk : PK) (l : List (M × R)) {f g : X → Y} {D : Finset X}
    {ms : List (Option X)} (h : ∀ x, x ∉ sc.RR pk ∨
      some x ∈ (steps (l.map (sc.runReads sk pk f))).take (ms.length - 1) → g x = f x)
    (H : Match D (steps (l.map (sc.runReads sk pk f))) ms) :
    Match D (steps (l.map (sc.runReads sk pk g))) ms := by
  refine H.congr (m := ms.length - 1 + 1) ?_ (by omega)
  rw [steps_runs] at h
  rw [steps_runs, steps_runs, ← List.map_take, ← List.map_take, Q.take_congr _ _ fun x hx => h x ?_]
  by_cases e : x ∈ sc.RR pk
  · exact Or.inr (by rw [← List.map_take]; exact List.mem_map.2 ⟨x, hx, if_pos e⟩)
  · exact Or.inl e
lemma step_RR {sk : SK} {pk : PK} {l : List (M × R)} {g : X → Y} {x : X}
    (h : some x ∈ steps (l.map (sc.runReads sk pk g))) : x ∈ sc.RR pk := by
  rw [steps_runs] at h
  obtain ⟨z, -, e⟩ := List.mem_map.1 h
  split_ifs at e with a
  exact Option.some.inj e ▸ a

lemma steps_split (ts : List (Reads X Y)) (u : ℕ) : steps ts = steps (ts.take u) ++ steps (ts.drop u) := by
  rw [steps, steps, steps, ← List.map_append, ← List.flatten_append, List.take_append_drop]
lemma cells_split {h : Hist X Y PK} (u : ℕ) {x : X} :
    x ∈ h.cells ↔ some x ∈ steps (h.2.2.take u) ∨ x ∈ (h.drop u).cells := by
  have := steps_split h.2.2 u
  simp only [steps] at this
  simp only [Hist.cells, Hist.drop, mem_cellsOf, steps, List.flatten_cons, List.map_append, List.mem_append]
  rw [this, List.mem_append]; exact or_left_comm
lemma steps_sub {ts bs : List (Reads X Y)} (h : ts.Sublist bs) : (steps ts).Sublist (steps bs) := h.flatten.map _
lemma mem_short {r : R0} {f : X → Y} {l : List (M × R)} {x : X} : x ∈ (sc.short r f l).cells ↔
    x ∈ sc.RR (sc.pk r f) ∧ (x ∈ (sc.Gen r).calls f ∨ ∃ ρ ∈ l, x ∈ (sc.tryT (sc.sk r f) (sc.pk r f) ρ).calls f) := by
  have a : ∀ c : List X, (∃ y, some (x, y) ∈ sc.mask (sc.pk r f) f c) ↔ x ∈ sc.RR (sc.pk r f) ∧ x ∈ c := fun c => by
    simp only [mask, List.mem_map]
    constructor
    · rintro ⟨y, z, h1, h2⟩
      split_ifs at h2 with e
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h2)
      exact ⟨e, h1⟩
    · exact fun H => ⟨_, x, H.2, if_pos H.1⟩
  simp only [Hist.cells, short, mem_cellsOf, steps, List.mem_map, List.mem_flatten, List.mem_cons, and_or_left]
  constructor
  · rintro ⟨_ | ⟨z, y⟩, ⟨T, h1, h2⟩, h3⟩
    · simp at h3
    obtain rfl : z = x := by simpa using h3
    rcases h1 with rfl | ⟨ρ, h1, rfl⟩
    · exact Or.inl ((a _).1 ⟨y, h2⟩)
    · exact Or.inr ⟨((a _).1 ⟨y, h2⟩).1, ρ, h1, ((a _).1 ⟨y, h2⟩).2⟩
  · rintro (H | ⟨H, ρ, h1, h2⟩)
    · obtain ⟨y, hy⟩ := (a _).2 H
      exact ⟨_, ⟨_, Or.inl rfl, hy⟩, rfl⟩
    · obtain ⟨y, hy⟩ := (a _).2 ⟨H, h2⟩
      exact ⟨_, ⟨_, Or.inr ⟨ρ, h1, rfl⟩, hy⟩, rfl⟩

lemma short_congr {r : R0} {f g : X → Y} {l : List (M × R)}
    (h0 : ∀ x ∈ (sc.Gen r).calls f, g x = f x)
    (h : ∀ ρ ∈ l, ∀ x ∈ (sc.tryT (sc.sk r f) (sc.pk r f) ρ).calls f, g x = f x) :
    sc.short r g l = sc.short r f l := by
  have a := (sc.Gen r).congr h0
  have ms : ∀ (p : PK) (c : List X), (∀ x ∈ c, g x = f x) → sc.mask p g c = sc.mask p f c :=
    fun p c hc => List.map_congr_left fun x hx => by rw [hc x hx]
  have b : sc.sk r g = sc.sk r f := by simp only [sk, a.1]
  have c : sc.pk r g = sc.pk r f := by simp only [pk, a.1]
  simp only [short, b, c, a.2, ms _ _ h0, Prod.mk.injEq, true_and]
  exact List.map_congr_left fun ρ hρ => by
    rw [runReads, (Q.congr _ (h ρ hρ)).2, ms _ _ (h ρ hρ), runReads]

lemma iid_nonneg {n acc} {G : List (M × R) → ℝ} (h : ∀ l, 0 ≤ G l) : 0 ≤ sc.rho.iid n acc G := by
  simpa using sc.rho.iid_mono (G := fun _ => 0) n acc h

variable (t k L : ℕ) (h : Hist X Y PK) (f : X → Y)
lemma replay_nonneg (ms) : 0 ≤ sc.replay t k h f ms :=
  Law.rat_nonneg _ _ _ (fun _ => sc.iid_nonneg fun _ => ind_nonneg _) fun _ => zero_le_one
lemma rwt_nonneg (ms) : 0 ≤ sc.rwt t k L h f ms := mul_nonneg (by positivity) (sc.replay_nonneg ..)
lemma rwt_nil : sc.rwt t k L h f [] ≤ 1 := by
  rw [rwt, List.countP_nil, pow_zero, one_mul]
  exact Law.rat_le _ _ _ zero_le_one (fun _ => zero_le_one) fun _ _ => by simp [Match, ind]
variable {f} in
lemma replay_congr {g : X → Y} {ms : List (Option X)} (e : ∀ x, some x ∈ ms.tail → g x = f x) :
    sc.replay t k h g ms = sc.replay t k h f ms := by
  have : ov (cellsOf ms.tail) g = ov (cellsOf ms.tail) f := by
    funext f' x; simp only [ov]; split_ifs with a
    exacts [e x (mem_cellsOf.1 a), rfl]
  simp only [replay, this]
lemma Odd_congr {g : X → Y} {u e A} (hA : ∀ x ∈ A, g x = f x) : sc.Odd t u k L e h g A ↔ sc.Odd t u k L e h f A := by
  have : ∀ h' D cs n, sc.replay t k h' g (marks D A cs n) = sc.replay t k h' f (marks D A cs n) :=
    fun h' D cs n => sc.replay_congr t k h' fun x hx => hA x (mem_marks.1 (List.mem_of_mem_tail hx)).1
  simp only [Odd, rwt, this]

/-- One more step: a blank costs nothing, and the marked cells share the probability. -/
lemma replay_step (ms : List (Option X)) : sc.replay t k h f (none :: ms) ≤ sc.replay t k h f ms ∧
    ∑ y, sc.replay t k h f (some y :: ms) ≤ sc.replay t k h f ms := by
  have key : ∀ sk f' l, Match h.cells (steps (List.map (sc.runReads sk h.1 (ov (cellsOf ms) f f')) l)) ms →
      Match h.cells (steps (List.map (sc.runReads sk h.1 (ov (cellsOf ms.tail) f f')) l)) ms := by
    intro sk f' l H
    refine sc.match_oracle sk h.1 l (fun x hx => ?_) H
    rcases ms with _ | ⟨o, ms⟩
    · rfl
    have : x ∈ cellsOf ms ↔ x ∈ cellsOf (o :: ms) := by
      rw [mem_cellsOf, mem_cellsOf, List.mem_cons]
      refine (or_iff_right fun e => ?_).symm
      obtain ⟨a, -, b⟩ := H.2 x e.symm
      exact hx.elim (fun c => c (sc.step_RR (List.mem_of_getElem? a))) b
    simp only [ov, List.tail_cons, this]
  refine ⟨Law.rat_mono _ _ _ (fun _ => zero_le_one) fun z _ => Law.iid_mono _ _ _ fun l =>
    ind_mono fun H => key _ _ _ H.1, ?_⟩
  simp only [replay, Law.post]
  rw [← Law.rat_sum]
  refine Law.rat_mono _ _ _ (fun _ => zero_le_one) fun z _ => ?_
  rw [← Law.iid_sum]
  refine Law.iid_mono _ _ _ fun l => ?_
  simp only [List.tail_cons]
  by_cases e : ∃ y, Match h.cells (steps (List.map (sc.runReads (sc.sk z.1 z.2.1) h.1
    (ov (cellsOf ms) f z.2.1)) l)) (some y :: ms)
  · obtain ⟨y, H⟩ := e
    rw [ind_pos (key _ _ _ H.1), sum_eq_single y (fun y' _ hy => ind_neg fun H' => hy ?_) (by simp)]
    · exact ind_le_one _
    · simpa using (H'.2 _ rfl).1.symm.trans (H.2 _ rfl).1
  · rw [sum_eq_zero fun y _ => ind_neg fun H => e ⟨y, H⟩]; exact ind_nonneg _

/-- All ways to go on to one more marked cell. -/
lemma rwt_kraft (ms : List (Option X)) :
    ∑ seg ∈ lsts univ L, ∑ y, sc.rwt t k L h f (some y :: (seg ++ ms)) ≤ 6 * sc.rwt t k L h f ms := by
  have a0 : (0 : ℝ) ≤ 1 / L := by positivity
  have one : ∀ ms, ∑ y, sc.rwt t k L h f (some y :: ms) ≤ 1 / L * sc.rwt t k L h f ms := fun ms => by
    simp only [rwt, List.countP_cons, Option.isSome_some, if_true, ← mul_sum, pow_succ']
    rw [mul_assoc]
    gcongr; exact (sc.replay_step t k h f ms).2
  have two := sum_lsts univ (fun seg => sc.rwt t k L h f (seg ++ ms)) (fun _ => sc.rwt_nonneg ..)
    (c := 1 + 1 / L) (by linarith) (fun seg => by
      rw [Fintype.sum_option, add_mul, one_mul]
      refine add_le_add ?_ (one _)
      simp only [rwt, List.cons_append, List.countP_cons, Option.isSome_none, Bool.false_eq_true, if_false, add_zero]
      exact mul_le_mul_of_nonneg_left (sc.replay_step t k h f _).1 (by positivity)) L
  refine (sum_le_sum fun seg _ => one _).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left two a0).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sc.rwt_nonneg ..)
  have b : 1 / (L : ℝ) * (L + 1) ≤ 2 := by
    rcases L.eq_zero_or_pos with rfl | hL
    · simp
    · have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
  exact (mul_le_mul b (pow_inv_le a0 le_rfl) (by positivity) (by norm_num)).trans_eq (by norm_num)
end Scheme
end PlainSigFloors
