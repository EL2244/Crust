import ShiftConjugacy.Obstruction.SignedSteps
import ShiftConjugacy.Obstruction.Numbering
/-!
# The sign-gyration number modulo 2, formula (11.2)

Order the parallel edges rs of RS and sr of SR lexicographically. Then the number modulo 2 counts the orbits of length 2
that are turned and the pairs of fixed points that change places, and both counts are sums of products of entries.
-/
namespace ShiftConjugacy.SignGyration
open Finset SymbolicDynamics.FullShift
variable {E F ι κ M : Type} [Edges E] [Edges F] [AddCommMonoid M] {G : Finset E} {H : Finset F} {k : ℕ}

/-! ## Lexicographic letters -/

/-- Any letters that begin with the two ends of an edge give the same numbers as the names. -/
theorem signGyration_letters {rest : E → List ℕ} (inj : Set.InjOn (fun e => src e :: tgt e :: rest e) G) :
    signGyration k (cycles G) (reading name) (fun x s => src (x s) :: tgt (x s) :: rest (x s)) = 0 := by
  classical
  set lab : E → List ℕ := fun e => src e :: tgt e :: rest e with hlab
  let n (e : E) : ℕ := #(G.filter (lab · < lab e))
  have forward {a b} (ha : a ∈ G) (h : lab a < lab b) : label n a < label n b := by
    have : n a < n b := card_lt_card ⟨fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.trans h⟩,
      fun sub => lt_irrefl _ (mem_filter.1 (sub (mem_filter.2 ⟨ha, h⟩))).2⟩
    simp only [hlab, label, List.cons_lt_cons_iff] at h ⊢
    tauto
  have same {a b} (ha : a ∈ G) (hb : b ∈ G) : label n a < label n b ↔ lab a < lab b := by
    refine ⟨fun h => ?_, forward ha⟩
    obtain lt | eq | gt := lt_trichotomy (lab a) (lab b)
    · exact lt
    · exact absurd h (by rw [inj ha hb eq]; exact lt_irrefl _)
    · exact absurd h (lt_asymm (forward hb gt))
  have hn : Set.InjOn (label n) G := fun a ha b hb e => by
    obtain lt | eq | gt := lt_trichotomy (lab a) (lab b)
    · exact absurd e (forward ha lt).ne
    · exact inj ha hb eq
    · exact absurd e (forward hb gt).ne'
  have reads (j : ℕ) : Reads j (cycles G j) fun x s => lab (x s) :=
    reads_cycles (fun _ _ => rfl) (fun _ hx _ hy e => funext fun s => inj (hx s).1 (hy s).1 (congrFun e s)) j
  rw [← signGyration_add (reads_reading label_injective.injOn) (reads_reading hn) reads,
    signGyration_renaming label_injective.injOn hn, zero_add]
  refine signGyration_of_same_order (reads_reading hn) reads fun j x hx y hy => map_lt_map_congr _ fun s => ?_
  have hx := ((mem_cycles.1 hx).1 s).1
  have hy := ((mem_cycles.1 hy).1 s).1
  exact ⟨same hx hy, same hy hx⟩

/-- The ends of the edge rs, then its middle vertex, then the names of r and s. -/
def pairLetter (p : E × F) : List ℕ := src p :: tgt p :: [tgt p.1, name p.1, name p.2]

theorem pairLetter_injOn : Set.InjOn (pairLetter : E × F → _) (concat G H) := fun p hp q hq e => by
  simp only [pairLetter, List.cons.injEq] at e
  exact Prod.ext (Edges.ext e.1 e.2.2.1 e.2.2.2.1) (Edges.ext
    ((mem_concat.1 hp).2.2.symm.trans (e.2.2.1.trans (mem_concat.1 hq).2.2)) e.2.1 e.2.2.2.2.1)

theorem graphClass_eq_pairLetter : graphClass k G H =
    signGyration k (cycles (concat G H)) (fun x s => pairLetter (x s)) fun x s => pairLetter (regroup x s) := by
  have r := recodes_regroup G H
  have names := reads_reading (G := concat G H) label_injective.injOn
  have before (j : ℕ) : Reads j (cycles (concat G H) j) fun x s => pairLetter (x s) := reads_cycles (fun _ _ => rfl)
    (fun _ hx _ hy e => funext fun s => pairLetter_injOn (hx s).1 (hy s).1 (congrFun e s)) j
  have after (j : ℕ) : Reads j (cycles (concat G H) j) fun x s => pairLetter (regroup x s) :=
    reads_cycles (fun i x => by rw [r.map_shift]; rfl) (fun _ hx _ hy e => r.bij.injOn hx hy <| funext fun s =>
      pairLetter_injOn (r.bij.mapsTo hx s).1 (r.bij.mapsTo hy s).1 (congrFun e s)) j
  have first : signGyration k (cycles (concat G H)) (reading name) (fun x s => pairLetter (x s)) = 0 :=
    signGyration_letters pairLetter_injOn
  have last : signGyration k (cycles (concat G H)) (reading name ∘ regroup) (fun x s => pairLetter (regroup x s)) = 0 :=
    (signGyration_bijOn (Q := cycles (concat H G)) (f' := reading name) (g' := fun y s => pairLetter (y s)) regroup
      (fun j _ => r.bijOn_cycles j) (fun _ _ _ => rfl) fun _ _ _ => rfl).trans
      (signGyration_letters (G := concat H G) (rest := fun p => [tgt p.1, name p.1, name p.2]) pairLetter_injOn)
  have one := signGyration_add (k := k) names before after
  have other := signGyration_add (k := k) names r.reads after
  rw [first, zero_add] at one
  rw [last, add_zero] at other
  exact other.trans one.symm

/-! ## Orbits of lengths 1 and 2 -/

theorem sum_cycles_one [DecidableEq E] (φ : E → M) :
    ∑ x ∈ cycles G 1, φ (x 0) = ∑ p ∈ G, if tgt p = src p then φ p else 0 := by
  rw [← sum_filter]
  refine sum_nbij (· 0) (fun x hx => ?_) (fun x hx y hy e => ?_) (fun p hp => ?_) fun _ _ => rfl
  · obtain ⟨path, period⟩ := mem_cycles.1 hx
    exact mem_filter.2 ⟨(path 0).1, (path 0).2.trans (congrArg src (congrFun period.self 0))⟩
  · exact (mem_cycles.1 hx).2.eq_of_forall_lt (mem_cycles.1 hy).2 fun s hs => by
      obtain rfl : s = 0 := by omega
      exact e
  · exact ⟨fun _ => p, mem_cycles.2 ⟨fun _ => mem_filter.1 hp,
      .of_fixed one_pos fun i => iff_of_true rfl (by simp)⟩, rfl⟩

theorem sum_cycles_two [DecidableEq E] (φ : E → E → M) : ∑ x ∈ cycles G 2, φ (x 0) (x 1) =
    ∑ p ∈ G, ∑ q ∈ G, if (tgt p = src q ∧ tgt q = src p) ∧ p ≠ q then φ p q else 0 := by
  rw [← sum_product', ← sum_filter]
  refine sum_nbij (fun x => (x 0, x 1)) (fun x hx => ?_) (fun x hx y hy e => ?_) ?_ fun _ _ => rfl
  · obtain ⟨path, period⟩ := mem_cycles.1 hx
    have back : x 2 = x 0 := congrFun period.self 0
    refine mem_filter.2 ⟨mem_product.2 ⟨(path 0).1, (path 1).1⟩, ⟨(path 0).2, (path 1).2.trans (congrArg src back)⟩,
      fun e : x 0 = x 1 => ?_⟩
    refine absurd ((period.fixed 1).1 ((period.shift 1).eq_of_forall_lt period fun s hs => ?_)) (by decide)
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    exacts [e.symm, back.trans e]
  · exact (mem_cycles.1 hx).2.eq_of_forall_lt (mem_cycles.1 hy).2 fun s hs => by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      exacts [congrArg Prod.fst e, congrArg Prod.snd e]
  · rintro ⟨p, q⟩ h
    obtain ⟨mem, ⟨pq, qp⟩, ne⟩ := mem_filter.1 h
    obtain ⟨hp, hq⟩ := mem_product.1 mem
    refine ⟨fun s => if s % 2 = 0 then p else q, mem_cycles.2 ⟨fun s => ?_, .of_fixed two_pos fun i => ?_⟩, rfl⟩
    · by_cases even : s % 2 = 0
      · simp only [ite_eq_left even, ite_eq_right (show ¬ (s + 1) % 2 = 0 by omega)]; exact ⟨hp, pq⟩
      · simp only [ite_eq_right even, ite_eq_left (show (s + 1) % 2 = 0 by omega)]; exact ⟨hq, qp⟩
    · refine ⟨fun e => by_contra fun odd => ne ?_, fun even => funext fun s => if_congr (by omega) rfl rfl⟩
      simpa [show ¬ 2 ∣ i from odd] using (congrFun e 0).symm

section
variable {L : Type} [LinearOrder L] {y : ℤ → L}

theorem start_one (y : ℤ → L) : start 1 y = 0 := Nat.lt_one_iff.1 (start_spec one_pos y).1

theorem necklace_one (y : ℤ → L) : necklace 1 y = [y 0] := by simp [necklace, start_one, word]

theorem start_two (h : y 2 = y 0) : start 2 y = if y 1 < y 0 then 1 else 0 := by
  have lt := (start_spec two_pos y).1
  have zero : start 2 y = 0 ↔ ¬ y 1 < y 0 := by
    simp [start, word, List.range_succ, List.findIdx_cons, h, List.cons_lt_cons_iff, one_add_one_eq_two]
    grind
  split_ifs with c
  · have := mt zero.1 (not_not.2 c); omega
  · exact zero.2 c

end

/-- The number modulo 2 as a count of pairs of edges of GH. -/
theorem graphClass_two : graphClass 2 G H = ∑ p ∈ concat G H, ∑ q ∈ concat G H,
    ((if (tgt p = src q ∧ tgt q = src p) ∧ pairLetter p < pairLetter q ∧
        pairLetter (q.2, p.1) < pairLetter (p.2, q.1) then 1 else 0) +
      if (tgt p = src p ∧ tgt q = src q) ∧ pairLetter p < pairLetter q ∧
        pairLetter (q.2, q.1) < pairLetter (p.2, p.1) then 1 else 0) := by
  classical
  have zero : halfTurns 0 2 = 0 := by simp [halfTurns]
  have one : halfTurns 1 2 = 1 := ite_eq_left ⟨0, rfl⟩
  rw [graphClass_eq_pairLetter, signGyration, show 2 / 2 + 1 = 1 + 1 from rfl, sum_range_succ, sum_range_one,
    sign_eq_zero fun _ => zero, zero_add, one]
  simp only [sum_add_distrib]
  refine congrArg₂ _ ?_ ?_
  · rw [gyration, bases, sum_filter]
    refine (sum_congr rfl fun x hx => ?_).trans ((sum_cycles_two fun p q => if ¬ pairLetter q < pairLetter p then
      if pairLetter (q.2, p.1) < pairLetter (p.2, q.1) then (1 : ZMod 2) else 0 else 0).trans
      (sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_))
    · have period := (mem_cycles.1 hx).2
      have back : x 2 = x 0 := congrFun period.self 0
      have back' : x 3 = x 1 := congrFun period.self 1
      rw [start_two (congrArg pairLetter back), start_two (y := fun s => pairLetter (regroup x s))
        (by simp only [regroup]; rw [back]; exact congrArg (fun e : E × F => pairLetter ((x 0).2, e.1)) back')]
      simp only [regroup, one_add_one_eq_two, zero_add, back]
      split_ifs <;> simp_all
    · have : p ≠ q ∧ ¬ pairLetter q < pairLetter p ↔ pairLetter p < pairLetter q :=
        ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) fun e => h.1 (pairLetter_injOn hp hq e),
          fun h => ⟨by rintro rfl; exact lt_irrefl _ h, lt_asymm h⟩⟩
      simp only [← this, ← ite_and, and_assoc]
  · have loop {x} (hx : x ∈ cycles (concat G H) 1) : regroup x 0 = ((x 0).2, (x 0).1) :=
      congrArg (fun e : E × F => ((x 0).2, e.1)) (congrFun (mem_cycles.1 hx).2.self 0)
    rw [sign_eq, bases, filter_true_of_mem fun _ _ => start_one _]
    simp only [necklace_one]
    refine (sum_congr rfl fun x hx => ?_).trans ((sum_cycles_one fun p => ∑ q ∈ concat G H, if tgt q = src q then
      if pairLetter p < pairLetter q ∧ pairLetter (q.2, q.1) < pairLetter (p.2, p.1) then (1 : ZMod 2) else 0
      else 0).trans (sum_congr rfl fun p _ => ?_))
    · rw [← sum_cycles_one]
      exact sum_congr rfl fun y hy => by simp [loop hx, loop hy, List.cons_lt_cons_iff]
    · by_cases h : tgt p = src p <;> simp [h, ite_and]

/-! ## Counting by vertices -/

theorem sum_pairs_lt (r : ℕ) : ∑ i ∈ range r, ∑ j ∈ range r, (if i < j then 1 else 0 : ZMod 2) = r.choose 2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sum_range_succ, sum_add_distrib, ih, lt_irrefl, ite_false, add_zero]
    rw [sum_congr rfl fun i hi => ite_eq_left (mem_range.1 hi),
      sum_eq_zero fun i hi => ite_eq_right (lt_asymm (mem_range.1 hi))]
    simp [Nat.choose_succ_succ, add_comm]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {a : ι ↪ ℕ} {b : κ ↪ ℕ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_graph (R : Matrix ι κ ℕ) (φ : Edge ℕ → M) :
    ∑ e ∈ graph a b R, φ e = ∑ i, ∑ j, ∑ n ∈ range (R i j), φ ⟨a i, b j, n⟩ := by
  classical
  rw [graph, sum_image, sum_sigma, Fintype.sum_prod_type]
  rintro ⟨⟨i, j⟩, n⟩ - ⟨⟨i', j'⟩, n'⟩ - h
  simp_all

omit [DecidableEq ι] in
/-- An edge of RS has three vertices and two names. -/
theorem sum_concat_graph (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) (φ : Edge ℕ × Edge ℕ → M) :
    ∑ p ∈ concat (graph a b R) (graph b a S), φ p = ∑ t : ι × κ × ι,
      ∑ u ∈ range (R t.1 t.2.1) ×ˢ range (S t.2.1 t.2.2), φ (⟨a t.1, b t.2.1, u.1⟩, ⟨b t.2.1, a t.2.2, u.2⟩) := by
  rw [concat, sum_filter, sum_product, sum_graph]
  simp only [Fintype.sum_prod_type, sum_product, sum_graph]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_eq_single j fun l ne => by simp [src, tgt, ne.symm]]
  simp [src, tgt]

/-- **Formula (11.2) for non-negative matrices**, when `a` and `b` number the vertices. -/
theorem natClass_two (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) : natClass 2 a b R S =
    ∑ i, ∑ j, ∑ k, ∑ l, (if a i < a j ∧ b l < b k then (R i k * S k i * R j l * S l j : ZMod 2) else 0) +
    ∑ i, ∑ j, ∑ k, ∑ l, (if a i < a j ∧ b l ≤ b k then (R i k * S k j * R j l * S l i : ZMod 2) else 0) +
    ∑ i, ∑ k, ((R i k).choose 2 * S k i ^ 2 : ZMod 2) := by
  -- The last sum counts the pairs of edges with the same three vertices. They belong to either count.
  have square (r s : ℕ) : ∑ u ∈ range r ×ˢ range s, ∑ v ∈ range r ×ˢ range s,
      ((if u.1 < v.1 ∧ v.2 ≤ u.2 then 1 else 0 : ZMod 2) + if u.1 < v.1 ∧ v.2 < u.2 then 1 else 0) =
      r.choose 2 * s ^ 2 := by
    have swap : ∑ i ∈ range s, ∑ j ∈ range s, (if j < i then 1 else 0 : ZMod 2) =
        ∑ i ∈ range s, ∑ j ∈ range s, if i < j then 1 else 0 := sum_comm
    have count : ∑ i ∈ range s, ∑ j ∈ range s, ((if j ≤ i then 1 else 0 : ZMod 2) + if j < i then 1 else 0) =
        s ^ 2 := by
      simp only [sum_add_distrib, swap]
      simp only [← sum_add_distrib]
      rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => show _ = (1 : ZMod 2) by split_ifs <;> first | omega | simp]
      simp [sq]
    rw [← sum_pairs_lt, ← count]
    simp only [sum_product, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
    by_cases h : i < i' <;> simp [h]
  have cell (i j i' j' : ι) (k l : κ) :
      ∑ u ∈ range (R i k) ×ˢ range (S k j), ∑ v ∈ range (R i' l) ×ˢ range (S l j'),
        ((if (a j = a i' ∧ a j' = a i) ∧ [a i, a j, b k, u.1, u.2] < [a i', a j', b l, v.1, v.2] ∧
            [b l, b k, a j', v.2, u.1] < [b k, b l, a j, u.2, v.1] then 1 else 0 : ZMod 2) +
          if (a j = a i ∧ a j' = a i') ∧ [a i, a j, b k, u.1, u.2] < [a i', a j', b l, v.1, v.2] ∧
            [b l, b l, a j', v.2, v.1] < [b k, b k, a j, u.2, u.1] then 1 else 0) =
      (if j = i ∧ j' = i' then if a i < a i' ∧ b l < b k then (R i k * S k i * R i' l * S l i' : ZMod 2) else 0
        else 0) +
      (if j = i' ∧ j' = i then if a i < a j ∧ b l ≤ b k then (R i k * S k j * R j l * S l i : ZMod 2) else 0 else 0) +
      if j = i ∧ i' = i ∧ l = k ∧ j' = i then ((R i k).choose 2 * S k i ^ 2 : ZMod 2) else 0 := by
    by_cases same : j = i ∧ i' = i ∧ l = k ∧ j' = i
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := same
      simp only [lt_irrefl, false_and, ite_false, and_self, ite_true, zero_add, ← square, List.cons_lt_cons_iff, true_and,
        false_or, List.lt_irrefl, and_false, or_false]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
        congrArg₂ _ (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl)
    rw [ite_eq_right same, add_zero, add_comm]
    simp only [← a.injective.eq_iff, ← b.injective.eq_iff] at same
    simp only [sum_add_distrib]
    refine congrArg₂ _ ?_ ?_
    · rw [sum_congr rfl fun u _ => sum_congr rfl fun v _ => if_congr
        (Q := (a j = a i' ∧ a j' = a i) ∧ a i < a j ∧ b l ≤ b k)
        (by simp only [List.cons_lt_cons_iff, List.lt_irrefl]; omega) rfl rfl, ← ite_and]
      simp only [a.injective.eq_iff]
      split_ifs with h
      · obtain ⟨⟨rfl, rfl⟩, -⟩ := h
        simp [mul_assoc]
      · simp
    · rw [sum_congr rfl fun u _ => sum_congr rfl fun v _ => if_congr
        (Q := (a j = a i ∧ a j' = a i') ∧ a i < a i' ∧ b l < b k)
        (by simp only [List.cons_lt_cons_iff, List.lt_irrefl]; omega) rfl rfl, ← ite_and]
      simp only [a.injective.eq_iff]
      split_ifs with h
      · obtain ⟨⟨rfl, rfl⟩, -⟩ := h
        simp [mul_assoc]
      · simp
  rw [natClass, graphClass_two]
  simp only [sum_concat_graph]
  rw [sum_congr rfl fun t _ => sum_comm.trans
    (sum_congr rfl fun t' _ => cell t.1 t.2.2 t'.1 t'.2.2 t.2.1 t'.2.1)]
  simp only [sum_add_distrib, Fintype.sum_prod_type]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_))
    (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
  · refine Eq.trans (sum_congr rfl fun k _ => ?_) sum_comm
    rw [Fintype.sum_eq_single i fun j ne => by simp [ne]]
    simp
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_eq_single j fun i' ne => by simp [ne.symm]]
    simp
  · rw [Fintype.sum_eq_single i fun j ne => by simp [ne], Fintype.sum_eq_single i fun j ne => by simp [ne],
      Fintype.sum_eq_single k fun j ne => by simp [ne]]
    simp

/-- **Formula (11.2)**, for integer matrices with numbered rows and columns. -/
theorem stepClass_two {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℤ) (S : Matrix (Fin m) (Fin n) ℤ) :
    stepClass (number _) (number _) R S 2 =
      ((∑ i, ∑ j, ∑ k, ∑ l, (if i < j ∧ l < k then R i k * S k i * R j l * S l j else 0) +
        ∑ i, ∑ j, ∑ k, ∑ l, (if i < j ∧ l ≤ k then R i k * S k j * R j l * S l i else 0) +
        ∑ i, ∑ k, R i k * (R i k - 1) / 2 * S k i ^ 2 : ℤ) : ZMod 2) := by
  have entry (x : ℤ) : (((x % (2 ^ 2 : ℕ)).toNat : ℕ) : ZMod 2) = x := by
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff']; omega
  have binomial (x : ℤ) : (((x % (2 ^ 2 : ℕ)).toNat.choose 2 : ℕ) : ZMod 2) = (x * (x - 1) / 2 : ℤ) := by
    obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℤ, x = r + 4 * q ∧ (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) := ⟨x / 4, x % 4, by omega⟩
    rw [show (r + 4 * q) * (r + 4 * q - 1) = r * (r - 1) + 2 * (2 * (4 * q ^ 2 + 2 * q * r - q)) by ring,
      Int.add_mul_ediv_left _ _ two_ne_zero, show (r + 4 * q) % (2 ^ 2 : ℕ) = r by omega, ← Int.cast_natCast,
      ZMod.intCast_eq_intCast_iff', Nat.cast_ofNat, Int.add_mul_emod_self_left]
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  simp only [stepClass, natClass_two, number_fin, reduce, Matrix.map_apply, entry, binomial, Fin.val_fin_lt,
    Fin.val_fin_le, Int.cast_add, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero, Int.cast_pow]

end ShiftConjugacy.SignGyration
