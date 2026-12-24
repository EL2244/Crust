import CollisionNP.Attackers.Imitation
import Shared.LinearAlgebra.Estimates

/-!
# Sam finds collisions and multicollisions

If a circuit compresses by a factor `c`, then a uniform input has a fiber of `c` or more points with probability at least
`1 / c`, and `c²` samples from such a fiber show `c` distinct points with probability at least `1 / 2`. (The paper takes
`2 c²` samples and bounds the waiting time; we follow the number of points still missing.) A batch of such trials almost
never fails. Collisions of circuits, collisions of a hash family and the problems of PWPP all reduce to this problem.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

variable {n m c : ℕ}

/-- An event of probability `1 / N` is missed in `N t` independent trials with probability at most `2 ^ -t`. -/
theorem one_sub_inv_pow_mul_le {N : ℕ} (pos : 0 < N) (t : ℕ) : (1 - 1 / N : ℝ) ^ (N * t) ≤ 1 / 2 ^ t := by
  have one_le : (1 : ℝ) ≤ N := by exact_mod_cast pos
  have le_one : (1 / N : ℝ) ≤ 1 := (div_le_one (by linarith)).2 one_le
  have half : (1 - 1 / N : ℝ) ^ N ≤ 1 / 2 := (Real.one_sub_pow_le_inv (by positivity) le_one N).trans <| by
    rw [mul_one_div_cancel (Nat.cast_ne_zero.2 pos.ne')]
    norm_num
  rw [pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 le_one) N) half t

/-! ## Collecting distinct points -/

section
variable {X : Type} [DecidableEq X] {s : Finset X} (hs : s.Nonempty)

/-- One more sample reduces the expected number of points still missing by a factor `1 - 1 / c`. -/
theorem ex_missing_insert (pos : 0 < c) (large : c ≤ #s) (U : Finset X) :
    ((unifOn s hs).ex fun x => (c - #(insert x U) : ℕ)) ≤ (1 - 1 / c) * (c - #U : ℕ) := by
  obtain done | few := le_or_gt c #U
  · simp [Nat.sub_eq_zero_of_le done, Nat.sub_eq_zero_of_le (done.trans (card_le_card (subset_insert _ U)))]
  have c_pos : (0 : ℝ) < c := by exact_mod_cast pos
  have old : (unifOn s hs).pr (· ∈ U) ≤ #U / c := by
    rw [pr_unifOn]
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (card_le_card fun x h => (mem_filter.1 h).2)) c_pos
      (Nat.cast_le.2 large)
  have missing (x : X) : ((c - #(insert x U) : ℕ) : ℝ) = c - #U - 1 + if x ∈ U then 1 else 0 := by
    rw [Nat.cast_sub ((card_insert_le x U).trans few)]
    by_cases h : x ∈ U <;> simp [h, sub_add_eq_sub_sub]
  simp only [missing]
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, Nat.cast_sub few.le]
  exact (add_le_add le_rfl old).trans_eq (by field_simp; ring)

theorem ex_missing_le (pos : 0 < c) (large : c ≤ #s) (w : ℕ) :
    (((unifOn s hs).iid (Fin w)).ex fun xs => (c - #(List.ofFn xs).toFinset : ℕ)) ≤ (1 - 1 / c) ^ w * c := by
  have factor : (0 : ℝ) ≤ 1 - 1 / c := sub_nonneg.2 ((div_le_one (by exact_mod_cast pos)).2 (by exact_mod_cast pos))
  induction w with
  | zero => simp
  | succ w ih =>
    simp only [Law.iid, Law.pi_finCons (n := w), Law.ex_bind, Law.ex_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.toFinset_cons]
    rw [Law.ex_comm, pow_succ', mul_assoc]
    refine (Law.ex_mono _ fun xs => ex_missing_insert hs pos large _).trans ?_
    rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left ih factor

/-- Among `c²` samples from a set of at least `c` points, there are probably `c` distinct ones. -/
theorem half_le_pr_distinct (pos : 0 < c) (large : c ≤ #s) :
    1 / 2 ≤ ((unifOn s hs).iid (Fin (c * c))).pr fun xs => c ≤ #(List.ofFn xs).toFinset := by
  have double : (2 * c : ℝ) ≤ 2 ^ c := by exact_mod_cast Nat.mul_le_pow (a := 2) (by decide) c
  have rare : (((unifOn s hs).iid (Fin (c * c))).pr fun xs => ¬c ≤ #(List.ofFn xs).toFinset) ≤ 1 / 2 := calc
    _ ≤ (1 - 1 / c : ℝ) ^ (c * c) * c := le_trans
      (Law.pr_le_ex _ (fun _ => Nat.cast_nonneg _) fun xs h => Nat.one_le_cast.2 (by omega)) (ex_missing_le hs pos large _)
    _ ≤ 1 / 2 ^ c * c := mul_le_mul_of_nonneg_right (one_sub_inv_pow_mul_le pos c) (Nat.cast_nonneg c)
    _ ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
  rw [Law.pr_not] at rare
  linarith

end

/-! ## One trial -/

/-- The fibers with fewer than `c` points cover at most `(c - 1) 2 ^ m` inputs. -/
theorem le_pr_large_fiber (f : Str n → Str m) (pos : 0 < c) (compresses : c * 2 ^ m ≤ 2 ^ n) :
    1 / c ≤ (unif (Str n)).pr fun x => c ≤ #{x' | f x' = f x} := by
  have cover : #{x : Str n | ¬c ≤ #{x' | f x' = f x}} ≤ (c - 1) * #(univ : Finset (Str m)) := by
    refine card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _) _ fun y _ => not_lt.1 fun many => ?_
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.zero_lt_of_lt many)
    obtain ⟨small, rfl⟩ := mem_filter.1 hx
    exact (mem_filter.1 small).2 ((Nat.le_of_pred_lt many).trans (card_le_card (filter_subset_filter _ (subset_univ _))))
  have total := card_filter_add_card_filter_not (s := univ) fun x : Str n => c ≤ #{x' | f x' = f x}
  rw [card_univ, card_strings] at cover total
  rw [pr_unif, card_strings, div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)]
  generalize #{x : Str n | c ≤ #{x' | f x' = f x}} = large at total ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  rw [Nat.add_sub_cancel] at cover
  have := Nat.mul_le_mul_left k (show 2 ^ m ≤ large by linarith)
  exact_mod_cast show 1 * 2 ^ n ≤ large * (k + 1) by linarith

/-- A trial asks Sam for `c²` more points of the fiber of a uniform input. -/
def trial (C : Netlist (Fin n) (Fin m)) (c : ℕ) : Law Answer := Sam ⟨n, m, c * c, fun _ => C⟩

variable {C : Netlist (Fin n) (Fin m)}

/-- A trial shows `c` distinct points with probability at least `1 / (2 c)`. -/
theorem le_pr_trial (pos : 0 < c) (compresses : c * 2 ^ m ≤ 2 ^ n) :
    1 / (2 * c : ℕ) ≤ (trial C c).pr fun a => c ≤ #a.toFinset := calc
  _ = 1 / (c : ℝ) * (1 / 2) := by push_cast; ring
  _ ≤ ((unif (Str n)).pr fun x => c ≤ #{x' | C.run x' = C.run x}) * (1 / 2) :=
    mul_le_mul_of_nonneg_right (le_pr_large_fiber C.run pos compresses) (by norm_num)
  _ = (unif (Str n)).ex fun x => if c ≤ #{x' | C.run x' = C.run x} then 1 / 2 else 0 := by
    rw [Law.ex_ite, mul_zero, add_zero]
  _ ≤ (unif (Str n)).ex fun x =>
      ((sibling C.run x).iid (Fin (c * c))).pr fun xs => c ≤ #(answer (x :: List.ofFn xs)).toFinset := by
    refine Law.ex_mono _ fun x => ?_
    split_ifs with large
    · refine (half_le_pr_distinct _ pos large).trans (Law.pr_mono _ fun xs h => h.trans ?_)
      exact card_le_card_of_injOn List.ofFn (fun y hy => List.mem_toFinset.2 <|
        List.mem_map_of_mem (List.mem_cons_of_mem x (List.mem_toFinset.1 hy))) List.ofFn_injective.injOn
    · exact Law.pr_nonneg _ _

/-- Any distinct points that a trial shows form a multicollision. -/
theorem isCollision_of_subset_trial {a points : Answer} (h : a ∈ (trial C c).support) (sub : points ⊆ a)
    (distinct : points.Nodup) : IsCollision C.run points.length points := by
  obtain ⟨x, xs, rfl, siblings⟩ := exists_of_mem_support_sam h
  obtain ⟨ys, rfl⟩ : points ∈ Set.range (answer (n := n)) :=
    (Set.range_list_map _).ge fun _ hp => (List.mem_map.1 (sub hp)).imp fun _ => And.right
  have among : ys ⊆ x :: List.ofFn xs := (List.map_subset_iff _ List.ofFn_injective).1 sub
  have same : ∀ y ∈ x :: List.ofFn xs, C.run y = C.run x := by simpa using siblings
  exact ⟨ys, rfl, by simp [answer], distinct.of_map _, C.run x, fun y hy => same y (among hy)⟩

/-! ## Many trials -/

/-- Take `c` distinct points from the first trial that shows so many. -/
def firstSuccess (c : ℕ) (trials : List Answer) : Answer :=
  (trials.find? fun a => c ≤ #a.toFinset).elim [] fun a => (sorted a.toFinset).take c

theorem pr_firstSuccess_fails (pos : 0 < c) (compresses : c * 2 ^ m ≤ 2 ^ n) (t : ℕ) :
    (((trial C c).iid (Fin (2 * c * t))).pr fun as => ¬IsCollision C.run c (firstSuccess c (List.ofFn as))) ≤
      1 / 2 ^ t := calc
  _ ≤ ((trial C c).iid (Fin (2 * c * t))).pr fun as => ∀ i, ¬c ≤ #(as i).toFinset := by
    refine Law.pr_mono_support _ fun as possible fails i => ?_
    cases found : (List.ofFn as).find? fun a => c ≤ #a.toFinset with
    | none => simpa using List.find?_eq_none.1 found (as i) (by simp)
    | some a =>
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some found)
      have enough : c ≤ #(as j).toFinset := by simpa using List.find?_some found
      have collides := isCollision_of_subset_trial (points := (sorted (as j).toFinset).take c)
        (Law.mem_support_pi.1 possible j) (fun p hp => by simpa using List.mem_of_mem_take hp)
        ((nodup_sorted _).sublist (List.take_sublist _ _))
      exact (fails (by simpa [firstSuccess, found, enough] using collides)).elim
  _ = ((trial C c).pr fun a => ¬c ≤ #a.toFinset) ^ (2 * c * t) := by
    rw [Law.pr_iid_forall (trial C c) fun a => ¬c ≤ #a.toFinset, Fintype.card_fin]
  _ ≤ (1 - 1 / (2 * c : ℕ)) ^ (2 * c * t) :=
    pow_le_pow_left₀ (Law.pr_nonneg _ _) ((Law.pr_not _ _).trans_le (sub_le_sub_left (le_pr_trial pos compresses) 1)) _
  _ ≤ 1 / 2 ^ t := one_sub_inv_pow_mul_le (by omega) t

/-! ## The search problems -/

/-- What a multicollision finder may answer. -/
def Multicollision : Circ × ℕ → Answer → Prop
  | (⟨n, m, C⟩, c), a => if 2 ≤ c ∧ c * 2 ^ m ≤ 2 ^ n then IsCollision C.run c a else a = []

/-- What a collision finder may answer. -/
def Collision : Circ → Answer → Prop
  | ⟨n, m, C⟩, a => if m < n then IsCollision C.run 2 a else a = []

theorem isMulticollisionFinder_eq : IsMulticollisionFinder = fun O => ∀ q, Multicollision q (O q) :=
  funext fun _ => propext ⟨fun h (⟨n, m, C⟩, c) => h n m C c, fun h n m C c => h (⟨n, m, C⟩, c)⟩

theorem isCollisionFinder_eq : IsCollisionFinder = fun O => ∀ q, Collision q (O q) :=
  funext fun _ => propext ⟨fun h ⟨n, m, C⟩ => h n m C, fun h n m C => h ⟨n, m, C⟩⟩

theorem samSolves_multicollision : SamSolves Multicollision := by
  have trials : Drawable enc fun p : (Circ × ℕ) × ℕ => (trial p.1.1.2.2 p.1.2).iid (Fin (2 * p.1.2 * p.2)) :=
    .pi (μ := fun (p : (Circ × ℕ) × ℕ) _ => trial p.1.1.2.2 p.1.2) (drawable_sam (by polytime)) (by polytime)
  refine ⟨_, trials.map (f := fun p as =>
    if 2 ≤ p.1.2 ∧ p.1.2 * 2 ^ p.1.1.2.1 ≤ 2 ^ p.1.1.1 then firstSuccess p.1.2 (List.ofFn as) else []) (by polytime), ?_⟩
  rintro ⟨⟨n, m, C⟩, c⟩ t
  by_cases valid : 2 ≤ c ∧ c * 2 ^ m ≤ 2 ^ n
  · simpa only [Multicollision, Law.pr_map, ite_eq_left valid] using pr_firstSuccess_fails (by omega) valid.2 t
  · simp [Multicollision, ite_eq_right valid, Law.pr_pure]

theorem samSolves_collision : SamSolves Collision :=
  samSolves_multicollision.of_reduction (·, 2) (·.2) (by polytime) (by polytime) fun ⟨n, m, C⟩ a h => by
    have compresses : 2 * 2 ^ m ≤ 2 ^ n ↔ m < n := by rw [← pow_succ']; exact Nat.pow_le_pow_iff_right Nat.one_lt_two
    simpa only [Multicollision, Collision, compresses, le_refl, true_and] using h

theorem HashFamily.samSolves_multicollision {K : Type} [Coded K] (H : HashFamily K) {c : K → ℕ} (hc : PolyTime c)
    (compresses : ∀ k, 2 ≤ c k ∧ c k * 2 ^ H.outputs k ≤ 2 ^ H.inputs k) :
    SamSolves fun k => IsCollision (H.hash k) (c k) := by
  obtain ⟨C, hC, computes⟩ := H.exists_circuit
  exact CollisionNP.samSolves_multicollision.of_reduction (fun k => (⟨_, _, C k⟩, c k)) (·.2) (hC.pair hc.ptime).polyTime
    (by polytime) fun k a h => by simpa only [Multicollision, ite_eq_left (compresses k), computes] using h

theorem HashFamily.samSolves {K : Type} [Coded K] (H : HashFamily K) : SamSolves fun k => IsCollision (H.hash k) 2 :=
  H.samSolves_multicollision (c := fun _ => 2) (by polytime) fun k =>
    ⟨le_rfl, (pow_succ' 2 _).ge.trans (Nat.pow_le_pow_right Nat.two_pos (H.compresses k))⟩

theorem InPWPP.samSolves {Solution : List Bool → List Bool → Prop} (h : InPWPP Solution) : SamSolves Solution := by
  obtain ⟨circuit, extract, hcircuit, hextract, correct⟩ := h
  refine samSolves_collision.of_reduction circuit extract hcircuit hextract fun x a h => ?_
  obtain ⟨compresses, solves⟩ := correct x _ _ (circuit x).2.2 rfl
  exact solves a (by simpa only [Collision, ite_eq_left compresses] using h)

end CollisionNP
