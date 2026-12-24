import Vrf.Math.Edges.Statement
import Common.Tools.StatDistBind
import Common.Tools.Mean
/-! # The walk: where it can end, by what law, and how it depends on the laws of its steps -/
noncomputable section
namespace Vrf.Math.Edges
open Classical Finset Common Function
open scoped ENNReal
variable {G : Type} [AddCommGroup G] {T : ℕ}

theorem fold_cons (v : Fin T → G) (K bits) (s : Option G) (j : Fin T) (l : List (Fin T)) :
    (j :: l).foldlM (move v K bits) s = (move v K bits s j).bind fun s' => l.foldlM (move v K bits) s' := rfl
theorem fold_nil (v : Fin T → G) (K bits) (s : Option G) :
    ([] : List (Fin T)).foldlM (move v K bits) s = PMF.pure s := rfl

theorem reach_list (v : Fin T → G) (K bits) (y' : G) : ∀ (l : List (Fin T)), l.Nodup → ∀ s,
    some y' ∈ (l.foldlM (move v K bits) s).support → ∃ y, s = some y ∧
      ∃ γ : Fin T → SignType, y' = y + ∑ j, (γ j : ℤ) • v j ∧ ∀ j, γ j ≠ 0 ↔ j ∈ l ∧ bits j = true
  | [], _, s, h => by
    rw [fold_nil, PMF.support_pure] at h
    exact ⟨y', h.symm, fun _ => 0, by simp, by simp⟩
  | j :: l, hl, s, h => by
    rw [fold_cons, PMF.mem_support_bind_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨y1, rfl, γ, e, hγ⟩ := reach_list v K bits y' l hl s1 h2
    have z : γ j = 0 := by by_contra c; exact hj ((hγ j).1 c).1
    cases s with
    | none => simp [move, pure, PMF.support_pure] at h1
    | some y =>
      refine ⟨y, rfl, ?_⟩
      by_cases b : bits j = true
      · simp only [move, b, if_true, PMF.support_map, Set.mem_image] at h1
        obtain ⟨γ0, -, h1⟩ := h1
        split_ifs at h1 with h0
        obtain rfl := Option.some.inj h1
        refine ⟨fun i => if i = j then γ0 else γ i, ?_, fun i => ?_⟩
        · have : ∀ i, (((if i = j then γ0 else γ i : SignType)) : ℤ) • v i =
              (if i = j then (γ0 : ℤ) • v j else 0) + (γ i : ℤ) • v i := fun i => by
            split_ifs with hi
            · subst hi; simp [z]
            · simp
          rw [e, sum_congr rfl fun i _ => this i, sum_add_distrib, add_assoc]; simp
        · by_cases hi : i = j
          · subst hi; simp [h0, b]
          · simp [hi, hγ]
      · simp only [move, b, pure, PMF.support_pure, Bool.false_eq_true, if_false, Set.mem_singleton_iff] at h1
        obtain rfl := Option.some.inj h1
        refine ⟨γ, e, fun i => ?_⟩
        by_cases hi : i = j
        · subst hi; simp [z, b]
        · simp [hi, hγ]

theorem reach : Reach := fun G _ T v K bits y y' h => by
  obtain ⟨y0, e, γ, h1, h2⟩ := reach_list v K bits y' _ (List.nodup_finRange T) _ h
  obtain rfl := Option.some.inj e
  exact ⟨γ, h1, by simpa using h2⟩

/-- From a start with even coordinates, the coefficients of the moves are nonzero exactly where the end is odd, and
these are the places of the bits 1. -/
theorem reach_odd (c : Fin T → G →+ ℤ) (v : Fin T → G) (hc : ∀ i j, c i (v j) = if i = j then 1 else 0) (K bits) {y y' : G}
    (even : ∀ j, Even (c j y)) (h : some y' ∈ (walk v K bits y).support) :
    ∃ γ : Fin T → SignType, y' = y + ∑ j, (γ j : ℤ) • v j ∧ (∀ j, γ j ≠ 0 ↔ Odd (c j y')) ∧
      ∀ j, bits j = true ↔ Odd (c j y') := by
  obtain ⟨γ, e, hγ⟩ := reach G T v K bits y y' h
  have o : ∀ j, γ j ≠ 0 ↔ Odd (c j y') := fun j => by
    have : c j y' = c j y + γ j := by rw [e]; simp [map_sum, hc]
    rw [this, Int.odd_add, iff_comm, ← Int.not_even_iff_odd]
    have := even j
    generalize γ j = g
    cases g <;> simp [this]
  exact ⟨γ, e, o, fun j => (hγ j).symm.trans (o j)⟩

theorem close_list (v : Fin T → G) (K K' bits) (δ : ℝ) (h : ∀ j y, statDist (K j y) (K' j y) ≤ δ) :
    ∀ (l : List (Fin T)) s, statDist (l.foldlM (move v K bits) s) (l.foldlM (move v K' bits) s) ≤ l.countP bits * δ
  | [], s => by simp
  | j :: l, s => by
    rw [fold_cons, fold_cons]
    refine (statDist_bind_le_add _ _ fun s' _ => close_list v K K' bits δ h l s').trans ?_
    have d : 0 ≤ δ := (statDist_nonneg _ _).trans (h j 0)
    by_cases b : bits j = true
    · have : statDist (move v K bits s j) (move v K' bits s j) ≤ δ := by
        cases s with
        | none => simpa [move] using d
        | some y => simp only [move, b, if_true]; exact (statDist_map _ _ _).trans (h j y)
      rw [List.countP_cons_of_pos b]; push_cast; linarith
    · have : move v K bits s j = move v K' bits s j := by cases s <;> simp [move, b]
      rw [List.countP_cons_of_neg b, this]; simp

theorem close : Close := fun G _ T v K K' δ bits y h => by
  have : (List.finRange T).countP bits = #{j | bits j = true} := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange T).filter _)]
    congr 1; ext; simp
  rw [← this]; exact close_list v K K' bits δ h _ _

/-- One coordinate of a uniform function may be drawn afresh. -/
theorem mean_redraw {C : Type} [Fintype C] [Nonempty C] (j : Fin T) (g : (Fin T → C) → ℝ≥0∞) :
    mean (unif (Fin T → C)) g = mean (unif C) fun a => mean (unif (Fin T → C)) fun u => g (update u j a) := by
  let f : C × (Fin T → C) → C × (Fin T → C) := fun p => (p.2 j, update p.2 j p.1)
  have i : Involutive f := fun p => by simp [f]
  rw [← mean_unif_prod fun p : C × (Fin T → C) => g (update p.2 j p.1)]
  have := mean_unif_equiv i.toPerm fun p => g p.2
  rw [mean_unif_prod fun p : C × (Fin T → C) => g p.2] at this
  exact (this.trans (mean_const (unif C) (mean (unif (Fin T → C)) g))).symm

theorem coins_list {C : Type} [Fintype C] [Nonempty C] (v : Fin T → G) (r : Fin T → G → C → SignType) (bits : Fin T → Bool) :
    ∀ (l : List (Fin T)), l.Nodup → ∀ y,
    ((unif (Fin T → C)).map fun u => l.foldlM (fun y j =>
      if bits j then (if r j y (u j) = 0 then none else some (y + (r j y (u j) : ℤ) • v j)) else some y) y) =
      l.foldlM (move v (fun j y => (unif C).map (r j y)) bits) (some y)
  | [], _, y => ext_mean fun g => by simp
  | j :: l, hl, y => ext_mean fun g => by
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    have ih := coins_list v r bits l hl
    have dead : ∀ l : List (Fin T), l.foldlM (move v (fun j y => (unif C).map (r j y)) bits) none = PMF.pure none := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [fold_cons]; simp [move, pure, ih]
    have same : ∀ (u : Fin T → C) a (l : List (Fin T)), j ∉ l → ∀ y, l.foldlM (fun y i => if bits i then
        (if r i y (update u j a i) = 0 then none else some (y + (r i y (update u j a i) : ℤ) • v i)) else some y) y =
        l.foldlM (fun y i => if bits i then (if r i y (u i) = 0 then none else some (y + (r i y (u i) : ℤ) • v i)) else some y) y := by
      intro u a l
      induction l with
      | nil => intros; rfl
      | cons i l ih =>
        intro h y
        rw [List.mem_cons, not_or] at h
        rw [List.foldlM_cons, List.foldlM_cons, update_of_ne (Ne.symm h.1)]
        congr 1; funext y; exact ih h.2 y
    rw [fold_cons, mean_map, mean_bind]
    by_cases b : bits j = true
    · rw [mean_redraw j]
      simp only [move, b, if_true, mean_map, List.foldlM_cons, update_self, same _ _ l hj]
      congr 1; funext a
      split_ifs with h0
      · simp [dead]
      · rw [← ih, mean_map]; rfl
    · simp only [move, b, List.foldlM_cons, Bool.false_eq_true, if_false, mean_pure']
      rw [← ih, mean_map]; rfl

theorem coins : Coins := fun _ _ T _ _ _ v r bits y => coins_list v r bits _ (List.nodup_finRange T) y

/-! ## The law of the end -/

theorem bind_move (v : Fin T → G) (K) {bits : Fin T → Bool} {j : Fin T} (b : bits j = true) (p : PMF (Option G)) (y : G) :
    (p.bind fun s => move v K bits s j) (some y) =
      p (some (y - v j)) * K j (y - v j) 1 + p (some (y + v j)) * K j (y + v j) (-1) := by
  have : ∀ s, p s * move v K bits s j (some y) =
      (if s = some (y - v j) then p (some (y - v j)) * K j (y - v j) 1 else 0) +
      (if s = some (y + v j) then p (some (y + v j)) * K j (y + v j) (-1) else 0) := fun s => by
    cases s with
    | none => simp [move, pure]
    | some x =>
      have e : move v K bits (some x) j (some y) =
          (if x = y - v j then K j x 1 else 0) + (if x = y + v j then K j x (-1) else 0) := by
        simp only [move, b, if_true, PMF.map_apply, tsum_fintype, show (univ : Finset SignType) = {1, -1, 0} by decide]
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
        simp [eq_sub_iff_add_eq, eq_comm (a := y), add_neg_eq_iff_eq_add]
      rw [e, mul_add]
      congr 1 <;> simp only [Option.some.injEq] <;> split_ifs with h <;> first | rw [mul_zero] | rw [h]
  rw [PMF.bind_apply, tsum_congr this, ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

theorem bind_stay (v : Fin T → G) (K) {bits : Fin T → Bool} {j : Fin T} (b : ¬ bits j = true) (p : PMF (Option G)) :
    (p.bind fun s => move v K bits s j) = p := by
  have : (fun s => move v K bits s j) = PMF.pure := funext fun s => by cases s <;> simp [move, b, pure]
  rw [this, PMF.bind_pure]

theorem option_ext {α : Type} {p q : PMF (Option α)} (h : ∀ a, p (some a) = q (some a)) : p = q := by
  ext s
  cases s with
  | some a => exact h a
  | none =>
    have k : ∀ r : PMF (Option α), (∀ a, r (some a) = q (some a)) →
        1 = r none + ∑' x : Option α, x.elim 0 fun a => q (some a) := fun r hr =>
      (r.tsum_coe.symm.trans (ENNReal.tsum_eq_add_tsum_ite none)).trans
        (congrArg _ (tsum_congr fun x => by cases x <;> simp [hr]))
    have hq := k q fun _ => rfl
    have t : (∑' x : Option α, x.elim 0 fun a => q (some a)) ≠ ⊤ := fun t => by simp [t] at hq
    exact (ENNReal.add_left_inj t).1 ((k p h).symm.trans hq)

namespace Space
variable (X : Space G T) {v : Fin T → G} {N μ : ℝ}

theorem ρ_pos (y : G) : 0 < X.ρ y := Real.exp_pos _
theorem summable_even : Summable fun y => if ∀ j, Even (X.c j y) then X.ρ y else 0 :=
  X.summable.of_nonneg_of_le (fun y => by split_ifs; exacts [(X.ρ_pos y).le, le_rfl])
    fun y => by split_ifs; exacts [le_rfl, (X.ρ_pos y).le]
theorem evenMass_pos : 0 < X.evenMass :=
  X.summable_even.tsum_pos (fun y => by split_ifs; exacts [(X.ρ_pos y).le, le_rfl]) 0 (by simpa using X.ρ_pos 0)
theorem start_apply (y : G) : X.start y = if ∀ j, Even (X.c j y) then .ofReal (X.ρ y / X.evenMass) else 0 := by
  have e : (∑' y, if ∀ j, Even (X.c j y) then ENNReal.ofReal (X.ρ y) else 0) = .ofReal X.evenMass := by
    rw [evenMass, ENNReal.ofReal_tsum_of_nonneg (fun y => by split_ifs; exacts [(X.ρ_pos y).le, le_rfl]) X.summable_even]
    exact tsum_congr fun y => by split_ifs <;> simp
  have z := X.evenMass_pos
  rw [start, dif_pos (by rw [e]; simpa using z), PMF.normalize_apply, e]
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos z, div_eq_mul_inv]
  · simp
theorem sub (x y z : G) : X.ip (x - y) z = X.ip x z - X.ip y z := by
  have := X.add (x - y) y z
  rw [sub_add_cancel] at this; linarith
theorem ρ_add (y w : G) : X.ρ (y + w) = X.ρ y * wt X.S (X.ip w w) (X.ip y w) 1 := by
  rw [ρ, ρ, wt, ← Real.exp_add, X.add, X.symm y, X.symm w, X.add, X.add, X.symm w y]; congr 1; push_cast; ring
theorem ρ_sub (y w : G) : X.ρ (y - w) = X.ρ y * wt X.S (X.ip w w) (X.ip y w) (-1) := by
  rw [ρ, ρ, wt, ← Real.exp_add, X.sub, X.symm y, X.symm w, X.sub, X.sub, X.symm w y]; congr 1; push_cast; ring

variable {X}
theorem Moves.one_le (hL : Line) (h : X.Moves v N μ) : 1 ≤ μ := by
  have := (hL X.S N N X.pos h.pos).2.2.2
  rw [if_neg (by simp)] at this
  exact this ▸ h.room N
theorem up_nonneg (hL : Line) {S N : ℝ} (s : 0 < S) (n : 0 < N) (I : ℝ) : 0 ≤ up S N I ∧ 0 ≤ down S N I := by
  obtain ⟨a, b, -⟩ := hL S N I s n
  unfold up down; split_ifs <;> exact ⟨‹_›, ‹_›⟩
theorem Moves.exact_apply (hL : Line) (h : X.Moves v N μ) (I : ℝ) :
    exact X.S N μ I 1 = .ofReal (up X.S N I / μ) ∧ exact X.S N μ I (-1) = .ofReal (down X.S N I / μ) := by
  have m : 0 < μ := one_pos.trans_le (h.one_le hL)
  obtain ⟨a, b⟩ := up_nonneg hL X.pos h.pos I
  have r : up X.S N I + down X.S N I ≤ μ := by have := h.room I; unfold up down; split_ifs <;> linarith
  rw [exact, three, dif_pos ⟨by positivity, by positivity, by rwa [← add_div, div_le_one m]⟩]
  exact ⟨rfl, rfl⟩

/-- The law of the state after the steps in `D`. -/
def After (X : Space G T) (μ : ℝ) (bits : Fin T → Bool) (D : Finset (Fin T)) (p : PMF (Option G)) : Prop := ∀ y,
  p (some y) = if ∀ i, Odd (X.c i y) ↔ i ∈ D ∧ bits i = true then
    .ofReal (X.ρ y / (μ ^ #{i ∈ D | bits i = true} * X.evenMass)) else 0

theorem After.step (hL : Line) (h : X.Moves v N μ) {bits D p} (a : X.After μ bits D p) {j} (hj : j ∉ D) :
    X.After μ bits (insert j D) (p.bind fun s => move v (fun j y => exact X.S N μ (X.ip y (v j))) bits s j) := fun y => by
  by_cases b : bits j = true
  · have m : 0 < μ := one_pos.trans_le (h.one_le hL)
    have z := X.evenMass_pos
    have c : ∀ w : G, (∀ i, X.c i w = if i = j then 1 else 0) ∨ (∀ i, X.c i w = if i = j then -1 else 0) →
        ((∀ i, Odd (X.c i (y + w)) ↔ i ∈ D ∧ bits i = true) ↔ ∀ i, Odd (X.c i y) ↔ i ∈ insert j D ∧ bits i = true) :=
      fun w hw => forall_congr' fun i => by
        by_cases e : i = j
        · subst e
          rcases hw with hw | hw <;> simp [hw, hj, b, Int.odd_add, parity_simps]
        · rcases hw with hw | hw <;> simp [hw, e]
    have c1 := c (v j) (.inl fun i => h.coord i j)
    have c2 := c (-v j) (.inr fun i => by rw [map_neg, h.coord]; split_ifs <;> simp)
    rw [← sub_eq_add_neg] at c2
    rw [bind_move _ _ b, a, a, (h.exact_apply hL _).1, (h.exact_apply hL _).2]
    simp only [c1, c2]
    split_ifs
    · have k := (hL X.S N (X.ip y (v j)) X.pos h.pos).2.2.1
      have r1 := X.ρ_pos (y - v j)
      have r2 := X.ρ_pos (y + v j)
      have u1 := (up_nonneg hL X.pos h.pos (X.ip (y - v j) (v j))).1
      have u2 := (up_nonneg hL X.pos h.pos (X.ip (y + v j) (v j))).2
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), X.ρ_add, X.ρ_sub, X.sub, X.add, h.norm, filter_insert, if_pos b,
        card_insert_of_notMem (by simp [hj])]
      congr 1
      rw [pow_succ, ← mul_one (X.ρ y / (_ * μ * _)), ← k]
      field_simp
    · simp
  · have e : ∀ i, (i ∈ insert j D ∧ bits i = true) ↔ i ∈ D ∧ bits i = true := fun i => by
      by_cases e : i = j
      · subst e; simp [b]
      · simp [e]
    rw [bind_stay _ _ b, a, filter_insert, if_neg b]
    simp only [e]

theorem After.list (hL : Line) (h : X.Moves v N μ) {bits} : ∀ (l : List (Fin T)), l.Nodup → ∀ {D p}, X.After μ bits D p →
    (∀ j ∈ l, j ∉ D) → X.After μ bits (D ∪ l.toFinset)
      (p.bind fun s => l.foldlM (move v (fun j y => exact X.S N μ (X.ip y (v j))) bits) s)
  | [], _, D, p, a, _ => by simpa [fold_nil, pure] using a
  | j :: l, hl, D, p, a, d => by
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    have := After.list hL h l hl (a.step hL h (d j (by simp))) fun i hi => by
      rw [mem_insert, not_or]; exact ⟨fun e => hj (e ▸ hi), d i (by simp [hi])⟩
    rw [PMF.bind_bind] at this
    rw [List.toFinset_cons, union_insert, ← insert_union]
    exact this
end Space

theorem given_of (hL : Line) : Given := fun G _ T X v N μ h bits y' => by
  have a : X.After μ bits ∅ (X.start.map some) := fun y => by
    rw [PMF.map_apply, tsum_eq_single y (by intro b hb; simp [Ne.symm hb]), if_pos rfl, X.start_apply]
    simp
  have := Space.After.list hL h _ (List.nodup_finRange T) a (by simp) y'
  rw [PMF.bind_map] at this
  refine this.trans ?_
  have e : (∀ i, Odd (X.c i y') ↔ i ∈ (∅ ∪ (List.finRange T).toFinset) ∧ bits i = true) ↔ bits = X.parity y' := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    cases bits i <;> simp [Space.parity]
  simp only [e]
  split_ifs with hb
  · subst hb; congr 4; congr 1; ext; simp [Space.parity]
  · rfl

theorem attempt_apply (hL : Line) (X : Space G T) {v N μ} (mask) (h : X.Moves v N μ) (bits y') :
    X.attempt v N μ mask (some (bits, y')) =
      if bits = X.parity y' then .ofReal (X.ρ y' / (2 ^ T * μ ^ X.odd y' * X.evenMass)) else 0 := by
  let F : G → (Fin T → Bool) → ℝ≥0∞ := fun y β =>
    mean (X.exactWalk v N μ β y) fun e => ind (e.map (fun y' => (β, y')) = some (bits, y'))
  have u : ∀ y, mean (unif (Fin T → Bool)) (fun b => F y fun j => xor (b j) (mask y j)) = mean (unif _) (F y) := fun y =>
    mean_unif_equiv (Involutive.toPerm (fun (b : Fin T → Bool) j => xor (b j) (mask y j)) fun b => by simp) (F y)
  have w : ∀ β, mean X.start (fun y => F y β) = ind (β = bits) * X.start.bind (X.exactWalk v N μ bits) (some y') := fun β => by
    by_cases e : β = bits
    · subst e
      rw [ind_pos rfl, one_mul, ← mean_ind_eq, mean_bind]
      refine mean_congr _ fun y _ => mean_congr _ fun e _ => ind_congr ?_
      cases e <;> simp
    · have : ∀ y, F y β = 0 := fun y => (mean_ind_eq_zero _ _).2 fun s _ => by cases s <;> simp [e]
      simp [this, ind_neg e]
  rw [← mean_ind_eq, Space.attempt]
  simp only [mean_bind', mean_pure']
  refine (mean_congr (g' := fun y => mean (unif (Fin T → Bool)) (F y)) _ fun y _ => u y).trans ?_
  refine (mean_comm _ _ F).trans ?_
  simp only [w]
  rw [mean_mul_const, mean_ind_eq, unif_apply, given_of hL G T X v N μ h]
  split_ifs
  · rw [mul_assoc, mul_comm ((2 : ℝ) ^ T), ← div_div _ _ ((2 : ℝ) ^ T),
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 ^ T), ENNReal.div_eq_inv_mul]
    simp [ENNReal.ofReal_pow]
  · simp

theorem ends_of (hL : Line) : Ends := fun _ _ _ X _ _ _ mask h =>
  ⟨attempt_apply hL X mask h, fun _ _ mask' h' => option_ext fun ⟨bits, y'⟩ => by
    rw [attempt_apply hL X mask h, attempt_apply hL X mask' h']⟩
end Vrf.Math.Edges
