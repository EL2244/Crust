import NoAdvice.Inverter.Projection
import ThreeXors.AnyPredicate.ToParities.ScoreOfCandidate

/-! # Recognizing the key

The inverter ends up with a list of candidates. It charges a candidate for every output that differs from two fresh
draws of the predicate under that candidate. On average a wrong candidate pays more than the key, by the square of the
difference between their rates. The rates differ on a fraction of about 1/n of the tuples, so a little more than n
outputs tell the two apart. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Finset NoisyPredicate Classical

variable {k Q : ℕ} {T Edge Pos : Type} [Finite T] [Nonempty T] [Finite Edge] [Nonempty Edge] [Fintype Pos]
  [Nonempty Pos] {P : V k → T → F2} {edge : Edge → Fin k → Pos} {x x' : Pos → F2}

theorem exists_disjoint_subsets {s : ℕ} : ∀ {k : ℕ} (A : Fin k → Finset Pos), (∀ j, k * s ≤ (A j).card) →
    ∃ B : Fin k → Finset Pos, (∀ j, B j ⊆ A j ∧ (B j).card = s) ∧ ∀ i j, ∀ v ∈ B i, v ∈ B j → i = j
  | 0, A, _ => ⟨A, nofun, nofun⟩
  | k + 1, A, large => by
    simp only [Nat.succ_mul] at large
    obtain ⟨B₀, sub, size⟩ := exists_subset_card_eq (s := A 0) (n := s) (by have := large 0; omega)
    obtain ⟨B, hB, disjoint⟩ := exists_disjoint_subsets (s := s) (fun j : Fin k => A j.succ \ B₀) fun j => by
      have := large j.succ
      have := le_card_sdiff B₀ (A j.succ)
      omega
    have apart (j) {v} (h : v ∈ B j) : v ∉ B₀ := (mem_sdiff.1 ((hB j).1 h)).2
    refine ⟨Fin.cases B₀ B, Fin.cases ⟨sub, size⟩ fun j => ⟨fun v h => (mem_sdiff.1 ((hB j).1 h)).1, (hB j).2⟩,
      Fin.cases (Fin.cases (fun _ _ _ => rfl) fun j v h h' => (apart j h' h).elim) fun i =>
        Fin.cases (fun v h h' => (apart i h h').elim) fun j v h h' => congrArg _ (disjoint i j v h h')⟩

/-- Dense sets, one for each input, are often hit. One input may even be prescribed, at the cost of a factor n. -/
theorem IsEdges.pr_hit (edges : IsEdges edge) (A : Fin k → Pos → Prop) (dense : ∀ j, 1 ≤ Q * (unif Pos).pr (A j))
    (room : (k + 1) * Q ≤ Fintype.card Pos) (F : Finset (Fin k)) (one : F.card ≤ 1) (v₀ : Pos) :
    1 ≤ (Fintype.card Pos ^ F.card * (2 * ((k + 1) * Q)) ^ k : ℕ) *
      (unif Edge).pr fun a => ∀ j, if j ∈ F then edge a j = v₀ else A j (edge a j) := by
  have npos : (0 : ℝ) < Fintype.card Pos := Nat.cast_pos.2 Fintype.card_pos
  have count (j) : Fintype.card Pos ≤ Q * (univ.filter (A j)).card := by
    have := dense j
    rw [pr_unif, ← mul_div_assoc, le_div_iff₀ npos, one_mul] at this
    exact_mod_cast this
  have Qpos (j : Fin k) : 0 < Q := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le (count j))
  obtain ⟨s, hs⟩ : ∃ s, s = Fintype.card Pos / ((k + 1) * Q) := ⟨_, rfl⟩
  have spos (j : Fin k) : 0 < s := hs ▸ Nat.div_pos room (Nat.mul_pos k.succ_pos (Qpos j))
  obtain ⟨B, hB, disjoint⟩ := exists_disjoint_subsets (s := s) (fun j => (univ.filter (A j)).erase v₀) fun j => by
    have le : (k + 1) * s ≤ (univ.filter (A j)).card := Nat.le_of_mul_le_mul_left
      (le_trans (le_of_eq (by rw [hs]; ring)) ((Nat.div_mul_le_self _ ((k + 1) * Q)).trans (count j))) (Qpos j)
    have := pred_card_le_card_erase (s := univ.filter (A j)) (a := v₀)
    have := spos j
    rw [Nat.succ_mul] at le
    omega
  let E (j : Fin k) (v : Pos) : Prop := if j ∈ F then v = v₀ else v ∈ B j
  have inside (j) {v} (h : v ∈ B j) : v ≠ v₀ ∧ A j v := by simpa using (hB j).1 h
  have distinct := edges.le_pr (E := fun S => ∀ j, E j (S j)) fun S h i j same => by
    have hi := h i
    have hj := h j
    simp only [E, same] at hi hj
    split_ifs at hi hj with mi mj mj
    exacts [card_le_one.1 one _ mi _ mj, ((inside j hj).1 hi).elim, ((inside i hi).1 hj).elim, disjoint i j _ hi hj]
  have product : ((unif (Fin k → Pos)).pr fun S => ∀ j, E j (S j)) = ∏ j, (unif Pos).pr (E j) := by
    simp only [Law.pr_eq]
    rw [← ex_unif_prod fun j v => if E j v then 1 else 0]
    refine congrArg _ (funext fun S => ?_)
    split_ifs with all
    · exact (prod_eq_one fun j _ => ite_eq_left (all j)).symm
    · obtain ⟨j, no⟩ := not_forall.1 all
      exact (prod_eq_zero (mem_univ j) (ite_eq_right no)).symm
  have each (j) : 1 ≤ ((if j ∈ F then Fintype.card Pos else 1) * (2 * ((k + 1) * Q)) : ℕ) * (unif Pos).pr (E j) := by
    have pos := Nat.mul_pos k.succ_pos (Qpos j)
    have lt := Nat.lt_mul_div_succ (Fintype.card Pos) pos
    have := spos j
    rw [← hs] at lt
    rw [pr_unif, ← mul_div_assoc, le_div_iff₀ npos, one_mul, ← Nat.cast_mul, Nat.cast_le]
    by_cases mem : j ∈ F
    · rw [ite_eq_left mem, show univ.filter (E j) = {v₀} by ext; simp [E, mem], card_singleton, mul_one]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos pos)
    · rw [ite_eq_right mem, show univ.filter (E j) = B j by ext; simp [E, mem], (hB j).2]
      exact lt.le.trans
        ((Nat.mul_le_mul_left _ (show s + 1 ≤ 2 * s by omega)).trans_eq (by rw [Nat.succ_eq_add_one]; ring))
  have all := prod_le_prod₀ (s := univ) (fun _ _ => zero_le_one) fun j _ => each j
  rw [prod_const_one, prod_mul_distrib, ← Nat.cast_prod, prod_mul_distrib, ← prod_filter, prod_const, prod_const,
    show univ.filter (· ∈ F) = F by ext; simp, card_univ, Fintype.card_fin, ← product] at all
  refine all.trans (mul_le_mul_of_nonneg_left (distinct.trans (Law.pr_mono _ fun a h j => ?_)) (Nat.cast_nonneg _))
  have := h j
  simp only [E] at this
  split_ifs at this ⊢
  exacts [this, (inside j this).2]

/-- Zeros and ones each make up a fraction 1/Q of the key. -/
def Mixed (Q : ℕ) (x : Pos → F2) : Prop := ∀ c, 1 ≤ Q * (unif Pos).pr fun v => x v = c

/-- The candidate x' is the key x, or its complement if the predicate cannot tell the two apart. -/
def Equivalent (P : V k → T → F2) (x' x : Pos → F2) : Prop :=
  x' = x ∨ (∀ z, mean P (fun i => z i + 1) = mean P z) ∧ x' = fun v => x v + 1

/-- If the rate is not constant, then somewhere a single input changes it. -/
theorem exists_sensitive (reads : Reads P) :
    ∃ z j, mean P (Function.update z j 0) ≠ mean P (Function.update z j 1) := by
  by_contra none
  have same (z : V k) (j c) : mean P (Function.update z j c) = mean P z := by
    have flip := not_not.1 fun h => none ⟨z, j, h⟩
    conv_rhs => rw [← Function.update_eq_self j z]
    rcases F2.eq_zero_or_one c with rfl | rfl <;> rcases F2.eq_zero_or_one (z j) with h | h <;> simp only [h, flip]
  obtain ⟨z, z', ne⟩ := reads
  have walk (U : Finset (Fin k)) : mean P (fun i => if i ∈ U then z i else z' i) = mean P z' := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert j U _ ih =>
      rw [← ih, ← same (fun i => if i ∈ U then z i else z' i) j (z j)]
      exact congrArg _ (funext fun i => by by_cases h : i = j <;> simp [h])
  exact ne (by simpa using walk univ)

/-- A wrong candidate has another rate on a fraction of about 1/n of the tuples. -/
theorem pr_rates_differ (reads : Reads P) (edges : IsEdges edge) (mixed : Mixed Q x)
    (room : (k + 1) * (2 * Q) ≤ Fintype.card Pos) (wrong : ¬Equivalent P x' x) :
    1 ≤ (Fintype.card Pos * (2 * ((k + 1) * (2 * Q))) ^ k : ℕ) *
      (unif Edge).pr fun a => (mean P fun j => x (edge a j)) ≠ mean P fun j => x' (edge a j) := by
  -- Where the key is c, the candidate is mostly f c.
  have mostly (c) : ∃ c', 1 ≤ (2 * Q : ℕ) * (unif Pos).pr fun v => x v = c ∧ x' v = c' := by
    by_contra none
    have split := mul_le_mul_of_nonneg_left ((Law.pr_mono (unif Pos) (E := fun v => x v = c) fun v h =>
      (F2.eq_zero_or_one (x' v)).imp (And.intro h) (And.intro h)).trans (Law.pr_or_le ..)) (Nat.cast_nonneg Q)
    have h₀ := not_le.1 (not_exists.1 none 0)
    have h₁ := not_le.1 (not_exists.1 none 1)
    push_cast at h₀ h₁
    linarith [mixed c]
  choose f dense using mostly
  by_cases visible : ∃ z, mean P z ≠ mean P fun i => f (z i)
  · obtain ⟨z, ne⟩ := visible
    refine (edges.pr_hit _ (fun j => dense (z j)) room ∅ (by simp) (Classical.arbitrary _)).trans
      (mul_le_mul (Nat.cast_le.2 (Nat.mul_le_mul_right _ Fintype.card_pos)) (Law.pr_mono _ fun a h => ?_)
        (Law.pr_nonneg ..) (Nat.cast_nonneg _))
    simp only [notMem_empty, ite_false] at h
    simpa only [h] using ne
  have same (z) : mean P (fun i => f (z i)) = mean P z := (not_not.1 fun h => visible ⟨z, h⟩).symm
  have kind : (∀ c, f c = c) ∨ ∀ c, f c = c + 1 :=
    (by decide : ∀ f : F2 → F2, ¬(∀ c, f c = f 0) → (∀ c, f c = c) ∨ ∀ c, f c = c + 1) f fun const => by
      obtain ⟨z, z', ne⟩ := reads
      exact ne ((same z).symm.trans ((congrArg _ (funext fun i => (const _).trans (const _).symm)).trans (same z')))
  obtain ⟨v₀, odd⟩ : ∃ v, x' v ≠ f (x v) :=
    not_forall.1 fun all => wrong (kind.imp (fun h => funext fun v => (all v).trans (h _))
      fun h => ⟨by simpa only [h] using same, funext fun v => (all v).trans (h _)⟩)
  replace odd : x' v₀ = f (x v₀ + 1) := by
    rcases kind with h | h <;> rw [h] at odd ⊢ <;> revert odd <;> generalize x' v₀ = a <;> generalize x v₀ = b <;>
      revert a b <;> decide
  obtain ⟨z, j₀, ne⟩ := exists_sensitive reads
  have hit := edges.pr_hit _ (fun j => dense (z j)) room {j₀} (by simp) v₀
  rw [card_singleton, pow_one] at hit
  refine hit.trans (mul_le_mul_of_nonneg_left (Law.pr_mono _ fun a h => ?_) (Nat.cast_nonneg _))
  have read (j) :
      x (edge a j) = Function.update z j₀ (x v₀) j ∧ x' (edge a j) = f (Function.update z j₀ (x v₀ + 1) j) := by
    have := h j
    by_cases is : j = j₀
    · subst is
      rw [ite_eq_left (mem_singleton_self _)] at this
      simp [this, odd]
    · simpa [is] using this
  simp only [read]
  rw [same]
  rcases F2.eq_zero_or_one (x v₀) with h | h <;> rw [h]
  exacts [ne, ne.symm]

/-- The candidate is charged for the output y if two fresh draws both differ from it. -/
def Charged (P : V k → T → F2) (x' : Pos → F2) (y : (Fin k → Pos) × F2) (t : T × T) : Prop :=
  ptSc P (mean P fun j => x' (y.1 j)) y.2 t

/-- A candidate pays the variance of the output, and the square of its own error. -/
theorem pr_charged (P : V k → T → F2) (edge : Edge → Fin k → Pos) (x x' : Pos → F2) :
    ((unif ((Edge × T) × T × T)).pr fun o => Charged P x' (output P edge x o.1) o.2) = (unif Edge).ex fun a =>
      (mean P fun j => x (edge a j)) * (1 - mean P fun j => x (edge a j)) +
        ((mean P fun j => x (edge a j)) - mean P fun j => x' (edge a j)) ^ 2 := by
  rw [pr_unif_prod, ex_unif_pair]
  refine congrArg _ (funext fun a => ?_)
  refine (congrArg _ (funext fun t => pt_sc P (fun j => x' (edge a j)) (P (fun j => x (edge a j)) t))).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
  show _ + _ * (mean P fun j => x (edge a j)) = _
  ring

/-- **A wrong candidate is charged more than the key.** -/
theorem rare_charged_le {L J E : ℕ}
    (differ : 1 ≤ L * (unif Edge).pr fun a => (mean P fun j => x (edge a j)) ≠ mean P fun j => x' (edge a j))
    (many : 4 * Nat.card T ^ 4 * L * E ≤ J) :
    Rare E fun ω : Fin J → (Edge × T) × T × T => (ptNum fun l => Charged P x' (output P edge x (ω l).1) (ω l).2) ≤
      ptNum fun l => Charged P x (output P edge x (ω l).1) (ω l).2 := by
  have sides : (0 : ℝ) < Nat.card T := Nat.cast_pos.2 Nat.card_pos
  refine pt_tail J E (fun o : (Edge × T) × T × T => Charged P x' (output P edge x o.1) o.2)
    (fun o => Charged P x (output P edge x o.1) o.2) (1 / (Nat.card T : ℝ) ^ 2 / 2)
    ((unif Edge).pr fun a => (mean P fun j => x (edge a j)) ≠ mean P fun j => x' (edge a j)) (by positivity) ?_ ?_ ?_
  · rw [← pr_unif_fst (Ω := Edge) (Ξ := T), ← pr_unif_fst (Ω := Edge × T) (Ξ := T × T)]
    exact Law.pr_mono _ fun o h same => h.2 (by simpa only [Charged, output, same] using h.1)
  · rw [pr_charged, pr_charged, ← Law.ex_sub, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun a => ?_
    rw [add_sub_add_left_eq_sub, sub_self, zero_pow two_ne_zero, sub_zero]
    split_ifs with h
    · linarith [pt_gap P h]
    · rw [mul_zero]
      exact sq_nonneg _
  · generalize Law.pr _ _ = p at differ ⊢
    have pos := (pos_of_mul_pos_right (one_pos.trans_le differ) (Nat.cast_nonneg _)).le
    refine (le_mul_of_one_le_right (Nat.cast_nonneg E) differ).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 many) (by positivity)))
    push_cast
    field_simp
    ring

end NoAdvice
