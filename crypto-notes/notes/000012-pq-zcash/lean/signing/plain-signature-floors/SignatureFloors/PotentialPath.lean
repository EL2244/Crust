-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.HeavyLabels
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} (tok : Finset ℕ)

def TTokR (ω : (Om X Y M R0 R pa)) : ℕ → Fam X → Finset X → Prop
  | 0, τ, xs => τ = ∅ ∧ xs = ∅
  | s + 1, τ', xs => IsFam pa.k τ' ∧ (τ'.biUnion id).card ≤ pa.v ∧
      ∃ τ : Fam X, (∀ U ∈ τ, ∃ U' ∈ τ', U ⊆ U') ∧
        ((τ'.biUnion id = τ.biUnion id ∧ TTokR ω s τ xs) ∨
        (s ∈ tok ∧ ∃ y, y ∉ τ.biUnion id ∧ τ'.biUnion id = insert y (τ.biUnion id) ∧
          ((TTokR ω s τ xs ∧ ∃ U' ∈ τ', y ∈ U' ∧ ∃ z ∈ U', z ≠ y) ∨
          (y ∈ xs ∧ TTokR ω s τ (xs.erase y) ∧
            ∃ h : s < pa.S, sc.Sur (sc.St pa tok s) ⟨s, h⟩ τ y ω))))
def tTokΦ (n : ℕ) (xs : Finset X) (ω : (Om X Y M R0 R pa)) : ℝ :=
  ∑ lab, ind (∃ τ, sc.TTokR tok ω n τ xs ∧ TTokCov τ lab) * sc.pool_weight_prod ω lab
def cover_token_count (n : ℕ) : ℕ := (tok.filter (· < n)).card
def tTokK0 (pa : Par) : ℝ := ((pa.k : ℝ) + 1) ^ pa.k * pa.k * (16 ^ pa.k * pa.c3 ^ (2 * pa.k) * pa.k ^ pa.k)
def tTokK (pa : Par) : ℝ := tTokK0 pa * pa.c3 ^ pa.k

lemma cover_token_count_succ (n : ℕ) : cover_token_count tok (n + 1) = cover_token_count tok n + if n ∈ tok then 1 else 0 := by
  unfold cover_token_count
  split_ifs with h
  · rw [← card_insert_of_notMem (a := n) (by simp)]
    congr 1; ext a
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨a1, a2⟩; by_cases e : a = n
      exacts [Or.inl e, Or.inr ⟨a1, by omega⟩]
    · rintro (rfl | ⟨a1, a2⟩)
      exacts [⟨h, by omega⟩, ⟨a1, by omega⟩]
  · congr 1; ext a
    simp only [mem_filter]
    refine and_congr_right fun a1 => ⟨fun a2 => ?_, fun a2 => by omega⟩
    have : a ≠ n := fun e => h (e ▸ a1)
    omega

variable {sc tok}
lemma TTokR.fam {ω : (Om X Y M R0 R pa)} : ∀ {n τ xs}, sc.TTokR tok ω n τ xs → IsFam pa.k τ ∧ (τ.biUnion id).card ≤ pa.v
  | 0, _, _, ⟨rfl, _⟩ => ⟨⟨⟨rfl, by simp, by simp⟩, by simp⟩, by simp⟩
  | _ + 1, _, _, H => ⟨H.1, H.2.1⟩

lemma O_refine (h : sc.Hyp pa) {n : ℕ} (hn : n + 1 ≤ pa.S) (ω : (Om X Y M R0 R pa)) {τ τ' : Fam X}
    (r : ∀ U ∈ τ, ∃ U' ∈ τ', U ⊆ U') : (sc.St pa tok n).O ω τ ⊆ (sc.St pa tok (n + 1)).O ω τ' := fun x hx => by
  rcases mem_O.1 hx with hx | ⟨U, hU, hx⟩
  · exact mem_O.2 (Or.inl (sc.Lam_le (Nat.le_succ n) ω _ hx))
  · obtain ⟨U', b1, b2⟩ := r U hU
    exact mem_O.2 (Or.inr ⟨U', b1, sc.Lam_le (Nat.le_succ n) ω _ ((sc.inv h tok n (by omega)).mono ω _ _ b2 hx)⟩)

lemma sur_measurable (h : sc.Hyp pa) {ω ω' : (Om X Y M R0 R pa)} {n : ℕ} (hs : n < pa.S) {τ : Fam X} {y : X}
    (hC : sc.CC (sc.St pa tok (n + 1)) (n + 1) ω' = sc.CC (sc.St pa tok (n + 1)) (n + 1) ω)
    (hf' : ∀ x ∈ (sc.St pa tok n).O ω τ, ω'.f x = ω.f x)
    (c3 : sc.Sur (sc.St pa tok n) ⟨n, hs⟩ τ y ω) : sc.Sur (sc.St pa tok n) ⟨n, hs⟩ τ y ω' := by
  have hi := sc.inv h tok n hs.le
  have hC' := sc.CC_le h (Nat.le_succ n) hs hC
  have e := sc.St_succ (pa := pa) tok ⟨n, hs⟩
  simp only at e
  rw [e] at hC
  have p : sc.PubN (sc.St pa tok n) ⟨n, hs⟩ _ ω' = sc.PubN (sc.St pa tok n) ⟨n, hs⟩ _ ω :=
    congrArg Prod.fst hC
  have q := (Inv.next_CC (s := ⟨n, hs⟩) hi p (congrArg Prod.snd hC)).2
  have d : sc.Cl (sc.St pa tok n) ⟨n, hs⟩ ω' = sc.Cl (sc.St pa tok n) ⟨n, hs⟩ ω := by
    simp only [Cl, ClA, q]
  have v := hi.view_eq (sc.Cl (sc.St pa tok n) ⟨n, hs⟩ ω ∪ τ) hC' fun y hy => by
    rcases mem_O.1 hy with hy | ⟨U, hU, hy⟩
    · exact hf' y (mem_O.2 (Or.inl hy))
    · rcases mem_union.1 hU with hU | hU
      · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hU
        exact (PubN_eq p).2.2.1 y (hi.Lam_PC hj hy)
      · exact hf' y (mem_O.2 (Or.inr ⟨U, hU, hy⟩))
  unfold Sur at c3 ⊢
  simp only [d, v, (PubN_eq p).2.2.2.1]
  exact c3

lemma cover_measurable (h : sc.Hyp pa) {ω ω' : (Om X Y M R0 R pa)} : ∀ n ≤ pa.S, ∀ τ xs,
    sc.CC (sc.St pa tok n) n ω' = sc.CC (sc.St pa tok n) n ω →
    (∀ x ∈ (sc.St pa tok n).O ω τ, ω'.f x = ω.f x) → sc.TTokR tok ω n τ xs → sc.TTokR tok ω' n τ xs
  | 0, _, _, _, _, _, H => H
  | n + 1, hn, τ', xs, hC, hf, ⟨a1, a2, τ, a3, H⟩ => by
      have hf' := fun x hx => hf x (O_refine h hn ω a3 hx)
      have ih := fun xs => cover_measurable h n (by omega) τ xs (sc.CC_le h (Nat.le_succ n) hn hC) hf'
      exact ⟨a1, a2, τ, a3, H.imp (fun b => ⟨b.1, ih _ b.2⟩) fun ⟨b1, y, b2, b3, b4⟩ =>
        ⟨b1, y, b2, b3, b4.imp (fun c => ⟨ih _ c.1, c.2⟩) fun ⟨c1, c2, hs, c3⟩ =>
          ⟨c1, ih _ c2, hs, sur_measurable h hs hC hf' c3⟩⟩⟩

lemma cover_uncovered {k : ℕ} {τ τ' : Fam X} {y : X} {lab : X → Option (Fin k)} (hc : TTokCov τ' lab)
    (r : ∀ U ∈ τ, ∃ U' ∈ τ', U ⊆ U') (hy : y ∉ τ.biUnion id)
    (hu : τ'.biUnion id = insert y (τ.biUnion id)) :
    TTokCov τ (Function.update lab y none) ∧ ∃ i, lab y = some i := by
  refine ⟨⟨fun x => ?_, fun U hU => ?_⟩, Option.ne_none_iff_exists'.1 ((hc.1 y).2 (by simp [hu]))⟩
  · by_cases e : x = y
    · subst e; simp only [Function.update_self, ne_eq, not_true, hy]
    · rw [Function.update_of_ne e, hc.1, hu, mem_insert]; simp only [e, false_or]
  · obtain ⟨U', a, b⟩ := r U hU
    obtain ⟨i, hi⟩ := hc.2 U' a
    exact ⟨i, fun x hx => by
      rw [Function.update_of_ne fun (e : x = y) => hy (mem_biUnion.2 ⟨U, hU, (e ▸ hx : y ∈ U)⟩)]; exact hi x (b hx)⟩

lemma cover_image_sum {A T : Type} (sA : Finset A) (s : Finset T) (Q : T → Prop) (φ : T → A) (p : A → ℝ)
    (p0 : ∀ a, 0 ≤ p a) :
    ∑ a ∈ sA, ind (∃ t ∈ s, Q t ∧ a = φ t) * p a ≤ ∑ t ∈ s, ind (Q t) * p (φ t) := by
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ind_exists_le _ _) (p0 a)).trans ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  by_cases e : φ t ∈ sA
  · rw [sum_eq_single_of_mem _ e fun b _ hb => by rw [ind_neg fun H => hb H.2, zero_mul]]; simp
  · rw [sum_eq_zero fun b hb => by rw [ind_neg fun (H : _ ∧ b = φ t) => e (H.2 ▸ hb), zero_mul]]
    exact mul_nonneg (ind_nonneg _) (p0 _)

lemma cover_case_split (p a b c d : Prop) (H : p → a ∨ b ∧ (c ∨ d)) :
    ind p ≤ ind a + ind b * (ind c + ind d) := by
  by_cases hp : p <;> by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [ind] <;> norm_num

lemma cover_pointwise_step (h : sc.Hyp pa) (s : Fin pa.S) (xs : Finset X) (ω : (Om X Y M R0 R pa)) :
    sc.tTokΦ tok (s + 1) xs ω ≤ sc.tTokΦ tok s xs ω + ind ((s : ℕ) ∈ tok) * (pa.k * pa.v * sc.tTokΦ tok s xs ω
      + ∑ y ∈ xs, ∑ τ : Fam X, ∑ lab, ∑ i, ind (IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none) *
        (ind (sc.TTokR tok ω s τ (xs.erase y)) * ind (sc.Sur (sc.St pa tok s) s τ y ω) *
          sc.pool_weight_prod ω (Function.update lab y (some i)))) := by
  have A := cover_image_sum univ (univ : Finset ((X → Option (Fin pa.k)) × Fin pa.k × X))
    (fun t => (∃ τ, sc.TTokR tok ω s τ xs ∧ TTokCov τ t.1) ∧ t.1 t.2.2 = none ∧ tTokblk t.1 t.2.1 ≠ ∅)
    (fun t => Function.update t.1 t.2.2 (some t.2.1)) _ (pool_weight_prod_nonneg (sc := sc) ω)
  have B := cover_image_sum univ (xs ×ˢ (univ : Finset (Fam X × (X → Option (Fin pa.k)) × Fin pa.k)))
    (fun t => (IsFam pa.k t.2.1 ∧ TTokCov t.2.1 t.2.2.1 ∧ t.2.2.1 t.1 = none) ∧
      sc.TTokR tok ω s t.2.1 (xs.erase t.1) ∧ sc.Sur (sc.St pa tok s) s t.2.1 t.1 ω)
    (fun t => Function.update t.2.2.1 t.1 (some t.2.2.2)) _ (pool_weight_prod_nonneg (sc := sc) ω)
  have A' := A.trans (b := _) (c := pa.k * pa.v * sc.tTokΦ tok s xs ω) (by
    rw [Fintype.sum_prod_type, tTokΦ, mul_sum]
    refine sum_le_sum fun lab _ => ?_
    rw [Fintype.sum_prod_type]
    refine (sum_le_card_nsmul _ _ (pa.v * (ind (∃ τ, sc.TTokR tok ω s τ xs ∧ TTokCov τ lab) * sc.pool_weight_prod ω lab))
      fun i _ => ?_).trans_eq (by simp [mul_assoc])
    by_cases H : (∃ τ, sc.TTokR tok ω s τ xs ∧ TTokCov τ lab) ∧ tTokblk lab i ≠ ∅
    · have P0 : 0 ≤ ∏ i' ∈ univ.erase i, sc.pool_weight ω (tTokblk lab i') := prod_nonneg fun _ _ => pool_weight_nonneg _ _
      rw [ind_pos H.1, one_mul, pool_weight_prod, ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (cover_weight_sum h ω H.2) P0)
      rw [sum_mul]
      refine sum_le_sum fun y _ => ?_
      by_cases e : lab y = none
      · simp only [pool_weight_prod_update ω e]
        exact mul_le_of_le_one_left (mul_nonneg (pool_weight_nonneg _ _) P0) (ind_le_one _)
      · rw [ind_neg fun G => e G.2.1, zero_mul]; exact mul_nonneg (pool_weight_nonneg _ _) P0
    · rw [sum_eq_zero fun y _ => by rw [ind_neg fun G => H ⟨G.1, G.2.2⟩, zero_mul]]
      exact mul_nonneg (by positivity) (mul_nonneg (ind_nonneg _) (pool_weight_prod_nonneg _ _)))
  have B' := B.trans_eq (c := ∑ y ∈ xs, ∑ τ : Fam X, ∑ lab, ∑ i, ind (IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none) *
        (ind (sc.TTokR tok ω s τ (xs.erase y)) * ind (sc.Sur (sc.St pa tok s) s τ y ω) *
          sc.pool_weight_prod ω (Function.update lab y (some i)))) (by
    rw [sum_product]
    simp only [Fintype.sum_prod_type, ind_and', mul_assoc])
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add A' B') (ind_nonneg _)))
  rw [tTokΦ, tTokΦ, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun lab _ => ?_
  rw [← add_mul, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pool_weight_prod_nonneg _ _)
  refine cover_case_split _ _ _ _ _ ?_
  rintro ⟨τ', ⟨-, -, τ, r, ⟨b1, b2⟩ | ⟨b1, y, b2, b3, b4⟩⟩, hc⟩
  · refine Or.inl ⟨τ, b2, fun x => by rw [hc.1, b1], fun U hU => ?_⟩
    obtain ⟨U', a, b⟩ := r U hU
    obtain ⟨i, hi⟩ := hc.2 U' a
    exact ⟨i, fun x hx => hi x (b hx)⟩
  · obtain ⟨c1, i, c2⟩ := cover_uncovered hc r b2 b3
    have e : lab = Function.update (Function.update lab y none) y (some i) := by
      rw [Function.update_idem, ← c2, Function.update_eq_self]
    refine Or.inr ⟨b1, b4.imp ?_ ?_⟩
    · rintro ⟨d1, U', d2, d3, z, d4, d5⟩
      refine ⟨(Function.update lab y none, i, y), mem_univ _, ⟨⟨τ, d1, c1⟩, by simp, ne_empty_of_mem (a := z) ?_⟩, e⟩
      obtain ⟨i', hi'⟩ := hc.2 U' d2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [Function.update_of_ne d5]
      rw [hi' z d4, ← hi' y d3, c2]
    · rintro ⟨d1, d2, _, d3⟩
      exact ⟨(y, τ, Function.update lab y none, i), mem_product.2 ⟨d1, mem_univ _⟩, ⟨⟨d2.fam.1, c1, by simp⟩, d2, d3⟩, e⟩

lemma cover_single_sum (h : sc.Hyp pa) (s : Fin pa.S) (y : X) (Z : Fam X → (Om X Y M R0 R pa) → ℝ)
    (Z0 : ∀ τ ω, 0 ≤ Z τ ω) (hZ : ∀ τ ω ω', sc.view (sc.St pa tok s) s τ ω' = sc.view (sc.St pa tok s) s τ ω →
      Z τ ω' = Z τ ω) :
    ((sc.PO pa).E fun ω => ∑ τ : Fam X, ∑ lab, ∑ i, ind (IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none) *
        (Z τ ω * ind (sc.Sur (sc.St pa tok s) s τ y ω) * sc.pool_weight_prod ω (Function.update lab y (some i))))
      ≤ tTokK0 pa * pa.θ * (sc.PO pa).E fun ω => ∑ τ, Z τ ω * ∑ l, ind (TTokCov τ l) * sc.pool_weight_prod ω l := by
  have hi := sc.inv h tok s s.2.le
  have c1 := c3_one pa
  have θ0 := h.θ
  let G : Fam X → ℝ := fun τ => (sc.PO pa).E fun ω => Z τ ω * ∑ l, ind (TTokCov τ l) * sc.pool_weight_prod ω l
  have G0 : ∀ τ, 0 ≤ G τ := fun τ => Law.E_nonneg _ fun ω => mul_nonneg (Z0 τ ω)
    (sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (pool_weight_prod_nonneg _ _))
  set κ : ℝ := 16 ^ pa.k * pa.c3 ^ (2 * pa.k) * pa.k ^ pa.k * pa.θ with hκ
  have κ0 : 0 ≤ κ := by positivity
  calc _ ≤ ∑ τ : Fam X, ((pa.k : ℝ) + 1) ^ pa.k * (pa.k * (κ * G τ)) := by
        simp only [Law.E_sum, Law.E_mul]
        refine sum_le_sum fun τ _ => ?_
        have g0 := mul_nonneg κ0 (G0 τ)
        by_cases hτ : IsFam pa.k τ
        swap
        · simp only [hτ, false_and, ind_neg not_false, zero_mul, sum_const_zero]; positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (cover_label_count hτ.2) (by positivity))
        rw [sum_mul]
        refine sum_le_sum fun lab _ => ?_
        refine (sum_le_card_nsmul _ _ (ind (TTokCov τ lab) * (κ * G τ)) fun i _ => ?_).trans_eq
          (by simp [mul_left_comm])
        by_cases H : IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none
        swap
        · rw [ind_neg H, zero_mul]; exact mul_nonneg (ind_nonneg _) g0
        rw [ind_pos H, ind_pos H.2.1, one_mul, one_mul]
        exact (cover_step_fresh h hi hτ H.2.1 H.2.2 i (Z τ) (Z0 τ) (hZ τ)).trans_eq (by simp only [G, hκ]; ring)
    _ = _ := by rw [Law.E_sum, mul_sum, hκ, tTokK0]; exact sum_congr rfl fun _ _ => by ring

lemma cover_fam_sum (h : sc.Hyp pa) (P : Fam X → Prop) (hP : ∀ τ, P τ → IsFam pa.k τ ∧ (τ.biUnion id).card ≤ pa.v)
    (lab : X → Option (Fin pa.k)) :
    ∑ τ, ind (P τ ∧ TTokCov τ lab) ≤ pa.c3 ^ pa.k * ind (∃ τ, P τ ∧ TTokCov τ lab) := by
  by_cases H : ∃ τ, P τ ∧ TTokCov τ lab
  · rw [ind_pos H, mul_one]
    obtain ⟨τ0, a, b⟩ := H
    exact (sum_le_sum fun τ _ => ind_mono fun c => ⟨(hP _ c.1).1, fun x hx =>
      (b.1 x).1 ((c.2.1 x).2 hx)⟩).trans (sc.fam_count h (hP _ a).2)
  · rw [ind_neg H, mul_zero, sum_eq_zero fun τ _ => ind_neg fun c => H ⟨τ, c⟩]

lemma cover_single_term (h : sc.Hyp pa) (s : Fin pa.S) (xs : Finset X) (y : X) (ψ : (Om X Y M R0 R pa) → ℝ) (ψ0 : ∀ ω, 0 ≤ ψ ω)
    (hψ : ∀ ω ω', sc.pub0 ω' = sc.pub0 ω → ψ ω' = ψ ω) :
    ((sc.PO pa).E fun ω => ψ ω * ∑ τ : Fam X, ∑ lab, ∑ i, ind (IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none) *
        (ind (sc.TTokR tok ω s τ xs) * ind (sc.Sur (sc.St pa tok s) s τ y ω) *
          sc.pool_weight_prod ω (Function.update lab y (some i))))
      ≤ tTokK pa * pa.θ * (sc.PO pa).E fun ω => ψ ω * sc.tTokΦ tok s xs ω := by
  have c1 := c3_one pa
  have θ0 := h.θ
  refine le_trans (le_of_eq ?_) ((cover_single_sum (tok := tok) h s y (fun τ ω => ψ ω * ind (sc.TTokR tok ω s τ xs))
    (fun _ ω => mul_nonneg (ψ0 ω) (ind_nonneg _)) fun τ ω ω' e => ?_).trans ?_)
  · congr 1; funext ω; simp only [mul_sum, mul_assoc, mul_left_comm (ψ ω)]
  · have e1 : sc.CC (sc.St pa tok s) s ω' = sc.CC (sc.St pa tok s) s ω := congrArg (·.1) e
    have e2 := (Om.tab_eq.1 (congrArg (·.2.2) e)).2
    have e3 := (Om.tab_eq.1 (congrArg (·.2.2) e.symm)).2
    rw [hψ _ _ ((sc.inv h tok s s.2.le).pub0 _ _ (congrArg Prod.fst e1)), propext
      ⟨cover_measurable h s s.2.le τ xs e1.symm e3, cover_measurable h s s.2.le τ xs e1 e2⟩]
  · rw [tTokK, mul_right_comm _ (pa.c3 ^ pa.k), mul_assoc _ (pa.c3 ^ pa.k), ← Law.E_mul _ (pa.c3 ^ pa.k)]
    refine mul_le_mul_of_nonneg_left (Law.E_mono _ fun ω => ?_) (by unfold tTokK0; positivity)
    simp only [mul_assoc, ← mul_sum]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (ψ0 ω)
    simp only [mul_sum, tTokΦ, ← mul_assoc, ← ind_and']
    rw [sum_comm]
    refine sum_le_sum fun lab _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (cover_fam_sum h _ (fun _ => TTokR.fam) lab) (pool_weight_prod_nonneg _ _)

lemma cover_potential_induct (h : sc.Hyp pa) (ψ : (Om X Y M R0 R pa) → ℝ) (ψ0 : ∀ ω, 0 ≤ ψ ω)
    (hψ : ∀ ω ω', sc.pub0 ω' = sc.pub0 ω → ψ ω' = ψ ω) : ∀ n ≤ pa.S, ∀ xs : Finset X, xs.card ≤ pa.k →
    ((sc.PO pa).E fun ω => ψ ω * sc.tTokΦ tok n xs ω)
      ≤ pa.c3 ^ cover_token_count tok n * ((tTokK pa * pa.θ) ^ xs.card * (sc.PO pa).E ψ) := by
  have c1 := c3_one pa
  have θ0 := h.θ
  have K0 : 0 ≤ tTokK pa * pa.θ := by unfold tTokK tTokK0; positivity
  have E0 := (sc.PO pa).E_nonneg ψ0
  intro n
  induction n with
  | zero =>
    intro _ xs _
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ c1))
    rw [← Law.E_mul]
    refine Law.E_mono _ fun ω => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (ψ0 ω)
    rw [tTokΦ, sum_eq_single (fun _ => none)]
    · by_cases e : xs = ∅
      · subst e; simpa [pool_weight_prod, tTokblk, pool_weight] using ind_le_one _
      · rw [ind_neg fun ⟨_, a, _⟩ => e a.2, zero_mul]; positivity
    · intro lab _ hl
      rw [ind_neg, zero_mul]
      rintro ⟨τ, ⟨rfl, -⟩, b⟩
      exact hl (funext fun x => by by_contra e; simpa using (b.1 x).1 e)
    · simp
  | succ n ih =>
    intro hn xs hx
    have I := ih (by omega)
    set b := pa.c3 ^ cover_token_count tok n * ((tTokK pa * pa.θ) ^ xs.card * (sc.PO pa).E ψ) with hb
    have b0 : 0 ≤ b := by positivity
    have A := (sc.PO pa).E_mono fun ω => mul_le_mul_of_nonneg_left
      (cover_pointwise_step (tok := tok) h ⟨n, hn⟩ xs ω) (ψ0 ω)
    refine A.trans ?_
    rw [cover_token_count_succ]
    by_cases ht : n ∈ tok
    swap
    · simp only [ind_neg ht, if_neg ht, zero_mul, add_zero]; exact I xs hx
    simp only [ind_pos ht, if_pos ht, one_mul, mul_add, Law.E_add, mul_left_comm (ψ _) (_ * _ : ℝ) (tTokΦ ..),
      Law.E_mul, mul_sum xs, Law.E_sum]
    have B := sum_le_card_nsmul xs _ b fun y hy =>
      (cover_single_term (tok := tok) h ⟨n, hn⟩ (xs.erase y) y ψ ψ0 hψ).trans
        ((mul_le_mul_of_nonneg_left (I _ (card_erase_le.trans hx)) K0).trans_eq (by
          rw [hb, ← card_erase_add_one hy]; ring))
    rw [nsmul_eq_mul] at B
    have k1 : (xs.card : ℝ) ≤ pa.k := by exact_mod_cast hx
    have C := mul_le_mul_of_nonneg_left (I xs hx) (show (0 : ℝ) ≤ pa.k * pa.v by positivity)
    have D : 1 + pa.k * pa.v + pa.k ≤ pa.c3 := by
      have := c3_bound pa le_rfl le_rfl
      have k0 : (0 : ℝ) ≤ pa.k := by positivity
      have v0 : (0 : ℝ) ≤ pa.v := by positivity
      simp only [pow_one] at this
      nlinarith [mul_nonneg k0 v0, mul_nonneg (mul_nonneg k0 v0) v0, mul_nonneg v0 v0]
    refine (add_le_add (I xs hx) (add_le_add C B)).trans ?_
    rw [pow_succ, mul_comm _ pa.c3, mul_assoc pa.c3, ← hb]
    nlinarith [mul_le_mul_of_nonneg_right D b0, mul_le_mul_of_nonneg_right k1 b0]

/-- one stage on the path of a good run that is not open -/
lemma path_step (h : sc.Hyp pa) {n : ℕ} (hn : n ≤ pa.S) (hc : tok.card = pa.k) (ω : (Om X Y M R0 R pa)) (ρ : M × R)
    (hg : sc.good ω ρ) (hW : ¬ sc.W ω ρ ⊆ (sc.St pa tok n).O ω ((sc.St pa tok n).pi ω (sc.W ω ρ)))
    (hb : ∀ s : Fin pa.S, (s : ℕ) ∈ tok → ¬ sc.badTok (sc.St pa tok s) s ω ρ) (s : Fin pa.S) (hs : s + 1 ≤ n)
    {τ τ' : Fam X} (e0 : (sc.St pa tok s).pi ω (sc.W ω ρ) = τ) (e1 : (sc.St pa tok (s + 1)).pi ω (sc.W ω ρ) = τ')
    (a4 : (τ.biUnion id).card = cover_token_count tok s) :
    ((s : ℕ) ∉ tok ∧ τ'.biUnion id = τ.biUnion id ∧ τ'.card ≤ τ.card) ∨
    ((s : ℕ) ∈ tok ∧ ∃ y ∈ firstOf (sc.chain ω (sc.W ω ρ))
      (sc.W ω ρ \ (sc.next (sc.St pa tok s) s (sc.pick (sc.St pa tok s) s)).O ω τ),
      y ∉ τ.biUnion id ∧ τ'.biUnion id = insert y (τ.biUnion id) ∧
      ((τ'.card + 1 = τ.card ∧ ∃ U' ∈ τ', y ∈ U' ∧ ∃ z ∈ U', z ≠ y) ∨
       (τ'.card = τ.card + 1 ∧ sc.Sur (sc.St pa tok s) s τ y ω))) := by
  subst e0
  have hi := sc.inv h tok s s.2.le
  have hi1 := sc.inv h tok (s + 1) s.2
  have up := (sc.pi_le (tok := tok) h hs hn ω (sc.W ω ρ)).2.1
  have rf := (sc.pi_le (tok := tok) h (Nat.le_succ s) s.2 ω (sc.W ω ρ)).1
  have p1 := (hi.part ω (sc.W ω ρ)).1.1
  have e := sc.St_succ (pa := pa) tok s
  have tc := cover_token_count_succ tok s
  have hO : ¬ sc.W ω ρ ⊆ (sc.St pa tok (s + 1)).O ω ((sc.St pa tok s).pi ω (sc.W ω ρ)) := fun H =>
    hW (H.trans (Subset.trans (fun y hy => by
      rcases mem_O.1 hy with hy | ⟨U, hU, hy⟩
      · exact mem_O.2 (Or.inl hy)
      · obtain ⟨U', c1, c2⟩ := rf U hU
        exact mem_O.2 (Or.inr ⟨U', c1, hi1.mono ω _ _ c2 hy⟩)) up))
  rw [e] at hO
  have ep := e1.symm.trans (congrArg (fun z => z.pi ω (sc.W ω ρ)) e)
  simp only [nextB] at ep
  by_cases ht : (s : ℕ) ∈ tok
  · rw [if_pos ht] at ep tc
    have le : cover_token_count tok (s + 1) ≤ pa.k := hc ▸ card_filter_le _ _
    rcases tokRule_cases pa.k ((sc.St pa tok s).pi ω (sc.W ω ρ)) (firstOf (sc.chain ω (sc.W ω ρ))
      (sc.W ω ρ \ (sc.next (sc.St pa tok s) s (sc.pick (sc.St pa tok s) s)).O ω ((sc.St pa tok s).pi ω (sc.W ω ρ))))
      (sc.tripP (sc.St pa tok s) s ω (sc.W ω ρ)) with ⟨c, -⟩ | ⟨-, y, hy, H⟩
    · exact absurd ⟨firstOf_ne _ sdiff_subset (sdiff_nonempty.2 hO), by omega⟩ c
    have hy0 := firstOf_sub _ _ hy
    have hy1 : y ∉ ((sc.St pa tok s).pi ω (sc.W ω ρ)).biUnion id := fun g =>
      (mem_sdiff.1 hy0).2 (hi.union_O ω _ g)
    rcases H with ⟨U, hU, U', hU', hne, -, g⟩ | ⟨g0, g⟩
    · obtain ⟨d1, d2⟩ := p1.triple hy1 hU hU' hne
      have m1 : insert y (U ∪ U') ∈ τ' := by rw [ep, g]; exact mem_insert_self _ _
      rw [← g, ← ep] at d1 d2
      obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 (show U ≠ ∅ from fun q => p1.ne (q ▸ hU))
      exact Or.inr ⟨ht, y, hy, hy1, d1.union, Or.inl ⟨d2, _, m1, mem_insert_self _ _, z,
        mem_insert_of_mem (mem_union_left _ hz), fun q => hy1 (q ▸ p1.sub hU hz)⟩⟩
    · obtain ⟨d1, d2⟩ := p1.single hy1
      have d3 := card_insert_of_notMem d2
      rw [← g, ← ep] at d1 d3
      refine Or.inr ⟨ht, y, hy, hy1, d1.union, Or.inr ⟨d3, ?_⟩⟩
      by_contra q; exact hb s ht (Or.inl ⟨hg, y, hy0, g0, q⟩)
  · rw [if_neg ht] at ep
    obtain ⟨a, b, -⟩ := hi.next_pi (s := s) (x := sc.pick (sc.St pa tok s) s) ω (sc.W ω ρ)
    rw [← ep] at a b
    refine Or.inl ⟨ht, ?_⟩
    by_cases hl : sc.Link (sc.St pa tok s) s ω (sc.W ω ρ)
    · obtain ⟨c, U, h1, U', h2, h3, -, g⟩ := b hl
      exact ⟨by rw [g]; exact (p1.merge h1 h2 h3).1.union, by omega⟩
    · rw [a hl]; exact ⟨rfl, le_rfl⟩

lemma cover_path (h : sc.Hyp pa) {n : ℕ} (hn : n ≤ pa.S) (hc : tok.card = pa.k) (ω : (Om X Y M R0 R pa)) (ρ : M × R)
    (hg : sc.good ω ρ) (hW : ¬ sc.W ω ρ ⊆ (sc.St pa tok n).O ω ((sc.St pa tok n).pi ω (sc.W ω ρ)))
    (hb : ∀ s : Fin pa.S, (s : ℕ) ∈ tok → ¬ sc.badTok (sc.St pa tok s) s ω ρ) : ∀ s ≤ n,
    (∃ τ xs, sc.TTokR tok ω s τ xs ∧ xs.card = pa.k0 ∧ xs ⊆ τ.biUnion id ∧ τ.biUnion id ⊆ sc.W ω ρ) ∨
    ∃ xs, sc.TTokR tok ω s ((sc.St pa tok s).pi ω (sc.W ω ρ)) xs ∧ xs.card < pa.k0 ∧
      xs ⊆ ((sc.St pa tok s).pi ω (sc.W ω ρ)).biUnion id ∧
      (((sc.St pa tok s).pi ω (sc.W ω ρ)).biUnion id).card = cover_token_count tok s ∧
      ((sc.St pa tok s).pi ω (sc.W ω ρ)).card + cover_token_count tok s ≤ 2 * xs.card := by
  intro s
  induction s with
  | zero =>
    intro _
    have := h.hk; have := h.hk0
    exact Or.inr ⟨∅, ⟨rfl, rfl⟩, by simp; omega, by simp, by simp [St, cover_token_count], by simp [St, cover_token_count]⟩
  | succ s ih =>
    intro hs
    rcases ih (by omega) with ⟨τ, xs, a, b⟩ | ⟨xs, a1, a2, a3, a4, a5⟩
    · exact Or.inl ⟨τ, xs, ⟨a.fam.1, a.fam.2, τ, fun U hU => ⟨U, hU, Subset.refl _⟩, Or.inl ⟨rfl, a⟩⟩, b⟩
    have hS : s < pa.S := by omega
    have rf := (sc.pi_le (tok := tok) h (Nat.le_succ s) hS ω (sc.W ω ρ)).1
    obtain ⟨f1, f2⟩ := (sc.inv h tok (s + 1) hS).part ω (sc.W ω ρ)
    have f3 := (card_le_card f2).trans (sc.W_card h ω ρ)
    have tc := cover_token_count_succ tok s
    have P := path_step h hn hc ω ρ hg hW hb ⟨s, hS⟩ hs rfl rfl a4
    simp only at P
    generalize (sc.St pa tok (s + 1)).pi ω (sc.W ω ρ) = τ' at *
    rcases P with ⟨ht, d1, d2⟩ | ⟨ht, y, -, hy1, d1, H⟩
    · rw [if_neg ht] at tc
      exact Or.inr ⟨xs, ⟨f1, f3, _, rf, Or.inl ⟨d1, a1⟩⟩, a2, d1 ▸ a3, by rw [d1]; omega, by omega⟩
    rw [if_pos ht] at tc
    have cc := card_insert_of_notMem hy1
    rcases H with ⟨d2, d3⟩ | ⟨d3, su⟩
    · exact Or.inr ⟨xs, ⟨f1, f3, _, rf, Or.inr ⟨ht, y, hy1, d1, Or.inl ⟨a1, d3⟩⟩⟩, a2,
        by rw [d1]; exact a3.trans (subset_insert _ _), by rw [d1]; omega, by omega⟩
    · have yx : y ∉ xs := fun q => hy1 (a3 q)
      have cx := card_insert_of_notMem yx
      have Rr : sc.TTokR tok ω (s + 1) τ' (insert y xs) := ⟨f1, f3, _, rf, Or.inr ⟨ht, y, hy1, d1,
        Or.inr ⟨mem_insert_self _ _, by rwa [erase_insert yx], hS, su⟩⟩⟩
      have sb : insert y xs ⊆ τ'.biUnion id := by rw [d1]; exact insert_subset_insert _ a3
      by_cases q : (insert y xs).card = pa.k0
      · exact Or.inl ⟨τ', _, Rr, q, sb, f2⟩
      · exact Or.inr ⟨_, Rr, by omega, sb, by rw [d1]; omega, by omega⟩

lemma cover_const_bound (h : sc.Hyp pa) : pa.c3 ^ 3 * tTokK pa ≤ (16 * pa.c3) ^ (12 * pa.k) := by
  have c1 := c3_one pa
  have hk := h.hk
  have k0 : (0 : ℝ) ≤ pa.k := by positivity
  have v0 : (0 : ℝ) ≤ pa.v := by positivity
  have a : (pa.k : ℝ) + 1 ≤ pa.c3 := by
    have := c3_bound pa le_rfl le_rfl
    simp only [pow_one] at this
    nlinarith [mul_nonneg k0 v0, mul_nonneg (mul_nonneg k0 v0) v0, mul_nonneg v0 v0]
  have b : (pa.k : ℝ) ≤ pa.c3 := by linarith
  calc _ ≤ pa.c3 ^ 3 * (pa.c3 ^ pa.k * pa.c3 * (16 ^ pa.k * pa.c3 ^ (2 * pa.k) * pa.c3 ^ pa.k)
        * pa.c3 ^ pa.k) := by unfold tTokK tTokK0; gcongr
    _ = 16 ^ pa.k * pa.c3 ^ (5 * pa.k + 4) := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ c1 (by omega))
        (by positivity) (by positivity)

variable (sc) in
theorem cover_potential_bound (h : sc.Hyp pa) (had : ¬ pa.ad) (tok : Finset ℕ) : sc.LTokens pa tok := by
  intro n hn hc hlt
  have c1 := c3_one pa
  have θ0 := h.θ
  have hk := h.hk
  have hk0 := h.hk0
  have hm : (1 : ℝ) ≤ pa.m := by have := h.hm; exact_mod_cast (by omega)
  have tc : cover_token_count tok n = pa.k := by rw [cover_token_count, filter_true_of_mem hlt, hc]
  let i0 : Fin pa.k := ⟨0, hk⟩
  let ψ : Finset X → (Om X Y M R0 R pa) → ℝ := fun xs ω =>
    ind (xs.card = pa.k0 ∧ ¬ sc.Light pa.t pa.u pa.el (sc.pub0 ω) xs)
  calc _ ≤ (sc.PO pa).E fun ω => (∑ s : Fin pa.S, ind ((s : ℕ) ∈ tok) *
          sc.rho.E fun ρ => ind (sc.badTok (sc.St pa tok s) s ω ρ)) + ∑ xs, ψ xs ω * sc.tTokΦ tok n xs ω := by
        refine Law.E_mono _ fun ω => ?_
        refine le_trans (b := sc.rho.E fun ρ => (∑ s : Fin pa.S, ind ((s : ℕ) ∈ tok) *
          ind (sc.badTok (sc.St pa tok s) s ω ρ)) + ∑ xs, ψ xs ω * ∑ lab : X → Option (Fin pa.k),
            ind (∃ τ, sc.TTokR tok ω n τ xs ∧ TTokCov τ lab) *
              (ind (tTokblk lab i0 ≠ ∅ ∧ ∀ i ≠ i0, tTokblk lab i = ∅) *
                ind (sc.good ω ρ ∧ tTokblk lab i0 ⊆ sc.W ω ρ))) (Law.E_mono _ fun ρ => ?_) ?_
        · simp only [ψ, mul_sum, ← ind_and']
          rw [← sum_product']
          by_cases hb : ∃ s ∈ (univ : Finset (Fin pa.S)), (s : ℕ) ∈ tok ∧ sc.badTok (sc.St pa tok s) s ω ρ
          · exact (ind_le_sum_ind _ _ fun _ => hb).trans
              (le_add_of_nonneg_right (sum_nonneg fun _ _ => ind_nonneg _))
          refine le_trans (ind_le_sum_ind _ _ fun H => ?_)
            (le_add_of_nonneg_left (sum_nonneg fun _ _ => ind_nonneg _))
          rcases cover_path h hn hc ω ρ H.1 H.2 (fun s a b => hb ⟨s, mem_univ _, a, b⟩) n le_rfl with
            ⟨τ, xs, a1, a2, a3, a4⟩ | ⟨xs, -, a2, -, -, a5⟩
          swap
          · omega
          have e0 : tTokblk (fun x => if x ∈ τ.biUnion id then some i0 else none) i0 = τ.biUnion id := by
            ext x; simp only [tTokblk, mem_filter, mem_univ, true_and]; split_ifs with q <;> simp only [q, reduceCtorEq]
          refine ⟨(xs, fun x => if x ∈ τ.biUnion id then some i0 else none), by simp,
            ⟨a2, ((if_neg had).mp H.1.2) xs (a3.trans a4) a2⟩, ⟨τ, a1, fun x => ?_, fun U hU => ⟨i0, fun x hx =>
              if_pos (mem_biUnion.2 ⟨U, hU, hx⟩)⟩⟩, ⟨?_, fun i hi => ?_⟩, H.1, by simp only [e0]; exact a4⟩
          · simp only; split_ifs with q <;> simp only [q, ne_eq, reduceCtorEq, not_false_iff, not_true]
          · simp only [e0]
            intro q; rw [q, subset_empty] at a3; rw [a3, card_empty] at a2; omega
          · refine filter_eq_empty_iff.2 fun x _ => ?_
            simp only
            split_ifs
            · exact fun q => hi (Option.some_inj.1 q).symm
            · simp
        · simp only [Law.E_add, Law.E_sum, Law.E_mul, tTokΦ]
          refine add_le_add le_rfl (sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun lab _ => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)) (ind_nonneg _))
          by_cases q : tTokblk lab i0 ≠ ∅ ∧ ∀ i ≠ i0, tTokblk lab i = ∅
          · rw [ind_pos q, pool_weight_prod, prod_eq_single i0 (fun i _ hi => by rw [q.2 i hi]; exact if_pos rfl)
              (by simp), pool_weight, if_neg q.1]
            exact mul_le_mul_of_nonneg_right hm (Law.E_nonneg _ fun _ => ind_nonneg _)
          · rw [ind_neg q, zero_mul]; exact pool_weight_prod_nonneg _ _
    _ ≤ _ := by
        simp only [Law.E_add, Law.E_sum, Law.E_mul]
        refine add_le_add le_rfl ?_
        set B := ((16 * pa.c3) ^ (12 * pa.k) * pa.θ) ^ pa.k0
        have B0 : 0 ≤ B := by positivity
        calc _ ≤ ∑ xs, (sc.PO pa).E (ψ xs) * B := by
              refine sum_le_sum fun xs _ => ?_
              have E0 : 0 ≤ (sc.PO pa).E (ψ xs) := Law.E_nonneg _ fun _ => ind_nonneg _
              by_cases q : xs.card = pa.k0
              · refine (cover_potential_induct h (ψ xs) (fun _ => ind_nonneg _) (fun ω ω' e => by simp only [ψ, e]) n hn xs
                  (by omega)).trans ?_
                rw [← mul_assoc, mul_comm, tc, q]
                refine mul_le_mul_of_nonneg_left ?_ E0
                rw [show pa.c3 ^ pa.k = (pa.c3 ^ 2) ^ pa.k0 by rw [← pow_mul, ← hk0], ← mul_pow, ← mul_assoc]
                exact pow_le_pow_left₀ (by unfold tTokK tTokK0; positivity)
                  (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 (by norm_num))
                    (by unfold tTokK tTokK0; positivity)) (cover_const_bound h)) θ0.le) _
              · refine le_trans (Law.E_le _ fun ω => ?_) (mul_nonneg E0 B0)
                simp only [ψ, q, false_and, ind_neg not_false, zero_mul, le_refl]
          _ ≤ _ := by
              rw [← sum_mul, ← Law.E_sum]
              exact mul_le_mul_of_nonneg_right (Law.E_le _ fun ω => heavy_set_bound h.bd _ _ _ h.el _) B0
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.cover_potential_bound
