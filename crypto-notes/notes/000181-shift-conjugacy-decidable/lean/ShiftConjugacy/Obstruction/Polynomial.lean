import ShiftConjugacy.Obstruction.SignedSteps
/-!
# The sign-gyration number of a step is a polynomial in the entries (Lemma 11.2)

Each term of the number modulo k uses at most k edges of R and at most k of S. So its differences of order k + 1 in any
one entry vanish, and Newton's formula writes it as a combination of products of binomial coefficients. The same
polynomial gives the number of a step with negative entries.
-/
namespace ShiftConjugacy.SignGyration
open Finset

/-! ## Newton's formula -/

section
variable {M : Type} [AddCommGroup M] {d : ℕ}

theorem newton {φ : ℕ → M} (h : ∀ n, (fwdDiff 1)^[d + 1] φ n = 0) (n : ℕ) :
    φ n = ∑ j : Fin (d + 1), n.choose j • (fwdDiff 1)^[j] φ 0 := by
  have zero (j : ℕ) (hj : d + 1 ≤ j) : (fwdDiff 1)^[j] φ 0 = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Function.iterate_add_apply, show (fwdDiff 1)^[d + 1] φ = 0 from funext h,
      Function.iterate_fixed (by ext; simp [fwdDiff])]
    rfl
  have := shift_eq_sum_fwdDiff_iter 1 φ n 0
  rw [zero_add, smul_eq_mul, mul_one] at this
  rw [this, Fin.sum_univ_eq_sum_range (fun j => n.choose j • (fwdDiff 1)^[j] φ 0)]
  refine (sum_subset (s₂ := range (n + d + 2)) (range_subset_range.2 (by omega)) fun j _ hj => ?_).trans
    (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hj), zero_smul]
  · rw [zero j (by simpa using hj), smul_zero]

/-- A function of several variables that has degree at most `d` in each of them. -/
theorem newton_several {σ : Type} [Fintype σ] [DecidableEq σ] (f : (σ → ℕ) → M)
    (h : ∀ s x n, (fwdDiff 1)^[d + 1] (fun n => f (Function.update x s n)) n = 0) :
    ∃ c : (σ → Fin (d + 1)) → M, ∀ x, f x = ∑ i, (∏ s, (x s).choose (i s)) • c i := by
  suffices ∀ (N : ℕ) (f : (Fin N → ℕ) → M),
      (∀ s x n, (fwdDiff 1)^[d + 1] (fun n => f (Function.update x s n)) n = 0) →
      ∃ c : (Fin N → Fin (d + 1)) → M, ∀ x, f x = ∑ i, (∏ s, (x s).choose (i s)) • c i by
    let e := Fintype.equivFin σ
    obtain ⟨c, hc⟩ := this _ (fun x => f (x ∘ e)) fun s x n => by
      simpa only [Function.update_comp_equiv] using h (e.symm s) (x ∘ e) n
    refine ⟨fun i => c (i ∘ e.symm), fun x => ?_⟩
    have := hc (x ∘ e.symm)
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id] at this
    rw [this]
    refine (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun i => ?_).symm
    rw [← e.symm.prod_comp]; rfl
  intro N
  induction N with
  | zero => exact fun f _ => ⟨fun _ => f 0, fun x => by simp [Subsingleton.elim x 0]⟩
  | succ N ih =>
    intro f h
    choose c hc using fun a : ℕ => ih (fun x => f (Fin.cons a x)) fun s x n => by
      simpa only [Fin.cons_update] using h s.succ (Fin.cons a x) n
    refine ⟨fun i => (fwdDiff 1)^[i 0] (fun a => c a (Fin.tail i)) 0, fun x => ?_⟩
    have first := newton (h 0 x) (x 0)
    rw [Function.update_eq_self] at first
    rw [first, ← (Fin.consEquiv fun _ => Fin (d + 1)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    have : (fun n => f (Function.update x 0 n)) =
        ∑ i : Fin N → Fin (d + 1), (∏ s, (x s.succ).choose (i s)) • fun a => c a i := by
      funext a
      rw [← Fin.cons_self_tail x, Fin.update_cons_zero, hc]
      simp [Fin.tail]
    rw [this, fwdDiff_iter_finsetSum, Finset.sum_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [fwdDiff_iter_const_smul, Fin.prod_univ_succ, mul_smul]
    rfl

end

/-! ## The degree in one entry -/

variable {E F ι κ : Type} [Edges E] [Edges F] [Fintype ι] [Fintype κ] {k : ℕ}

section
variable (W : Finset (E × F)) (extra : E × F → Prop) [DecidablePred extra] (index : E × F → ℕ)

/-- As in `exists_low_degree`, where now either half of an edge of GH may be extra. -/
theorem exists_low_degree_pairs : ∃ Φ : Finset ℕ → ZMod k, mixedDifference (k + 1) Φ ∅ = 0 ∧
    ∀ s, Φ s = recodingClass k (W.filter fun e => extra e → index e ∈ s) regroup := by
  let T (j : ℕ) (x : ℤ → E × F) : Finset ℕ := ((range j).filter fun t : ℕ => extra (x t)).image fun t : ℕ => index (x t)
  let B j := bases j (cycles W j) (reading name)
  have card j x : #(T j x) ≤ j := card_image_le.trans ((card_filter_le _ _).trans (card_range j).le)
  have sub j s : bases j (cycles (W.filter fun e => extra e → index e ∈ s) j) (reading name) =
      (B j).filter (T j · ⊆ s) := by
    ext x
    rw [mem_filter]
    simp only [T, B, mem_filter, mem_bases, mem_cycles, IsPath, image_subset_iff, mem_range]
    constructor
    · rintro ⟨⟨path, period⟩, base⟩
      exact ⟨⟨⟨fun t => by have := path t; tauto, period⟩, base⟩, fun t ht => by have := path t; tauto⟩
    · rintro ⟨⟨⟨path, period⟩, base⟩, used⟩
      have kept (t : ℤ) : extra (x t) → index (x t) ∈ s := by
        rw [← period.apply_natMod]
        exact fun e => used _ ⟨Int.natMod_lt period.pos.ne', e⟩
      exact ⟨⟨fun t => by have := path t; have := kept t; tauto, period⟩, base⟩
  refine ⟨fun s => ∑ x ∈ B k, (if T k x ⊆ s then (start k (reading name (regroup x)) : ZMod k) else 0) +
    ∑ j ∈ range (k / 2 + 1), ∑ x ∈ B j, ∑ y ∈ B j, if T j x ∪ T j y ⊆ s then
      (if necklace j (reading name x) < necklace j (reading name y) ∧
        necklace j (reading name (regroup y)) < necklace j (reading name (regroup x)) then halfTurns j k else 0) else 0,
    ?_, ?_⟩
  · simp only [mixedDifference_add, mixedDifference_sum]
    rw [sum_eq_zero fun x _ => mixedDifference_indicator (Nat.lt_succ_of_le (card k x)) _, zero_add]
    refine sum_eq_zero fun j hj => sum_eq_zero fun x _ => sum_eq_zero fun y _ => mixedDifference_indicator ?_ _
    have := (card_union_le (T j x) (T j y)).trans (add_le_add (card j x) (card j y))
    have := mem_range.1 hj
    omega
  · intro s
    simp only [recodingClass, signGyration, gyration, sign_eq, sub, sum_filter, union_subset_iff]
    refine congrArg _ (sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_)
    by_cases h : T j x ⊆ s
    · rw [ite_eq_left h]
      exact sum_congr rfl fun y _ => if_congr (and_iff_right h) rfl rfl
    · simp [h]

end

variable [DecidableEq ι] [DecidableEq κ]

/-- A graph with k + 1 spare edges from `i` to `j`, of which those in `s` are kept. -/
theorem exists_spare_edges (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) (i : ι) (j : κ) (n : ℕ) :
    ∃ (U : Finset (Edge ℕ)) (N : ℕ), ∀ s ⊆ range (k + 1),
      Counts a b (R + Matrix.single i j (n + #s)) (U.filter fun e => N ≤ e.num → e.num - N ∈ s) := by
  classical
  let G := graph a b (R + Matrix.single i j n)
  let N := G.sup Edge.num + 1
  have old {e} (he : e ∈ G) : ¬ N ≤ e.num := not_le.2 (Nat.lt_succ_of_le (le_sup he))
  let new (t : ℕ) : Edge ℕ := ⟨a i, b j, N + t⟩
  refine ⟨G ∪ (range (k + 1)).image new, N, fun s hs f => ?_⟩
  rw [sum_filter, sum_union, sum_image, sum_congr rfl fun e he => ite_eq_left fun h => absurd h (old he), counts_graph]
  · simp [new, src, tgt, inter_eq_right.2 hs, Matrix.single_apply, add_mul, sum_add_distrib, ite_and, add_assoc]
  · intro t _ t' _ h
    simpa [new] using h
  · refine disjoint_left.2 fun e he h => ?_
    obtain ⟨t, -, rfl⟩ := mem_image.1 h
    exact old he (Nat.le_add_right _ _)

variable (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ)

theorem natClass_degree_left (i : ι) (j : κ) (n : ℕ) :
    (fwdDiff 1)^[k + 1] (fun n => natClass k a b (R + Matrix.single i j n) S) n = 0 := by
  obtain ⟨U, N, counts⟩ := exists_spare_edges (k := k) a b R i j n
  obtain ⟨Φ, low, eq⟩ := exists_low_degree (k := k) U (graph b a S) (N ≤ ·.num) (·.num - N)
  rw [← low]
  exact (mixedDifference_card (Z := range (k + 1)) (n := n) (fun s hs => (eq s).trans
    (graphClass_congr ((counts s hs).sameCounts counts_graph) fun _ => rfl)) (empty_subset _) (by simp)).symm

theorem natClass_degree_right (j : κ) (i : ι) (n : ℕ) :
    (fwdDiff 1)^[k + 1] (fun n => natClass k a b R (S + Matrix.single j i n)) n = 0 := by
  obtain ⟨U, N, counts⟩ := exists_spare_edges (k := k) b a S j i n
  obtain ⟨Φ, low, eq⟩ := exists_low_degree_pairs (k := k) (concat (graph a b R) U) (N ≤ ·.2.num) (·.2.num - N)
  rw [← low]
  refine (mixedDifference_card (Z := range (k + 1)) (n := n) (fun s hs => (eq s).trans ?_) (empty_subset _)
    (by simp)).symm
  refine Eq.trans ?_ (graphClass_congr (fun _ => rfl) ((counts s hs).sameCounts counts_graph))
  refine congrArg (recodingClass k · regroup) (Finset.ext fun p => ?_)
  simp only [mem_filter, mem_concat]
  tauto

/-! ## The polynomial -/

/-- The entries of R and those of S, in one list. -/
def entries {α : Type} (R : Matrix ι κ α) (S : Matrix κ ι α) : (ι × κ) ⊕ (κ × ι) → α :=
  Sum.elim (fun p => R p.1 p.2) fun p => S p.1 p.2

/-- Modulo k, a binomial coefficient of order at most k has period k^k. -/
theorem choose_periodic_pow {i : ℕ} (hi : i ≤ k) :
    Function.Periodic (fun x : ℤ => ((Ring.choose x i : ℤ) : ZMod k)) (k ^ k : ℕ) := fun x => by
  have differences (d : ℕ) : ∀ i < d, ∀ n, (fwdDiff 1)^[d] (fun n : ℕ => ((Ring.choose (x + n) i : ℤ) : ZMod k)) n = 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rintro (_ | i) hi n <;> rw [Function.iterate_succ_apply]
      · rw [show fwdDiff 1 (fun n : ℕ => ((Ring.choose (x + n) 0 : ℤ) : ZMod k)) = 0 by ext; simp [fwdDiff],
          Function.iterate_fixed (by ext; simp [fwdDiff])]
        rfl
      · rw [← ih i (by omega) n]
        refine congrFun (congrArg _ (funext fun n => ?_)) n
        simp [fwdDiff, ← add_assoc, Ring.choose_succ_succ]
  simpa using periodic_of_differences (differences (k + 1) i (by omega)) 0

/-- It also has period k · k!. -/
theorem choose_periodic_factorial {i : ℕ} (hi : i ≤ k) :
    Function.Periodic (fun x : ℤ => ((Ring.choose x i : ℤ) : ZMod k)) (k * k.factorial : ℕ) := fun x => by
  have multiple (j : ℕ) (pos : 0 < j) (hj : j ≤ k) : (((k * k.factorial).choose j : ℕ) : ZMod k) = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
    obtain ⟨q, hq⟩ := Nat.dvd_factorial pos hj
    obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos (pos.trans_le hj) k.factorial_pos).ne'
    have := Nat.add_one_mul_choose_eq N j
    rw [← hN] at this
    rw [ZMod.natCast_eq_zero_iff]
    refine ⟨q * N.choose j, Nat.eq_of_mul_eq_mul_right pos ?_⟩
    rw [← this, hq]; ring
  dsimp only
  rw [Ring.add_choose_eq _ (Commute.all _ _), Int.cast_sum, sum_eq_single (i, 0)]
  · simp
  · rintro ⟨p, j⟩ mem ne
    have sum : p + j = i := mem_antidiagonal.1 mem
    have pos : 0 < j := Nat.pos_of_ne_zero fun e => ne (by simp_all)
    rw [Ring.choose_natCast, Int.cast_mul, Int.cast_natCast, multiple j pos (by omega), mul_zero]
  · simp

/-- **Lemma 11.2.** For matrices of given sizes, one combination of products of binomial coefficients of order at most
k gives the number of every step, with entries of either sign. -/
theorem exists_polynomial (k : ℕ) : ∃ c : ((ι × κ) ⊕ (κ × ι) → Fin (k + 1)) → ZMod k,
    (∀ R S, natClass k a b R S = ∑ i, c i * ∏ x, ((entries R S x).choose (i x) : ZMod k)) ∧
    ∀ R S, stepClass a b R S k = ∑ i, c i * ∏ x, ((Ring.choose (entries R S x) (i x) : ℤ) : ZMod k) := by
  obtain ⟨c, hc⟩ := newton_several (d := k)
    (fun x : (ι × κ) ⊕ (κ × ι) → ℕ => natClass k a b (.of fun i j => x (.inl (i, j))) (.of fun j i => x (.inr (j, i))))
    (by
      rintro (⟨i, j⟩ | ⟨j, i⟩) x n
      · convert natClass_degree_left (k := k) a b (.of fun i' j' => Function.update x (.inl (i, j)) 0 (.inl (i', j')))
          (.of fun j i => x (.inr (j, i))) i j n using 3 with n
        congr 1
        · ext i' j'; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, Function.update_apply]; grind
      · convert natClass_degree_right (k := k) a b (.of fun i j => x (.inl (i, j)))
          (.of fun j' i' => Function.update x (.inr (j, i)) 0 (.inr (j', i'))) j i n using 3 with n
        congr 1
        · ext i' j'; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, Function.update_apply]; grind)
  have nat (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) :
      natClass k a b R S = ∑ i, c i * ∏ x, ((entries R S x).choose (i x) : ZMod k) :=
    (hc (entries R S)).trans (sum_congr rfl fun i _ => by rw [nsmul_eq_mul, mul_comm, Nat.cast_prod])
  refine ⟨c, nat, fun R S => (nat _ _).trans (sum_congr rfl fun i _ => congrArg _ (prod_congr rfl fun x _ => ?_))⟩
  have reduced : (entries (reduce k R) (reduce k S) x : ℕ) = (entries R S x % (k ^ k : ℕ)).toNat := by
    cases x <;> rfl
  have periodic := choose_periodic_pow (Nat.le_of_lt_succ (i x).2)
  rw [← Int.cast_natCast, ← Ring.choose_natCast, reduced,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 Nat.pow_self_pos.ne')), Int.emod_def, mul_comm]
  exact periodic.sub_zsmul_eq _

/-- So the entries may be reduced modulo k · k!. -/
theorem stepClass_congr_factorial {R R' : Matrix ι κ ℤ} {S S' : Matrix κ ι ℤ}
    (hR : ∀ i j, R i j ≡ R' i j [ZMOD (k * k.factorial : ℕ)]) (hS : ∀ j i, S j i ≡ S' j i [ZMOD (k * k.factorial : ℕ)]) :
    stepClass a b R S k = stepClass a b R' S' k := by
  obtain ⟨c, -, hc⟩ := exists_polynomial a b k
  rw [hc, hc]
  refine sum_congr rfl fun i _ => congrArg _ (prod_congr rfl fun x _ => ?_)
  have : entries R S x ≡ entries R' S' x [ZMOD (k * k.factorial : ℕ)] := by
    cases x
    exacts [hR .., hS ..]
  obtain ⟨q, hq⟩ := this.dvd
  rw [show entries R' S' x = entries R S x + q * (k * k.factorial : ℕ) by linear_combination hq]
  exact ((choose_periodic_factorial (Nat.le_of_lt_succ (i x).2)).int_mul q (entries R S x)).symm

end ShiftConjugacy.SignGyration
