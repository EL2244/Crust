import PolynomialFactoring.Algorithm.Implicit

/-!
# Counting in implicit sets

Sums, subsets, images, sums over fibers and quantifiers, and the choice of one number that tells many polynomials
apart.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Lagrange Classical

variable {α : Type} {e : α → Tree} {K σ τ : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {S : ∀ a, Finset (σ a)}
  {S' : ∀ a, Finset (τ a)} {key f φ : ∀ a, σ a → K a} {key' g : ∀ a, τ a → K a} {P : ∀ a, σ a → Prop}

/-- The derivative of the polynomial of the keys. -/
theorem ImplicitSet.differences (h : ImplicitSet e S key) :
    ImplicitFun e S key fun a u => ∏ v ∈ (S a).erase u, (key a u - key a v) :=
  ⟨h, _, PTime.derivative h.field h.polynomial, fun a u hu => by rw [eval_nodal_derivative_eval_node_eq hu, eval_nodal]⟩

/-- The sum of a function is a coefficient of an interpolating polynomial. -/
theorem ImplicitFun.sum (h : ImplicitFun e S key φ) : PTime e fun a => ∑ u ∈ S a, φ a u := by
  refine (PTime.coeff h.set.field (h.mul h.set.differences).interpolate h.set.card.pred).congr fun a => ?_
  have inj := h.set.injOn a
  rw [coeff_eq_sum inj (degree_interpolate_lt _ inj)]
  exact sum_congr rfl fun u hu => by
    rw [eval_interpolate_at_node _ inj hu, mul_div_cancel_right₀ _ (prod_sub_ne_zero inj hu)]

/-- A function is recovered from its sums against the powers of the key. -/
theorem ImplicitSet.of_moments (h : ImplicitSet e S key)
    (sums : PTime (ext e fun _ => ℕ) fun p => ∑ u ∈ S p.1, φ p.1 u * key p.1 u ^ p.2) : ImplicitFun e S key φ := by
  have hK := h.field
  have coeffs (d : α → ℕ) (F : ∀ a, (K a)[X]) (m : ∀ a, ℕ → K a) (hd : PTime e d) (hF : PTime e F)
      (hm : PTime (ext e fun _ => ℕ) fun p => m p.1 p.2) :
      PTime (ext e fun _ => ℕ) fun p => ∑ j ∈ range (d p.1), (F p.1).coeff (p.2 + j + 1) * m p.1 j := by effective
  have top : PTime e fun a => numerator (S a) (key a) (φ a) :=
    PTime.of_coeff hK _ _ (fun _ => natDegree_numerator_le) (fun _ _ => coeff_numerator) h.card
      (coeffs _ _ (fun a j => ∑ u ∈ S a, φ a u * key a u ^ j) h.card h.polynomial sums)
  exact ((h.self.eval top).mul h.differences.inv).congr fun a u hu => by
    rw [eval_numerator hu, mul_inv_cancel_right₀ (prod_sub_ne_zero (h.injOn a) hu)]

/-- The values of a function form an implicit set. -/
theorem ImplicitFun.image (h : ImplicitFun e S key f) : ImplicitSet e (fun a => (S a).image (f a)) fun _ x => x :=
  ⟨h.set.field, fun a => (h.set.counts a).mono card_image_le, fun _ _ _ _ _ eq => eq,
    ptime_vanishing_image h.set.field (ptime_nodal h.set.field h.set.counts h.set.card (h.weaken.pow PTime.var).sum)⟩

section Subsets

variable [∀ a, DecidablePred (P a)]

/-- A subset is counted by summing its indicator. -/
theorem ImplicitPred.card (h : ImplicitPred e S key P) : PTime e fun a => #((S a).filter (P a)) :=
  ptime_of_cast h.set.field h.set.card h.set.counts (fun _ => card_filter_le ..)
    ((h.ite h.set.one h.set.zero).sum.congr fun _ => by rw [← sum_filter, sum_const, nsmul_one])

/-- A subset is an implicit set of its own. -/
theorem ImplicitPred.subset (h : ImplicitPred e S key P) : ImplicitSet e (fun a => (S a).filter (P a)) key :=
  have counts (a : α) := (h.set.counts a).mono (card_filter_le (S a) (P a))
  ⟨h.set.field, counts, fun a => (h.set.injOn a).mono (coe_subset.2 (filter_subset ..)),
    ptime_nodal h.set.field counts h.card
      ((h.weaken.ite (h.set.weaken.self.pow PTime.var) h.set.weaken.zero).sum.congr fun _ => sum_filter ..)⟩

theorem ImplicitFun.restrict (h : ImplicitFun e S key φ) (hP : ImplicitPred e S key P) :
    ImplicitFun e (fun a => (S a).filter (P a)) key φ :=
  let ⟨_, g, hg, value⟩ := h
  ⟨hP.subset, g, hg, fun a u hu => value a u (mem_filter.1 hu).1⟩

end Subsets

theorem ImplicitPred.nonempty (h : ImplicitPred e S key P) : PDec e fun a => ∃ u ∈ S a, P a u :=
  (PDec.ltNat (.const 0) h.card).congr fun _ => by rw [card_pos, filter_nonempty_iff]

/-- Sums over the fibers of `f`. As a function on the image of `f`, they have moments that are sums over `S`. -/
theorem ImplicitFun.fiberSum (h : ImplicitFun e S key φ) (hf : ImplicitFun e S key f) (hg : ImplicitFun e S' key' g) :
    ImplicitFun e S' key' fun a v => ∑ u ∈ (S a).filter (f a · = g a v), φ a u := by
  obtain ⟨-, Φ, hΦ, value⟩ := hf.image.of_moments (φ := fun a y => ∑ u ∈ (S a).filter (f a · = y), φ a u) <|
    (h.weaken.mul (hf.weaken.pow PTime.var)).sum.congr fun p => by
      rw [← sum_fiberwise_of_maps_to (s := S p.1) fun u => mem_image_of_mem (f p.1)]
      exact sum_congr rfl fun y _ => (sum_mul ..).trans (sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2])
  refine (((hg.eval hf.image.polynomial).eq hg.set.zero).ite (hg.eval hΦ) hg.set.zero).congr fun a v _ => ?_
  split_ifs with root
  · exact value a _ (eval_vanishing_eq_zero.1 root)
  · refine (sum_eq_zero fun u hu => absurd ?_ root).symm
    exact eval_vanishing_eq_zero.2 (mem_image.2 ⟨u, mem_filter.1 hu⟩)

theorem ImplicitFun.fiberCard (hf : ImplicitFun e S key f) (hg : ImplicitFun e S' key' g) :
    ImplicitFun e S' key' fun a v => (#((S a).filter (f a · = g a v)) : K a) :=
  (hf.set.one.fiberSum hf hg).congr fun _ _ _ => by rw [sum_const, nsmul_one]

/-- Whether `g v` is a value of `f` on a subset. -/
theorem ImplicitPred.exists_eq (h : ImplicitPred e S key P) (hf : ImplicitFun e S key f)
    (hg : ImplicitFun e S' key' g) :
    ImplicitPred e S' key' fun a v => ∃ u ∈ S a, P a u ∧ f a u = g a v :=
  ((hg.eval (hf.restrict h).image.polynomial).eq hg.set.zero).congr fun _ _ _ =>
    eval_vanishing_eq_zero.trans (by simp [and_assoc])

/-- A function that is constant on the fibers of `f` is a polynomial in `f`. -/
theorem ImplicitFun.descend (h : ImplicitFun e S key φ) (hf : ImplicitFun e S key f) :
    ∃ G : ∀ a, (K a)[X], PTime e G ∧ ∀ a, (G a).natDegree ≤ #(S a) ∧
      ((∀ u ∈ S a, ∀ v ∈ S a, f a u = f a v → φ a u = φ a v) → ∀ u ∈ S a, (G a).eval (f a u) = φ a u) := by
  refine ⟨_, ((hf.fiberCard hf.image.self).inv.mul (h.fiberSum hf hf.image.self)).interpolate, fun a =>
    ⟨(natDegree_interpolate_le _).trans ((Nat.sub_le ..).trans card_image_le), fun const u hu => ?_⟩⟩
  refine (eval_interpolate_at_node _ (hf.image.injOn a) (mem_image_of_mem _ hu)).trans ?_
  rw [sum_congr rfl fun v hv => const v (mem_filter.1 hv).1 u hu (mem_filter.1 hv).2, sum_const, nsmul_eq_mul]
  refine inv_mul_cancel_left₀ (h.set.counts a _ (card_pos.2 ⟨u, ?_⟩) (card_filter_le ..)) _
  exact mem_filter.2 ⟨hu, rfl⟩

/-- Any test can be applied to a function whose values are small numbers. -/
theorem ImplicitFun.test {m : ∀ a, σ a → ℕ} {c : α → ℕ → Prop} (h : ImplicitFun e S key fun a u => (m a u : K a))
    (le : ∀ a, ∀ u ∈ S a, m a u ≤ #(S a)) (hc : PDec (ext e fun _ => ℕ) fun p => c p.1 p.2) :
    ImplicitPred e S key fun a u => c a (m a u) := by
  have hS := h.set.weaken
  refine ⟨(ImplicitFun.sum_range h.set h.set.card.succ
    ((h.weaken.eq (hS.natCast PTime.var)).ite (hS.test hc).indicator hS.zero)).congr fun a u hu => ?_⟩
  rw [sum_eq_single_of_mem (m a u) (mem_range.2 (Nat.lt_succ_of_le (le a u hu))), ite_eq_left rfl]
  exact fun i hi ne => ite_eq_right fun eq =>
    ne (((h.set.counts a).cast_inj (le a u hu) (Nat.le_of_lt_succ (mem_range.1 hi))).1 eq).symm

/-! ## One number for many polynomials -/

/-- The least natural number at which the polynomials of `Q` take distinct values. -/
def separator {K : Type} [Field K] (Q : Finset K[X]) : ℕ := sInf {c : ℕ | Set.InjOn (eval (c : K)) Q}

/-- Two polynomials agree at few numbers, so the separator exists and is small. -/
theorem separator_spec {K : Type} [Field K] {Q : Finset K[X]} {N : ℕ} (counts : CountsTo K (N ^ 3)) (few : #Q ≤ N)
    (low : ∀ f ∈ Q, f.natDegree ≤ N) : separator Q ≤ N ^ 3 ∧ Set.InjOn (eval (separator Q : K)) Q := by
  let bad := (Q ×ˢ Q).biUnion fun p => (p.1 - p.2).roots.toFinset
  have : #bad < #((range (N ^ 3 + 1)).image (Nat.cast : ℕ → K)) := by
    rw [card_image_of_injOn fun i hi j hj =>
      (counts.cast_inj (Nat.le_of_lt_succ (mem_range.1 hi)) (Nat.le_of_lt_succ (mem_range.1 hj))).1, card_range,
      Nat.lt_succ_iff]
    calc #bad ≤ ∑ _p ∈ Q ×ˢ Q, N := card_biUnion_le.trans <| sum_le_sum fun p hp =>
          (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <| (natDegree_sub_le ..).trans <|
            max_le (low _ (mem_product.1 hp).1) (low _ (mem_product.1 hp).2)
      _ = #Q * #Q * N := by simp
      _ ≤ N * N * N := by gcongr
      _ = N ^ 3 := by ring
  obtain ⟨_, hc, good⟩ := exists_mem_notMem_of_card_lt_card this
  obtain ⟨c, le, rfl⟩ := mem_image.1 hc
  have mem : c ∈ {c : ℕ | Set.InjOn (eval (c : K)) Q} := fun f hf g hg eq => by_contra fun ne =>
    good (mem_biUnion.2 ⟨(f, g), mem_product.2 ⟨hf, hg⟩, by
      rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.2 ne)]; simp [eq]⟩)
  exact ⟨(Nat.sInf_le mem).trans (Nat.le_of_lt_succ (mem_range.1 le)), Nat.sInf_mem ⟨c, mem⟩⟩

/-- The separator is the first number that gives as many distinct values as any other. -/
theorem ptime_separator {Q : ∀ a, Finset (K a)[X]} {N : α → ℕ} (hN : PTime e N)
    (spec : ∀ a, separator (Q a) ≤ N a ^ 3 ∧ Set.InjOn (eval (separator (Q a) : K a)) (Q a))
    (values : PTime (ext e fun _ => ℕ) fun p => #((Q p.1).image (eval (p.2 : K p.1)))) :
    PTime e fun a => separator (Q a) := by
  have best (m : α → ℕ → ℕ) (hm : PTime (ext e fun _ => ℕ) fun p => m p.1 p.2) :
      PDec (ext e fun _ => ℕ) fun p => ∃ c ≤ p.2, ∀ c' ≤ N p.1 ^ 3, m p.1 c' ≤ m p.1 c := by ptime
  refine .of_pdec_le ((best (fun a c => #((Q a).image (eval (c : K a)))) values).congr fun p => ⟨fun le => ?_, ?_⟩)
    ((hN.pbound.pow 3).of_le fun a => (spec a).1)
  · exact ⟨_, le, fun _ _ => card_image_le.trans (card_image_of_injOn (spec p.1).2).ge⟩
  · rintro ⟨c, le, most⟩
    exact (Nat.sInf_le (injOn_of_card_image_eq (card_image_le.antisymm
      ((card_image_of_injOn (spec p.1).2).ge.trans (most _ (spec p.1).1))))).trans le

end PolynomialFactoring
