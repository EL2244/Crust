import Vrf.Qrom.Proof.Samples.Steps
/-! # Samples, part seven: the induction on the attacker's tree -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Common Finset Function Sum Quantum Quantum.Unrolled Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {G X Y α β σ : Type} {RG : G → Type} {n m r : ℕ} [Fintype X] [Fintype Y] {S : Regs}
variable (ν : PMF Y) (h : (x : G) → σ → PMF (RG x × σ)) (φ : α × σ → ℝ≥0∞)

abbrev pr (y : Y) : ℝ := (ν y).toReal
theorem pr_one : ∑ y, pr ν y = 1 := (tsum_fintype _).symm.trans (tsum_pmf_toReal ν)
theorem iid_apply {J : Type} [Fintype J] (s : J → Y) : iid J ν s = .ofReal (∏ j, pr ν (s j)) := by
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  exact prod_congr rfl fun j _ => (ENNReal.ofReal_toReal (ν.apply_ne_top _)).symm
def real (T : Tree S (G ⊕ X) (Both RG X Y) α) (u : σ) (g : (X → Option Y) × S.Basis → ℂ) : ℝ≥0∞ :=
  ∑ O, iid X ν O * (T.fixSide O).form h (value h) φ (fun z => g (fun x => some (O x), z)) u
def sim (T : (Fin r → Y) → Tree (regs S X n m r) G RG α) (u : σ) (U : (Place X n m → Option Y) × S.Basis → ℂ) : ℝ≥0∞ :=
  ∑ s, iid (Fin r) ν s * (T s).form h (value h) φ (lift s U) u
variable {ν h φ} {l η : ℝ} {R : ((X → Option Y) × S.Basis → ℂ) → ℝ≥0∞} {N : S.Basis → X → ℕ} {t k : ℕ} {Z : S.Basis → Finset X}
  {T : (Fin r → Y) → Tree (regs S X n m r) G RG α} {u : σ}

theorem Good.test (hl : 0 < l) (h0 : 0 ≤ η) (ht : t < 2 * n) (q : (Fin S.K → S.X) → Option X) (hq : ∀ z x, q z.1 = some x → x ∈ Z z)
    (room : ∀ z, k + #(Z z) ≤ n) (g : Good r (pr ν) l R (sim ν h φ T u) (fun z x => N z x + if q z.1 = some x then 1 else 0) (t + 1) k Z η) :
    Good r (pr ν) l R (sim ν h φ (fun s => test t q (T s)) u) N t k Z (η + √2 / (m + 1)) := by
  refine (g.tst hl (fun _ => ENNReal.toReal_nonneg) (pr_one ν) h0 ⟨t, ht⟩ (fun z => q z.1) hq room).of_le (fun _ => le_rfl)
    fun U => le_of_eq ?_
  have c : ‖((√(m + 1) : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / (m + 1) := by
    rw [norm_inv, Complex.norm_real, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), one_div]
  simp only [sim, Samples.test, dif_pos ht, Tree.form, smul_mulVec, form_smul, lift_test, c, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem Good.tests (hl : 0 < l) (h0 : 0 ≤ η) (L : List ((Fin S.K → S.X) → Option X)) (ht : t + L.length ≤ 2 * n)
    (hq : ∀ q ∈ L, ∀ z x, q z.1 = some x → x ∈ Z z) (room : ∀ z, k + #(Z z) ≤ n)
    (g : Good r (pr ν) l R (sim ν h φ T u) (fun z x => N z x + (L.map fun q => if q z.1 = some x then 1 else 0).sum) (t + L.length) k Z η) :
    Good r (pr ν) l R (sim ν h φ (fun s => tests L t (T s)) u) N t k Z (η + L.length * (√2 / (m + 1))) := by
  induction L generalizing N t with
  | nil => simpa [Samples.tests] using g
  | cons q L ih =>
    rw [List.length_cons] at ht g ⊢
    have := Good.test hl (N := N) (by positivity) (by omega) q (hq q List.mem_cons_self) room
      (ih (t := t + 1) (by omega) (fun q' m => hq q' (List.mem_cons_of_mem _ m)) (by
        simpa only [List.map_cons, List.sum_cons, add_assoc, add_comm 1] using g))
    simpa only [Samples.tests, Nat.cast_add_one, add_mul, one_mul, add_assoc] using this

/-! ## Layers -/
section Layer
variable (l : Finset (Fin S.K)) (f : S.X → Prog (G ⊕ X) (Both RG X Y) S.V)
/-- The points that a layer reads. -/
def read (z : S.Basis) : Finset X := (readers l f).biUnion fun i => (point (f (z.1 i))).toFinset
theorem card_read (z) : #(read l f z) ≤ #(readers l f) :=
  (card_biUnion_le_card_mul _ _ 1 fun i _ => by cases point (f (z.1 i)) <;> simp).trans_eq (mul_one _)
variable {l f}
theorem mem_read {z : S.Basis} {x} : x ∈ read l f z ↔ ∃ i ∈ l, point (f (z.1 i)) = some x := by
  simp only [read, readers, mem_biUnion, Option.mem_toFinset, Option.mem_def]
  split_ifs with c
  · rfl
  · simp only [notMem_empty, false_and, exists_false, false_iff]
    exact fun ⟨i, _, e⟩ => c ⟨z.1 i, by simp [e]⟩
theorem firsts_read : ∀ q ∈ firsts l f, ∀ (z : S.Basis) x, q z.1 = some x → x ∈ read l f z := by
  intro q hq z x e
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
  dsimp only at e
  split_ifs at e
  exact mem_biUnion.2 ⟨i, mem_toList.1 hi, by simp [e]⟩
theorem firsts_count (z : S.Basis) (x) :
    ((firsts l f).map fun q => if q z.1 = some x then 1 else 0).sum = if x ∈ read l f z then 1 else 0 := by
  rw [firsts, List.map_map, sum_map_toList]
  split_ifs with c
  · obtain ⟨i, hi, least⟩ := exists_min_image (l.filter fun i => point (f (z.1 i)) = some x) id (by simpa [Finset.Nonempty] using mem_read.1 c)
    obtain ⟨hi, e⟩ := mem_filter.1 hi
    rw [readers, if_pos ⟨z.1 i, by simp [e]⟩, sum_eq_single_of_mem i hi fun j hj ne => ?_]
    · simp only [Function.comp]
      exact if_pos ((if_neg fun ⟨j, hj, lt, e'⟩ => lt.not_ge (least j (mem_filter.2 ⟨hj, e'.trans e⟩))).trans e)
    · refine if_neg fun e' => ?_
      dsimp only at e'
      split_ifs at e' with c'
      exact c' ⟨i, hi, lt_of_le_of_ne (least j (mem_filter.2 ⟨hj, e'⟩)) ne.symm, e.trans e'.symm⟩
  · refine sum_eq_zero fun i hi => if_neg fun e => c ?_
    dsimp only at e
    split_ifs at e
    exact mem_biUnion.2 ⟨i, hi, by simp [e]⟩
end Layer
theorem feed_plain [Zero β] {a : G → Bool} (O : X → Y) (y : Option Y) {f : Prog (G ⊕ X) (Both RG X Y) β} {k}
    (u : Law.Plain (Sum.elim a fun _ => false) f k) : fixSide O f = feed y f := by
  induction f generalizing k with
  | ret b => rfl
  | draw p g ih => exact u.elim
  | ask x g ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun v => ih v (u.2.2 v))
    · exact absurd u.1 (by simp)
theorem feed_lead [Zero β] {a : G → Bool} (O : X → Y) {f : Prog (G ⊕ X) (Both RG X Y) β} {k} (u : Lead a k f) :
    fixSide O f = feed ((point f).bind fun x => some (O x)) f := by
  rcases f with b | ⟨p, g⟩ | ⟨x | x, g⟩
  · rfl
  · exact u.elim
  · exact feed_plain O _ u
  · exact feed_plain (f := g (O x)) O (some (O x)) (u _)
variable (h) in
/-- What a layer does to the attacker's registers, on a table. -/
def adds (u : σ) (l : Finset (Fin S.K)) (f : S.X → Prog (G ⊕ X) (Both RG X Y) S.V) (D : X → Option Y) : Equiv.Perm S.Basis :=
  shiftPerm l fun x => value h u (feed ((point (f x)).bind D) (f x))
theorem lift_layer (s : Fin r → Y) (U : (Place X n m → Option Y) × S.Basis → ℂ) (l : Finset (Fin S.K)) (f : S.X → Prog (G ⊕ X) (Both RG X Y) S.V) :
    (fun z => shift (S := regs S X n m r) l (fun x => value h u (feed (x.2.map s) (f x.1))) (fun z => lift s U (load l f z)) (load l f z)) =
      lift s (loc (fun κ x => κ (inl (inl x))) (fun _ _ => 1) (adds h u l f) U) := by
  funext z
  simp only [shift, load, Equiv.swap_apply_self, lift, loc, one_mul]
  refine ite_congr rfl (fun c => ?_) fun _ => rfl
  congr 3
  refine Prod.ext rfl (Prod.ext (funext fun i => ite_congr rfl (fun hi => ?_) fun _ => rfl) rfl)
  simp only [c.1 i, Equiv.swap_apply_left, if_pos hi, Option.map_bind]
  rfl

theorem good (hφ : ∀ y, φ y ≤ 1) (hl : 0 < l) (hr : n + 2 * n * m ≤ r) (b : α) {a c j} (T : Tree S (G ⊕ X) (Both RG X Y) α) {q d e w k}
    (caps : T.Caps c (Lead a j) q d e) (reads : Reads T w) (room : k + w ≤ n) (u : σ) :
    Good r (pr ν) l (real ν h φ T u) (sim (n := n) (m := m) (r := r) ν h φ (fun s => pool s b T (2 * k)) u) (fun _ _ => 0) (2 * k) k (fun _ => ∅)
      (2 * w * (√2 / (m + 1))) := by
  have hp (y) : 0 ≤ pr ν y := ENNReal.toReal_nonneg
  have one := pr_one ν
  induction T generalizing q d e w k u with
  | ret x =>
    intro g U o i s
    have e1 : sim ν h φ (fun s : Fin r → Y => pool s b (.ret x : Tree S (G ⊕ X) (Both RG X Y) α) (2 * k)) u U = φ (x, u) * .ofReal (sq (wt₂ (pr ν)) U) := by
      rw [← mass_lift one (fresh_nonempty hr) o, ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hp _) (mass_nonneg _),
        mul_sum]
      exact sum_congr (by congr) fun s _ => by
        rw [iid_apply, ENNReal.ofReal_mul (prod_nonneg fun _ _ => hp _), mul_left_comm]; rfl
    have e2 : real ν h φ (.ret x) u g ≤ φ (x, u) * .ofReal (sq (wt₂ (pr ν)) g) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (ENNReal.ofReal_le_ofReal (p := ∑ O : X → Y, (∏ x, pr ν (O x)) *
        mass fun z => g (fun x => some (O x), z)) ?_) _)
      · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hp _) (mass_nonneg _), mul_sum]
        exact sum_congr rfl fun s _ => by rw [iid_apply, ENNReal.ofReal_mul (prod_nonneg fun _ _ => hp _), mul_left_comm]; rfl
      · rw [sq, Fintype.sum_prod_type (f := fun a => wt₂ (pr ν) a * ‖g a‖ ^ 2)]
        refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image fun (O : X → Y) x => some (O x)))
          fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (wt_nonneg hp _) (sq_nonneg _))
        rw [sum_image fun O _ O' _ e => funext fun x => Option.some.inj (congrFun e x)]
        exact sum_congr rfl fun O _ => mul_sum _ _ _
    have tri : nrm (wt₂ (pr ν)) g ≤ nrm (wt₂ (pr ν)) U + gap n m (pr ν) (fun _ _ => 0) g U := by
      have := nrm_add (w := wt₂ (pr ν)) (fun a => wt_nonneg hp _) (avg m (pr ν) U)
        (((-1 : ℝ) : ℂ) • (avg m (pr ν) U - spare n (cmp (pr ν) (fun _ _ => 0) g)))
      rw [show avg m (pr ν) U + ((-1 : ℝ) : ℂ) • (avg m (pr ν) U - spare n (cmp (pr ν) (fun _ _ => 0) g)) =
        spare n (cmp (pr ν) (fun _ _ => 0) g) by simp] at this
      simp only [nrm, gap, sq_spare one, sq_cmp one, sq_smul, neg_one_sq, one_mul] at this ⊢
      exact this.trans (add_le_add (Real.sqrt_le_sqrt (sq_avg one hp U)) le_rfl)
    have g0 : 0 ≤ gap n m (pr ν) (fun _ _ => 0) g U := nrm_nonneg _
    have lin := (pow_le_pow_left₀ (nrm_nonneg _) tri 2).trans (sq_add_le_linear hl)
    rw [nrm_wt hp, nrm_wt hp] at lin
    rw [e1]
    refine e2.trans ((mul_le_mul_right ((ENNReal.ofReal_le_ofReal lin).trans ENNReal.ofReal_add_le) _).trans ?_)
    rw [mul_add, ENNReal.ofReal_mul (by positivity), mul_left_comm]
    exact add_le_add le_rfl ((mul_le_of_le_one_left' (hφ _)).trans (err_mono hl g0
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (nrm_nonneg _)))))
  | draw p T ih =>
    refine (Good.mix p fun x hx => ih x (caps x hx) (reads x hx) room u).of_le (fun g => le_of_eq ?_) fun U => le_of_eq ?_ <;>
      simp only [real, sim, pool, Tree.fixSide, Tree.form, ← ENNReal.tsum_mul_left, mul_sum] <;>
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable] <;>
      exact sum_congr rfl fun _ _ => tsum_congr fun _ => mul_left_comm _ _ _
  | act j op T ih =>
    refine (Good.act hl hp (by positivity) caps.1 fun o => ih o (caps.2 o) (reads o) room u).of_le (fun g => le_of_eq ?_) fun U => le_of_eq ?_ <;>
      simp only [real, sim, pool, Tree.fixSide, Tree.form, lift_widen, mul_sum]
    · exact sum_comm
    · exact sum_comm
  | ask x T ih =>
    rcases x with x | x
    · refine (Good.mix (h x u) fun y _ => ih y.1 (caps.2 _) (reads.2 _) room y.2).of_le (fun g => le_of_eq ?_) fun U => le_of_eq ?_ <;>
        simp only [real, sim, pool, Tree.fixSide, Tree.form, ← ENNReal.tsum_mul_left, mul_sum] <;>
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable] <;>
        exact sum_congr rfl fun _ _ => tsum_congr fun _ => mul_left_comm _ _ _
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ w from reads.1)
    have last (y : Y) := Good.test (N := fun _ x' => 0 + if some x = some x' then 1 else 0) (Z := fun _ => {x}) (k := k) (t := 2 * k + 1) hl
      (by positivity) (by omega) (fun _ => some x) (by simp) (by simp; omega)
      ((ih y (w := w) (k := k + 1) (caps.2 y) (reads.2 y) (by omega) u).shut one (by simp) fun _ _ => by split_ifs <;> simp)
    have mid := Good.loc hl hp one (by positivity) (c := fun (y : Y) D _ => if D x = some y then 1 else 0)
      (fun D _ => by cases D x <;> simp [apply_ite fun z : ℂ => ‖z‖ ^ 2]) (fun _ => 1) (by simp) (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ _ e => ⟨by rw [e x (mem_singleton_self x)], rfl⟩) last
    refine ((Good.test (N := fun _ _ => 0) hl (by positivity) (by omega) (fun _ => some x) (by simp) (by simp; omega)
      (mid.of_le (fun g => le_of_eq ?_) fun U => ?_)).grow).mono hl (by positivity) (le_of_eq (by push_cast; ring))
    · simp only [real]
      rw [sum_comm]
      refine sum_congr rfl fun O _ => ?_
      rw [sum_eq_single (O x) (fun y _ hy => ?_) (by simp)]
      · simp [loc, Tree.fixSide]
      · simp [loc, hy.symm, show (fun _ : S.Basis => (0 : ℂ)) = 0 from rfl]
    · simp only [sim, Tree.form]
      rw [sum_comm]
      refine sum_le_sum fun s _ => ?_
      rw [← mul_sum, ← (Equiv.ofBijective _ outcome_bijective).symm.sum_comp, Fintype.sum_option]
      refine mul_le_mul_right (le_add_left (le_of_eq (sum_congr rfl fun y _ => ?_))) _
      have e : outcome ((Equiv.ofBijective _ (outcome_bijective (Y := Y))).symm (some y)) = some y := Equiv.ofBijective_apply_symm_apply _ _ _
      have v : (diagonal fun z : (regs S X n m r).Basis => if (z.2.2.2 (inl (inl x))).map s = some y then (1 : ℂ) else 0) *ᵥ lift s U =
          lift s (loc (fun κ x => κ (inl (inl x))) (fun D _ => if D x = some y then 1 else 0) (fun _ => 1) U) := by
        funext z
        simp only [mulVec_diagonal, lift, loc]
        split_ifs <;> simp
      simp only [e, Option.elim]
      rw [← v]
      split_ifs with c
      · rfl
      · have : (diagonal fun z : (regs S X n m r).Basis => if (z.2.2.2 (inl (inl x))).map s = some y then (1 : ℂ) else 0) = 0 := by
          rw [← diagonal_zero]; congr; funext z
          exact if_neg fun e => c (by obtain ⟨i, -, e⟩ := Option.map_eq_some_iff.1 e; exact ⟨i, e⟩)
        simp only [this, zero_mulVec, form_zero]
  | layer s f T ih =>
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' reads.1
    have len : (firsts s f).length = #(readers s f) := by simp [firsts]
    have fit (z) : k + #(read s f z) ≤ n := by have := card_read s f z; omega
    have last := Good.tests (N := fun z x => 0 + if x ∈ read s f z then 1 else 0) (Z := read s f) (k := k) (t := 2 * k + #(readers s f))
      (R := real ν h φ T u) (T := fun s' => pool s' b T (2 * k + 2 * #(readers s f))) (η := 2 * w * (√2 / (m + 1))) (u := u) (ν := ν) (h := h) (φ := φ) hl
      (by positivity) (firsts s f) (by omega) firsts_read fit (by
        have := (ih (w := w) (k := k + #(readers s f)) caps.2.2.2 (by simpa using reads.2) (by omega) u).shut one (card_read s f)
          (N' := fun z x => (0 + if x ∈ read s f z then 1 else 0) + if x ∈ read s f z then 1 else 0) fun _ _ => by split_ifs <;> simp
        simpa only [firsts_count, len, mul_add, add_assoc, ← two_mul] using this)
    have mid := Good.loc (N := fun z x => 0 + if x ∈ read s f z then 1 else 0) (Z := read s f) hl hp one (by positivity) (c := fun (_ : Unit) _ _ => 1) (by simp) (adds h u s f) (by simp +contextual)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ D D' z e => ⟨rfl, Prod.ext rfl (Prod.ext (funext fun i => ite_congr rfl (fun hi => ?_) fun _ => rfl) rfl)⟩)
      fun _ => last
    · refine ((Good.tests (N := fun _ _ => 0) (η := 2 * w * (√2 / (m + 1)) + (firsts s f).length * (√2 / (m + 1))) hl (by positivity) (firsts s f) (by omega) firsts_read fit (by
        simp only [firsts_count, len] at mid ⊢
        refine mid.of_le (fun g => le_of_eq ?_) fun U => le_of_eq ?_
        · simp only [real, Tree.fixSide, Tree.form, univ_unique, sum_singleton, fun O x => feed_lead O (caps.1 x)]
          exact sum_congr rfl fun O _ => by congr 2; funext z; exact (one_mul _).symm
        · simp only [sim, step, Tree.form, univ_unique, sum_singleton, pull_mulVec, lift_layer, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
          )).grow).mono hl (by positivity) (le_of_eq (by rw [len]; push_cast; ring))
    · dsimp only
      cases hx : point (f (z.1 i)) with
      | none => rfl
      | some x => rw [Option.bind_some, Option.bind_some, e x (mem_read.2 ⟨i, hi, hx⟩)]

theorem forms : Forms := by
  intro I G X Y α RG _ _ B a c j q d e n caps reads ν m r b i σ h φ u l hr hφ hl
  have one := pr_one ν
  let g₀ : (X → Option Y) × B.S.Basis → ℂ := fun a => if a.1 = fun _ => none then B.start a.2 else 0
  let U : (Place X n m → Option Y) × B.S.Basis → ℂ := fun a => if ∀ c, a.1 c = none ↔ ∃ x, c = inl (inl x) then B.start a.2 else 0
  have back : cmp (pr ν) (fun _ _ => 0) (cmp (pr ν) (fun _ _ => 0) g₀) = g₀ := by
    funext ⟨D, z⟩
    have : tens (fun _ : X => (1 : Matrix (Option Y) (Option Y) ℂ)) = 1 := by
      ext D D'
      by_cases e : D = D'
      · subst e; simp [tens]
      · rw [one_apply_ne e]; exact by_contra fun c => e (funext fun x => tens_ne c rfl)
    simp only [cmp]
    rw [show (fun D => (tens (fun _ : X => turn (pr ν) ^ (0 + 1)) *ᵥ fun D => g₀ (D, z)) D) = _ from rfl, mulVec_mulVec, tens_mul]
    simp [turn_turn one, this]
  have key := good (ν := ν) (h := h) hφ hl hr b (B.tree i) (k := 0) (caps.2 i) (reads i) (by simp) u (cmp (pr ν) (fun _ _ => 0) g₀) U
    (fun κ z o => if_neg fun s => o (congrArg Finset.card (filter_congr fun κ' _ => and_congr_left fun _ => ?_)))
    (fun κ κ' z o => if_congr (forall_congr' fun c => iff_congr ?_ Iff.rfl) rfl rfl) fun D z nz => ?_
  · have e1 (O : X → Y) : (fun z => cmp (pr ν) (fun _ _ => 0) g₀ (fun x => some (O x), z)) = B.start := by
      funext z; simp [cmp, g₀, mulVec, dotProduct, tens, turn]
    have e2 (s : Fin r → Y) : lift s U = (simulator B n m r b).start := by
      funext z
      have f : z.2.2.2 ∈ fresh X n m r ↔ (∀ c, (z.2.2.2 c).map s = none ↔ ∃ x, c = inl (inl x)) ∧ Distinct z.2.2.2 := by
        simp only [fresh, mem_filter, mem_univ, true_and, Option.map_eq_none_iff, Distinct]
      dsimp only [lift, simulator, U]
      by_cases c : (∀ i, (z.1 i).2 = none) ∧ z.2.2.2 ∈ fresh X n m r
      · rw [if_pos c, if_pos ⟨c.1, (f.1 c.2).2⟩, if_pos (f.1 c.2).1]
      · rw [if_neg c]
        split_ifs with c₁ c₂
        · exact absurd ⟨c₁.1, f.2 ⟨c₂, c₁.2⟩⟩ c
        · exact zero_div _
        · rfl
    have e3 : gap n m (pr ν) (fun _ _ => 0) (cmp (pr ν) (fun _ _ => 0) g₀) U = 0 := by
      rw [gap, back, show avg m (pr ν) U = spare n g₀ from funext fun ⟨ρ, z⟩ => ?_, sub_self]
      · simp [nrm, sq]
      have s (c : Fin (2 * n) × Fin m → Y) : (∀ k, join ρ c k = none ↔ ∃ x, k = inl (inl x)) ↔ Stacked ρ ∧ ρ ∘ inl = fun _ => none := by
        rw [and_comm, Sum.forall, Sum.forall, and_iff_left (by simp [join])]
        refine (and_congr_left' (by simp [join, funext_iff])).trans (and_congr_right fun e => forall_congr' fun j => ?_)
        have : ∀ x, ρ (inl x) = none := congrFun e
        simp [join, this, Option.isSome_iff_ne_none]
      simp only [avg, U, s, spare, g₀, ← sum_mul, ← Complex.ofReal_sum, mean_one one, ite_and]
      simp
    have e4 : nrm (wt₂ (pr ν)) (cmp (pr ν) (fun _ _ => 0) g₀) = 1 := by
      rw [nrm, sq_cmp one, sq, Fintype.sum_prod_type (f := fun a => wt₂ (pr ν) a * ‖g₀ a‖ ^ 2), sum_eq_single (fun _ => none)
        (fun D _ e => by simp [g₀, e]) (by simp), ← Real.sqrt_one, ← caps.1]
      simp [g₀, wt₂, wt, w₀, mass]
    simp only [real, sim, e1, e2, e3, e4] at key
    refine key.trans (le_of_eq ?_)
    congr 4; ring
  · have e (c) : (shape κ' c = shape κ c) ↔ (κ' c = none ↔ ∃ x, c = inl (inl x)) := by
      rw [← s c]; cases e : κ' c <;> cases e' : κ c <;> simp [shape, e, e']
    exact funext_iff.trans (forall_congr' e)
  · have := congrFun o.shape c
    cases e : κ c <;> cases e' : κ' c <;> simp_all [shape]
  · rw [back] at nz
    have : D = fun _ => none := by_contra fun c => nz (if_neg c)
    simp [this]
end Vrf.Qrom.Samples
