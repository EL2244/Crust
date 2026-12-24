import Mathlib
/-! Window cascade potential, max-plus form, monotonicity of 'pinned',
deterministic counting for the pinning lemma (Lemma 5). Stratum s+1, counting from 1, has index s here. -/
open Finset Classical
namespace SpotCheckBinding.CascadeBinding

/-- sup_s(c) = ceil min(σ n, log binom(n,c) + σ(n-c)). -/
def supF (σ n c : ℕ) : ℕ := Nat.clog 2 (min (2^(σ*n)) (n.choose c * 2^(σ*(n-c))))
/-- o_s = 3 + ceil log(n+1). -/
def oF (n : ℕ) : ℕ := 3 + Nat.clog 2 (n+1)

lemma g_step (σ n c : ℕ) (hc : c < n) :
    (c+1) * 2^σ * (n.choose (c+1) * 2^(σ*(n-(c+1)))) = (n-c) * (n.choose c * 2^(σ*(n-c))) := by
  have h := Nat.choose_succ_right_eq n c
  have e : σ*(n-c) = σ + σ*(n-(c+1)) := by
    have : n - c = (n-(c+1)) + 1 := by omega
    rw [this]; ring
  rw [e, pow_add]
  calc _ = (n.choose (c+1) * (c+1)) * (2^σ * 2^(σ*(n-(c+1)))) := by ring
    _ = _ := by rw [h]; ring

/-- sup_s is non-increasing. -/
theorem supF_antitone (σ n : ℕ) : Antitone (supF σ n) := by
  apply antitone_nat_of_succ_le
  intro c
  unfold supF
  apply Nat.clog_mono_right
  by_cases hc : c < n
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < c+1)]; simp
  by_cases h : (c+1) * 2^σ ≤ n - c
  · have : ∀ j, j ≤ c → 2^(σ*n) ≤ n.choose j * 2^(σ*(n-j)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have e := g_step σ n j (by omega)
        have h1 : (j+1) * 2^σ ≤ n - j :=
          le_trans (Nat.mul_le_mul_right _ (by omega)) (le_trans h (by omega))
        have h2 := Nat.mul_le_mul_right (n.choose j * 2^(σ*(n-j))) h1
        rw [← e] at h2
        exact le_trans (ih (by omega)) (Nat.le_of_mul_le_mul_left h2 (by positivity))
    exact le_min (min_le_left _ _) (le_trans (min_le_left _ _) (this c le_rfl))
  · have e := g_step σ n c hc
    have h2 := Nat.mul_le_mul_right (n.choose c * 2^(σ*(n-c))) (le_of_lt (not_le.mp h))
    rw [← e] at h2
    exact min_le_min_left _ (Nat.le_of_mul_le_mul_left h2 (by positivity))

/-! ### Max-plus form -/
/-- φ_0 = M, φ_{s+1} = (φ_s - C cov_s)^+ + a_s (truncated subtraction), a_s = sup_s(cor_s)+o_s. -/
def phi (M C : ℕ) (cov a : ℕ → ℕ) : ℕ → ℕ
  | 0 => M
  | s+1 => (phi M C cov a s - C * cov s) + a s
def base (M : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => M
  | T+1 => a T
/-- base_T + Σ_{strata T+1..J} (a - C c). -/
def window (M C : ℕ) (c a : ℕ → ℕ) (T J : ℕ) : ℤ :=
  base M a T + ∑ s ∈ Ico T J, ((a s : ℤ) - C * c s)

/-- Max-plus identity: φ_J = max_{T ≤ J} window_T. -/
theorem maxplus (M C : ℕ) (cov a : ℕ → ℕ) (J : ℕ) :
    IsGreatest {x | ∃ T ≤ J, x = window M C cov a T J} (phi M C cov a J : ℤ) := by
  induction J with
  | zero => exact ⟨⟨0, le_rfl, by simp [window, base, phi]⟩, by
      rintro x ⟨T, hT, rfl⟩; obtain rfl : T = 0 := by omega
      simp [window, base, phi]⟩
  | succ J ih =>
    obtain ⟨⟨T, hT, e⟩, hub⟩ := ih
    have ws : ∀ T ≤ J, window M C cov a T (J+1) = window M C cov a T J + (a J - C * cov J) := by
      intro T hT; simp [window, sum_Ico_succ_top hT, add_assoc]
    have wt : window M C cov a (J+1) (J+1) = a J := by simp [window, base]
    constructor
    · by_cases h : C * cov J ≤ phi M C cov a J
      · refine ⟨T, by omega, ?_⟩
        rw [ws T hT, ← e]; simp only [phi]; push_cast [h]; ring
      · refine ⟨J+1, le_rfl, ?_⟩
        rw [wt]; simp only [phi]; congr 1; omega
    · rintro x ⟨T', hT', rfl⟩
      rcases Nat.lt_or_ge T' (J+1) with h | h
      · rw [ws T' (by omega)]
        have := hub ⟨T', by omega, rfl⟩
        simp only [phi]
        have h2 : (phi M C cov a J : ℤ) - (C * cov J : ℕ) ≤ ((phi M C cov a J - C * cov J : ℕ) : ℤ) := by
          omega
        push_cast at h2 ⊢; linarith
      · obtain rfl : T' = J+1 := by omega
        rw [wt]; simp only [phi]; push_cast; linarith [Int.natCast_nonneg (phi M C cov a J - C * cov J)]

/-- Premise of WindowCondition: if φ_J > X and c ≤ cov, some window with c in place of cov
exceeds X. With a_s = sup_s(cor_s)+o_s and c = cor this is the ask half-step / unpinned case; with
a computed from cor BEFORE an answer and c = cor AFTER it (one sup at c-1) it is the answer half-step. -/
theorem premise (M C : ℕ) (cov c a : ℕ → ℕ) (J : ℕ) (X : ℤ) (hc : ∀ s < J, c s ≤ cov s)
    (h : X < phi M C cov a J) : ∃ T ≤ J, X < window M C c a T J := by
  obtain ⟨T, hT, e⟩ := (maxplus M C cov a J).1
  refine ⟨T, hT, lt_of_lt_of_le (e ▸ h) ?_⟩
  unfold window
  gcongr with s hs
  exact hc s (mem_Ico.mp hs).2

/-! ### Counting lemmas -/
/-- Union bound: tuples x with x_i ∈ Q_i on at least c coordinates. -/
theorem cover_count {A : Type} [Fintype A] (n c : ℕ) (Q : Fin n → Finset A) :
    (univ.filter fun x : Fin n → A => c ≤ (univ.filter fun i => x i ∈ Q i).card).card
      ≤ (∑ S ∈ powersetCard c (univ : Finset (Fin n)), ∏ i ∈ S, (Q i).card) * Fintype.card A ^ (n-c) := by
  have hsub : (univ.filter fun x : Fin n → A => c ≤ (univ.filter fun i => x i ∈ Q i).card) ⊆
      (powersetCard c (univ : Finset (Fin n))).biUnion
        fun S => Fintype.piFinset fun i => if i ∈ S then Q i else univ := by
    intro x hx
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨S, by simp [hc], Fintype.mem_piFinset.mpr fun i => ?_⟩
    split_ifs with h
    · exact (mem_filter.mp (hS h)).2
    · exact mem_univ _
  refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
  rw [sum_mul]
  refine sum_le_sum fun S hS => le_of_eq ?_
  have hc : S.card = c := (mem_powersetCard.mp hS).2
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_univ]
  rw [prod_ite]
  simp only [filter_mem_eq_inter, univ_inter, prod_const]
  congr 2
  rw [← hc, filter_not, card_sdiff_of_subset (filter_subset _ _)]; simp

/-- e_c(x) ≤ (Σ x)^c / c!. -/
theorem esymm_le {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (c : ℕ) :
    ∑ S ∈ powersetCard c s, ∏ i ∈ S, x i ≤ (∑ i ∈ s, x i)^c / c.factorial := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    cases c with
    | zero => simp
    | succ c => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | insert a s ha ih =>
    cases c with
    | zero => simp
    | succ c =>
      rw [powersetCard_succ_insert ha, sum_insert ha]
      have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
      have h1 : ∑ S ∈ (powersetCard c s).image (insert a), ∏ i ∈ S, x i
          ≤ x a * ∑ S ∈ powersetCard c s, ∏ i ∈ S, x i := by
        refine le_trans (sum_image_le_of_nonneg fun S _ => prod_nonneg fun i _ => hx i) ?_
        rw [mul_sum]
        refine sum_le_sum fun S hS => le_of_eq ?_
        exact prod_insert fun h => ha ((mem_powersetCard.mp hS).1 h)
      have h0 : ∑ S ∈ powersetCard (c+1) s ∪ (powersetCard c s).image (insert a), ∏ i ∈ S, x i
          ≤ ∑ S ∈ powersetCard (c+1) s, ∏ i ∈ S, x i
            + ∑ S ∈ (powersetCard c s).image (insert a), ∏ i ∈ S, x i := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun S _ => prod_nonneg fun i _ => hx i)
      have h2 := mul_le_mul_of_nonneg_left (ih c) (hx a)
      have h3 : ∀ k : ℕ, (∑ i ∈ s, x i)^(k+1) + (k+1) * x a * (∑ i ∈ s, x i)^k
          ≤ (x a + ∑ i ∈ s, x i)^(k+1) := by
        intro k
        induction k with
        | zero => simp; linarith
        | succ k ihk =>
          have := mul_le_mul_of_nonneg_right ihk (add_nonneg (hx a) hS)
          have t : 0 ≤ ((k:ℝ)+1) * x a * (∑ i ∈ s, x i)^k * x a := by have := hx a; positivity
          rw [pow_succ (x a + _)]; push_cast
          refine le_trans ?_ this
          ring_nf at t ⊢; linarith
      have hf : (0:ℝ) < c.factorial := by positivity
      refine le_trans h0 (le_trans (add_le_add (ih (c+1)) (h1.trans h2)) ?_)
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (h3 c) (by positivity))
      rw [Nat.factorial_succ]; push_cast; field_simp

/-- Pinning lemma, covering probability: if |X| = 2^(q+C) and the n lists have total size ≤ 2^q, a uniform
tuple of points is covered ≥ c times with probability ≤ 2^(-Cc)/c!. -/
theorem cover_prob {X : Type} [Fintype X] (n c q C : ℕ) (hX : Fintype.card X = 2^(q+C))
    (Q : Fin n → Finset X) (hQ : ∑ i, (Q i).card ≤ 2^q) :
    ((univ.filter fun x : Fin n → X => c ≤ (univ.filter fun i => x i ∈ Q i).card).card : ℝ)
      / (Fintype.card (Fin n → X)) ≤ 1 / (2^(C*c) * c.factorial) := by
  by_cases hc : c ≤ n
  swap
  · rw [filter_eq_empty_iff.mpr]
    · simp
    · intro x _ h
      have := le_trans h (card_le_univ _); simp at this; omega
  have h1 : ((univ.filter fun x : Fin n → X => c ≤ (univ.filter fun i => x i ∈ Q i).card).card : ℝ)
      ≤ (∑ S ∈ powersetCard c (univ : Finset (Fin n)), ∏ i ∈ S, ((Q i).card : ℝ))
        * (Fintype.card X : ℝ) ^ (n-c) := by exact_mod_cast cover_count n c Q
  have h2 := esymm_le univ (fun i => ((Q i).card : ℝ)) (fun _ => by positivity) c
  have h3 : ∑ i, ((Q i).card : ℝ) ≤ 2^q := by exact_mod_cast hQ
  have h4 : (∑ i, ((Q i).card : ℝ))^c / c.factorial ≤ (2^q)^c / c.factorial := by
    gcongr
  have h5 := h1.trans (mul_le_mul_of_nonneg_right (h2.trans h4) (by positivity))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Fintype.card_fun, Fintype.card_fin, hX, div_le_iff₀ (by positivity)]
  refine h5.trans (le_of_eq ?_)
  rw [hX, Nat.add_sub_cancel_left]; push_cast; field_simp; ring

/-- Pinning lemma: a prefix has ≤ 2^sup(c) extensions with cor = c. -/
theorem ext_count (σ n c : ℕ) (ans : Fin n → Option (Fin (2^σ))) :
    (univ.filter fun D : Fin n → Fin (2^σ) =>
      (univ.filter fun i => ans i = some (D i)).card = c).card ≤ 2 ^ supF σ n c := by
  refine le_trans (le_min ?_ ?_) (Nat.le_pow_clog (by norm_num) _)
  · refine le_trans (card_le_univ _) (le_of_eq ?_); simp [pow_mul]
  · have h := cover_count n c (fun i => (ans i).toFinset)
    refine le_trans (card_le_card ?_) (le_trans h ?_)
    · intro D hD
      have := (mem_filter.mp hD).2
      simp only [mem_filter, mem_univ, true_and, Option.mem_toFinset, Option.mem_def]
      exact this.ge
    · rw [Fintype.card_fin, ← pow_mul]
      apply Nat.mul_le_mul_right
      refine le_trans (sum_le_card_nsmul _ _ 1 fun S _ => ?_) (by simp)
      refine prod_le_one fun i _ => ?_
      cases ans i <;> simp

/-- Pinning lemma, layer step: #{χ ≤ g} ≤ 8 m0 2^g for all g ⇒ #{(z,D) : φ ≤ f} ≤ m0 2^f for all f. -/
theorem layer {P : Type} [Fintype P] (σ n m0 : ℕ) (chi : P → ℕ)
    (ans : P → Fin n → Option (Fin (2^σ)))
    (h : ∀ g, (univ.filter fun z => chi z ≤ g).card ≤ 8 * m0 * 2^g) (f : ℕ) :
    (univ.filter fun z : P × (Fin n → Fin (2^σ)) =>
      chi z.1 + (supF σ n (univ.filter fun i => ans z.1 i = some (z.2 i)).card + oF n) ≤ f).card
      ≤ m0 * 2^f := by
  by_cases ho : oF n ≤ f
  swap
  · rw [filter_eq_empty_iff.mpr (fun _ _ _ => by omega)]; simp
  set S := univ.filter fun z : P × (Fin n → Fin (2^σ)) =>
      chi z.1 + (supF σ n (univ.filter fun i => ans z.1 i = some (z.2 i)).card + oF n) ≤ f
  have h1 : S.card ≤ (8 * m0 * 2^(f - oF n)) * (range (n+1)).card := by
    apply card_le_mul_card_image_of_maps_to
      (f := fun z : P × (Fin n → Fin (2^σ)) => (univ.filter fun i => ans z.1 i = some (z.2 i)).card)
    · intro z _; have := card_le_univ (univ.filter fun i => ans z.1 i = some (z.2 i))
      simp at this ⊢; omega
    intro c _
    by_cases hc : supF σ n c + oF n ≤ f
    swap
    · rw [filter_eq_empty_iff.mpr]
      · simp
      · intro z hz e
        have := (mem_filter.mp hz).2; rw [e] at this; omega
    refine le_trans (card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (t := univ.filter fun z => chi z ≤ f - (supF σ n c + oF n)) ?_ (2 ^ supF σ n c) ?_) ?_
    · intro z hz
      have e := (mem_filter.mp hz).2
      have := (mem_filter.mp (mem_filter.mp hz).1).2
      rw [e] at this
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · intro z _
      refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (ext_count σ n c (ans z))
      · intro y hy
        have hy := mem_filter.mp (mem_coe.mp hy)
        have e := (mem_filter.mp hy.1).2
        rw [hy.2] at e
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, e⟩)
      · intro y hy y' hy' e
        exact Prod.ext ((mem_filter.mp (mem_coe.mp hy)).2.trans (mem_filter.mp (mem_coe.mp hy')).2.symm) e
    · refine le_trans (Nat.mul_le_mul_left _ (h _)) (le_of_eq ?_)
      have : f - oF n = supF σ n c + (f - (supF σ n c + oF n)) := by omega
      rw [this, pow_add]; ring
  refine h1.trans ?_
  have h2 : n + 1 ≤ 2 ^ Nat.clog 2 (n+1) := Nat.le_pow_clog (by norm_num) _
  rw [card_range]
  have : f = (f - oF n) + (3 + Nat.clog 2 (n+1)) := by unfold oF at *; omega
  calc _ ≤ 8 * m0 * 2^(f - oF n) * 2 ^ Nat.clog 2 (n+1) := Nat.mul_le_mul_left _ h2
    _ = _ := by conv_rhs => rw [this]
                ring

/-- Pinning lemma: χ = φ - C cov ≤ g iff cov ≥ c(z) = ceil((φ-g)/C). -/
theorem chi_iff (φ g C cov : ℕ) (hC : 0 < C) : φ - C * cov ≤ g ↔ (φ - g) ⌈/⌉ C ≤ cov := by
  rw [ceilDiv_le_iff_le_smul hC, smul_eq_mul]; omega

/-- Pinning lemma, mean: if #{φ ≤ f} ≤ m0 2^f for all f, then Σ_{z : c(z) ≥ 1} 2^(-C c(z))/c(z)! ≤ (e-1) m0 2^g. -/
theorem mean_bound {P : Type} [Fintype P] (φ : P → ℕ) (m0 C g : ℕ) (hC : 0 < C)
    (h : ∀ f, (univ.filter fun z => φ z ≤ f).card ≤ m0 * 2^f) :
    ∑ z ∈ univ.filter (fun z => 1 ≤ (φ z - g) ⌈/⌉ C),
      (1:ℝ) / (2^(C * ((φ z - g) ⌈/⌉ C)) * ((φ z - g) ⌈/⌉ C).factorial)
      ≤ (Real.exp 1 - 1) * (m0 * 2^g) := by
  obtain ⟨N, hN⟩ := Finite.exists_le (fun z => (φ z - g) ⌈/⌉ C)
  rw [← sum_fiberwise_of_maps_to (t := Ico 1 (N+1)) (g := fun z => (φ z - g) ⌈/⌉ C)
    (fun z hz => mem_Ico.mpr ⟨(mem_filter.mp hz).2, Nat.lt_succ_of_le (hN z)⟩)]
  have he := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (N+1)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at he
  simp only [one_pow, Nat.factorial_zero, Nat.cast_one, div_one, zero_add] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr he) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [sum_congr rfl (g := fun _ => (1:ℝ) / (2^(C*c) * c.factorial))
    (fun z hz => by rw [(mem_filter.mp hz).2]), sum_const, nsmul_eq_mul]
  have : (((univ.filter fun z => 1 ≤ (φ z - g) ⌈/⌉ C).filter fun z => (φ z - g) ⌈/⌉ C = c).card : ℝ)
      ≤ m0 * 2^(g + C*c) := by
    have := le_trans (card_le_card (s := (univ.filter fun z => 1 ≤ (φ z - g) ⌈/⌉ C).filter
      fun z => (φ z - g) ⌈/⌉ C = c) (fun z hz => mem_filter.mpr ⟨mem_univ _, by
        have := (chi_iff (φ z) g C c hC).mpr (mem_filter.mp hz).2.le
        omega⟩)) (h (g + C*c))
    exact_mod_cast this
  refine le_trans (mul_le_mul_of_nonneg_right this (by positivity)) (le_of_eq ?_)
  rw [pow_add]; field_simp

/-! ### The cascade -/
variable (M : ℕ) (n σ : ℕ → ℕ)
/-- Strings z_s = (u, D_1..D_s). -/
def Z : ℕ → Type
  | 0 => Fin (2^M)
  | s+1 => Z s × (Fin (n s) → Fin (2^σ s))
instance instF : ∀ s, Fintype (Z M n σ s)
  | 0 => inferInstanceAs (Fintype (Fin _))
  | s+1 => letI := instF s; inferInstanceAs (Fintype (_ × _))

/-- A database: asked points at labels (s,i) and *, and (cut) answers of some asked points. -/
structure DB (X : Type) where
  asked : ∀ s, Fin (n s) → X → Prop
  ans : ∀ s, Fin (n s) → X → Option (Fin (2^σ s))
  star : X → Prop
  ans_asked : ∀ s i x y, ans s i x = some y → asked s i x

variable {M n σ} {X : Type}
def DB.le (d d' : DB n σ X) : Prop :=
  (∀ s i x, d.asked s i x → d'.asked s i x) ∧ (∀ s i x y, d.ans s i x = some y → d'.ans s i x = some y)
    ∧ ∀ x, d.star x → d'.star x

variable (C : ℕ) (E : ∀ s, Fin (n s) → Z M n σ s → X)
noncomputable def cov (d : DB n σ X) (s : ℕ) (z : Z M n σ s) : ℕ :=
  (univ.filter fun i => d.asked s i (E s i z)).card
noncomputable def cor (d : DB n σ X) (s : ℕ) (z : Z M n σ s × (Fin (n s) → Fin (2^σ s))) : ℕ :=
  (univ.filter fun i => d.ans s i (E s i z.1) = some (z.2 i)).card
noncomputable def Phi (d : DB n σ X) : ∀ s, Z M n σ s → ℕ
  | 0, _ => M
  | s+1, z => (Phi d s z.1 - C * cov E d s z.1) + (supF (σ s) (n s) (cor E d s z) + oF (n s))
/-- pinned: (*;E_*(z)) ∈ DB and φ_J ≤ C - 74 (as φ_J + 74 ≤ C). -/
def pinned (d : DB n σ X) (J : ℕ) (Es : Z M n σ J → X) (z : Z M n σ J) : Prop :=
  d.star (Es z) ∧ Phi C E d J z + 74 ≤ C

theorem cor_le_cov (d : DB n σ X) (s : ℕ) (z) : cor E d s z ≤ cov E d s z.1 :=
  card_le_card fun _ hi => mem_filter.mpr ⟨mem_univ _, d.ans_asked _ _ _ _ (mem_filter.mp hi).2⟩

theorem Phi_anti {d d' : DB n σ X} (h : d.le d') : ∀ s z, Phi C E d' s z ≤ Phi C E d s z
  | 0, _ => le_rfl
  | s+1, z => by
    have a := Phi_anti h s z.1
    have b : cov E d s z.1 ≤ cov E d' s z.1 :=
      card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h.1 _ _ _ (mem_filter.mp hi).2⟩
    have c : cor E d s z ≤ cor E d' s z :=
      card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h.2.1 _ _ _ _ (mem_filter.mp hi).2⟩
    have e := supF_antitone (σ s) (n s) c
    have b' := Nat.mul_le_mul_left C b
    simp only [Phi]; omega

/-- 'pinned' is monotone in DB. -/
theorem pinned_mono {d d' : DB n σ X} (h : d.le d') (J : ℕ) (Es) (z : Z M n σ J)
    (hp : pinned C E d J Es z) : pinned C E d' J Es z :=
  ⟨h.2.2 _ hp.1, le_trans (Nat.add_le_add_right (Phi_anti C E h J z) _) hp.2⟩

/-- Along a chain of prefixes the cascade's potential is the scalar recursion phi. -/
theorem Phi_eq_phi (d : DB n σ X) (z : ∀ s, Z M n σ s) (hz : ∀ s, (z (s+1)).1 = z s) (J : ℕ) :
    Phi C E d J (z J) = phi M C (fun s => cov E d s (z s))
      (fun s => supF (σ s) (n s) (cor E d s (z (s+1))) + oF (n s)) J := by
  induction J with
  | zero => rfl
  | succ J ih => simp only [Phi, phi, hz, ih]

/-- Window theorem, both half-steps. d = DB before the step, d' = DB after it, with every point answered in d'
already asked in d (d' = d, or d' = d plus one answer). If φ_J(d) > C-74 then the window
inequality holds for some T with c = cor(d') in the subtracted term and all sups at cor(d); with cor_step this gives the premise of WindowCondition. -/
theorem halfstep (d d' : DB n σ X) (hd : ∀ s i x y, d'.ans s i x = some y → d.asked s i x)
    (z : ∀ s, Z M n σ s) (hz : ∀ s, (z (s+1)).1 = z s) (J : ℕ) (h : ¬ Phi C E d J (z J) + 74 ≤ C) :
    ∃ T ≤ J, (C:ℤ) - 74 < window M C (fun s => cor E d' s (z (s+1)))
      (fun s => supF (σ s) (n s) (cor E d s (z (s+1))) + oF (n s)) T J := by
  apply premise M C (fun s => cov E d s (z s))
  · intro s _
    show cor E d' s (z (s+1)) ≤ cov E d s (z s)
    rw [← hz s]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hd _ _ _ _ (mem_filter.mp hi).2⟩
  · rw [← Phi_eq_phi C E d z hz]; omega

/-- Pinning lemma, deterministic part. If for each stratum s < J and g at most 7 m0 2^g prefixes have
c(z) ≥ 1 and are covered c(z) times (the Chernoff event), then #{z_J : φ_J ≤ f} ≤ m0 2^f. -/
theorem pinning_bound_det (hC : 0 < C) (d : DB n σ X) (m0 : ℕ) (hm : 1 ≤ m0) (J : ℕ)
    (good : ∀ s < J, ∀ g, (univ.filter fun z : Z M n σ s => 1 ≤ (Phi C E d s z - g) ⌈/⌉ C ∧
      (Phi C E d s z - g) ⌈/⌉ C ≤ cov E d s z).card ≤ 7 * (m0 * 2^g)) (f : ℕ) :
    (univ.filter fun z : Z M n σ J => Phi C E d J z ≤ f).card ≤ m0 * 2^f := by
  induction J generalizing f with
  | zero =>
    by_cases h : M ≤ f
    · refine le_trans (card_le_univ _) ?_
      have : Fintype.card (Z M n σ 0) = 2^M := Fintype.card_fin _
      rw [this]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) h) (Nat.le_mul_of_pos_left _ hm)
    · rw [filter_eq_empty_iff.mpr]
      · simp
      · intro _ _; exact h
  | succ J ih =>
    have ih := ih (fun s hs => good s (by omega))
    refine le_trans (le_of_eq ?_) (layer (σ J) (n J) m0
      (fun z : Z M n σ J => Phi C E d J z - C * cov E d J z)
      (fun z i => d.ans J i (E J i z)) (fun g => ?_) f)
    · congr
    · have := add_le_add (ih g) (good J (by omega) g)
      refine le_trans (le_trans (card_le_card ?_) (card_union_le _ _)) (this.trans (le_of_eq (by ring)))
      intro z hz
      have h1 := (chi_iff _ g C _ hC).mp (mem_filter.mp hz).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases h0 : (Phi C E d J z - g) ⌈/⌉ C ≤ 0
      · left; simpa using (chi_iff _ g C 0 hC).mpr h0
      · right; exact ⟨by omega, h1⟩

/-! ### The pinning lemma, full statement (random maps) -/
/-- Uniform probability on a finite type. -/
noncomputable def pr {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card α

lemma pr_mono {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : pr p ≤ pr q := by
  unfold pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩

lemma pr_union {α ι : Type} [Fintype α] (s : Finset ι) (q : ι → α → Prop) (p : α → Prop)
    (h : ∀ a, p a → ∃ i ∈ s, q i a) : pr p ≤ ∑ i ∈ s, pr (q i) := by
  unfold pr
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : (univ.filter p).card ≤ ∑ i ∈ s, (univ.filter (q i)).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro a ha
    obtain ⟨i, hi, hq⟩ := h a (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
  exact_mod_cast this

lemma pr_eq {α : Type} [Fintype α] (p : α → Prop) :
    pr p = (∑ a, if p a then (1:ℝ) else 0) / Fintype.card α := by
  unfold pr; rw [sum_boole]

lemma pr_le_one {α : Type} [Fintype α] (p : α → Prop) : pr p ≤ 1 := by
  unfold pr
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)

lemma pr_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (p : α × β → Prop) (bad : α → Prop)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ a, ¬ bad a → pr (fun b => p (a, b)) ≤ ε) : pr p ≤ pr bad + ε := by
  have hα : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have e : pr p = (∑ a, pr (fun b => p (a, b))) / Fintype.card α := by
    simp only [pr_eq]
    rw [Fintype.sum_prod_type, ← sum_div, Fintype.card_prod, div_div, mul_comm]; push_cast; rfl
  have : ∑ a, pr (fun b => p (a, b)) ≤ ∑ a, ((if bad a then (1:ℝ) else 0) + ε) :=
    sum_le_sum fun a _ => by
      split_ifs with hb
      · linarith [pr_le_one (fun b => p (a, b))]
      · linarith [h a hb]
  rw [e, pr_eq bad]
  refine le_trans (div_le_div_of_nonneg_right this hα.le) (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- Chernoff bound for independent uniform coordinates. -/
theorem chernoff {P Ω : Type} [Fintype P] [Fintype Ω] [Nonempty Ω] (A : P → Ω → Prop) (μ lam : ℝ)
    (t : ℕ) (hl : 1 ≤ lam) (hμ : ∑ z, pr (A z) ≤ μ) :
    pr (fun ω : P → Ω => t ≤ (univ.filter fun z => A z (ω z)).card)
      ≤ Real.exp ((lam - 1) * μ) / lam^t := by
  have hΩ : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ ω : P → Ω, (if t ≤ (univ.filter fun z => A z (ω z)).card then (1:ℝ) else 0) * lam^t
      ≤ ∏ z, if A z (ω z) then lam else 1 := by
    intro ω
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    split_ifs with h
    · rw [one_mul]; exact pow_le_pow_right₀ hl h
    · rw [zero_mul]; positivity
  have h2 : ∑ ω : P → Ω, ∏ z, (if A z (ω z) then lam else 1) = ∏ z, ∑ x, if A z x then lam else 1 := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∀ z, (∑ x, if A z x then lam else 1)
      ≤ Fintype.card Ω * Real.exp ((lam - 1) * pr (A z)) := by
    intro z
    have : (∑ x, if A z x then lam else 1) = Fintype.card Ω * ((lam - 1) * pr (A z) + 1) := by
      have : ∀ x, (if A z x then lam else 1) = (lam - 1) * (if A z x then (1:ℝ) else 0) + 1 := by
        intro x; split_ifs <;> ring
      rw [pr_eq, sum_congr rfl (fun x _ => this x), sum_add_distrib, ← mul_sum, sum_const,
        card_univ, nsmul_eq_mul]
      field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hΩ.le
  have h4 : ∏ z, (∑ x, if A z x then lam else 1)
      ≤ (Fintype.card Ω : ℝ) ^ Fintype.card P * Real.exp ((lam - 1) * μ) := by
    refine le_trans (prod_le_prod₀ (fun z _ => sum_nonneg fun x _ => by split_ifs <;> linarith)
      fun z _ => h3 z) ?_
    rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum]
    have : 0 ≤ lam - 1 := by linarith
    gcongr
  have h5 := (sum_le_sum fun ω (_ : ω ∈ univ) => h1 ω).trans (h2.le.trans h4)
  rw [← sum_mul] at h5
  rw [pr_eq, Fintype.card_fun, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [mul_comm (Real.exp _)]
  convert h5

lemma const1 (k : ℕ) : Real.exp ((4 - 1) * ((Real.exp 1 - 1) * (168 * k))) / 4^(7 * (168 * k))
    ≤ (1/2:ℝ)^(1102 * k) := by
  have h : Real.exp (3 * ((Real.exp 1 - 1) * 168)) ≤ 2^1250 := by
    rw [← Real.exp_log (x := 2) (by norm_num), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := Real.exp_one_lt_d9; have := Real.log_two_gt_d9
    push_cast; linarith
  have e : (4 - 1) * ((Real.exp 1 - 1) * (168 * k)) = k * (3 * ((Real.exp 1 - 1) * 168)) := by ring
  rw [e, Real.exp_nat_mul, ← mul_assoc 7, pow_mul _ _ k, pow_mul _ _ k, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, one_div, inv_pow, eq_inv_mul_iff_mul_eq₀ (by positivity),
    ← pow_add, show 1102 + 1250 = 2 * (7 * 168) by norm_num]

lemma const2 (k : ℕ) : Real.exp ((3 * 2^69 - 1) * ((168 * k) / 2^74)) / (3 * 2^69)^(16 * k)
    ≤ (1/2:ℝ)^(1106 * k) := by
  have h : Real.exp ((3 * 2^69 - 1) * (168 / 2^74)) ≤ 3^16 / 2^2 := by
    calc _ ≤ Real.exp ((16:ℕ) * 1) := Real.exp_le_exp.mpr (by norm_num)
      _ = Real.exp 1 ^ 16 := Real.exp_nat_mul _ _
      _ ≤ 2.7182818286 ^ 16 := pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le _
      _ ≤ _ := by norm_num
  have e : (3 * 2^69 - 1) * ((168 * (k:ℝ)) / 2^74) = k * ((3 * 2^69 - 1) * (168 / 2^74)) := by ring
  rw [e, Real.exp_nat_mul, pow_mul, pow_mul, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, ← pow_mul, one_div, inv_pow, show 1106 = 69*16 + 2 by norm_num, pow_add]
  generalize hx : (2:ℝ)^(69*16) = x
  have : x ≠ 0 := by rw [← hx]; positivity
  field_simp

/-- Pinning lemma, stratum step over a uniform E_s (k = Q'+1, m0 = 168 k). -/
theorem stratum {P X : Type} [Fintype P] [Fintype X] (n q C k : ℕ) (hk : 1 ≤ k) (hC : 0 < C)
    (hX : Fintype.card X = 2^(q+C)) (Q : Fin n → Finset X) (hQ : ∑ i, (Q i).card ≤ 2^q)
    (φ : P → ℕ) (h : ∀ f, (univ.filter fun z => φ z ≤ f).card ≤ 168 * k * 2^f) :
    pr (fun e : P → Fin n → X => ∃ g, 7 * (168 * k * 2^g) <
      (univ.filter fun z => 1 ≤ (φ z - g) ⌈/⌉ C ∧
        (φ z - g) ⌈/⌉ C ≤ (univ.filter fun i => e z i ∈ Q i).card).card) ≤ 2 * (1/2)^(1102 * k) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by rw [hX]; positivity)
  obtain ⟨N, hN⟩ := Finite.exists_le φ
  refine le_trans (pr_union (range N) (fun g (e : P → Fin n → X) => 7 * (168 * (k * 2^g)) ≤
      (univ.filter fun z => (fun z (x : Fin n → X) => 1 ≤ (φ z - g) ⌈/⌉ C ∧
        (φ z - g) ⌈/⌉ C ≤ (univ.filter fun i => x i ∈ Q i).card) z (e z)).card) _ ?_) ?_
  · rintro e ⟨g, hg⟩
    refine ⟨g, ?_, by rw [← mul_assoc 168]; exact hg.le⟩
    obtain ⟨z, hz⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hg)
    have h1 := (mem_filter.mp hz).2.1
    have h2 := (chi_iff (φ z) g C 0 hC).not.mpr (by omega)
    have := hN z
    exact mem_range.mpr (by omega)
  have hg : ∀ g, pr (fun (e : P → Fin n → X) => 7 * (168 * (k * 2^g)) ≤
      (univ.filter fun z => (fun z (x : Fin n → X) => 1 ≤ (φ z - g) ⌈/⌉ C ∧
        (φ z - g) ⌈/⌉ C ≤ (univ.filter fun i => x i ∈ Q i).card) z (e z)).card)
      ≤ (1/2)^g * (1/2)^(1102 * k) := by
    intro g
    have hc := chernoff (fun z (x : Fin n → X) => 1 ≤ (φ z - g) ⌈/⌉ C ∧
        (φ z - g) ⌈/⌉ C ≤ (univ.filter fun i => x i ∈ Q i).card)
        ((Real.exp 1 - 1) * (168 * (k * 2^g : ℕ))) 4 (7 * (168 * (k * 2^g))) (by norm_num) (by
      have hm := mean_bound φ (168 * k) C g hC h
      rw [sum_filter] at hm
      refine le_trans (sum_le_sum fun z _ => ?_) (hm.trans (le_of_eq (by push_cast; ring)))
      split_ifs with h1
      · refine le_trans (pr_mono fun x hx => hx.2) ?_
        unfold pr
        convert cover_prob n _ q C hX Q hQ
      · simp [pr, h1])
    refine le_trans (le_of_eq ?_) (hc.trans ((const1 _).trans ?_))
    · congr!
    rw [← pow_add]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have := Nat.lt_two_pow_self (n := g)
    nlinarith
  refine le_trans (sum_le_sum fun g _ => hg g) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le N) (by positivity)

variable (M n σ X) in
/-- The maps E_1..E_s, as a finite type. -/
def EE : ℕ → Type
  | 0 => Unit
  | s+1 => EE s × (Z M n σ s → Fin (n s) → X)
noncomputable instance instE [Fintype X] : ∀ s, Fintype (EE M n σ X s)
  | 0 => inferInstanceAs (Fintype Unit)
  | s+1 => letI := instE s; inferInstanceAs (Fintype (_ × _))
instance instN [Nonempty X] : ∀ s, Nonempty (EE M n σ X s)
  | 0 => inferInstanceAs (Nonempty Unit)
  | s+1 => letI := instN s; inferInstanceAs (Nonempty (_ × _))
/-- The potential as a function of E_1..E_s only. -/
noncomputable def PhiR (d : DB n σ X) : ∀ s, EE M n σ X s → Z M n σ s → ℕ
  | 0, _, _ => M
  | s+1, e, z => (PhiR d s e.1 z.1 - C * (univ.filter fun i => d.asked s i (e.2 z.1 i)).card)
      + (supF (σ s) (n s) (univ.filter fun i => d.ans s i (e.2 z.1 i) = some (z.2 i)).card + oF (n s))
def restrict : ∀ s, EE M n σ X s
  | 0 => ()
  | s+1 => (restrict s, fun z i => E s i z)
/-- PhiR is the same potential as Phi. -/
theorem PhiR_eq (d : DB n σ X) : ∀ s z, PhiR C d s (restrict E s) z = Phi C E d s z
  | 0, _ => rfl
  | s+1, z => by simp only [PhiR, Phi, restrict, PhiR_eq d s, cov, cor]; rfl

theorem claim_prob [Fintype X] (q k : ℕ) (hk : 1 ≤ k) (hC : 0 < C) (hX : Fintype.card X = 2^(q+C))
    (d : DB n σ X) (hd : ∀ s, ∑ i, (univ.filter (d.asked s i)).card ≤ 2^q) (J : ℕ) :
    pr (fun e : EE M n σ X J => ¬ ∀ f, (univ.filter fun z => PhiR C d J e z ≤ f).card ≤ 168 * k * 2^f)
      ≤ J * (2 * (1/2)^(1102 * k)) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by rw [hX]; positivity)
  induction J with
  | zero =>
    refine le_trans (pr_mono (q := fun _ => False) fun e he => he fun f => ?_) (by simp [pr])
    exact pinning_bound_det (M := M) C (fun _ _ _ => Classical.arbitrary X) hC d (168*k) (by omega) 0
      (by simp) f
  | succ J ih =>
    refine le_trans (pr_prod (α := EE M n σ X J) (β := Z M n σ J → Fin (n J) → X) _ _
      (2 * (1/2)^(1102 * k)) (by positivity) ?_) (le_trans (add_le_add ih le_rfl)
        (le_of_eq (by push_cast; ring)))
    intro e he
    have he := not_not.mp he
    refine le_trans (pr_mono ?_) (stratum (n J) q C k hk hC hX (fun i => univ.filter (d.asked J i))
      (hd J) (PhiR C d J e) he)
    intro b hb
    by_contra good
    push Not at good
    apply hb; intro f
    refine le_trans (le_of_eq ?_) (layer (σ J) (n J) (168*k)
      (fun z : Z M n σ J => PhiR C d J e z - C * (univ.filter fun i => d.asked J i (b z i)).card)
      (fun z i => d.ans J i (b z i)) (fun g => ?_) f)
    · congr
    · have := add_le_add (he g) (good g)
      refine le_trans (le_trans (card_le_card ?_) (card_union_le _ _)) (this.trans (le_of_eq (by ring)))
      intro z hz
      have h1 := (chi_iff _ g C _ hC).mp (mem_filter.mp hz).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases h0 : (PhiR C d J e z - g) ⌈/⌉ C ≤ 0
      · left; simpa using (chi_iff _ g C 0 hC).mpr h0
      · right; exact ⟨by omega, h1⟩

/-- number of strings pinned by d under (E_1..E_J, E_*). -/
noncomputable def npinned (d : DB n σ X) (J : ℕ) (e : EE M n σ X J × (Z M n σ J → X)) : ℕ :=
  (univ.filter fun z => d.star (e.2 z) ∧ PhiR C d J e.1 z + 74 ≤ C).card

/-- The pinning lemma for one DB. -/
theorem pinning_bound_one [Fintype X] (q k : ℕ) (hk : 1 ≤ k) (hC : 74 ≤ C) (hX : Fintype.card X = 2^(q+C))
    (d : DB n σ X) (hd : ∀ s, ∑ i, (univ.filter (d.asked s i)).card ≤ 2^q)
    (hs : (univ.filter d.star).card ≤ 2^q) (J : ℕ) :
    pr (fun e : EE M n σ X J × (Z M n σ J → X) => 16 * k < npinned C d J e)
      ≤ J * (2 * (1/2)^(1102 * k)) + (1/2)^(1106 * k) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by rw [hX]; positivity)
  refine le_trans (pr_prod _ _ _ (by positivity) ?_)
    (add_le_add (claim_prob C q k hk (by omega) hX d hd J) le_rfl)
  intro e he
  have he := not_not.mp he (C - 74)
  have hc := chernoff (fun z (x : X) => d.star x ∧ PhiR C d J e z + 74 ≤ C) ((168 * k) / 2^74)
    (3 * 2^69) (16 * k) (by norm_num) (by
      have h1 : ∀ z, pr (fun x : X => d.star x ∧ PhiR C d J e z + 74 ≤ C)
          ≤ (if PhiR C d J e z ≤ C - 74 then (1:ℝ) else 0) * (1 / 2^C) := by
        intro z
        split_ifs with h
        · refine le_trans (pr_mono fun x hx => hx.1) ?_
          unfold pr
          have : ((univ.filter d.star).card : ℝ) ≤ 2^q := by exact_mod_cast hs
          rw [hX, div_le_iff₀ (by positivity)]
          refine this.trans (le_of_eq ?_); push_cast; field_simp; ring
        · have : ¬ PhiR C d J e z + 74 ≤ C := by omega
          simp [pr, this]
      refine le_trans (sum_le_sum fun z _ => h1 z) ?_
      rw [← sum_mul, sum_boole]
      have : ((univ.filter fun z => PhiR C d J e z ≤ C - 74).card : ℝ) ≤ 168 * k * 2^(C-74) := by
        exact_mod_cast he
      refine le_trans (mul_le_mul_of_nonneg_right this (by positivity)) (le_of_eq ?_)
      have e2 : (2:ℝ)^C = 2^(C-74) * 2^74 := by rw [← pow_add]; congr 1; omega
      rw [e2]; field_simp)
  refine le_trans (pr_mono fun b hb => ?_) (hc.trans (const2 k))
  convert hb.le using 1
  unfold npinned; congr!

/-- **Pinning lemma.** |X| = 2^(q+C) (B = q+C), C ≥ 74, J ≤ 2^65 strata of any shape. DBs of size Q' ≤ 2^q are
decoded (by any mk) from Q' entries of ≤ 1090 bits and ask ≤ Q' points per stratum and at *.
For all but a 2^-1000 fraction of (E_1..E_J,E_*), every DB of size Q' pins ≤ 16(Q'+1) strings. -/
theorem pinning_bound [Fintype X] {Ent : Type} [Fintype Ent] (hE : Fintype.card Ent ≤ 2^1090) (q J : ℕ)
    (hJ : J ≤ 2^65) (hC : 74 ≤ C) (hX : Fintype.card X = 2^(q+C))
    (mk : ∀ Q', (Fin Q' → Ent) → DB n σ X)
    (hd : ∀ Q' l s, ∑ i, (univ.filter ((mk Q' l).asked s i)).card ≤ Q')
    (hs : ∀ Q' l, (univ.filter (mk Q' l).star).card ≤ Q') :
    pr (fun e : EE M n σ X J × (Z M n σ J → X) =>
      ∃ Q' ≤ 2^q, ∃ l, 16 * (Q'+1) < npinned C (mk Q' l) J e) ≤ (1/2)^1000 := by
  refine le_trans (pr_union (range (2^q+1)) (fun Q' e => ∃ l, 16 * (Q'+1) < npinned C (mk Q' l) J e) _
    (fun e ⟨Q', h, h'⟩ => ⟨Q', mem_range.mpr (by omega), h'⟩)) ?_
  have : ∀ Q' ∈ range (2^q+1), pr (fun e : EE M n σ X J × (Z M n σ J → X) =>
      ∃ l, 16 * (Q'+1) < npinned C (mk Q' l) J e) ≤ (1/2)^Q' * (1/2)^1001 := by
    intro Q' hQ
    have hQ : Q' ≤ 2^q := by have := mem_range.mp hQ; omega
    refine le_trans (pr_union univ (fun l e => 16 * (Q'+1) < npinned C (mk Q' l) J e) _
      (fun e ⟨l, h⟩ => ⟨l, mem_univ _, h⟩)) ?_
    refine le_trans (sum_le_card_nsmul _ _ _ fun l _ => pinning_bound_one C q (Q'+1) (by omega) hC hX _
      (fun s => (hd Q' l s).trans hQ) ((hs Q' l).trans hQ) J) ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have a : ((Fintype.card Ent ^ Q' : ℕ) : ℝ) ≤ 2^(1090 * Q') := by
      have := Nat.pow_le_pow_left hE Q'
      rw [← pow_mul] at this
      exact_mod_cast this
    have b : (J:ℝ) ≤ 2^65 := by exact_mod_cast hJ
    clear hE
    have c : (1/2:ℝ)^(1106 * (Q'+1)) ≤ (1/2)^(1102 * (Q'+1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have c2 : (1/2:ℝ)^(1102 * (Q'+1)) ≤ (1/2)^(1090 * Q' + (67 + (Q' + 1001))) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have p : (0:ℝ) ≤ (1/2)^(1102 * (Q'+1)) := by positivity
    have e : (J:ℝ) * (2 * (1/2)^(1102 * (Q'+1))) + (1/2)^(1106 * (Q'+1))
        ≤ 2^67 * (1/2)^(1090 * Q' + (67 + (Q' + 1001))) := by
      have aux : ∀ x y w : ℝ, y ≤ x → x ≤ w → 0 ≤ x → (J:ℝ) * (2 * x) + y ≤ 2^67 * w := by
        intro x y w h1 h2 h3
        have := mul_le_mul_of_nonneg_right b h3
        clear a
        linarith
      exact aux _ _ _ c c2 p
    refine le_trans (mul_le_mul a e (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two p))
      (pow_nonneg (by norm_num) _)) (pow_nonneg zero_le_two _)) (le_of_eq ?_)
    rw [pow_add, pow_add, pow_add]
    generalize (1/2:ℝ)^Q' * (1/2)^1001 = w
    rw [one_div, inv_pow, inv_pow]
    generalize 1090 * Q' = t
    field_simp
  refine le_trans (sum_le_sum this) ?_
  rw [← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)) (le_of_eq ?_)
  rw [pow_succ]
  generalize (1/2:ℝ)^1000 = w
  ring

/-- The DB given by a finite set S of entries (label, point, optional answer). -/
noncomputable def ofSet {Lab Y : Type} (lab : ∀ s, Fin (n s) → Lab) (st : Lab)
    (cut : ∀ s, Y → Fin (2^σ s)) (S : Finset (Lab × X × Option Y)) : DB n σ X where
  asked s i x := ∃ y, (lab s i, x, y) ∈ S
  ans s i x := if h : ∃ y, (lab s i, x, some y) ∈ S then some (cut s h.choose) else none
  star x := ∃ y, (st, x, y) ∈ S
  ans_asked s i x y h := by
    split_ifs at h with h'
    exact ⟨_, h'.choose_spec⟩

lemma fib_le [Fintype X] {Lab Y : Type} (S : Finset (Lab × X × Option Y)) (a : Lab) :
    (univ.filter fun x => ∃ y, (a, x, y) ∈ S).card ≤ (S.filter fun e => e.1 = a).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := fun e => e.2.1))
  intro x hx
  obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hy, rfl⟩, rfl⟩

/-- **Pinning lemma at concrete parameters** (B=768, q=128, C=640, labels ≤ 65 bits, 256-bit answers):
for all but a 2^-1000 fraction of the maps, every DB S with |S| ≤ 2^128 pins ≤ 16(|S|+1) strings. -/
theorem pinning_bound_concrete [Fintype X] {Lab Y : Type} [Fintype Lab] [Fintype Y]
    (hL : Fintype.card Lab ≤ 2^65) (hY : Fintype.card Y ≤ 2^256) (hX : Fintype.card X = 2^(128+640))
    (J : ℕ) (hJ : J ≤ 2^65) (lab : ∀ s, Fin (n s) → Lab) (hlab : ∀ s, Function.Injective (lab s))
    (st : Lab) (cut : ∀ s, Y → Fin (2^σ s)) :
    pr (fun e : EE M n σ X J × (Z M n σ J → X) => ∃ S : Finset (Lab × X × Option Y),
      S.card ≤ 2^128 ∧ 16 * (S.card+1) < npinned 640 (ofSet lab st cut S) J e) ≤ (1/2)^1000 := by
  have hE : Fintype.card (Lab × X × Option Y) ≤ 2^1090 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, hX,
      show 1090 = 65 + ((128+640) + (256+1)) by norm_num, pow_add 2 65, pow_add 2 (128+640)]
    refine Nat.mul_le_mul hL (Nat.mul_le_mul_left _ ?_)
    rw [pow_succ]; omega
  have him : ∀ Q' (l : Fin Q' → Lab × X × Option Y), (univ.image l).card ≤ Q' :=
    fun Q' l => card_image_le.trans (by simp)
  refine le_trans (pr_mono ?_) (pinning_bound (M := M) 640 hE 128 J hJ (by norm_num) hX
    (fun Q' l => ofSet lab st cut (univ.image l)) ?_ ?_)
  · rintro e ⟨S, hS, h⟩
    refine ⟨S.card, hS, fun j => (S.equivFin.symm j).1, ?_⟩
    have : univ.image (fun j => (S.equivFin.symm j).1) = S := by
      ext a; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (S.equivFin.symm j).2, fun ha => ⟨S.equivFin ⟨a, ha⟩, by simp⟩⟩
    rw [this]; exact h
  · intro Q' l s
    refine le_trans (sum_le_sum fun i _ => le_trans (le_of_eq ?_) (fib_le (univ.image l) (lab s i))) ?_
    · congr!
    rw [← card_biUnion]
    · refine le_trans (card_le_card ?_) (him Q' l)
      exact biUnion_subset.mpr fun i _ => filter_subset _ _
    · intro i _ j _ hij
      exact disjoint_filter.mpr fun e _ h1 h2 => hij (hlab s (h1.symm.trans h2))
  · intro Q' l
    refine le_trans (le_of_eq ?_) ((fib_le (univ.image l) st).trans ((card_filter_le _ _).trans (him Q' l)))
    congr!

/-- Non-vacuity of the hypotheses of pinning_bound_concrete. -/
example := pinning_bound_concrete (M := 2^19) (n := fun _ => 4) (σ := fun _ => 10) (X := Fin (2^(128+640)))
  (Lab := Fin 5) (Y := Fin (2^256)) (by simp) (Fintype.card_fin _).le (Fintype.card_fin _) 1 (by norm_num)
  (fun _ => Fin.castSucc) (fun _ => Fin.castSucc_injective _) (Fin.last _)
  (fun _ y => ⟨y % 2^10, Nat.mod_lt _ (by norm_num)⟩)

/-! Non-vacuity -/
example : (List.range 5).map (supF 1 4) = [4,4,4,3,0] := by decide +kernel
example : phi 10 4 (fun _ => 1) (fun _ => 1) 2 = 4 ∧ window 10 4 (fun _ => 1) (fun _ => 1) 0 2 = 4 := by
  decide +kernel
/-- for the empty DB and every E, #{z : φ_J ≤ f} ≤ 168·2^f (the good event of claim_prob at k = 1). -/
example (E : ∀ s, Fin (n s) → Z M n σ s → X) (J f : ℕ) :
    (univ.filter fun z : Z M n σ J => Phi 640 E ⟨fun _ _ _ => False, fun _ _ _ => none, fun _ => False,
      by simp⟩ J z ≤ f).card ≤ 168 * 2^f :=
  pinning_bound_det 640 E (by norm_num) _ 168 (by norm_num) J (fun s _ g => by
    rw [filter_eq_empty_iff.mpr]
    · simp
    · intro z _ h; have := h.1.trans h.2; simp [cov] at this) f
/-- a pinned string exists: M = 1000 > C-74, one stratum of one call, asked and answered. -/
example : pinned (M := 1000) (n := fun _ => 1) (σ := fun _ => 8) (X := Unit) 640 (fun _ _ _ => ())
    ⟨fun _ _ _ => True, fun _ _ _ => some 0, fun _ => True, by simp⟩ 1 (fun _ => ())
    (⟨0, by positivity⟩, fun _ => 0) := by
  refine ⟨trivial, ?_⟩
  simp [Phi, cov, cor, supF, oF]
  decide +kernel

#print axioms supF_antitone
#print axioms maxplus
#print axioms premise
#print axioms cover_prob
#print axioms ext_count
#print axioms layer
#print axioms mean_bound
#print axioms pinned_mono
#print axioms halfstep
#print axioms pinning_bound_det
#print axioms chernoff
#print axioms stratum
#print axioms PhiR_eq
#print axioms pinning_bound_one
#print axioms pinning_bound
#print axioms pinning_bound_concrete
end SpotCheckBinding.CascadeBinding
