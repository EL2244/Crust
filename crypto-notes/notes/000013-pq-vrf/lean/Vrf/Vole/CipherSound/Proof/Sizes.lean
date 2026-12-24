import Vrf.Vole.CipherSound.Proof.Rare
import Vrf.Vole.Aes.Proof.InUse
/-! # The events that are set aside: a crowded expander, and a dense counter -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype Equiv Function
open scoped ENNReal
variable {P : Params}

theorem exists_equiv {A B I : Type} [Finite A] [Finite B] (c : Nat.card A = Nat.card B) {f : I → A} {g : I → B} (hf : Injective f)
    (hg : Injective g) : ∃ e : A ≃ B, ∀ i, e (f i) = g i := by
  obtain ⟨e₀⟩ := Finite.card_eq.1 c
  have : Finite I := .of_injective f hf
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair (fun i => e₀ (f i)) g (e₀.injective.comp hf) hg
  exact ⟨e₀.trans σ, h⟩
theorem exists_split : ∃ e : Blk ≃ Ctr × RestB, ∀ i : Ctr, e (num i) = (i, 0) :=
  exists_equiv (f := fun i : Ctr => num i) (g := fun i => (i, 0))
    (by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin, Nat.card_zmod, ← pow_add])
    (fun i j h => Fin.ext (Aes.num_inj (i.2.trans (by norm_num)) (j.2.trans (by norm_num)) h)) fun _ _ h => congrArg Prod.fst h
theorem low_share (thr : ℕ) : portion (fun x : Blk => low x < thr) ≤ thr / 2 ^ 64 := by
  have lo (x : Blk) : low x = (finFunctionFinEquiv (m := 2) fun b : Fin 64 => x (b.castLE (by omega))).val :=
    (finFunctionFinEquiv_apply (m := 2) _).symm
  have : {x : Blk | low x < thr}.ncard ≤ (Finset.range thr ×ˢ (Finset.univ : Finset (Bits (Fin 64)))).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x => (low x, fun b : Fin 64 => x ⟨b + 64, by omega⟩)) (fun x h => by simpa using h)
      (fun x _ y _ h => funext fun b => ?_) (Finset.finite_toSet _)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    by_cases c : b.val < 64
    · rw [lo, lo] at h₁; exact congrFun (finFunctionFinEquiv.injective (Fin.ext h₁)) ⟨b, c⟩
    · have := congrFun h₂ ⟨b - 64, by omega⟩
      simpa only [show b.val - 64 + 64 = b by omega] using this
  rw [portion_eq]
  refine (frac_le_ncard (n := thr * 2 ^ 64) ?_).trans (by rw [Vrf.Vole.Aes.card_blk]; push_cast; exact le_of_eq (by field_simp; norm_num))
  rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_fun, ZMod.card, card_fin] at this
  exact_mod_cast this
theorem dense_mass (grind : GrindShare) (thr : 2 ^ 32 ≤ P.thr) (e : Blk ≃ Ctr × RestB) : mean (unif (Dg → Perm (Ctr × RestB)))
    (fun π => ind (Dense (passing P e) ((1 + 1 / 2 ^ 20) * (P.thr / 2 ^ 64)) π)) ≤ .ofReal (Real.exp (-2 ^ 22)) := by
  have m := (grind Dg Ctr RestB (passing P e) (P.thr / 2 ^ 64) (1 / 2 ^ 20) (by positivity) (by positivity) fun h i =>
    mass_le (by positivity) ((mean_along (i := inferInstance) e _).symm.trans_le (by
      simpa only [passing, Set.mem_ofPred_eq, Equiv.symm_apply_apply] using portion_mean _ (low_share P.thr)))).1
  have t : tail (1 / 2 ^ 20) (P.thr / 2 ^ 64) (card RestB) ≤ Real.exp (-(2 ^ 22 + 288)) := tail_le (by positivity) (by
    have : (1 : ℝ) / 2 ^ 32 ≤ P.thr / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]; exact le_trans (by norm_num) (Nat.cast_le.2 thr)
    rw [card_fun, ZMod.card, card_fin]; push_cast
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)))
  have n : Real.logb 2 (card Dg * card Ctr) ≤ 288 := by
    rw [card_fun, ZMod.card, card_fin, card_fin, ← Nat.cast_mul, ← pow_add, Nat.cast_pow, Real.logb_pow]; simp
  replace m := m.trans ((mul_le_mul_of_nonneg_left t (by positivity)).trans (contexts_le (by positivity) n (by norm_num)))
  rw [add_sub_cancel_right] at m
  exact le_trans (le_of_eq (congrArg (fun i => mean (@unif _ i _) _) (Subsingleton.elim _ _))) (le_of_mass m)

/-- T has at most 2^k members. -/
def Size (T : Type) (k : ℝ) : Prop := Real.logb 2 (Nat.card T) ≤ k
theorem Size.prod {A B : Type} {a b} (h : Size A a) (h' : Size B b) : Size (A × B) (a + b) := by
  have p (T : Type) : 0 ≤ Real.logb 2 (Nat.card T) := div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg one_le_two)
  unfold Size at *
  rw [Nat.card_prod, Nat.cast_mul]
  by_cases z : (Nat.card A : ℝ) * Nat.card B = 0
  · rw [z, Real.logb_zero]; linarith [p A, p B]
  · rw [Real.logb_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]; linarith
theorem Size.pi {ι : Type} [Finite ι] {B : ι → Type} [∀ i, Nonempty (B i)] [∀ i, Finite (B i)] {b : ℝ} {m : ℕ} (b0 : 0 ≤ b)
    (h : ∀ i, Size (B i) b) (c : Nat.card ι ≤ m) : Size ((i : ι) → B i) (m * b) := by
  have := Fintype.ofFinite ι
  unfold Size at *
  rw [Nat.card_pi, Nat.cast_prod, Real.logb_prod _ _ fun i _ => Nat.cast_ne_zero.2 Nat.card_pos.ne']
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) b0
theorem size_bits {ι : Type} [Finite ι] {m : ℕ} (c : Nat.card ι ≤ m) : Size (Bits ι) (m * 1) :=
  Size.pi zero_le_one (fun _ => by simp [Size]) c
theorem card_K : card P.G.K = 2 ^ 128 := (card_congr P.toK.toEquiv).symm.trans Vrf.Vole.Aes.card_blk
theorem size_lines (ok : P.Sound) : Size (Set.range P.quad × (Addr P → Blk) × P.S.First) (2 ^ 60) := by
  have τ := ok.trees; have := ok.weights; have := ok.masks; have := ok.short
  have E : card P.G.E ≤ 2 ^ 20 := (card_le_of_injective (fun e => (⟨P.eno e, ok.few e⟩ : Fin (2 ^ 20)))
    fun _ _ h => ok.eno (congrArg Fin.val h)).trans_eq (card_fin _)
  have sum (f : Fin P.G.τ → ℕ) (b : ℕ) (h : ∀ i, f i ≤ b) : ∑ i, f i ≤ 20 * b :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simpa using Nat.mul_le_mul_right b τ)
  have A : Nat.card (Addr P) ≤ 2 ^ 22 := by
    have a := sum P.G.n 22 fun i => (ok.depth i).le
    have b := sum (fun i => blocks P i + 1) (2 ^ 12) fun i => by
      have : (P.dm + 4) * (P.G.n i + 1) ≤ 128 * 22 := Nat.mul_le_mul ok.masks (ok.depth i)
      unfold blocks; omega
    simp only [Nat.card_eq_fintype_card, card_sum, card_sigma, card_fin, card_prod]; omega
  have M : Nat.card P.S.Mask ≤ 128 := by simpa using ok.masks
  have S : Nat.card {p : P.G.Pos // ¬ P.G.lead p.1} ≤ 440 := (Finite.card_subtype_le _).trans (by
    simpa using sum (fun i => P.G.n i + 1) 22 ok.depth)
  have L : Nat.card {i // P.G.lead i} ≤ 20 := (Finite.card_subtype_le _).trans (by simpa using τ)
  have I (i) : Nat.card (Idx (P.G.n i)) ≤ 2 ^ 22 := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) (ok.depth i)
  refine le_trans (Size.prod (a := 2 ^ 50) ok.lists (.prod (.pi (by positivity) (fun _ => size_bits (m := 128) (by simp)) A)
    (.prod (.pi (m := 20) (by positivity) (fun i => .pi (by positivity) (fun _ => size_bits (m := 256) (by simpa)) (I i)) (by simpa))
    (.prod (.prod (.pi (by positivity) (fun _ => size_bits (m := 2 ^ 18) (by simp; omega)) L) (.pi (by positivity) (fun _ => size_bits S) M))
      (.pi (m := 2 ^ 20) (by positivity) (fun _ => size_bits M) (by simpa)))))) (by norm_num)
theorem col_lt (k : P.R.Col) : col P k < 128 + P.tl + P.dm + 4 + P.nq := by
  rcases k with ((k | k) | k) | k | k
  exacts [by have := k.2; simp only [col]; omega, by have := k.2; simp only [col]; omega, k.elim,
    by simp only [col]; omega, by have := Fin.is_lt (n := P.nq) k; simp only [col]; omega]
theorem ctr₁_inj (ok : P.Ok) : Injective (ctr₁ P) := fun ⟨r, k⟩ ⟨r', k'⟩ h => by
  have := ok.weights
  have b (r : Fin 4) (k) : r * (128 + P.tl + P.dm + 4 + P.nq) + col P k < 2 ^ 128 := by
    have := col_lt k; have := Nat.mul_le_mul_right (128 + P.tl + P.dm + 4 + P.nq) (Nat.le_of_lt_succ r.2); omega
  have e := Aes.num_inj (b r k) (b r' k') h
  have m := congrArg (· % (128 + P.tl + P.dm + 4 + P.nq)) e
  simp only [Nat.mul_add_mod_of_lt (col_lt _)] at m
  refine Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel (m ▸ e)))) ?_
  rcases k with ((k | k) | k) | k | k <;> rcases k' with ((k' | k') | k') | k' | k' <;>
    first | exact k.elim | exact k'.elim | skip
  all_goals
    have a := Fin.is_lt k; have b := Fin.is_lt k'
    try change _ < P.dm at a
    try change _ < P.dm at b
    simp only [col] at m
    first | omega | (obtain rfl : k = k' := Fin.ext (by omega); rfl)
theorem inst_le {A : Type} {i j : Fintype A} [Nonempty A] {φ c} (h : mean (@unif A i _) φ ≤ c) : mean (@unif A j _) φ ≤ c :=
  Subsingleton.elim i j ▸ h
theorem good_mass (ok : P.Sound) (a) (n : ℝ) :
    mean (unif (Dg → Perm Blk)) (fun c => ind (¬ GoodB P a n c)) ≤ .ofReal (Real.exp (-2 ^ 63)) + .ofReal (Real.exp (-2 ^ 63)) := by
  set ε : ℝ := max (n ^ 3 / 6 / 2 ^ 512) (max (1 / 2 ^ 128) ((max 2 (P.dm + 1) : ℝ) / card P.G.Chal * (P.thr / 2 ^ 64)))
  have ε₁ : 1 / 2 ^ 128 ≤ ε := le_max_of_le_right (le_max_left ..)
  have ε₀ : 0 ≤ ε := le_trans (by positivity) ε₁
  have w := ok.weights
  have one {C ι : Type} [Finite C] [Fintype ι] (ctr : ι → Blk) (L : C → Dg → Set (ι → Blk)) (s : Size C (2 ^ 60))
      (c : card ι ≤ 2 ^ 20) (inj : Injective ctr) (thin : ∀ c s, mean (unif (ι → Blk)) (fun b => ind (b ∈ L c s)) ≤ .ofReal ε) :
      mean (unif (Dg → Perm Blk)) (fun c => ind (Crowded L (err P n) (counterMode ctr c))) ≤ .ofReal (Real.exp (-2 ^ 63)) := by
    have := Fintype.ofFinite C
    have := expandAt C Dg ε (by simp) (le_trans (by norm_num) ε₁)
    have m := (this.2.2 ι Blk ctr L c Vrf.Vole.Aes.card_blk inj fun c s => mass_le ε₀ (by convert thin c s)).trans
      (this.1 (by rw [← Nat.card_eq_fintype_card]; exact s))
    exact inst_le (le_of_mass m)
  have := ok.finite.to_subtype
  have : Finite (P.G.Leaves P.S.Com) := inferInstance
  have : Finite P.S.Fix := inferInstance
  have : Finite P.S.First := inferInstance
  have : Finite (Addr P → Blk) := inferInstance
  refine le_trans (mean_mono _ fun c _ => (ind_mono fun u => ?_).trans (ind_or_le _ _)) ((mean_add ..).trans_le (add_le_add
    (one (ctr₁ P) (lines a n) (size_lines ok) ?_ (ctr₁_inj ok.toOk) fun x _ => ?_) (one (ctr₂ P) dots ?_ ?_ ?_ fun v _ => ?_)))
  · simpa only [GoodB, not_and_or, not_not] using u
  · have : card P.R.NQ = P.nq := (card_congr (.refl _)).trans (card_fin _)
    simp only [card_prod, card_sum, card_fin, card_empty, this]; omega
  · obtain ⟨⟨_, s, rfl⟩, κ, f⟩ := x
    by_cases few : ((pts (bothOf a) κ f).ncard : ℝ) ≤ n
    · let E : (Fin 4 × P.R.Col → Blk) ≃ P.R.Mat := (Equiv.piCongrRight fun _ => P.toK.toEquiv).trans (Equiv.curry ..)
      refine le_trans (mean_mono _ fun b _ => ind_mono (p' := P.R.LuckyLine s () (pts (bothOf a) κ f) (E b)) fun ⟨_, s', e, l⟩ => ?_)
        ((mean_along (j := inferInstance) E fun M => ind (P.R.LuckyLine s () (pts (bothOf a) κ f) M)).trans_le (portion_mean _ ((line_le few).trans ?_)))
      · have : P.R.column s' () = P.R.column s () := by
          unfold Rel.column; rw [show P.R.quad s' () = P.R.quad s () from
            funext fun k => funext fun x => congrFun (congrFun e k) (x ∘ Sum.inl)]
        unfold Rel.LuckyLine at l ⊢; rw [← this]; exact l
      · rw [card_K]; exact le_max_of_le_left (le_of_eq (congrArg _ (by rw [Nat.cast_pow, ← pow_mul]; rfl)))
    · exact (mean_le _ fun _ _ => (ind_neg fun u => few u.1).le).trans zero_le
  · refine le_trans (Size.pi (ι := Fin P.nh) (b := 128) (m := 2 ^ 20) (by norm_num) (fun _ => ?_) (by simp; omega)) (by norm_num)
    rw [Size, Nat.card_eq_fintype_card, card_K, Nat.cast_pow, Real.logb_pow]; simp
  · simp; omega
  · exact fun i j h => Fin.ext (Aes.num_inj (by omega) (by omega) h)
  · by_cases z : v = 0
    · exact (mean_le _ fun _ _ => (ind_neg fun u => u.1 z).le).trans zero_le
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 z
      let E : (Fin P.nh → Blk) ≃ (Fin P.nh → P.G.K) := Equiv.piCongrRight fun _ => P.toK.toEquiv
      refine le_trans (mean_mono _ fun b _ => ind_mono (p' := ∑ j, E b j * v j + 0 = 0) fun u => (add_zero _).trans u.2)
        ((mean_along (j := inferInstance) E fun x => ind (∑ j, x j * v j + 0 = 0)).trans_le (portion_mean _ ((portion_eq _).trans_le ((frac_dot hk 0).trans ?_))))
      rw [card_K]; exact le_trans (le_of_eq (by norm_num)) ε₁
end Vrf.Vole.Cipher
