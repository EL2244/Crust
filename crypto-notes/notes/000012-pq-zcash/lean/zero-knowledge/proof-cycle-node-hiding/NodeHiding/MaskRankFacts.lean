import NodeHiding.TrueValueSupport
/-! Solving for masks: the three rank facts of view_uniform. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

attribute [local irreducible] tot dot hatK hatF ext oo ss
def zn (g : ℕ → ℕ → K) : Fin 52 → Fin 256 → K := fun ν p => g ν p
theorem nat_zn (g : ℕ → ℕ → K) (ν p : ℕ) : nat (nat (zn g) ν) p = if ν < 52 ∧ p < 256 then g ν p else 0 := by
  unfold nat zn
  by_cases a : ν < 52 <;> by_cases b : p < 256 <;> simp [a, b]
theorem put_off (σ : Fin 52 → Fin 256 → K) (u j : ℕ) (h : 64 ≤ u) : put σ 0 u j = 0 := if_neg (by omega)
theorem row_put0 (σ : Fin 52 → Fin 256 → K) (ν p : ℕ) : row (put σ 0) ν p = nat (nat σ ν) p := by
  rw [row_put]
  split_ifs with h
  · rfl
  · exact (nat_ge _ (by omega)).symm

theorem tot_single {u j : ℕ} (hu : u < 4096) (hj : j < 256) (f : ℕ → ℕ → F)
    (h : ∀ u' j', ¬ (u' = u ∧ j' = j) → f u' j' = 0) : tot f = f u j := by
  unfold tot
  rw [sum_eq_single u (fun u' _ e => sum_eq_zero fun j' _ => h _ _ fun a => e a.1)
    fun a => absurd (mem_range.mpr hu) a]
  exact sum_eq_single j (fun j' _ e => h _ _ fun a => e a.2) fun a => absurd (mem_range.mpr hj) a

theorem sum_nat {R : Type} [Semiring R] {n N : ℕ} (l : n ≤ N) (a : Fin n → R) (h : ℕ → R) :
    ∑ p ∈ range N, nat a p * h p = ∑ p : Fin n, a p * h p := by
  rw [← sum_subset (range_mono l) fun p _ hp => by
    rw [show nat a p = 0 from dif_neg fun q => hp (mem_range.mpr q), zero_mul], sum_range]
  simp only [nat_fin]

variable (c : ℕ → Coin F)
theorem exists_s [CharP F 2] (h : AddSubgroup.closure {v | ∃ u j, 16 ≤ u ∧ u < 24 ∧ j < 208 ∧ v = mm c u j} = ⊤)
    (τ : Fin 64 → F) : ∃ σ, ∀ i : Fin 64, oo S (put σ 0) c i = τ i := by
  let L : (Fin 52 → Fin 256 → K) →+ (Fin 64 → F) := AddMonoidHom.mk' (fun σ i => oo S (put σ 0) c i)
    fun a b => funext fun i => by rw [put_add, oo_add]; rfl
  have one : ∀ (i : Fin 64) (v : F), Pi.single i v ∈ L.range := fun i v => by
    have : AddSubgroup.closure {v | ∃ u j, 16 ≤ u ∧ u < 24 ∧ j < 208 ∧ v = mm c u j}
        ≤ L.range.comap (AddMonoidHom.single (fun _ : Fin 64 => F) i) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨u, j, a, b, d, rfl⟩
      refine ⟨zn fun ν p => if ν = j / 4 ∧ p = 4 * u + j % 4 then S.bits.symm (Pi.single i 1) else 0,
        funext fun i' => ?_⟩
      show oo S _ c i' = (Pi.single i (mm c u j) : Fin 64 → F) i'
      unfold oo
      rw [tot_single (u := u) (j := j) (by omega) (by omega)]
      · rw [put, if_pos (by omega), nat_zn, if_pos (by omega), if_pos ⟨rfl, rfl⟩, bit,
          AddEquiv.apply_symm_apply, nat_fin]
        by_cases e : i' = i
        · subst e; simp
        · simp [e]
      · intro u' j' e
        have : put (zn fun ν p => if ν = j / 4 ∧ p = 4 * u + j % 4 then S.bits.symm (Pi.single i 1) else 0)
            0 u' j' = 0 := by
          rw [put, nat_zn, if_neg (show ¬ (j' / 4 = j / 4 ∧ 4 * u' + j' % 4 = 4 * u + j % 4) by omega)]
          simp
        rw [this, bit_zero, mul_zero]
    exact this (h ▸ AddSubgroup.mem_top v)
  obtain ⟨σ, e⟩ : τ ∈ L.range := by
    rw [← Finset.univ_sum_single τ]; exact sum_mem fun i _ => one i _
  exact ⟨σ, congrFun e⟩

theorem exists_rows (h : Submodule.span K {v | ∃ ν < 16, v = eqn 6 (ϑ c) ν} = ⊤) (δ : ℕ → F) :
    ∃ σ : Fin 52 → Fin 256 → K, (∀ ν p, δ p = 0 → nat (nat σ ν) p = 0) ∧
      ∀ p, ff (put σ 0) c p = if p < 256 then δ p else 0 := by
  have one : ∀ v : F, ∃ a : ℕ → K, (∀ ν, 16 ≤ ν → a ν = 0) ∧ ext 6 (ϑ c) (fun ν => ι (a ν)) 0 = v := fun v => by
    have m : v ∈ Submodule.span K {v | ∃ ν < 16, v = eqn 6 (ϑ c) ν} := h ▸ Submodule.mem_top
    induction m using Submodule.span_induction with
    | mem v m =>
      obtain ⟨ν, l, rfl⟩ := m
      refine ⟨fun ν' => if ν' = ν then 1 else 0, fun _ _ => if_neg (by omega), ?_⟩
      unfold ext
      rw [sum_eq_single ν (fun ν' _ e => by simp [e]) fun a => absurd (mem_range.mpr (by omega)) a]
      simp
    | zero => exact ⟨0, fun _ _ => rfl, by simp only [Pi.zero_apply, map_zero, ext_nil]⟩
    | add v w _ _ p q =>
      obtain ⟨a, a0, rfl⟩ := p; obtain ⟨b, b0, rfl⟩ := q
      exact ⟨a + b, fun ν l => by simp [a0 ν l, b0 ν l], by simp only [Pi.add_apply, map_add, ext_plus]⟩
    | smul r v _ p =>
      obtain ⟨a, a0, rfl⟩ := p
      refine ⟨fun ν => r * a ν, fun ν l => by simp [a0 ν l], ?_⟩
      simp only [ext, Algebra.smul_def, mul_sum, map_mul]
      exact sum_congr rfl fun _ _ => by ring
  choose a a0 e using one
  refine ⟨zn fun ν p => if δ p = 0 then 0 else a (δ p) ν, fun ν p d => by simp [nat_zn, d], fun p => ?_⟩
  split_ifs with l
  · by_cases d : δ p = 0
    · rw [d]; exact ff_nil c fun ν => by simp [row_put0, nat_zn, d]
    · rw [← e (δ p), ff]
      refine congrArg (fun A => ext 6 (ϑ c) A 0) (funext fun ν => ?_)
      rw [row_put0, nat_zn, if_neg d]
      split_ifs with q
      · rfl
      · rw [a0 _ ν (by omega)]
  · exact ff_nil c fun ν => by simp [row_put0, nat_zn, l]

theorem exists_cols [Finite K] (t : Fin 48 ↪ Fin n0) (τ : Fin 48 → Fin 52 → K) :
    ∃ σ : Fin 52 → Fin 256 → K, (∀ ν p, 48 ≤ p → nat (nat σ ν) p = 0) ∧
      ∀ j (ν : Fin 52), hatK S (row (put σ 0) ν) (t j) = τ j ν := by
  let L : (Fin 48 → K) →+ (Fin 48 → K) := AddMonoidHom.mk'
    (fun a j => ∑ p : Fin 48, a p * (S.X p).eval (S.ω (t j)))
    fun a b => funext fun j => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a e
    have li := ((⟨S.X, S.X_deg⟩ : Polynomial.Sequence K).linearIndependent).comp
      (fun p : Fin 48 => (p : ℕ)) Fin.val_injective
    refine funext (Fintype.linearIndependent_iff.mp li a ?_)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v := fun j => S.ω (t j)) univ
      (fun i _ j _ q => t.injective (Fin.ext (S.ω_inj _ (t i).2 _ (t j).2 q))) ?_ fun j _ => ?_
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun p _ => ?_)
      refine (degree_smul_le _ _).trans_lt ?_
      show (S.X p).degree < _
      rw [S.X_deg, card_univ, Fintype.card_fin]
      exact_mod_cast p.2
    · simp only [eval_finset_sum, eval_smul, smul_eq_mul]
      exact congrFun e j
  choose a e using fun ν : Fin 52 => Finite.injective_iff_surjective.mp inj fun j => τ j ν
  refine ⟨zn fun ν p => nat (nat a ν) p, fun ν p l => ?_, fun j ν => ?_⟩
  · rw [nat_zn, show nat (nat a ν) p = 0 from dif_neg (by omega), ite_self]
  · have : row (put (zn fun ν p => nat (nat a ν) p) 0) ν = nat (a ν) := funext fun p => by
      rw [row_put0, nat_zn, nat_fin]
      split_ifs with q
      · rfl
      · exact (nat_ge _ (by have := ν.2; omega)).symm
    rw [this, hatK, sum_nat (by norm_num [k0])]
    exact congrFun (e ν) j

theorem pads_inj (h : lam1 c ≠ 0) (W : ℕ → ℕ → K) (G₀ : ℕ → F) (G : (Pad → F) → ℕ → F)
    (hG : ∀ τ k, G τ (pos k) = G₀ (pos k) + τ k / scl c k) :
    Function.Injective fun τ => sent S P W (G τ) c := by
  intro τ τ' e
  have one : ∀ k, (rnd k = 22 → ∀ l b, τ (n4 l b) = τ' (n4 l b)) → τ k = τ' k := fun k q => by
    have := congrFun e k
    simp only [sent, hG] at this
    rw [tv_G S c (G τ) (G τ') k fun r l b => by rw [hG, hG, q r]] at this
    have s := scl_ne c h k
    exact (div_left_inj' s).mp (add_left_cancel (mul_left_cancel₀ s (add_left_cancel this)))
  exact funext fun k => one k fun _ l b => one _ fun r => absurd r (by simp [rnd])

/-- a vector on positions with given values at the pads -/
def atPos (τ : Pad → F) (p : ℕ) : F := ∑ k, if pos k = p then τ k else 0
theorem atPos_pos (τ : Pad → F) (k : Pad) : atPos τ (pos k) = τ k := by
  simp only [atPos, pos_inj.eq_iff, sum_ite_eq', mem_univ, if_true]
theorem atPos_off (τ : Pad → F) {p : ℕ} (h : p < 97) : atPos τ p = 0 :=
  sum_eq_zero fun k _ => if_neg (by have := pos_rng k; omega)

theorem unif_inj {B : Type} [Finite B] [Nonempty B] {g : B → B} (h : Function.Injective g) :
    (unif B).map g = unif B := ext_E fun f => by rw [E_map, E_unif_inj h]
theorem unif_bij {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {g : A → B}
    (h : Function.Bijective g) : (unif A).map g = unif B :=
  ext_E fun f => by rw [E_map]; exact E_unif_equiv (Equiv.ofBijective g h) f
end NodeHiding
