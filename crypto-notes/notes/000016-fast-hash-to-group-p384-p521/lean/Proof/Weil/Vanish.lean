import Proof.Weil.Norms
import Proof.Weil.Euler

/-! # The character sums to zero over each class of divisors of degree at least three

A divisor `D` of degree `n` and sum `S` corresponds, up to scalars, to a function with poles at infinity only that
vanishes on `D + (-S)`. A linear automorphism of these functions reverses the sign of the character. -/
namespace HashToGroup.Proof.Weil.Data
open NistP Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K] [IsAlgClosed K] (d : Data K p)

/-- The function `U + V y` has coefficients in the prime field. -/
def Fixed (_d : Data K p) (h : K[X] × K[X]) : Prop :=
  h.1.map (frobenius K p) = h.1 ∧ h.2.map (frobenius K p) = h.2

/-- The finite zeros of `h` are the finite points of `D + (-S)`. -/
def Corr (S : d.P) (D : Multiset d.P) (h : K[X] × K[X]) : Prop :=
  ∃ E k, 0 ∉ E ∧ (-S) ::ₘ D = E + Multiset.replicate k 0 ∧ d.IsDiv h.1 h.2 E

/-- Pole order at most `m`, and a zero at `-S`. -/
def Mem (S : d.P) (m : ℕ) (h : K[X] × K[X]) : Prop :=
  2 * h.1.natDegree ≤ m ∧ 2 * h.2.natDegree + 3 ≤ m ∧ ∀ x y, IsAff (-S) x y → h.1.eval x + h.2.eval x * y = 0

theorem van_decomp (D : Multiset d.P) : ∃ E k, 0 ∉ E ∧ D = E + Multiset.replicate k 0 := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons P D ih =>
    obtain ⟨E, k, h0, rfl⟩ := ih
    by_cases hP : P = 0
    · exact ⟨E, k + 1, h0, by rw [hP, Multiset.replicate_succ, Multiset.add_cons]⟩
    · exact ⟨P ::ₘ E, k, by simp [h0, Ne.symm hP], by rw [Multiset.cons_add]⟩

theorem van_fr_zero : d.fr 0 = 0 := rfl

theorem van_fr_neg (P : d.P) : d.fr (-P) = -d.fr P := map_neg d.frHom P

theorem exists_corr {S : d.P} {n : ℕ} {D : Multiset d.P} (hD : D ∈ stab d.fr n) (hs : D.sum = S) :
    ∃ h, d.Fixed h ∧ d.Corr S D h := by
  obtain ⟨E, k, h0, hE⟩ := d.van_decomp ((-S) ::ₘ D)
  have hS : d.fr S = S := hs ▸ d.sum_fixed hD.1
  have h1 : E.sum = 0 := by
    have := congrArg Multiset.sum hE
    simpa [hs] using this.symm
  have h2 : E.map d.fr = E := by
    have := congrArg (Multiset.map d.fr) hE
    rw [Multiset.map_cons, van_fr_neg, hS, hD.1, hE, Multiset.map_add, Multiset.map_replicate, van_fr_zero] at this
    exact (add_right_cancel this).symm
  obtain ⟨U, V, hU, hV, h⟩ := d.van_exists_fun_fixed h0 h1 h2
  exact ⟨(U, V), ⟨hU, hV⟩, E, k, h0, hE, h⟩

theorem corr_mem {S : d.P} {n m : ℕ} (hn : 3 ≤ n) (hm : S = 0 ∧ m = n ∨ S ≠ 0 ∧ m = n + 1)
    {D : Multiset d.P} (hD : D.card = n) {h : K[X] × K[X]} (hc : d.Corr S D h) : d.Mem S m h := by
  obtain ⟨E, k, h0, hE, hd⟩ := hc
  have hcard : n + 1 = E.card + k := by simpa [hD] using congrArg Multiset.card hE
  have hmem : -S ∈ E + Multiset.replicate k 0 := hE ▸ Multiset.mem_cons_self _ _
  have hle : E.card ≤ m := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · rcases k with _ | k
      · simp [h0] at hmem
      · omega
    · omega
  have := (d.van_norm_le_iff (d.isDiv_ne_zero h0 hd) (m := m) (by omega)).1 (by rw [d.van_norm_natDegree h0 hd]; exact hle)
  refine ⟨this.1, this.2, fun x y hxy => (d.mem_isDiv h0 hd hxy).1 ?_⟩
  rcases Multiset.mem_add.1 hmem with h1 | h1
  · exact h1
  · exact absurd (Multiset.eq_of_mem_replicate h1) hxy.ne_zero

theorem mem_corr {S : d.P} (hS : d.fr S = S) {n m : ℕ} (hn : 3 ≤ n) (hm : S = 0 ∧ m = n ∨ S ≠ 0 ∧ m = n + 1)
    {h : K[X] × K[X]} (hne : h.1 ≠ 0 ∨ h.2 ≠ 0) (hf : d.Fixed h) (hM : d.Mem S m h) :
    ∃ D, D ∈ stab d.fr n ∧ D.sum = S ∧ d.Corr S D h := by
  obtain ⟨E, h0, hd⟩ := d.exists_isDiv hne
  have hle : E.card ≤ m := by
    rw [← d.van_norm_natDegree h0 hd]
    exact (d.van_norm_le_iff hne (by omega)).2 ⟨hM.1, hM.2.1⟩
  have hst : E.map d.fr = E := by
    have h1 := d.isDiv_fr h0 hd
    rw [hf.1, hf.2] at h1
    refine d.isDiv_unique ?_ h0 h1 hd
    intro h2
    obtain ⟨P, hP, h3⟩ := Multiset.mem_map.1 h2
    exact h0 (d.fr_injective (h3.trans d.van_fr_zero.symm) ▸ hP)
  have hmem : -S ∈ E + Multiset.replicate (n + 1 - E.card) 0 := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨hS0, rfl⟩
    · rw [neg_zero]; exact Multiset.mem_add.2 (Or.inr (Multiset.mem_replicate.2 ⟨by omega, rfl⟩))
    · obtain ⟨x, y, hxy⟩ := exists_isAff (neg_ne_zero.2 hS0)
      exact Multiset.mem_add.2 (Or.inl ((d.mem_isDiv h0 hd hxy).2 (hM.2.2 x y hxy)))
  obtain ⟨D, hD⟩ := Multiset.exists_cons_of_mem hmem
  refine ⟨D, ⟨?_, ?_⟩, ?_, E, _, h0, hD.symm, hd⟩
  · have := congrArg (Multiset.map d.fr) hD
    rw [Multiset.map_add, Multiset.map_replicate, van_fr_zero, hst, hD, Multiset.map_cons, van_fr_neg, hS] at this
    exact ((Multiset.cons_inj_right _).1 this).symm
  · have := congrArg Multiset.card hD
    simp at this; omega
  · have := congrArg Multiset.sum hD
    simp [d.isDiv_sum h0 hd] at this
    exact (neg_add_eq_zero.1 this.symm).symm

theorem corr_scalar {S : d.P} {D : Multiset d.P} {h h' : K[X] × K[X]} (hc : d.Corr S D h) (hc' : d.Corr S D h') :
    ∃ l : K, l ≠ 0 ∧ h' = (C l * h.1, C l * h.2) := by
  classical
  obtain ⟨E, k, h0, hE, hd⟩ := hc
  obtain ⟨E', k', h0', hE', hd'⟩ := hc'
  have e := hE.symm.trans hE'
  have hk : k = k' := by
    have := congrArg (Multiset.count 0) e
    simpa [Multiset.count_eq_zero_of_notMem h0, Multiset.count_eq_zero_of_notMem h0'] using this
  subst hk
  obtain rfl := add_right_cancel e
  obtain ⟨l, hl, h1, h2⟩ := d.isDiv_scalar h0 hd hd'
  exact ⟨l, hl, Prod.ext h1 h2⟩

theorem corr_inj {S : d.P} {D D' : Multiset d.P} (hcard : D.card = D'.card) {h : K[X] × K[X]} {l : K} (hl : l ≠ 0)
    (hc : d.Corr S D h) (hc' : d.Corr S D' (C l * h.1, C l * h.2)) : D = D' := by
  obtain ⟨E, k, h0, hE, hd⟩ := hc
  obtain ⟨E', k', h0', hE', hd'⟩ := hc'
  obtain rfl := d.isDiv_unique h0 h0' (d.isDiv_smul hd hl) hd'
  have h1 := congrArg Multiset.card hE
  have h2 := congrArg Multiset.card hE'
  simp at h1 h2
  obtain rfl : k = k' := by omega
  exact (Multiset.cons_inj_right _).1 (hE.trans hE'.symm)

theorem van_core {S : d.P} (hS : d.fr S = S) {n m : ℕ} (hn : 3 ≤ n) (hm : S = 0 ∧ m = n ∨ S ≠ 0 ∧ m = n + 1)
    (F : K[X] × K[X] → K) (κ : ℤ) (hκ : κ ≠ 0)
    (hF : ∀ D h, D ∈ stab d.fr n → d.Fixed h → d.Corr S D h → chi p (F h) = κ * d.chiD D)
    (T : K[X] × K[X] → K[X] × K[X])
    (hT : ∀ h, d.Fixed h → d.Mem S m h → d.Fixed (T h) ∧ d.Mem S m (T h) ∧ chi p (F (T h)) = -chi p (F h))
    (hI : ∀ h h' (l : K), T h' = (C l * (T h).1, C l * (T h).2) → h' = (C l * h.1, C l * h.2)) :
    ∑ᶠ D ∈ {D ∈ stab d.fr n | D.sum = S}, d.chiD D = 0 := by
  set A := {D ∈ stab d.fr n | D.sum = S} with hA
  have hfin : A.Finite := (stab_finite d.fr_injective (fun k hk => d.fix_finite hk) n).subset (Set.sep_subset _ _)
  have step : ∀ D, ∃ D', D ∈ A → D' ∈ A ∧ d.chiD D' = -d.chiD D ∧ ∃ h, d.Corr S D h ∧ d.Corr S D' (T h) := by
    intro D
    by_cases hD : D ∈ A
    swap
    · exact ⟨D, fun h => absurd h hD⟩
    obtain ⟨h, hf, hc⟩ := d.exists_corr hD.1 hD.2
    obtain ⟨hf', hM', hx⟩ := hT h hf (d.corr_mem hn hm hD.1.2 hc)
    have hne : (T h).1 ≠ 0 ∨ (T h).2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := hI h h 0 (Prod.ext (by simp [hcon.1]) (by simp [hcon.2]))
      obtain ⟨E, k, h0, -, hd⟩ := hc
      rcases d.isDiv_ne_zero h0 hd with h1 | h1
      · exact h1 (by simpa using congrArg Prod.fst this)
      · exact h1 (by simpa using congrArg Prod.snd this)
    obtain ⟨D', hD', hs', hc'⟩ := d.mem_corr hS hn hm hne hf' hM'
    refine ⟨D', fun _ => ⟨⟨hD', hs'⟩, ?_, h, hc, hc'⟩⟩
    rw [hF D' _ hD' hf' hc', hF D _ hD.1 hf hc, ← mul_neg] at hx
    exact mul_left_cancel₀ hκ hx
  choose τ hτ using step
  have hmaps : Set.MapsTo τ A A := fun D hD => (hτ D hD).1
  have hinj : Set.InjOn τ A := by
    intro D hD D' hD' e
    obtain ⟨-, -, h, hc, ht⟩ := hτ D hD
    obtain ⟨-, -, h', hc', ht'⟩ := hτ D' hD'
    rw [← e] at ht'
    obtain ⟨l, hl, hh⟩ := d.corr_scalar ht ht'
    rw [hI h h' l hh] at hc'
    exact d.corr_inj (hD.1.2.trans hD'.1.2.symm) hl hc hc'
  have h1 : ∑ᶠ D ∈ A, -d.chiD D = ∑ᶠ D ∈ A, d.chiD D :=
    finsum_mem_eq_of_bijOn τ ((hfin.injOn_iff_bijOn_of_mapsTo hmaps).1 hinj) (fun D hD => (hτ D hD).2.1.symm)
  rw [finsum_mem_neg_distrib _ hfin] at h1
  omega

include d in
theorem van_p_ne_two : p ≠ 2 := by have := d.three_lt; omega

theorem prod_xf_corr {S : d.P} {D E : Multiset d.P} {k : ℕ} (hE : (-S) ::ₘ D = E + Multiset.replicate k 0) :
    (E.map d.xf).prod = d.xf (-S) * (D.map d.xf).prod := by
  have := congrArg (fun M => (Multiset.map d.xf M).prod) hE
  have h1 : d.xf 0 = 1 := rfl
  simpa [h1] using this.symm

theorem van_g_eval (x : K) : d.g.eval x = x ^ 3 + d.a * x + d.b := by simp [g]

theorem van_gc_ne : d.g.eval d.c ≠ 0 := by rw [van_g_eval]; exact d.noroot _ d.hc

/-- The case that `x(S) - c` is not zero, given two functions with values `(1, 0)` and `(0, 1)` at `c`. -/
theorem vanish_generic {S : d.P} (hS : d.fr S = S) {n m : ℕ} (hn : 3 ≤ n)
    (hm : S = 0 ∧ m = n ∨ S ≠ 0 ∧ m = n + 1) (hx : d.xf (-S) ≠ 0) (e₁ e₂ : K[X])
    (f₁ : e₁.map (frobenius K p) = e₁) (f₂ : e₂.map (frobenius K p) = e₂)
    (d₁ : e₁.natDegree ≤ 1) (d₂ : e₂.natDegree ≤ 1) (c₁ : e₁.eval d.c = 1) (c₂ : e₂.eval d.c = 0)
    (hv : ∀ x y, IsAff (-S) x y → e₁.eval x = 0 ∧ e₂.eval x + y = 0) :
    ∑ᶠ D ∈ {D ∈ stab d.fr n | D.sum = S}, d.chiD D = 0 := by
  have hp := d.van_p_ne_two
  set γ := d.g.eval d.c with hγ
  have hγf : γ ^ p = γ := van_eval_fixed d.van_g_map d.hc
  obtain ⟨u₀, v₀, hu₀, hv₀, hν⟩ := van_exists_form hp hγf d.van_gc_ne
  have hν0 := van_ne_zero_of_chi hν
  have hxf : d.xf (-S) ^ p = d.xf (-S) := by rw [← d.xf_fr, van_fr_neg, hS]
  have fx : ∀ z : K, z ^ p = z ↔ frobenius K p z = z := fun z => by rw [frobenius_def]
  let α : K[X] × K[X] → K := fun h => h.1.eval d.c * u₀ + γ * h.2.eval d.c * v₀ - h.1.eval d.c
  let β : K[X] × K[X] → K := fun h => h.1.eval d.c * v₀ + h.2.eval d.c * u₀ - h.2.eval d.c
  refine d.van_core hS hn hm (fun h => h.1.eval d.c ^ 2 - γ * h.2.eval d.c ^ 2) _ (van_chi_ne_zero (p := p) hx) ?_
    (fun h => (h.1 + C (α h) * e₁ + C (β h) * e₂, h.2 + C (β h))) ?_ ?_
  · rintro D h hD hf ⟨E, k, h0, hE, hd⟩
    obtain ⟨s, hs0, hsf, hs⟩ := d.van_norm_lc (d.isDiv_ne_zero h0 hd) hf.1 hf.2
    have h1 := congrArg (eval d.c) (d.isDiv_norm h0 hd)
    rw [eval_mul, eval_C, d.van_eval_prod h0, ← d.van_norm_natDegree h0 hd, ← mul_assoc, hs, d.prod_xf_corr hE] at h1
    simp only [eval_sub, eval_mul, eval_pow] at h1
    have hpf := d.prod_fixed hD.1
    rw [hγ, h1, chi_mul hp (by rw [← pow_mul, mul_comm, pow_mul, hsf]) (by rw [mul_pow, hxf, hpf]),
      chi_sq hp hsf hs0, one_mul, chi_mul hp hxf hpf]
    rfl
  · intro h hf hM
    have hu := (fx _).1 (van_eval_fixed hf.1 d.hc)
    have hw := (fx _).1 (van_eval_fixed hf.2 d.hc)
    have hα : frobenius K p (α h) = α h := by
      simp only [α, map_sub, map_add, map_mul, hu, hw, (fx _).1 hu₀, (fx _).1 hv₀, (fx _).1 hγf]
    have hβ : frobenius K p (β h) = β h := by
      simp only [β, map_sub, map_add, map_mul, hu, hw, (fx _).1 hu₀, (fx _).1 hv₀]
    have hm3 : 3 ≤ m := by omega
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hf.1, f₁, f₂, hα, hβ]
    · simp only [Polynomial.map_add, map_C, hf.2, hβ]
    · have h1 := natDegree_add_le (h.1 + C (α h) * e₁) (C (β h) * e₂)
      have h2 := natDegree_add_le h.1 (C (α h) * e₁)
      have h3 := natDegree_C_mul_le (α h) e₁
      have h4 := natDegree_C_mul_le (β h) e₂
      have := hM.1
      dsimp only; omega
    · dsimp only; rw [natDegree_add_C]; exact hM.2.1
    · intro x y hxy
      obtain ⟨h1, h2⟩ := hv x y hxy
      have h3 := hM.2.2 x y hxy
      simp only [eval_add, eval_mul, eval_C, h1]
      linear_combination h3 + β h * h2
    · simp only [eval_add, eval_mul, eval_C, c₁, c₂]
      have : (eval d.c h.1 + α h * 1 + β h * 0) ^ 2 - γ * (eval d.c h.2 + β h) ^ 2 =
          (u₀ ^ 2 - γ * v₀ ^ 2) * (eval d.c h.1 ^ 2 - γ * eval d.c h.2 ^ 2) := by simp only [α, β]; ring
      rw [this, chi_mul hp, hν, neg_one_mul]
      · rw [fx]; simp only [map_sub, map_mul, map_pow, (fx _).1 hu₀, (fx _).1 hv₀, (fx _).1 hγf]
      · rw [fx]; simp only [map_sub, map_mul, map_pow, hu, hw, (fx _).1 hγf]
  · intro h h' l e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    have a1 := congrArg (eval d.c) e1
    have a2 := congrArg (eval d.c) e2
    simp only [eval_add, eval_mul, eval_C, c₁, c₂, α, β] at a1 a2
    have b1 : h'.1.eval d.c = l * h.1.eval d.c := by
      apply mul_left_cancel₀ hν0; linear_combination u₀ * a1 - γ * v₀ * a2
    have b2 : h'.2.eval d.c = l * h.2.eval d.c := by
      apply mul_left_cancel₀ hν0; linear_combination u₀ * a2 - v₀ * a1
    have hα : C (α h') = C l * C (α h) := by rw [← C_mul]; simp only [α, b1, b2]; congr 1; ring
    have hβ : C (β h') = C l * C (β h) := by rw [← C_mul]; simp only [β, b1, b2]; congr 1; ring
    rw [hβ] at e1 e2
    rw [hα] at e1
    exact Prod.ext (by linear_combination e1) (by linear_combination e2)

/-- The case `x(S) = c`. -/
theorem vanish_special {S : d.P} (hS : d.fr S = S) {n : ℕ} (hn : 3 ≤ n) {y₀ : K} (hB : IsAff (-S) d.c y₀) :
    ∑ᶠ D ∈ {D ∈ stab d.fr n | D.sum = S}, d.chiD D = 0 := by
  have hp := d.van_p_ne_two
  have hS0 : S ≠ 0 := fun h => hB.ne_zero (by rw [h, neg_zero])
  have fx : ∀ z : K, z ^ p = z ↔ frobenius K p z = z := fun z => by rw [frobenius_def]
  have hy : y₀ ^ 2 = d.g.eval d.c := by rw [van_g_eval]; exact hB.eqn
  have hy0 : y₀ ≠ 0 := fun h => d.van_gc_ne (by rw [← hy, h]; simp)
  have h2y : 2 * y₀ ≠ 0 := mul_ne_zero d.two_ne hy0
  have hyf : frobenius K p y₀ = y₀ := by
    have h1 : IsAff (d.fr (-S)) (frobenius K p d.c) (frobenius K p y₀) := isAff_mapFun _ _ _ hB
    rw [van_fr_neg, hS] at h1
    exact (h1.unique hB).2
  obtain ⟨u₀, v₀, hu₀, hv₀, hν⟩ := van_exists_form (K := K) hp (one_pow p) one_ne_zero
  set ν := u₀ ^ 2 - 1 * v₀ ^ 2 with hνdef
  have hνf : frobenius K p ν = ν := by simp only [hνdef, map_sub, map_mul, map_pow, map_one, (fx _).1 hu₀, (fx _).1 hv₀]
  have hν0 := van_ne_zero_of_chi hν
  have der : ∀ W : K[X], W.map (frobenius K p) = W → frobenius K p (W.derivative.eval d.c) = W.derivative.eval d.c :=
    fun W hW => (fx _).1 (van_eval_fixed (by rw [← derivative_map, hW]) d.hc)
  let L : K[X] × K[X] → K := fun h => -(2 * y₀ * h.1.derivative.eval d.c) - d.g.derivative.eval d.c * h.2.eval d.c
    - 2 * y₀ ^ 2 * h.2.derivative.eval d.c
  have hL : ∀ h, d.Fixed h → frobenius K p (L h) = L h := fun h hf => by
    simp only [L, map_sub, map_neg, map_mul, map_pow, map_ofNat, hyf, der _ hf.1, der _ hf.2, der _ d.van_g_map,
      (fx _).1 (van_eval_fixed hf.2 d.hc)]
  let t : K[X] × K[X] → K := fun h => (1 - ν) * L h / (2 * y₀)
  have hLT : ∀ h, L (h.1 + C (t h) * (X - C d.c), h.2) = ν * L h := fun h => by
    have : 2 * y₀ * t h = (1 - ν) * L h := mul_div_cancel₀ _ h2y
    simp only [L] at this ⊢
    simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X, eval_add, eval_mul,
      eval_C, eval_sub, eval_X, eval_zero, eval_one]
    linear_combination -this
  have hm1 : (-1 : K) ^ p = -1 := by rw [fx, map_neg, map_one]
  refine d.van_core hS hn (Or.inr ⟨hS0, rfl⟩) (fun h => h.2.eval d.c * L h) _
    (van_chi_ne_zero (p := p) (z := (-1 : K)) (by simp)) ?_
    (fun h => (h.1 + C (t h) * (X - C d.c), h.2)) ?_ ?_
  · rintro D h hD hf hc
    have hM := (d.corr_mem hn (Or.inr ⟨hS0, rfl⟩) hD.2 hc).2.2 _ _ hB
    obtain ⟨E, k, h0, hE, hd⟩ := hc
    obtain ⟨s, hs0, hsf, hs⟩ := d.van_norm_lc (d.isDiv_ne_zero h0 hd) hf.1 hf.2
    obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem ((d.mem_isDiv h0 hd hB).2 hM)
    rw [Multiset.cons_add, Multiset.cons_inj_right] at hE
    have h0' : 0 ∉ E' := fun h => h0 (Multiset.mem_cons_of_mem h)
    have hxc : d.xc (-S) = d.c := by obtain ⟨_, e⟩ := hB; rw [e]; rfl
    have hpr : (E'.map d.xf).prod = (D.map d.xf).prod := by
      have h1 : d.xf 0 = 1 := rfl
      simp [hE, h1]
    rw [d.van_norm_natDegree h0 hd, Multiset.card_cons] at hs
    have h1 := congrArg (fun q => (derivative q).eval d.c) (d.isDiv_norm h0 hd)
    rw [Multiset.map_cons, Multiset.prod_cons, hxc] at h1
    generalize (h.1 ^ 2 - d.g * h.2 ^ 2).leadingCoeff = lc at hs h1
    have h2 := d.van_eval_prod h0'
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_sq, eval_add, eval_mul,
      eval_C, eval_sub, eval_X, eval_zero, eval_one, eval_pow, sub_self, h2, hpr] at h1
    have h3 : h.2.eval d.c * L h = s ^ 2 * (-1 * (D.map d.xf).prod) := by
      simp only [L]
      rw [← hs]
      have hU : h.1.eval d.c = -(h.2.eval d.c * y₀) := by linear_combination hM
      rw [hU, ← hy] at h1
      linear_combination h1
    have hpf := d.prod_fixed hD.1
    rw [h3, chi_mul hp (by rw [← pow_mul, mul_comm, pow_mul, hsf]) (by rw [mul_pow, hm1, hpf]),
      chi_sq hp hsf hs0, one_mul, chi_mul hp hm1 hpf]
    rfl
  · intro h hf hM
    have ht : frobenius K p (t h) = t h := by
      simp only [t, map_div₀, map_mul, map_sub, map_one, map_ofNat, hνf, hL h hf, hyf]
    refine ⟨⟨?_, hf.2⟩, ⟨?_, hM.2.1, ?_⟩, ?_⟩
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, hf.1, ht,
        (fx _).1 d.hc]
    · have h2 := natDegree_add_le h.1 (C (t h) * (X - C d.c))
      have h3 := natDegree_C_mul_le (t h) (X - C d.c)
      rw [natDegree_X_sub_C] at h3
      have := hM.1
      dsimp only; omega
    · intro x y hxy
      have h3 := hM.2.2 x y hxy
      obtain ⟨rfl, -⟩ := hB.unique hxy
      simpa using h3
    · dsimp only
      rw [hLT, mul_left_comm, chi_mul hp ((fx _).2 hνf), hν, neg_one_mul]
      rw [fx, map_mul, hL h hf, (fx _).1 (van_eval_fixed hf.2 d.hc)]
  · intro h h' l e
    have lin : ∀ g : K[X] × K[X], L (C l * g.1, C l * g.2) = l * L g := fun g => by
      simp only [L, derivative_mul, derivative_C, eval_add, eval_mul, eval_C, eval_zero]; ring
    have a := congrArg L e
    rw [lin, hLT, hLT] at a
    have b : L h' = l * L h := by apply mul_left_cancel₀ hν0; linear_combination a
    have ht : C (t h') = C l * C (t h) := by rw [← C_mul]; simp only [t, b]; congr 1; ring
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    rw [ht] at e1
    exact Prod.ext (by linear_combination e1) e2

theorem vanish {n : ℕ} (hn : 3 ≤ n) (S : d.P) :
    ∑ᶠ D ∈ {D ∈ stab d.fr n | D.sum = S}, d.chiD D = 0 := by
  by_cases hS : d.fr S = S
  swap
  · have : {D ∈ stab d.fr n | D.sum = S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun D hD => hS (hD.2 ▸ d.sum_fixed hD.1.1)
    rw [this, finsum_mem_empty]
  by_cases h0 : S = 0
  · refine d.vanish_generic hS hn (Or.inl ⟨h0, rfl⟩) ?_ 1 0 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) ?_
    · rw [h0, neg_zero]; exact one_ne_zero
    · intro x y hxy; exact absurd (by rw [h0, neg_zero]) hxy.ne_zero
  obtain ⟨x, y, hxy⟩ := exists_isAff (neg_ne_zero.2 h0)
  by_cases hx : x = d.c
  · subst hx; exact d.vanish_special hS hn hxy
  have h1 : IsAff (d.fr (-S)) (frobenius K p x) (frobenius K p y) := isAff_mapFun _ _ _ hxy
  rw [van_fr_neg, hS] at h1
  obtain ⟨fx, fy⟩ := h1.unique hxy
  have fc : frobenius K p d.c = d.c := d.hc
  have hcx : d.c - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  refine d.vanish_generic hS hn (Or.inr ⟨h0, rfl⟩) ?_ (C (d.c - x)⁻¹ * (X - C x)) (C (y * (d.c - x)⁻¹) * (X - C d.c))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨_, e⟩ := hxy; rw [e]; exact sub_ne_zero.2 hx
  · simp only [Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, map_inv₀, map_sub, fx, fc]
  · simp only [Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, map_inv₀, map_sub, map_mul, fx, fy, fc]
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C x).le
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
  · simp [hcx]
  · simp
  · intro x' y' h'
    obtain ⟨rfl, rfl⟩ := hxy.unique h'
    simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, true_and]
    field_simp; ring

end HashToGroup.Proof.Weil.Data
