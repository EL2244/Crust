import Mathlib
import SummedVectorPrivacy
import MdsLeftoverHash
/-! Security of the packed encoding (Theorem 7 with d = 1), its Reed-Solomon case (Corollary 8), and the
parameters of the two-party balance test. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Polynomial Finset Classical
namespace ZeroErrorEncodings
noncomputable section
/-- mean over a finite type -/
def av {A : Type*} [Fintype A] (f : A → ℝ) : ℝ := (∑ a, f a) / Fintype.card A

lemma av_equiv {A : Type*} [Fintype A] (e : A ≃ A) (f : A → ℝ) : av (fun a => f (e a)) = av f := by
  rw [av, e.sum_comp f, av]
lemma av_const {A : Type*} [Fintype A] [Nonempty A] (x : ℝ) : av (fun _ : A => x) = x := by simp [av]
lemma av_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    av (fun a => av (f a)) = av fun b => av fun a => f a b := by
  simp only [av, ← sum_div]; rw [sum_comm, div_right_comm]
lemma av01 {A : Type*} [Fintype A] (f : A → ℝ) (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ av f ∧ av f ≤ 1 :=
  avg01 univ f h

variable {F K ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

/-- L takes every value on every set of at most s blocks, as in (S3) -/
def Onto (L : Submodule F (K → F)) (s : ℕ) : Prop :=
  ∀ J : Finset K, #J ≤ s → ∀ d : K → F, ∃ l ∈ L, ∀ k ∈ J, l k = d k

/-- Acceptance probability of D over the noise, given the roots c. Block k shows its multiset and its summed
vector, with inputs (x k, γ k) at party 1. Party 2 holds the roots in S. -/
def blocks (S : Finset ι) (D : (K → Multiset F × Vec ι F) → ℝ) (x γ : K → F) (c : K → ι → F) : ℝ :=
  av fun r : K → ι → F => D fun k => (ps (c k), fun i => sumU S (x k) (γ k) (c k) (r k) i)

variable (S : Finset ι) (D : (K → Multiset F × Vec ι F) → ℝ)

lemma blocks_empty (x γ : K → F) (c) : blocks S D x γ c = blocks ∅ D (x - u (fun _ => S) c * γ) γ c := by
  unfold blocks
  congr 1; funext r; congr 1; funext k; congr 1; funext i
  rw [sumU_eq, sumU_eq ∅]
  simp only [sumU, u, compl_empty, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, ← sum_compl_add_sum S (c k),
    Pi.add_apply, Pi.zero_apply, mul_zero, sum_const_zero]
  congr 4; ring

lemma blocks_perm (z γ : K → F) (σ : K → Equiv.Perm ι) (c : K → ι → F) :
    blocks ∅ D z γ (fun k => c k ∘ σ k) = blocks ∅ D z γ c := by
  unfold blocks
  rw [← av_equiv (Equiv.piCongrRight fun k => Equiv.arrowCongr (σ k).symm (Equiv.refl F))]
  congr 1; funext r; congr 1; funext k
  have e1 : ps (c k ∘ σ k) = ps (c k) := by
    rw [ps, ← Multiset.map_map, Multiset.map_univ_val_equiv, ps]
  rw [e1]; congr 1; funext i
  simp [sumU, Equiv.sum_comp (σ k) (c k), Equiv.sum_comp (σ k) fun e => c k e ^ (i : ℕ) * r k e]

/-- γ matters only in the blocks with a repeated root -/
lemma blocks_local [Nonempty ι] (z γ γ' : K → F) (c : K → ι → F)
    (h : ∀ k, ¬ Function.Injective (c k) → γ k = γ' k) : blocks ∅ D z γ c = blocks ∅ D z γ' c := by
  have : ∀ k, ∃ δ : ι → F, ∀ i ≤ Fintype.card ι,
      noise (c k) δ i = sumU ∅ (z k) (γ k) (c k) 0 i - sumU ∅ (z k) (γ' k) (c k) 0 i := fun k => by
    by_cases hk : Function.Injective (c k)
    · refine (spans (c k) hk _ ?_).exists
      have a := correct (c k) ∅ 0 (by simp) (z k) (γ k) 0
      have b := correct (c k) ∅ 0 (by simp) (z k) (γ' k) 0
      rw [pair_fin] at a b ⊢
      simp only [smul_sub, sum_sub_distrib]
      exact sub_eq_zero.2 (a.trans (by simp) |>.trans (b.trans (zero_smul F (γ' k) ▸ add_zero _)).symm)
    · exact ⟨0, fun i _ => by simp [noise, h k hk]⟩
  choose δ hδ using this
  unfold blocks
  rw [← av_equiv (Equiv.addRight δ) fun r : K → ι → F =>
    D fun k => (ps (c k), fun i => sumU ∅ (z k) (γ' k) (c k) (r k) i)]
  congr 1; funext r; congr 1; funext k; congr 1; funext i
  have := hδ k i (Nat.lt_succ_iff.1 i.2)
  rw [sumU_eq, sumU_eq ∅ (z k) (γ' k)]
  simp only [noise, Equiv.coe_addRight, Pi.add_apply, smul_add, sum_add_distrib] at this ⊢
  rw [this]; ring

lemma av_coset (L : Submodule F (K → F)) (t : ℕ) (hL : Onto L t) (J : Finset K) (hJ : #J ≤ t)
    (h : (K → F) → ℝ) (hh : ∀ γ γ', (∀ k ∈ J, γ k = γ' k) → h γ = h γ') (g0 : K → F) :
    av (fun l : L => h (g0 + l)) = av h := by
  have e1 : ∀ γ, av (fun l : L => h (γ + l)) = av fun l : L => h (g0 + l) := fun γ => by
    obtain ⟨l0, m, e⟩ := hL J hJ (γ - g0)
    rw [← av_equiv (Equiv.addLeft (⟨l0, m⟩ : L)) fun l : L => h (g0 + l)]
    congr 1; funext l
    exact hh _ _ fun k hk => by simp [e k hk]; ring
  rw [← av_const (A := K → F) (av fun l : L => h (g0 + l))]
  rw [show (fun _ : K → F => av fun l : L => h (g0 + l)) = fun γ => av fun l : L => h (γ + l) from
    funext fun γ => (e1 γ).symm, av_comm, ← av_const (A := L) (av h)]
  congr 1; funext l
  exact av_equiv (Equiv.addRight (l : K → F)) h

/-- The real sum: the shares of β, which are minus the block sums on S, are uniform in b0 + Lb, and those of
Γ and X are uniform in g0 + Lg and x0 + Lx. -/
def realP (Lb Lg Lx : Submodule F (K → F)) (b0 g0 x0 : K → F) : ℝ :=
  (∑ c with -u (fun _ => S) c - b0 ∈ Lb, av fun lg : Lg => av fun lx : Lx => blocks S D (x0 + lx) (g0 + lg) c)
    / #{c : K → ι → F | -u (fun _ => S) c - b0 ∈ Lb}

/-- The simulator: a uniform sharing of the output in z0 + Lx, uniform roots and uniform γ. -/
def simP (Lx : Submodule F (K → F)) (z0 : K → F) : ℝ :=
  av fun c : K → ι → F => av fun γ : K → F => av fun lx : Lx => blocks ∅ D (z0 + lx) γ c

/-- Theorem 7, security, with q^(j-s) for (q-1)^(j-s). -/
theorem packed_privacy (hS : S.Nonempty) (hD : ∀ v, 0 ≤ D v ∧ D v ≤ 1) (Lb Lg Lx : Submodule F (K → F))
    (s t : ℕ) (hb : Onto Lb s) (hg : Onto Lg t) (b0 g0 x0 z0 : K → F)
    (hx : ∀ lb ∈ Lb, ∀ lg ∈ Lg, x0 + (b0 + lb) * (g0 + lg) - z0 ∈ Lx) :
    |realP S D Lb Lg Lx b0 g0 x0 - simP D Lx z0|
      ≤ #{c : K → ι → F | t < #{k | ¬ Function.Injective (c k)}} / Fintype.card (K → ι → F)
        + √(∑ j ∈ range (Fintype.card K + 1), (Fintype.card K).choose j * if s < j then
          (Fintype.card F : ℝ) ^ (j - s) / ((Fintype.card ι).choose #S) ^ j else 0) / 2 := by
  have : Nonempty ι := ⟨hS.choose⟩
  let g : (K → ι → F) → ℝ := fun c => av fun lg : Lg => av fun lx : Lx => blocks ∅ D (z0 + lx) (g0 + lg) c
  let g' : (K → ι → F) → ℝ := fun c => av fun γ : K → F => av fun lx : Lx => blocks ∅ D (z0 + lx) γ c
  have b01 : ∀ z γ c, 0 ≤ blocks ∅ D z γ c ∧ blocks ∅ D z γ c ≤ 1 := fun _ _ _ => av01 _ fun _ => hD _
  have g01 : ∀ c, 0 ≤ g c ∧ g c ≤ 1 := fun c => av01 _ fun _ => av01 _ fun _ => b01 _ _ _
  have g01' : ∀ c, 0 ≤ g' c ∧ g' c ≤ 1 := fun c => av01 _ fun _ => av01 _ fun _ => b01 _ _ _
  let H : (K → F) →+ (K → F) ⧸ Lb := Lb.mkQ.toAddMonoidHom
  have := Fintype.ofFinite ((K → F) ⧸ Lb)
  have hH : Function.Surjective H := Lb.mkQ_surjective
  have ev : ∀ c : K → ι → F, -u (fun _ => S) c - b0 ∈ Lb ↔ H (u (fun _ => S) c) = H (-b0) := fun c => by
    rw [← Lb.neg_mem_iff]
    exact ((Submodule.Quotient.eq Lb).trans (by rw [neg_sub, sub_neg_eq_add, sub_neg_eq_add, add_comm])).symm
  have h1 : ∑ c with -u (fun _ => S) c - b0 ∈ Lb,
      (av fun lg : Lg => av fun lx : Lx => blocks S D (x0 + lx) (g0 + lg) c)
      = ∑ c with H (u (fun _ => S) c) = H (-b0), g c := by
    refine sum_congr (filter_congr fun c _ => ev c) fun c hc => ?_
    have hc := (ev c).2 (mem_filter.1 hc).2
    simp only [g]
    congr 1; funext lg
    rw [← av_equiv (Equiv.addRight (⟨_, hx _ hc lg lg.2⟩ : Lx)) fun lx : Lx => blocks ∅ D (z0 + lx) (g0 + lg) c]
    congr 1; funext lx
    rw [blocks_empty]
    congr 1
    simp only [Equiv.coe_addRight, Submodule.coe_add]; ring
  have h2 := packed_lhl H hH s (fun J hJ d => by
      obtain ⟨l, m, e⟩ := hb J hJ d
      exact ⟨l, (Submodule.Quotient.mk_eq_zero Lb).2 m, e⟩) S hS (H (-b0)) g (fun c => (g01 c).1)
    (fun c => (g01 c).2) fun σ c => by simp only [g, blocks_perm]
  have h3 : (Fintype.card ((K → F) ⧸ Lb) : ℝ) * #{c : K → ι → F | -u (fun _ => S) c - b0 ∈ Lb}
      = Fintype.card (K → ι → F) := by
    have := fiber (H.comp (AddMonoidHom.mk' (u fun _ => S) (u_add _))) (fun x => by
      obtain ⟨x, rfl⟩ := hH x
      choose c hc _ using fun k => solve S S hS rfl (x k) (x k) fun _ => rfl
      exact ⟨c, congrArg H (funext hc)⟩) (H (-b0))
    rw [filter_congr fun c _ => ev c]
    exact_mod_cast this
  have h4 : |∑ c, g c - ∑ c, g' c| ≤ #{c : K → ι → F | t < #{k | ¬ Function.Injective (c k)}} := by
    rw [← sum_sub_distrib, ← sum_boole]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    split_ifs with h
    · rw [abs_le]; constructor <;> linarith [(g01 c).1, (g01 c).2, (g01' c).1, (g01' c).2]
    · have := av_coset Lg t hg _ (not_lt.1 h) (fun γ => av fun lx : Lx => blocks ∅ D (z0 + lx) γ c)
        (fun γ γ' e => by
          congr 1; funext lx
          exact blocks_local D _ _ _ c fun k hk => e k (mem_filter.2 ⟨mem_univ _, hk⟩)) g0
      simp only [g, g', this, sub_self, abs_zero, le_refl]
  have p0 : (0:ℝ) < Fintype.card ((K → F) ⧸ Lb) := by exact_mod_cast Fintype.card_pos
  have O0 : (0:ℝ) < Fintype.card (K → ι → F) := by exact_mod_cast Fintype.card_pos
  rw [realP, h1, simP, av, ← mul_div_mul_left _ _ p0.ne', h3, ← sub_div, abs_div, abs_of_pos O0,
    div_le_iff₀' O0, mul_add, mul_div_cancel₀ _ O0.ne']
  exact (abs_sub_le _ (∑ c, g c) _).trans ((add_le_add h2 h4).trans (add_comm _ _).le)

/-- the test that decodes every block and asks whether the outputs are a sharing in z0 + Lx -/
def decodes (Lx : Submodule F (K → F)) (z0 : K → F) (v : K → Multiset F × Vec ι F) : ℝ :=
  if (fun k => ∑ i, (((v k).1.map fun t => X - C t).prod).coeff (i : Fin _) • (v k).2 i) - z0 ∈ Lx then 1 else 0

lemma blocks_decodes [Nonempty ι] (Lx : Submodule F (K → F)) (z0 z γ : K → F) (c : K → ι → F) :
    blocks ∅ (decodes Lx z0) z γ c = if z - z0 ∈ Lx then 1 else 0 := by
  have : ∀ r : K → ι → F, (fun k => ∑ i : Fin (Fintype.card ι + 1), (((ps (c k)).map fun t => X - C t).prod).coeff i
      • sumU ∅ (z k) (γ k) (c k) (r k) i) = z := fun r => funext fun k => by
    have e : ((ps (c k)).map fun t => X - C t).prod = PC (c k) := by rw [ps, Multiset.map_map]; rfl
    rw [e, ← pair_fin]
    exact (correct (c k) ∅ 0 (by simp) (z k) (γ k) (r k)).trans (by simp)
  simp only [blocks, decodes, this, av_const]

/-- The real sum always decodes to a sharing of the output, and a simulator given another output never does. -/
theorem packed_decodes (hS : S.Nonempty) (Lb Lg Lx : Submodule F (K → F)) (b0 g0 x0 z0 z1 : K → F)
    (hx : ∀ lb ∈ Lb, ∀ lg ∈ Lg, x0 + (b0 + lb) * (g0 + lg) - z0 ∈ Lx) (h1 : z1 - z0 ∉ Lx) :
    realP S (decodes Lx z0) Lb Lg Lx b0 g0 x0 = 1 ∧ simP (ι := ι) (decodes Lx z0) Lx z1 = 0 := by
  have : Nonempty ι := ⟨hS.choose⟩
  constructor
  · have ne : #{c : K → ι → F | -u (fun _ => S) c - b0 ∈ Lb} ≠ 0 := by
      choose c hc _ using fun k => solve S S hS rfl (-b0 k) (-b0 k) fun _ => rfl
      have : u (fun _ => S) c = -b0 := funext hc
      exact (card_pos.2 ⟨c, by simp [this]⟩).ne'
    rw [realP, div_eq_one_iff_eq (by exact_mod_cast ne), card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun c hc => ?_
    have : ∀ (lg : Lg) (lx : Lx), blocks S (decodes Lx z0) (x0 + lx) (g0 + lg) c = 1 := fun lg lx => by
      rw [blocks_empty, blocks_decodes, if_pos]
      convert Lx.add_mem (hx _ (mem_filter.1 hc).2 lg lg.2) lx.2 using 1
      ring
    simp [this, av_const]
  · have : ∀ (lx : Lx) γ (c : K → ι → F), blocks ∅ (decodes Lx z0) (z1 + lx) γ c = 0 := fun lx γ c => by
      rw [blocks_decodes, if_neg]
      intro h
      exact h1 (by convert Lx.sub_mem h lx.2 using 1; ring)
    simp [simP, this, av_const]

/-- The binomial term: the number of tuples with more than t bad blocks. -/
theorem bad_blocks {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] (t : ℕ) :
    #{c : K → A | t < #{k | p (c k)}} = ∑ j ∈ range (Fintype.card K + 1), (Fintype.card K).choose j *
      if t < j then #{a | p a} ^ j * #{a | ¬ p a} ^ (Fintype.card K - j) else 0 := by
  have e := sum_powerset_apply_card (x := (univ : Finset K))
    fun j => if t < j then #{a | p a} ^ j * #{a | ¬ p a} ^ (Fintype.card K - j) else 0
  simp only [smul_eq_mul, card_univ] at e
  rw [← e, card_eq_sum_card_fiberwise (f := fun c : K → A => ({k | p (c k)} : Finset K))
    (t := powerset univ) (by simp [Set.MapsTo])]
  refine sum_congr rfl fun J _ => ?_
  split_ifs with h
  · have : ({c ∈ ({c : K → A | t < #{k | p (c k)}} : Finset _) | ({k | p (c k)} : Finset K) = J} : Finset _)
        = Fintype.piFinset fun k => if k ∈ J then univ.filter p else univ.filter fun a => ¬ p a := by
      ext c
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, rfl⟩ k; split_ifs with hk <;> simpa using hk
      · intro hc
        have : ({k | p (c k)} : Finset K) = J := by
          ext k; have := hc k; split_ifs at this with hk <;> simp_all
        exact ⟨this ▸ h, this⟩
    rw [this, Fintype.card_piFinset]
    simp only [apply_ite card, prod_ite, prod_const, filter_mem_eq_inter, univ_inter]
    rw [show ({x | x ∉ J} : Finset K) = Jᶜ by ext; simp, card_compl]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc e
    exact h (e ▸ (mem_filter.1 hc).2)

/-- values at the points -/
def evals (z : K → F) : F[X] →ₗ[F] (K → F) := LinearMap.pi fun k => leval (z k)
lemma evals_mul (z : K → F) (p q : F[X]) : evals z (p * q) = evals z p * evals z q := by
  funext k; simp [evals]
/-- the code {Z W : deg W < n} -/
def rsCode (z : K → F) (Z : F[X]) (n : ℕ) : Submodule F (K → F) :=
  (degreeLT F n).map (evals z ∘ₗ LinearMap.mulLeft F Z)

theorem rs_onto (z : K → F) (hz : Function.Injective z) (Z : F[X]) (hZ : ∀ k, Z.eval (z k) ≠ 0) (n : ℕ) :
    Onto (rsCode z Z n) n := fun J hJ d => by
  have := Fintype.ofFinite ((K → F) ⧸ rsCode z Z n)
  obtain ⟨l, m, e⟩ := rs_mds (rsCode z Z n).mkQ.toAddMonoidHom n z hz Z hZ (fun r hr =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨r, mem_degreeLT.2 hr, by funext k; simp [evals]⟩) J hJ d
  exact ⟨l, (Submodule.Quotient.mk_eq_zero _).1 m, e⟩

/-- (S1) for Corollary 8 -/
theorem rs_product (z : K → F) (Z : F[X]) (hZ : Z.Monic) (m s t : ℕ) (hm : Z.natDegree = m + 1)
    (Xp G β : F[X]) (hX : Xp.natDegree ≤ m) (hG : G.natDegree ≤ m) (hβ : β.natDegree ≤ m) :
    ∀ lb ∈ rsCode z Z s, ∀ lg ∈ rsCode z Z t,
      evals z Xp + (evals z β + lb) * (evals z G + lg) - evals z ((Xp + β * G) %ₘ Z) ∈ rsCode z Z (m + s + t) := by
  rintro _ ⟨r, hr, rfl⟩ _ ⟨T, hT, rfl⟩
  have d : ∀ (n : ℕ) (p w : F[X]), p.natDegree ≤ m → w ∈ degreeLT F n → (p + Z * w).natDegree ≤ m + n := by
    intro n p w hp hw
    refine natDegree_add_le_of_degree_le (by omega) ?_
    by_cases h0 : w = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hw)
      exact natDegree_mul_le.trans (by omega)
  set W := (Xp + β * G) /ₘ Z + β * T + r * (G + Z * T) with hW
  have e : Z * W = Xp + (β + Z * r) * (G + Z * T) - (Xp + β * G) %ₘ Z := by
    have := modByMonic_add_div (Xp + β * G) Z
    rw [hW]; linear_combination this
  refine ⟨W, mem_degreeLT.2 ?_, ?_⟩
  · by_cases h0 : W = 0
    · rw [h0]; exact WithBot.bot_lt_coe _
    · have d1 : ((Xp + β * G) %ₘ Z).natDegree < Z.natDegree :=
        natDegree_modByMonic_lt _ hZ (by rintro rfl; simp at hm)
      have d2 : (Z * W).natDegree ≤ m + s + (m + t) := by
        rw [e]
        exact (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le (by omega)
          (natDegree_mul_le.trans (add_le_add (d s β r hβ hr) (d t G T hG hT)))) (by omega))
      rw [hZ.natDegree_mul' h0] at d2
      exact (natDegree_lt_iff_degree_lt h0).1 (by omega)
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, e, map_sub, map_add, evals_mul]

/-- The packed two-party test at q = 2^11, m = 5, D = 10, N = 101, t = 39 and s = 53. The simulator is given
X + βΓ modulo Z, and every test has advantage at most 2^-128. -/
theorem packed_128 (hF : Fintype.card F = 2 ^ 11) (hK : Fintype.card K = 101) (hι : Fintype.card ι = 10)
    (hS : #S = 5) (hD : ∀ v, 0 ≤ D v ∧ D v ≤ 1) (z : K → F) (hz : Function.Injective z) (Z : F[X])
    (hZ : Z.Monic) (hm : Z.natDegree = 5) (h0 : ∀ k, Z.eval (z k) ≠ 0)
    (Xp G β : F[X]) (hX : Xp.natDegree ≤ 4) (hG : G.natDegree ≤ 4) (hβ : β.natDegree ≤ 4) :
    |realP S D (rsCode z Z 53) (rsCode z Z 39) (rsCode z Z 96) (evals z β) (evals z G) (evals z Xp)
      - simP D (rsCode z Z 96) (evals z ((Xp + β * G) %ₘ Z))| ≤ 1 / 2 ^ 128 := by
  refine (packed_privacy S D (card_pos.1 (by omega)) hD _ _ _ 53 39 (rs_onto z hz Z h0 53) (rs_onto z hz Z h0 39)
    _ _ _ _ (rs_product z Z hZ 4 53 39 hm Xp G β hX hG hβ)).trans ?_
  have g : #{a : ι → F | ¬ ¬ Function.Injective a} = Nat.descFactorial 2048 10 := by
    rw [← Fintype.card_subtype]
    simp only [not_not]
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding ι F), Fintype.card_embedding_eq, hF, hι]; rfl
  have b : #{a : ι → F | ¬ Function.Injective a} = 2048 ^ 10 - Nat.descFactorial 2048 10 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (ι → F))) fun a => ¬ Function.Injective a
    rw [card_univ, Fintype.card_fun, hF, hι] at this
    refine Nat.eq_sub_of_add_eq ?_
    rw [← g]; convert this
  have h1 : (#{c : K → ι → F | 39 < #{k | ¬ Function.Injective (c k)}} : ℝ) / Fintype.card (K → ι → F)
      ≤ 7 / 10 / 2 ^ 128 := by
    have e := bad_blocks (K := K) (fun a : ι → F => ¬ Function.Injective a) 39
    rw [b, g, hK] at e
    have c : Fintype.card (K → ι → F) = (2048 ^ 10) ^ 101 := by
      rw [Fintype.card_fun, Fintype.card_fun, hF, hι, hK]; rfl
    have n : #{c : K → ι → F | 39 < #{k | ¬ Function.Injective (c k)}} * (10 * 2 ^ 128)
        ≤ 7 * Fintype.card (K → ι → F) := by
      rw [c]
      refine le_of_eq_of_le (congrArg (· * _) (Eq.trans (by congr!) e)) ?_
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
    have O0 : (0:ℝ) < Fintype.card (K → ι → F) := by exact_mod_cast Fintype.card_pos
    rw [div_div, div_le_div_iff₀ O0 (by positivity)]
    exact_mod_cast n
  have h2 : √(∑ j ∈ range (101 + 1), (Nat.choose 101 j : ℝ) * if 53 < j then
      ((2 ^ 11 : ℕ) : ℝ) ^ (j - 53) / (Nat.choose 10 5 : ℕ) ^ j else 0) ≤ 2 / 10 / 2 ^ 128 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (∑ j ∈ range (101 + 1), (Nat.choose 101 j : ℚ) * if 53 < j then
        ((2 ^ 11 : ℕ) : ℚ) ^ (j - 53) / (Nat.choose 10 5 : ℕ) ^ j else 0) ≤ (2 / 10 / 2 ^ 128) ^ 2 := by
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this
    simpa [apply_ite (Rat.cast : ℚ → ℝ)] using this
  rw [hK, hF, hι, hS]
  refine (add_le_add h1 (div_le_div_of_nonneg_right h2 zero_le_two)).trans (by norm_num)

example : ∃ (z : Fin 101 → GaloisField 2 11) (Z : (GaloisField 2 11)[X]), Function.Injective z ∧ Z.Monic ∧
    Z.natDegree = 5 ∧ (∀ k, Z.eval (z k) ≠ 0) ∧ Nat.card (GaloisField 2 11) = 2 ^ 11 := by
  have c := GaloisField.card 2 11 (by norm_num)
  have := Fintype.ofFinite (GaloisField 2 11)
  obtain ⟨f⟩ : Nonempty (Fin 101 ↪ (GaloisField 2 11)ˣ) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card (α := GaloisField 2 11), c]; simp)
  exact ⟨fun k => f k, X ^ 5, Units.val_injective.comp f.injective, monic_X_pow 5, by simp, by simp, c⟩
end
end ZeroErrorEncodings
#print axioms ZeroErrorEncodings.packed_privacy
#print axioms ZeroErrorEncodings.packed_decodes
#print axioms ZeroErrorEncodings.bad_blocks
#print axioms ZeroErrorEncodings.rs_onto
#print axioms ZeroErrorEncodings.rs_product
#print axioms ZeroErrorEncodings.packed_128
