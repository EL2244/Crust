import Support.PinStepMean
import Support.EndBound

/-! The step bound for packed rows, for θ ≥ 2D²-2D. The bad ξ give independent
elements ν/(X-ξ) of the fitting space over K, which has dimension ≤ m. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R K : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K] [Algebra F K]
  {κ m : ℕ} {T : Finset ι}

noncomputable def evK (ξ : K) : PG K R →ₗ[K] K × (R → K) where
  toFun π := (π.1.eval ξ, fun r => (π.2 r).eval ξ)
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

def Ind {β : Type} (h : β → PG K R) (B : Finset β) : Prop :=
  ∀ c : β → K[X], ∑ b ∈ B, c b • h b = 0 → ∀ b ∈ B, c b = 0

lemma coef_div {ξ : K} {u : K[X]} {j : ℕ} (h : ∀ n, j ≤ n → ((X - C ξ) * u).coeff n = 0) :
    ∀ n, j ≤ n → u.coeff n = 0 :=
  (degree_lt_iff_coeff_zero _ _).1 ((degree_le_mul_left u (X_sub_C_ne_zero ξ)).trans_lt
    (by rw [mul_comm]; exact (degree_lt_iff_coeff_zero _ _).2 h))

lemma bad_card {x : ι → K} {v : ι → R → K} (hT : Tr x T) (hc : κ + m ≤ T.card) {β : Type}
    {h : β → PG K R} {B : Finset β} (hB : ∀ b ∈ B, h b ∈ Vs x v κ T m) (hI : Ind h B) (S : Finset K)
    (hS : ∀ ξ ∈ S, (∀ s, x s ≠ ξ) ∧ ¬ LinearIndepOn K (fun b => evK ξ (h b)) B) : S.card ≤ m := by
  classical
  have : ∀ ξ : S, ∃ (c : β → K) (u : Vs x v κ T m), (∃ b ∈ B, c b ≠ 0) ∧
      (X - C ξ.1 : K[X]) • u.1 = ∑ b ∈ B, C (c b) • h b := fun ξ => by
    obtain ⟨c, h1, h2⟩ := not_linearIndepOn_finset_iff.1 (hS _ ξ.2).2
    simp only [← map_smul, ← map_sum] at h1
    have hm : ∑ b ∈ B, c b • h b ∈ Vs x v κ T m := sum_mem fun b hb => Submodule.smul_mem _ _ (hB b hb)
    have e : ∑ b ∈ B, C (c b) • h b = ∑ b ∈ B, c b • h b :=
      sum_congr rfl fun b _ => algebraMap_smul K[X] (c b) (h b)
    rw [← e] at h1 hm
    refine ⟨c, ?_⟩
    generalize ∑ b ∈ B, C (c b) • h b = ν at h1 hm
    obtain ⟨p, hp⟩ := dvd_iff_isRoot.2 (congrArg Prod.fst h1 : ν.1.eval ξ.1 = 0)
    choose g hg using fun r => dvd_iff_isRoot.2 (congrFun (congrArg Prod.snd h1) r : (ν.2 r).eval ξ.1 = 0)
    refine ⟨⟨(p, g), coef_div (hp ▸ hm.1), fun r => coef_div (hg r ▸ hm.2.1 r), fun s hs r => ?_⟩, h2,
      Prod.ext hp.symm (funext fun r => (hg r).symm)⟩
    have := hm.2.2 s hs r
    rw [hp, hg, eval_mul, eval_mul, mul_assoc] at this
    exact mul_left_cancel₀ (by simpa [sub_eq_zero] using (hS _ ξ.2).1 s) this
  choose c u h1 h2 using this
  have := (Vs_top (v := v) hT hc).1
  have li : LinearIndependent K u := Fintype.linearIndependent_iff.2 fun d hd ξ0 => by
    have hd' : ∑ ξ, C (d ξ) • (u ξ).1 = 0 := by
      have := congrArg Subtype.val hd
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact (sum_congr rfl fun ξ _ => algebraMap_smul K[X] (d ξ) (u ξ).1).trans this
    obtain ⟨b, hb, c0⟩ := h1 ξ0
    have z := hI (fun b => ∑ ξ, C (d ξ) * (∏ ζ ∈ univ.erase ξ, (X - C ζ.1)) * C (c ξ b)) (by
      simp only [sum_smul]
      rw [sum_comm, ← smul_zero (∏ ζ : S, (X - C ζ.1)), ← hd', smul_sum]
      refine sum_congr rfl fun ξ _ => ?_
      simp only [mul_smul _ (C (c ξ _)), ← smul_sum, ← h2]
      rw [smul_smul, smul_smul, ← mul_prod_erase _ _ (mem_univ ξ)]
      congr 1; ring) b hb
    have := congrArg (eval ξ0.1) z
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at this
    rw [sum_eq_single ξ0 (fun ξ _ e => by
      rw [prod_eq_zero (mem_erase.2 ⟨e.symm, mem_univ ξ0⟩) (sub_self _)]; simp) (by simp)] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right c0)).resolve_right
      (prod_ne_zero_iff.2 fun ζ hζ e => (mem_erase.1 hζ).1 (Subtype.ext (sub_eq_zero.1 e)).symm)
  simpa using li.fintype_card_le_finrank.trans (Vs_top hT hc).2

variable (e : R → ℕ) (be : R → K)
noncomputable def pack (g : R → F[X]) : R → K[X] := fun r =>
  ∑ i, C (if e i = e r then be i else 0) * (g i).map (algebraMap F K)
noncomputable def hat : PG F R →+ PG K R where
  toFun π := (π.1.map (algebraMap F K), pack e be π.2)
  map_zero' := by ext <;> simp [pack]
  map_add' a b := by
    refine Prod.ext (by simp) (funext fun r => ?_)
    simp [pack, mul_add, sum_add_distrib]
lemma hat_smul (f : F[X]) (π : PG F R) : hat e be (f • π) = f.map (algebraMap F K) • hat e be π := by
  refine Prod.ext (by simp [hat]) (funext fun r => ?_)
  simp [hat, pack, mul_sum, mul_left_comm]
lemma cross_hat (a b : PG F R) : cross (hat e be a) (hat e be b) = pack e be (cross a b) := by
  funext r
  simp [hat, pack, cross, mul_sub, sum_mul, mul_assoc]
variable {e be}
lemma pack_inj (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) {g : R → F[X]}
    (h : pack e be g = 0) : g = 0 := by
  ext i n
  have := congrArg (coeff · n) (congrFun h i)
  simp only [pack, finsetSum_coeff, coeff_C_mul, coeff_map, Pi.zero_apply, coeff_zero, ite_mul,
    zero_mul, ← sum_filter] at this
  refine Fintype.linearIndependent_iff.1 (hb (e i)) (fun l => (g l.1).coeff n) ?_ ⟨i, rfl⟩
  rw [sum_subtype (p := fun l => e l = e i) _ (by simp)] at this
  rw [← this]
  exact sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]

variable {x : ι → F} {v : ι → R → F}
lemma hat_mem {j} {a : PG F R} (ha : a ∈ Vs x v κ T j) : hat e be a ∈ Vs (fun s => algebraMap F K (x s))
    (fun s r => ∑ i, (if e i = e r then be i else 0) * algebraMap F K (v s i)) κ T j := by
  refine ⟨fun n h => by simp [hat, ha.1 n h], fun r n h => ?_, fun s hs r => ?_⟩
  · show (pack e be a.2 r).coeff n = 0
    simp only [pack, finsetSum_coeff, coeff_C_mul, coeff_map, ha.2.1 _ n h, map_zero, mul_zero,
      sum_const_zero]
  · show (a.1.map _).eval _ * _ = (pack e be a.2 r).eval _
    simp only [pack, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, ← ha.2.2 s hs, map_mul, mul_sum, mul_left_comm]

lemma thick_of [Fintype K] (hT : Tr x T) (hc : κ + m ≤ T.card) {D : ℕ} (hD : 2 ≤ D)
    {N : Submodule F[X] (PG F R)} {B : Finset (PG F R)} (hB : ∀ b ∈ B, b ∈ Vs x v κ T m)
    (hI : Ind (hat e be) B) (P : Finset (ℕ × PG F R))
    (hP : ∀ p ∈ P, p.1 < D ∧ p.1 ≤ m ∧ p.2 ∈ B ∧ p.2 ∈ Lv x v κ T N (m - p.1)) :
    ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ m ∧ ∀ ξ, Gen F ξ D → f.eval ξ ≠ 0 →
      dl x v κ T (N ⊓ Kev F e be ξ) m + P.card ≤ dl x v κ T N m := by
  classical
  let S := univ.filter fun ξ : K => (∀ s, algebraMap F K (x s) ≠ ξ) ∧
    ¬ LinearIndepOn K (fun b : PG F R => evK ξ (hat e be b)) B
  refine ⟨∏ ξ ∈ S, (X - C ξ), prod_ne_zero_iff.2 fun _ _ => X_sub_C_ne_zero _, ?_, fun ξ hξ hf => ?_⟩
  · rw [natDegree_finset_prod_X_sub_C_eq_card]
    exact bad_card (fun a ha b hb z => hT ha hb ((algebraMap F K).injective z)) hc
      (fun b h => hat_mem (hB b h)) hI S fun ξ h => (mem_filter.1 h).2
  have l1 : LinearIndepOn K (fun b : PG F R => evK ξ (hat e be b)) B := by_contra fun h => hf (by
    rw [eval_prod]
    exact prod_eq_zero (mem_filter.2 ⟨mem_univ ξ, fun s => sub_ne_zero.1 (hξ.unit hD _).ne_zero, h⟩)
      (by simp))
  have l2 : LinearIndependent F fun t : Fin D => ξ ^ (t : ℕ) :=
    Fintype.linearIndependent_iff.2 fun g hg t => by
      have z : ∑ t : Fin D, C (g t) * X ^ (t : ℕ) = 0 := by_contra fun h =>
        (hξ _ h ((natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt g))).ne_zero
          (by simpa [Algebra.smul_def] using hg)
      simpa [Fin.val_inj] using congrArg (coeff · t) z
  have sm : ∀ (f : F[X]) a, evK ξ (hat e be (f • a)) = aeval ξ f • evK ξ (hat e be a) := fun f a => by
    rw [hat_smul]; ext <;> simp [evK]
  let ev : PG F R →ₗ[F] K × (R → K) :=
    { toFun := fun a => evK ξ (hat e be a)
      map_add' := by simp
      map_smul' := fun c a => by
        rw [← algebraMap_smul F[X] c a, sm]; simp }
  have l3 := (linearIndependent_smul l2 l1).comp
    (fun p : P => ((⟨p.1.1, (hP _ p.2).1⟩, ⟨p.1.2, (hP _ p.2).2.2.1⟩) : Fin D × (B : Set (PG F R))))
    fun p q h => Subtype.ext (Prod.ext (congrArg (·.1.1) h) (congrArg (·.2.1) h))
  have := fun N => Lv_fin (v := v) (N := N) hT hc
  have r1 := rank_null ev (Lv x v κ T N m)
  have r2 : Fintype.card P ≤ finrank F ((Lv x v κ T N m).map ev) := by
    rw [← finrank_span_eq_card l3]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨p, rfl⟩
    obtain ⟨-, a, -, b⟩ := hP _ p.2
    have := sh_memN b (Nat.sub_le m p.1.1)
    rw [Nat.sub_sub_self a] at this
    exact ⟨_, this, (sm (X ^ p.1.1) p.1.2).trans (by simp)⟩
  have r3 : dl x v κ T (N ⊓ Kev F e be ξ) m ≤
      finrank F (Lv x v κ T N m ⊓ LinearMap.ker ev : Submodule F _) :=
    Submodule.finrank_mono fun a ha => ⟨⟨ha.1, ha.2.1⟩, by
      obtain ⟨k1, k2⟩ := mem_Kev.1 ha.2.2
      refine Prod.ext (by simpa [ev, evK, hat] using k1) (funext fun r => ?_)
      show (pack e be a.2 r).eval ξ = 0
      simp only [pack, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, k2]⟩
  rw [Fintype.card_coe] at r2
  unfold dl at *
  omega

lemma poly_dec {D : ℕ} (β : Basis (Fin D) F K) (c : K[X]) :
    ∃ d : Fin D → F[X], c = ∑ u, C (β u) * (d u).map (algebraMap F K) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d, rfl⟩ := hp; obtain ⟨d', rfl⟩ := hq
    exact ⟨d + d', by simp [mul_add, sum_add_distrib]⟩
  | monomial n a =>
    refine ⟨fun u => monomial n (β.repr a u), ?_⟩
    conv_lhs => rw [← β.sum_repr a]
    simp only [map_sum, map_monomial, C_mul_monomial, Algebra.smul_def, mul_comm (β _)]

lemma Ind_ext {β : Type} (h : β → PG K R) {B U : Finset β} (hU : B ⊆ U) (hI : Ind h B) :
    ∃ B', B ⊆ B' ∧ B' ⊆ U ∧ Ind h B' ∧
      ∀ a ∈ U, ∃ δ ≠ (0 : K[X]), ∃ c : β → K[X], δ • h a = ∑ b ∈ B', c b • h b := by
  classical
  obtain ⟨B', h1, h2⟩ := exists_max_image (U.powerset.filter fun B' => B ⊆ B' ∧ Ind h B') card
    ⟨B, mem_filter.2 ⟨mem_powerset.2 hU, Subset.rfl, hI⟩⟩
  obtain ⟨a1, a2, a3⟩ := mem_filter.1 h1
  have a1 := mem_powerset.1 a1
  refine ⟨B', a2, a1, a3, fun a ha => ?_⟩
  by_cases m : a ∈ B'
  · exact ⟨1, one_ne_zero, Pi.single a 1, by simp [Pi.single_apply, m]⟩
  by_contra! hn
  have := h2 (insert a B') (mem_filter.2 ⟨mem_powerset.2 (insert_subset ha a1),
    a2.trans (subset_insert _ _), fun c hc => ?_⟩)
  · rw [card_insert_of_notMem m] at this; omega
  rw [sum_insert m] at hc
  have z : c a = 0 := by_contra fun z => hn _ z (-c) (by
    simpa [sum_neg_distrib] using eq_neg_of_add_eq_zero_left hc)
  rw [z, zero_smul, zero_add] at hc
  exact forall_mem_insert _ _ _ |>.2 ⟨z, a3 c hc⟩

lemma level_le [FiniteDimensional F K] (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hT : Tr x T) {l : ℕ} (hc : κ + (l + 1) ≤ T.card) {N : Submodule F[X] (PG F R)} {B : Finset (PG F R)}
    (hB : ∀ a ∈ Lv x v κ T N (l + 1), ∃ δ ≠ (0 : K[X]), ∃ c : PG F R → K[X],
      δ • hat e be a = ∑ b ∈ B, c b • hat e be b) :
    dl x v κ T N (l + 1) ≤ dl x v κ T N l + finrank F K * B.card := by
  classical
  rw [← dl_lead hT hc]
  set W := LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)
  let w := Module.finBasis F W
  choose a ha using fun k => (w k).2
  choose δ δ0 c hc using fun k => hB _ (a k).2
  choose d hd using fun k b => poly_dec (Module.finBasis F K) ((∏ k' ∈ univ.erase k, δ k') * c k b)
  have li : LinearIndependent F[X] fun k (p : Fin (finrank F K) × B) => d k p.2 p.1 :=
    Fintype.linearIndependent_iff.2 fun f hf => by
      have z : (∏ k, δ k) • hat e be (∑ k, f k • (a k).1) = 0 := by
        have : ∀ k, (∏ k, δ k) • hat e be (f k • (a k).1) = ∑ b ∈ B, ((f k).map (algebraMap F K) *
            ((∏ k' ∈ univ.erase k, δ k') * c k b)) • hat e be b := fun k => by
          simp only [mul_smul, ← smul_sum, ← hc]
          rw [hat_smul, ← prod_erase_mul _ _ (mem_univ k), smul_comm, mul_smul]
        rw [map_sum, smul_sum]
        simp only [this, hd]
        rw [sum_comm]
        refine sum_eq_zero fun b hb => ?_
        rw [← sum_smul]
        simp only [mul_sum]
        rw [sum_comm, sum_eq_zero, zero_smul]
        intro u _
        have := congrArg (Polynomial.map (algebraMap F K)) (congrFun hf (u, ⟨b, hb⟩))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Polynomial.map_sum, Polynomial.map_mul,
          Pi.zero_apply, Polynomial.map_zero] at this
        simp only [mul_left_comm _ (C _), ← mul_sum, this, mul_zero]
      have z := (smul_eq_zero.1 z).resolve_left (prod_ne_zero_iff.2 fun k _ => δ0 k)
      have z : ∑ k, f k • (a k).1 = 0 := Prod.ext (Polynomial.map_eq_zero _ |>.1 (congrArg Prod.fst z))
        (pack_inj hb (congrArg Prod.snd z))
      by_contra! hn
      obtain ⟨k1, h1⟩ := hn
      obtain ⟨k0, h2, h3⟩ := exists_max_image (univ.filter fun k => f k ≠ 0) (fun k => (f k).natDegree)
        ⟨k1, by simpa⟩
      have h4 : ∀ k, (f k).natDegree ≤ (f k0).natDegree := fun k => by
        by_cases q : f k = 0
        · simp [q]
        · exact h3 k (by simpa)
      have := congrArg (lead κ ((f k0).natDegree + l)) z
      rw [map_sum, map_zero, sum_congr rfl fun k _ => lead_smul (a k).2.1 (h4 k)] at this
      refine leadingCoeff_ne_zero.2 (mem_filter.1 h2).2 (Fintype.linearIndependent_iff.1
        w.linearIndependent (fun k => (f k).coeff (f k0).natDegree) (Subtype.ext ?_) k0)
      simp only [Submodule.coe_sum, Submodule.coe_smul, ← ha]
      exact this
  have := li.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe] at this
  omega

lemma level_le_trace [FiniteDimensional F K] (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hT : Tr x T) {l : ℕ} (hc : κ + (l + 1) ≤ T.card) {N : Submodule F[X] (PG F R)} {B : Finset (PG F R)}
    (hB : ∀ a ∈ Lv x v κ T N (l + 1), ∃ δ ≠ (0 : K[X]), ∃ c : PG F R → K[X],
      δ • hat e be a = ∑ b ∈ B, c b • hat e be b) {b0} (h0 : b0 ∈ B) (p0 : b0.1 ≠ 0) :
    dl x v κ T N (l + 1) + finrank F K ≤ dl x v κ T N l + finrank F K * B.card + 1 := by
  classical
  rw [← dl_lead hT hc]
  set W := LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)
  let w := Module.finBasis F W
  choose a ha using fun k => (w k).2
  choose δ δ0 c hc using fun k => hB _ (a k).2
  choose d hd using fun k b => poly_dec (Module.finBasis F K) ((∏ k' ∈ univ.erase k, δ k') * c k b)
  have li : LinearIndependent F[X] fun k (p : Option (Fin (finrank F K) × B.erase b0)) =>
      p.elim (a k).1.1 fun p => d k p.2 p.1 :=
    Fintype.linearIndependent_iff.2 fun f hf => by
      have z : (∏ k, δ k) • hat e be (∑ k, f k • (a k).1) = (∑ k, (f k).map (algebraMap F K) *
          ∑ u, C (Module.finBasis F K u) * (d k b0 u).map (algebraMap F K)) • hat e be b0 := by
        have : ∀ k, (∏ k, δ k) • hat e be (f k • (a k).1) = ∑ b ∈ B, ((f k).map (algebraMap F K) *
            ((∏ k' ∈ univ.erase k, δ k') * c k b)) • hat e be b := fun k => by
          simp only [mul_smul, ← smul_sum, ← hc]
          rw [hat_smul, ← prod_erase_mul _ _ (mem_univ k), smul_comm, mul_smul]
        rw [map_sum, smul_sum]
        simp only [this, hd]
        rw [sum_comm, ← add_sum_erase _ _ h0, ← sum_smul, add_eq_left]
        refine sum_eq_zero fun b hb => ?_
        rw [← sum_smul]
        simp only [mul_sum]
        rw [sum_comm, sum_eq_zero, zero_smul]
        intro u _
        have := congrArg (Polynomial.map (algebraMap F K)) (congrFun hf (some (u, ⟨b, hb⟩)))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Polynomial.map_sum, Polynomial.map_mul,
          Pi.zero_apply, Polynomial.map_zero, Option.elim_some] at this
        simp only [mul_left_comm _ (C _), ← mul_sum, this, mul_zero]
      have z1 : (∑ k, f k • (a k).1).1 = 0 := by simpa [Prod.fst_sum] using congrFun hf none
      have z2 : (∏ k, δ k) * ((∑ k, f k • (a k).1).1.map (algebraMap F K)) =
        _ * b0.1.map (algebraMap F K) := congrArg Prod.fst z
      rw [z1, Polynomial.map_zero, mul_zero] at z2
      rw [(mul_eq_zero.1 z2.symm).resolve_right (by simpa), zero_smul] at z
      have z := (smul_eq_zero.1 z).resolve_left (prod_ne_zero_iff.2 fun k _ => δ0 k)
      have z : ∑ k, f k • (a k).1 = 0 := Prod.ext (Polynomial.map_eq_zero _ |>.1 (congrArg Prod.fst z))
        (pack_inj hb (congrArg Prod.snd z))
      by_contra! hn
      obtain ⟨k1, h1⟩ := hn
      obtain ⟨k0, h2, h3⟩ := exists_max_image (univ.filter fun k => f k ≠ 0) (fun k => (f k).natDegree)
        ⟨k1, by simpa⟩
      have h4 : ∀ k, (f k).natDegree ≤ (f k0).natDegree := fun k => by
        by_cases q : f k = 0
        · simp [q]
        · exact h3 k (by simpa)
      have := congrArg (lead κ ((f k0).natDegree + l)) z
      rw [map_sum, map_zero, sum_congr rfl fun k _ => lead_smul (a k).2.1 (h4 k)] at this
      refine leadingCoeff_ne_zero.2 (mem_filter.1 h2).2 (Fintype.linearIndependent_iff.1
        w.linearIndependent (fun k => (f k).coeff (f k0).natDegree) (Subtype.ext ?_) k0)
      simp only [Submodule.coe_sum, Submodule.coe_smul, ← ha]
      exact this
  have := li.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_option] at this
  rw [← card_erase_add_one h0, mul_add]
  omega

theorem thick_pack [Fintype F] [Fintype K]
    (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) (hT : Tr x T) (hc : κ + m ≤ T.card)
    {D θ : ℕ} (hK : finrank F K = D) (hD : 2 ≤ D) (hθ : 2 * D * D ≤ θ + 2 * D)
    {N : Submodule F[X] (PG F R)} (h : Go x v κ T m θ N) :
    ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ m ∧ ∀ ξ, Gen F ξ D → f.eval ξ ≠ 0 →
      dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * D ≤ dl x v κ T N m := by
  classical
  have : FiniteDimensional F K := Module.Finite.of_finite
  obtain ⟨N', hN, i1, i2, a1, a2, a3, a4, a5, a6⟩ := h
  suffices ∃ (B : Finset (PG F R)) (P : Finset (ℕ × PG F R)), (∀ b ∈ B, b ∈ Vs x v κ T m) ∧
      Ind (hat e be) B ∧ 2 * D ≤ P.card ∧
      ∀ p ∈ P, p.1 < D ∧ p.1 ≤ m ∧ p.2 ∈ B ∧ p.2 ∈ Lv x v κ T N (m - p.1) by
    obtain ⟨B, P, b1, b2, b3, b4⟩ := this
    obtain ⟨f, c1, c2, c3⟩ := thick_of hT hc hD b1 b2 P b4
    exact ⟨f, c1, c2, fun ξ h1 h2 => le_trans (by omega) (c3 ξ h1 h2)⟩
  by_cases hh : i2 + D ≤ m
  · obtain ⟨a, ha, b, hb', z⟩ := a5
    have ab : a ≠ b := by rintro rfl; exact z (by funext i; simp [cross])
    obtain ⟨r, hr⟩ := Function.ne_iff.1 fun q => z (pack_inj hb ((cross_hat e be a b).symm.trans q))
    refine ⟨{a, b}, range D ×ˢ {a, b}, ?_, fun c hc => ?_, by simp [card_pair ab, mul_comm], fun p hp => ?_⟩
    · simpa using ⟨Vs_mono a2 ha.1, Vs_mono a2 hb'.1⟩
    · rw [sum_pair ab] at hc
      have e1 : c a * (hat e be a).1 + c b * (hat e be b).1 = 0 := congrArg Prod.fst hc
      have e2 : c a * (hat e be a).2 r + c b * (hat e be b).2 r = 0 := congrFun (congrArg Prod.snd hc) r
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      constructor <;> refine (mul_eq_zero.1 ?_).resolve_right hr <;> simp only [cross]
      · linear_combination (hat e be b).1 * e2 - (hat e be b).2 r * e1
      · linear_combination (hat e be a).2 r * e1 - (hat e be a).1 * e2
    · obtain ⟨p1, p2⟩ := mem_product.1 hp
      have := mem_range.1 p1
      refine ⟨this, by omega, p2, Lv_mono (i := i2 + 1) (by omega) hN ?_⟩
      rcases mem_insert.1 p2 with q | q
      · rwa [q]
      · rwa [mem_singleton.1 q]
  have key : ∀ n, m - D + n ≤ m → ∃ (B : Finset (PG F R)) (P : Finset (ℕ × PG F R)),
      (∀ b ∈ B, b ∈ Lv x v κ T N' (m - D + n)) ∧ Ind (hat e be) B ∧
      (dl x v κ T N' (m - D + n) ≤ dl x v κ T N' (m - D) + D * P.card ∧
        (B = ∅ ∨ dl x v κ T N' (m - D + n) + D ≤ dl x v κ T N' (m - D) + D * P.card + 1)) ∧
      ∀ p ∈ P, m - (m - D + n) ≤ p.1 ∧ p.1 < D ∧ p.1 ≤ m ∧ p.2 ∈ B ∧ p.2 ∈ Lv x v κ T N (m - p.1) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅, ∅, by simp, fun _ _ => by simp, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨B, P, b1, b2, b3, b4⟩ := ih (by omega)
      have := Lv_fin (v := v) (N := N') (κ := κ) hT (j := m - D + n + 1) (by omega)
      obtain ⟨B', c1, c2, c3, c4⟩ := Ind_ext (hat e be) (U := fs (Lv x v κ T N' (m - D + n + 1)))
        (fun b h => mem_fs.2 (Lv_mono (by omega) le_rfl (b1 b h))) b2
      have l := level_le hb hT (by omega) fun a h => c4 a (mem_fs.2 h)
      refine ⟨B', P ∪ {m - (m - D + n + 1)} ×ˢ B', fun b h => mem_fs.1 (c2 h), c3, ?_, fun p hp => ?_⟩
      · rw [card_union_of_disjoint (disjoint_left.2 fun p h h' => by
          have := (b4 p h).1
          have := mem_singleton.1 (mem_product.1 h').1
          omega), card_product, card_singleton, one_mul, mul_add]
        rw [hK] at l
        refine ⟨l.trans (by omega), B'.eq_empty_or_nonempty.imp_right fun ⟨b0, h0⟩ => ?_⟩
        have l2 := level_le_trace hb hT (by omega) (fun a h => c4 a (mem_fs.2 h)) h0 fun z => by
          have z := Vs_det hT (by omega) (mem_fs.1 (c2 h0)).1 z
          have := c3 (fun b => if b = b0 then 1 else 0) (by simp [h0, z]) b0 h0
          simp at this
        rw [hK] at l2
        exact l2.trans (by omega)
      · rcases mem_union.1 hp with h | h
        · obtain ⟨q1, q2, q3, q4, q5⟩ := b4 p h
          exact ⟨by omega, q2, q3, c1 q4, q5⟩
        · obtain ⟨q1, q2⟩ := mem_product.1 h
          have := mem_singleton.1 q1
          exact ⟨by omega, by omega, by omega, q2, Lv_mono (by omega) hN (mem_fs.1 (c2 q2))⟩
  obtain ⟨B, P, b1, b2, b3, b4⟩ := key (m - (m - D)) (by omega)
  rw [show m - D + (m - (m - D)) = m by omega] at b1 b3
  refine ⟨B, P, fun b h => (b1 b h).1, b2, ?_, fun p h => (b4 p h).2⟩
  have := dl_rank1 hT a3 (j := m - D) (by omega) fun q => a4 (q.mono (Lv_mono (by omega) le_rfl))
  have k : θ + 1 + D ≤ D * P.card := by
    rcases b3.2 with rfl | q
    · obtain rfl : P = ∅ := eq_empty_of_forall_notMem fun p h => by simpa using (b4 p h).2.2.2.1
      have := b3.1
      simp only [card_empty] at this; omega
    · omega
  by_contra! lt
  have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ, mul_comm D (2 * D)] at this
  omega
end SampledLists
