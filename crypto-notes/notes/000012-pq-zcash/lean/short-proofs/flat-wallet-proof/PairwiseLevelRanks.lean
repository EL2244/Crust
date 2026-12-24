import Support.PinInduction

/-! Level ranks, clean sets and their properties. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)
variable {F ι R K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Field K] [Algebra F K] (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι) (m : ℕ)

instance Lv_fd (N : Submodule F[X] (PG F R)) (j) : FiniteDimensional F (Lv x v κ T N j) :=
  have : Finite (Lv x v κ T N j) := ((fin_nrm κ (j - 1)).subset fun _ h => Vs_nrm h.1).to_subtype
  Module.Finite.of_finite

/-- rank of the leading vectors at level j+1 = number of heights ≥ m - j -/
noncomputable def lr (N : Submodule F[X] (PG F R)) (j : ℕ) : ℕ :=
  finrank F ((Lv x v κ T N (j + 1)).map (lead κ j))
/-- the image of the short part of N in N/N0 holds no nonzero submodule -/
def Clean (N N0 : Submodule F[X] (PG F R)) : Prop :=
  ∀ Y ≤ Lv x v κ T N m, (∀ a ∈ Y, ∃ u ∈ N0, (X : F[X]) • a - u ∈ Y) → ∀ a ∈ Y, a ∈ N0
/-- rank ≥ i over F(X) -/
def Rk (i : ℕ) (U : Submodule F (PG F R)) : Prop :=
  ∃ a : Fin i → PG F R, (∀ k, a k ∈ U) ∧ LinearIndependent F[X] a
noncomputable def evx (F R : Type) [Field F] [Algebra F K] (ξ : K) : PG F R →ₗ[F] K × (R → K) where
  toFun π := (aeval ξ π.1, fun i => aeval ξ (π.2 i))
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp
lemma evx_smul (ξ : K) (f : F[X]) (a : PG F R) : evx F R ξ (f • a) = aeval ξ f • evx F R ξ a := by
  ext <;> simp [evx]
/-- two-wise seeds -/
structure TwoWise {C : Type} [Fintype C] (φ : C → R → K) (c0 : ℚ) : Prop where
  one : ∀ a : R → K, a ≠ 0 → Pr (fun o => ∑ i, φ o i * a i = 0) ≤ c0
  two : ∀ a b : R → K, LinearIndependent K ![a, b] →
    Pr (fun o => ∑ i, φ o i * a i = 0 ∧ ∑ i, φ o i * b i = 0) ≤ c0 ^ 2

variable {x v κ T m} {N N' N0 : Submodule F[X] (PG F R)}
lemma dl_lr (j) : dl x v κ T N (j + 1) = dl x v κ T N j + lr x v κ T N j := by
  have := rank_null (lead κ j) (Lv x v κ T N (j + 1))
  rw [show Lv x v κ T N (j + 1) ⊓ LinearMap.ker (lead κ j) = Lv x v κ T N j from Submodule.ext fun a =>
    ⟨fun h => (lead_zeroN h.1).1 h.2, fun h => ⟨Lv_mono j.le_succ le_rfl h,
      (lead_zeroN (Lv_mono j.le_succ le_rfl h)).2 h⟩⟩] at this
  unfold dl lr; omega
lemma lr_mono {i j} (h : i ≤ j) (hN : N ≤ N') : lr x v κ T N i ≤ lr x v κ T N' j :=
  Submodule.finrank_mono (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, Lv_mono le_rfl hN (sh_memN ha (Nat.succ_le_succ h)), lead_sh a h⟩)
lemma pow_mem {j} {a : PG F R} (h : a ∈ Lv x v κ T N j) (t) : (X ^ t : F[X]) • a ∈ Lv x v κ T N (j + t) := by
  have := sh_memN h (Nat.le_add_right j t)
  rwa [Nat.add_sub_cancel_left] at this

theorem Clean.drop (h : Clean x v κ T m N N0) (h0 : N0 ≤ N) {ρ : ℕ}
    (hρ : dl x v κ T N m ≤ dl x v κ T N0 m + ρ) : ∀ k j, j + k = m →
    dl x v κ T N j ≤ dl x v κ T N0 j + (ρ - k) := by
  intro k
  induction k with
  | zero => rintro j rfl; exact hρ
  | succ k ih =>
    intro j e
    have a := ih (j + 1) (by omega)
    rw [dl_lr, dl_lr] at a
    rcases (lr_mono (x := x) (v := v) (κ := κ) (T := T) (le_refl j) h0).lt_or_eq with b | b
    · omega
    have E := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (Lv_mono le_rfl h0)) b
    refine le_trans (Submodule.finrank_mono (t := Lv x v κ T N0 j) fun u hu => ⟨hu.1, h _ (Lv_mono (by omega) le_rfl)
      (fun a ha => ?_) u hu⟩) (Nat.le_add_right _ _)
    have m1 : (X : F[X]) • a ∈ Lv x v κ T N (j + 1) := by simpa using pow_mem ha 1
    obtain ⟨w, w1, w2⟩ := E.ge ⟨_, m1, rfl⟩
    exact ⟨w, w1.2, (lead_zeroN (sub_mem m1 (Lv_mono le_rfl h0 w1))).1 (by rw [map_sub, w2, sub_self])⟩

/-- U + XU + .. + X^t U -/
noncomputable def Sx (U : Submodule F (PG F R)) : ℕ → Submodule F (PG F R)
  | 0 => U
  | t + 1 => Sx U t ⊔ U.map ((LinearMap.lsmul F[X] _ (X ^ (t + 1))).restrictScalars F)
variable {U : Submodule F (PG F R)}
lemma Sx_mono : Monotone (Sx U) := monotone_nat_of_le_succ fun _ => le_sup_left
lemma Sx_pow {u} (h : u ∈ U) : ∀ t, (X ^ t : F[X]) • u ∈ Sx U t
  | 0 => by simpa [Sx] using h
  | _ + 1 => Submodule.mem_sup_right ⟨u, h, rfl⟩
lemma Sx_smul {u} (h : u ∈ U) {f : F[X]} {t} (hf : f.natDegree ≤ t) : f • u ∈ Sx U t := by
  rw [as_sum_range_C_mul_X_pow f, sum_smul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← smul_eq_C_mul, smul_assoc]
  exact Submodule.smul_mem _ _ (Sx_mono (by have := mem_range.1 hi; omega) (Sx_pow h i))
lemma Sx_le {V : Submodule F (PG F R)} : ∀ {t}, (∀ s ≤ t, ∀ u ∈ U, (X ^ s : F[X]) • u ∈ V) → Sx U t ≤ V
  | 0, h => fun u a => by simpa using h 0 le_rfl u a
  | t + 1, h => sup_le (Sx_le fun s a => h s (by omega)) (by rintro _ ⟨u, a, rfl⟩; exact h _ le_rfl u a)
lemma Sx_X {t} {s} (h : s ∈ Sx U t) : (X : F[X]) • s ∈ Sx U (t + 1) :=
  Sx_le (V := (Sx U (t + 1)).comap ((LinearMap.lsmul F[X] _ X).restrictScalars F)) (fun s a u b => by
    show (X : F[X]) • (X ^ s : F[X]) • u ∈ Sx U (t + 1)
    rw [smul_smul, ← pow_succ']; exact Sx_mono (by omega) (Sx_pow b _)) h
lemma Sx_Lv {j t} : Sx (Lv x v κ T N j) t ≤ Lv x v κ T N (j + t) :=
  Sx_le fun s a _ b => Lv_mono (by omega) le_rfl (pow_mem b s)
lemma Sx_dim (j) : ∀ t, finrank F (Sx (Lv x v κ T N (j + 1)) t) = dl x v κ T N (j + 1) + lr x v κ T N j * t
  | 0 => rfl
  | t + 1 => by
    have fd := fun t => Submodule.finiteDimensional_of_le (Sx_Lv (x := x) (v := v) (κ := κ) (T := T) (N := N)
      (j := j + 1) (t := t))
    have ld : ∀ u ∈ Lv x v κ T N (j + 1), lead κ (j + 1 + t) ((X ^ (t + 1) : F[X]) • u) = lead κ j u :=
      fun u a => by
        rw [show j + 1 + t = t + 1 + j by omega, lead_smul a.1 (natDegree_X_pow_le _)]; simp
    have z : ∀ s ∈ Sx (Lv x v κ T N (j + 1)) t, lead κ (j + 1 + t) s = 0 := fun s a =>
      (lead_zeroN (Lv_mono (Nat.le_succ _) le_rfl (Sx_Lv a))).2 (Sx_Lv a)
    have := rank_null (lead κ (j + 1 + t)) (Sx (Lv x v κ T N (j + 1)) (t + 1))
    rw [show (Sx (Lv x v κ T N (j + 1)) (t + 1)).map (lead κ (j + 1 + t)) =
        (Lv x v κ T N (j + 1)).map (lead κ j) from le_antisymm (by
          rintro _ ⟨s0, a0, rfl⟩
          obtain ⟨s, a, _, ⟨u, b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a0
          exact ⟨u, b, by rw [map_add, z s a, zero_add]; exact (ld u b).symm⟩) (by
          rintro _ ⟨u, a, rfl⟩; exact ⟨_, Sx_pow a _, ld u a⟩),
      show Sx (Lv x v κ T N (j + 1)) (t + 1) ⊓ LinearMap.ker (lead κ (j + 1 + t)) =
        Sx (Lv x v κ T N (j + 1)) t from le_antisymm (by
          rintro s0 ⟨a0, e⟩
          obtain ⟨s, a, _, ⟨u, b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a0
          have e : lead κ (j + 1 + t) (s + (X ^ (t + 1) : F[X]) • u) = 0 := e
          rw [map_add, z s a, zero_add, ld u b] at e
          refine add_mem a ?_
          show (X ^ (t + 1) : F[X]) • u ∈ Sx (Lv x v κ T N (j + 1)) t
          rw [pow_add, mul_smul]
          exact Sx_pow (pow_mem ((lead_zeroN b).1 e) 1) t) fun s a => ⟨Submodule.mem_sup_left a, z s a⟩,
      Sx_dim j t] at this
    rw [← this, mul_add]; unfold lr; omega

theorem rk_of_lr {i j} (h : i ≤ lr x v κ T N j) : Rk i (Lv x v κ T N (j + 1)) := by
  classical
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank h
  choose a a1 ha using fun k => (w k).2
  refine ⟨a, a1, Fintype.linearIndependent_iff.2 fun f z => ?_⟩
  by_contra! hn
  obtain ⟨k1, h1⟩ := hn
  obtain ⟨k0, h2, h3⟩ := exists_max_image (univ.filter fun k => f k ≠ 0) (fun k => (f k).natDegree)
    ⟨k1, by simpa⟩
  have h4 : ∀ k, (f k).natDegree ≤ (f k0).natDegree := fun k => by
    by_cases q : f k = 0
    · simp [q]
    · exact h3 k (by simpa)
  have := congrArg (lead κ ((f k0).natDegree + j)) z
  rw [map_sum, map_zero, sum_congr rfl fun k _ => lead_smul (a1 k).1 (h4 k)] at this
  refine leadingCoeff_ne_zero.2 (mem_filter.1 h2).2 (Fintype.linearIndependent_iff.1
    hw (fun k => (f k).coeff (f k0).natDegree) (Subtype.ext ?_) k0)
  simp only [Submodule.coe_sum, Submodule.coe_smul, ← ha]
  exact this

variable [Fintype K]
lemma div_min {D : ℕ} (hD : 2 ≤ D) {ξ : K} (hξ : D ≤ (minpoly F ξ).natDegree) (hS : Sat N ξ) {j}
    {u : PG F R} (h : minpoly F ξ • u ∈ Lv x v κ T N (j + D)) : u ∈ Lv x v κ T N j := by
  have : Module.Finite F K := Module.Finite.of_finite
  have irr := minpoly.irreducible (A := F) (x := ξ) (.of_finite F _)
  obtain ⟨⟨v1, v2, v3⟩, n1⟩ := h
  refine ⟨⟨fun n hn => coeff_div irr.ne_zero hξ v1 n (by omega),
    fun i n hn => coeff_div irr.ne_zero hξ (v2 i) n (by omega), fun s hs i => ?_⟩, hS _ n1⟩
  have u0 : (minpoly F ξ).eval (x s) ≠ 0 := fun z => by
    have : (minpoly F ξ).natDegree = 1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr z)
    omega
  have : (minpoly F ξ * u.1).eval (x s) * v s i = (minpoly F ξ * u.2 i).eval (x s) := v3 s hs i
  rw [eval_mul, eval_mul, mul_assoc] at this
  exact mul_left_cancel₀ u0 this
lemma evx_zero {ξ : K} {a : PG F R} (h : evx F R ξ a = 0) : ∃ u, minpoly F ξ • u = a := by
  obtain ⟨p, hp⟩ := minpoly.dvd F ξ (p := a.1) (congrArg Prod.fst h)
  choose g hg using fun i => minpoly.dvd F ξ (p := a.2 i) (congrFun (congrArg Prod.snd h) i)
  exact ⟨(p, g), Prod.ext hp.symm (funext fun i => (hg i).symm)⟩

/-- the values at a fresh ξ of level j+1 of N0 have K-rank ≥ its rank -/
theorem Clean.ev (h : Clean x v κ T m N N0) (h0 : N0 ≤ N) {D : ℕ} (hK : finrank F K = D) (hD : 2 ≤ D)
    {ξ : K} (hξ : D ≤ (minpoly F ξ).natDegree) (hS : Sat N ξ) {j} (hj : j ≤ m)
    (H : Submodule K (K × (R → K))) (hH : finrank K H < lr x v κ T N0 j) :
    ∃ u ∈ Lv x v κ T N0 (j + 1), evx F R ξ u ∉ H := by
  have : Module.Finite F K := Module.Finite.of_finite
  by_contra! n
  obtain ⟨t, rfl⟩ : ∃ t, D = t + 1 := ⟨D - 1, by omega⟩
  have dg : (minpoly F ξ).natDegree = t + 1 := le_antisymm ((minpoly.natDegree_le _).trans hK.le) hξ
  have fd := Submodule.finiteDimensional_of_le (Sx_Lv (x := x) (v := v) (κ := κ) (T := T) (N := N0)
      (j := j + 1) (t := t))
  have rn := rank_null (evx F R ξ) (Sx (Lv x v κ T N0 (j + 1)) t)
  have a : finrank F ((Sx (Lv x v κ T N0 (j + 1)) t).map (evx F R ξ)) ≤ (t + 1) * finrank K H := by
    rw [← hK, Module.finrank_mul_finrank]
    exact Submodule.finrank_mono (t := H.restrictScalars F) (Submodule.map_le_iff_le_comap.2
      (Sx_le fun s _ u b => by
        show evx F R ξ _ ∈ H
        rw [evx_smul]; exact H.smul_mem _ (n u b)))
  let M := (LinearMap.lsmul F[X] (PG F R) (minpoly F ξ)).restrictScalars F
  have yl : (Sx (Lv x v κ T N0 (j + 1)) t).comap M ≤ Lv x v κ T N j := fun u e =>
    div_min hD hξ hS (Lv_mono (by omega) h0 (Sx_Lv e))
  have y0 := h _ (yl.trans (Lv_mono hj le_rfl)) fun a ha => by
    obtain ⟨s, s1, _, ⟨u, u1, rfl⟩, e⟩ := Submodule.mem_sup.1 (Sx_X ha)
    refine ⟨u, u1.2, ?_⟩
    have e : s + (X ^ (t + 1) : F[X]) • u = (X : F[X]) • minpoly F ξ • a := e
    show minpoly F ξ • ((X : F[X]) • a - u) ∈ Sx (Lv x v κ T N0 (j + 1)) t
    rw [smul_sub, smul_comm, ← e, add_sub_assoc, ← sub_smul]
    refine add_mem s1 (Sx_smul u1 (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_))
    rw [coeff_sub, coeff_X_pow]
    split_ifs with c
    · rw [c, ← dg]; exact sub_eq_zero.2 (minpoly.monic (.of_finite F ξ)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have b : finrank F (Sx (Lv x v κ T N0 (j + 1)) t ⊓ LinearMap.ker (evx F R ξ) : Submodule F _) ≤
      dl x v κ T N0 j := le_trans (Submodule.finrank_mono fun a ha => by
    obtain ⟨u, rfl⟩ := evx_zero ha.2
    exact ⟨u, ⟨(yl ha.1).1, y0 u ha.1⟩, rfl⟩) (Submodule.finrank_map_le M _)
  rw [Sx_dim, dl_lr] at rn
  nlinarith [Nat.mul_le_mul_left (t + 1) (Nat.succ_le_of_lt hH)]
end SampledLists
#print axioms SampledLists.Clean.drop
#print axioms SampledLists.Clean.ev
#print axioms SampledLists.rk_of_lr
