import PatternDimensions
/-! 28 points with distinct coordinates force a prime that holds all cubics through them and no X_j - c. Proof: Krull's height theorem and a count of dimensions. -/
open Finset MvPolynomial
open scoped Classical
namespace ShortAgreementSets
variable {K R ι α : Type*} [Field K] [CommRing R] [Algebra K R]

def Ind (K : Type*) [Field K] [Algebra K R] (p : ι → Ideal R) (v : ι × α → R) : Prop :=
  ∀ (t : Finset (ι × α)) (c : ι × α → K), (∀ i ∈ t, ∑ j ∈ t, c j • v j ∈ p i.1) → ∀ i ∈ t, c i = 0

lemma Ind.step {p q : ι → Ideal R} {v : ι × α → R} {f g : ι → R} {f0 : R} (h : Ind K q v)
    (hp : ∀ P, (p P).IsPrime) (hpq : ∀ P, p P ≤ q P) (hq : ∀ P, f P ∈ q P) (hf : ∀ P, f P ∉ p P)
    (hv : ∀ i, g i.1 ∣ v i) (hx : ∀ P, f P = f0 ∨ ∀ P' ≠ P, g P' ∈ p P) :
    Ind K p fun i : ι × ℕ × α => f i.1 ^ i.2.1 * v (i.1, i.2.2) := by
  intro t c ht
  have key : ∀ (u : Finset (ι × ℕ × α)) (e : R), (∀ i ∈ u, f i.1 = e ∧ c i ≠ 0 ∧
      ∑ j ∈ u, c j • (f j.1 ^ j.2.1 * v (j.1, j.2.2)) ∈ p i.1) → ¬ u.Nonempty := fun u e hu hn => by
    obtain ⟨⟨P, l, a⟩, hm, hmin⟩ := exists_min_image u (·.2.1) hn
    refine (hu _ hm).2.1 (h ((u.filter (·.2.1 = l)).image fun i => (i.1, i.2.2))
      (fun j => c (j.1, l, j.2)) (fun i hi => ?_) (P, a) (mem_image.2 ⟨_, mem_filter.2 ⟨hm, rfl⟩, rfl⟩))
    obtain ⟨i, hi', rfl⟩ := mem_image.1 hi
    obtain ⟨h1, -, h2⟩ := hu i (mem_filter.1 hi').1
    rw [sum_congr rfl (g := fun j => e ^ l * c j • (e ^ (j.2.1 - l) * v (j.1, j.2.2))) fun j hj => by
      rw [(hu j hj).1, mul_smul_comm, ← mul_assoc, pow_mul_pow_sub _ (hmin j hj)], ← mul_sum] at h2
    have h3 := hpq _ (((hp _).mem_or_mem h2).resolve_left
      fun e' => hf _ (h1 ▸ (hp _).mem_of_pow_mem _ e'))
    rw [← sum_filter_add_sum_filter_not u (·.2.1 = l), Ideal.add_mem_iff_left _ (Ideal.sum_mem _
      fun j hj => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
        (h1 ▸ hq _) _ (Nat.sub_pos_of_lt (lt_of_le_of_ne (hmin j (mem_filter.1 hj).1)
          (Ne.symm (mem_filter.1 hj).2))))))] at h3
    rw [sum_image (g := fun i : ι × ℕ × α => (i.1, i.2.2)) fun x hx y hy e => Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) (Prod.ext_iff.1 e).2)]
    convert h3 using 2 with j hj
    rw [← (mem_filter.1 hj).2]; simp
  have hs : ∑ j ∈ t.filter (c · ≠ 0), c j • (f j.1 ^ j.2.1 * v (j.1, j.2.2)) =
      ∑ j ∈ t, c j • (f j.1 ^ j.2.1 * v (j.1, j.2.2)) :=
    sum_filter_of_ne fun j _ h0 e => h0 (by rw [e, zero_smul])
  intro i hi
  by_contra hc
  refine key (t.filter (c · ≠ 0)) f0 (fun j hj => ⟨(hx j.1).resolve_right fun hj' => ?_,
    (mem_filter.1 hj).2, hs ▸ ht j (mem_filter.1 hj).1⟩) ⟨i, mem_filter.2 ⟨hi, hc⟩⟩
  refine key ((t.filter (c · ≠ 0)).filter (·.1 = j.1)) (f j.1) (fun k hk => ?_)
    ⟨j, mem_filter.2 ⟨hj, rfl⟩⟩
  have h1 := ht j (mem_filter.1 hj).1
  rw [← hs, ← sum_filter_add_sum_filter_not _ (·.1 = j.1), Ideal.add_mem_iff_left _ (Ideal.sum_mem _
    fun m hm => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _
      (hv (m.1, m.2.2)) (hj' _ (mem_filter.1 hm).2))))] at h1
  rw [(mem_filter.1 hk).2]
  exact ⟨rfl, (mem_filter.1 (mem_filter.1 hk).1).2, h1⟩

lemma height_point (x : Fin 3 → K) : 3 ≤ (RingHom.ker (eval x)).height := by
  let φ : ℕ → MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K := fun i =>
    aeval fun j => if (j : ℕ) < i then C (x j) else X j
  have pr : ∀ i, (RingHom.ker (φ i)).IsPrime := fun i => RingHom.ker_isPrime _
  have st : ∀ j : Fin 3, (RingHom.ker (φ j)).height + 1 ≤ (RingHom.ker (φ (j + 1))).height := fun j =>
    Ideal.height_add_one_le_of_lt_of_isPrime (SetLike.lt_iff_le_and_exists.2 ⟨fun q hq => by
      have : (φ (j + 1)).comp (φ j) = φ (j + 1) := algHom_ext fun l => by
        by_cases h : l < j
        · simp [φ, h, h.le]
        · simp [φ, h]
      rw [RingHom.mem_ker, ← this, AlgHom.comp_apply, (RingHom.mem_ker).1 hq, map_zero],
      X j - C (x j), by simp [φ, RingHom.mem_ker], fun h => by
        simpa [φ] using congrArg (eval fun l => x l + 1) ((RingHom.mem_ker).1 h)⟩)
  refine le_trans ?_ ((st 2).trans (Ideal.height_mono fun q hq => ?_))
  · exact add_le_add_left ((add_le_add_left (le_add_self.trans (st 0)) 1).trans (st 1)) 1
  · have : (aeval x).comp (φ 3) = aeval x := algHom_ext fun l => by simp [φ]
    rw [RingHom.mem_ker, ← coe_aeval_eq_eval, RingHom.coe_coe, ← this, AlgHom.comp_apply]
    exact (congrArg _ ((RingHom.mem_ker).1 hq)).trans (map_zero _)

lemma countCubic [Fintype ι] (s e : ℕ) (f1 f2 f3 g : ι → MvPolynomial (Fin 3) K)
    (h1 : ∀ P, (f1 P).totalDegree ≤ 3) (h2 : ∀ P, (f2 P).totalDegree ≤ 3)
    (h3 : ∀ P, (f3 P).totalDegree ≤ 3) (hg : ∀ P, (g P).totalDegree ≤ e)
    (li : LinearIndependent K fun i : ι × ℕ × ℕ × ℕ × Unit =>
      f1 i.1 ^ i.2.1 * (f2 i.1 ^ i.2.2.1 * (f3 i.1 ^ i.2.2.2.1 * g i.1))) :
    Fintype.card ι * (s + 3).choose 3 ≤ (3 * s + e + 3).choose 3 := by
  obtain ⟨M, hM, hM'⟩ := card_deg_le (σ := Fin 3) (3 * s + e)
  obtain ⟨N, hN, hN1, hN2⟩ := exists_space (F := K) M
  obtain ⟨A, hA, sm⟩ : ∃ A : Finset (Fin 4 →₀ ℕ), #A = (s + 3).choose 3 ∧
      ∀ a ∈ A, a 0 + a 1 + a 2 + a 3 = s := ⟨finsuppAntidiag univ s, by
    rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
      show 4 + s - 1 = s + 3 by omega, Nat.choose_symm_add], fun a ha => by
    simpa [Fin.sum_univ_four] using (mem_finsuppAntidiag.1 ha).1⟩
  have w : ∀ (f r : MvPolynomial (Fin 3) K) (l : ℕ), f.totalDegree ≤ 3 →
      (f ^ l * r).totalDegree ≤ l * 3 + r.totalDegree := fun f r l h =>
    (totalDegree_mul _ _).trans (Nat.add_le_add_right ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ h)) _)
  have mem : ∀ i : ι × A, f1 i.1 ^ i.2.1 0 * (f2 i.1 ^ i.2.1 1 * (f3 i.1 ^ i.2.1 2 * g i.1)) ∈ N :=
    fun i => hN2 _ fun d hd => hM' d ((le_totalDegree hd).trans (by
      have := w _ (f2 i.1 ^ i.2.1 1 * (f3 i.1 ^ i.2.1 2 * g i.1)) (i.2.1 0) (h1 i.1)
      have := w _ (f3 i.1 ^ i.2.1 2 * g i.1) (i.2.1 1) (h2 i.1)
      have := w _ (g i.1) (i.2.1 2) (h3 i.1)
      have := hg i.1; have := sm _ i.2.2
      omega))
  have := LinearIndependent.fintype_card_le_finrank (b := fun i => (⟨_, mem i⟩ : N))
    (LinearIndependent.of_comp N.subtype (li.comp
      (fun i : ι × A => (i.1, i.2.1 0, i.2.1 1, i.2.1 2, ())) fun x y e => by
        simp only [Prod.mk.injEq, and_true] at e
        have := sm _ x.2.2; have := sm _ y.2.2
        exact Prod.ext e.1 (Subtype.ext (Finsupp.ext fun j => by fin_cases j <;> simp <;> omega))))
  simpa [hA] using this.trans (hN1.trans hM)

lemma num : ∃ s, ¬ 28 * (s + 3).choose 3 ≤ (3 * s + 81 + 3).choose 3 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  exact ⟨5000, by norm_num [Nat.descFactorial, Nat.factorial]⟩

theorem generic_point [Infinite K] [Fintype ι] (hι : Fintype.card ι = 28) (pt : ι → Fin 3 → K)
    (hpt : ∀ j, Function.Injective fun P => pt P j) : ∃ (P : ι) (p : Ideal (MvPolynomial (Fin 3) K)),
    p.IsPrime ∧ p ≤ RingHom.ker (eval (pt P)) ∧ (∀ f : MvPolynomial (Fin 3) K, f.totalDegree ≤ 3 →
      (∀ P, eval (pt P) f = 0) → f ∈ p) ∧ ∀ j c, X j - C c ∉ p := by
  by_contra H
  push Not at H
  obtain ⟨m, hm⟩ : ∃ m : ι → Ideal (MvPolynomial (Fin 3) K), ∀ P, m P = RingHom.ker (eval (pt P)) :=
    ⟨_, fun _ => rfl⟩
  have mm : ∀ P f, f ∈ m P ↔ eval (pt P) f = 0 := fun P f => by rw [hm, RingHom.mem_ker]
  have mp : ∀ P, (m P).IsPrime := fun P => hm P ▸ RingHom.ker_isPrime _
  let g : ι → MvPolynomial (Fin 3) K := fun P => ∏ Q ∈ univ.erase P, ∏ j, (X j - C (pt Q j))
  have gd : ∀ P Q j, Q ≠ P → X j - C (pt P j) ∣ g Q := fun P Q j h =>
    (dvd_prod_of_mem (fun j => (X j - C (pt P j) : MvPolynomial (Fin 3) K)) (mem_univ j)).trans
      (dvd_prod_of_mem (fun Q => ∏ j, (X j - C (pt Q j) : MvPolynomial (Fin 3) K))
      (mem_erase.2 ⟨h.symm, mem_univ P⟩))
  have dX : ∀ j c, (X j - C c : MvPolynomial (Fin 3) K).totalDegree ≤ 1 := fun j c =>
    (totalDegree_sub _ _).trans (by simp)
  have pick : ∀ p : ι → Ideal (MvPolynomial (Fin 3) K), (∀ P, (p P).IsPrime) → (∀ P, p P ≤ m P) →
      (∀ P, (p P).height ≤ 2) → ∃ (f0 : _) (f : ι → MvPolynomial (Fin 3) K), ∀ P,
      (f P).totalDegree ≤ 3 ∧ f P ∈ m P ∧ f P ∉ p P ∧ (f P = f0 ∨ ∀ Q ≠ P, g Q ∈ p P) := by
    intro p hp hl hh
    let F : Submodule K (MvPolynomial (Fin 3) K) :=
      restrictTotalDegree (Fin 3) K 3 ⊓ ⨅ P, (m P).restrictScalars K
    have hF : ∀ f, f ∈ F ↔ f.totalDegree ≤ 3 ∧ ∀ P, f ∈ m P := fun f => by
      simp [F, mem_restrictTotalDegree]
    obtain ⟨f0, h0⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun P : {P // ¬ F ≤ (p P).restrictScalars K} => ((p P).restrictScalars K).comap F.subtype)
      fun P e => P.2 (Submodule.comap_subtype_eq_top.1 e)
    refine ⟨f0, (Classical.skolem (p := fun P (f : MvPolynomial (Fin 3) K) => f.totalDegree ≤ 3 ∧
      f ∈ m P ∧ f ∉ p P ∧ (f = f0 ∨ ∀ Q ≠ P, g Q ∈ p P))).1 fun P => ?_⟩
    by_cases e : F ≤ (p P).restrictScalars K
    swap
    · exact ⟨f0, ((hF _).1 f0.2).1, ((hF _).1 f0.2).2 P, h0 ⟨P, e⟩, Or.inl rfl⟩
    obtain ⟨j, c, hj⟩ := H P _ (hp P) (hm P ▸ hl P) fun f a b => e ((hF f).2 ⟨a, fun Q => (mm _ _).2 (b Q)⟩)
    obtain rfl : pt P j = c := by simpa [sub_eq_zero] using (mm _ _).1 (hl P hj)
    obtain ⟨l, h2⟩ := not_forall.1 fun h2 : ∀ l, X l - C (pt P l) ∈ p P => by
      have : ∀ q : MvPolynomial (Fin 3) K, q - C (eval (pt P) q) ∈ p P := fun q => by
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simpa [add_sub_add_comm] using add_mem ha hb
        | mul_X a l ha =>
          convert add_mem (Ideal.mul_mem_left _ a (h2 l)) (Ideal.mul_mem_right (C (pt P l)) _ ha) using 1
          simp only [map_mul, eval_X]; ring
      exact absurd ((height_point (pt P)).trans ((Ideal.height_mono fun q hq => by
        simpa [(RingHom.mem_ker).1 hq] using this q).trans (hh P))) (by decide)
    exact ⟨_, (dX _ _).trans (by omega), by simp [mm], h2,
      Or.inr fun Q hQ => Ideal.mem_of_dvd _ (gd P Q j hQ) hj⟩
  obtain ⟨e1, f1, h1⟩ := pick (fun _ => ⊥) (fun _ => Ideal.isPrime_bot) (fun _ => bot_le) fun _ => by simp
  have : ∀ P, ∃ π, Prime π ∧ π ∈ m P ∧ π ∣ f1 P := fun P => by
    have n0 : f1 P ≠ 0 := by simpa using (h1 P).2.2.1
    obtain ⟨π, a, b⟩ := ((mp P).multiset_prod_mem_iff_exists_mem _).1 (Ideal.mem_of_dvd _
      (UniqueFactorizationMonoid.factors_prod n0).symm.dvd (h1 P).2.1)
    exact ⟨π, UniqueFactorizationMonoid.prime_of_factor _ a, b,
      UniqueFactorizationMonoid.dvd_of_mem_factors a⟩
  choose π a1 a2 a3 using this
  have p1 := fun P => (Ideal.span_singleton_prime (a1 P).ne_zero).2 (a1 P)
  obtain ⟨e2, f2, h2⟩ := pick (fun P => Ideal.span {π P}) p1
    (fun P => (Ideal.span_singleton_le_iff_mem _).2 (a2 P))
    fun P => (Ideal.height_span_singleton_le_one (a1 P).not_unit).trans one_le_two
  choose q b1 b2 using fun P => Ideal.exists_minimalPrimes_le (J := m P)
    (I := Ideal.span ({π P, f2 P} : Finset _)) (Ideal.span_le.2 (by
      simp [Set.insert_subset_iff, a2, (h2 P).2.1]))
  obtain ⟨e3, f3, h3⟩ := pick q (fun P => (b1 P).1.1) b2 fun P =>
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (b1 P)).trans (by exact_mod_cast card_le_two)
  have i0 : Ind K m fun i : ι × Unit => g i.1 := fun t c ht i hi => by
    have := (mm _ _).1 (ht i hi)
    rw [map_sum, sum_eq_single_of_mem i hi fun j _ hj => (mm _ _).1 (Submodule.smul_of_tower_mem _ _
      (Ideal.mem_of_dvd _ (gd i.1 j.1 0 fun e => hj (Prod.ext e rfl)) (by simp [mm]))), smul_eval] at this
    refine (mul_eq_zero.1 this).resolve_right ?_
    simp only [g, map_prod, prod_eq_zero_iff, map_sub, eval_X, eval_C, sub_eq_zero]
    rintro ⟨Q, hQ, j, -, e⟩
    exact (mem_erase.1 hQ).1 (hpt j e).symm
  have i3 := ((i0.step (fun P => (b1 P).1.1) b2 (fun P => (h3 P).2.1) (fun P => (h3 P).2.2.1)
    (fun _ => dvd_rfl) fun P => (h3 P).2.2.2).step p1 (fun P => (Ideal.span_mono (by simp)).trans
      (b1 P).1.2) (fun P => (b1 P).1.2 (Ideal.subset_span (by simp))) (fun P => (h2 P).2.2.1)
    (fun _ => dvd_mul_left _ _) fun P => (h2 P).2.2.2).step (fun _ => Ideal.isPrime_bot)
    (fun _ => bot_le) (fun P => Ideal.mem_span_singleton.2 (a3 P)) (fun P => (h1 P).2.2.1)
    (fun _ => (dvd_mul_left _ _).mul_left _) fun P => (h1 P).2.2.2
  have li := linearIndependent_iff'.2 fun t c e => i3 t c fun _ _ => Ideal.mem_bot.2 e
  obtain ⟨s, hs⟩ := num
  have := countCubic s 81 f1 f2 f3 g (fun P => (h1 P).1) (fun P => (h2 P).1) (fun P => (h3 P).1)
    (fun P => (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ 3 fun Q _ =>
      (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ => dX _ _).trans
        (by simp))).trans (by simp [hι]))) li
  exact hs (hι ▸ this)
#print axioms generic_point
end ShortAgreementSets
