import Support.PackedStepBound
import Support.PinInduction
/-! The deterministic part of the proof of Theorem 4, with its rule for stopping. This file uses the letters of
`Support/`: `κ` is `k - 1`, the set `T` has `κ + m` points, and `θ` is the threshold for thickness.
`Lv N l` is the part of norm below `l`, and `dl` is its dimension. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R J K : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]
  (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι) (m : ℕ)

/-- thick: a submodule with dimension minus height above θ -/
def GoThick (θ : ℕ) (N : Submodule F[X] (PG F R)) : Prop := ∃ N' ≤ N, ∃ i1 i2, i1 ≤ i2 ∧ i2 < m ∧
  Lv x v κ T N' i1 = ⊥ ∧ ¬ Rk2 (Lv x v κ T N' i2) ∧ Rk2 (Lv x v κ T N' (i2 + 1)) ∧
  m + θ + 1 ≤ dl x v κ T N' m + i1
/-- the state kept from step to step -/
def EvThick (θ ν : ℕ) (N : Submodule F[X] (PG F R)) (e : ℕ) (ξ : J → K) (φ : J → R → K) : Prop :=
  ∃ y, Rk2 (Lv x v κ T (KK N ξ φ y) m) ∧ dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + ν ∧
    dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e
/-- the state, and the stop rule -/
def EndThick (θ ν : ℕ) (N : Submodule F[X] (PG F R)) (e : ℕ) (ξ : J → K) (φ : J → R → K) : Prop :=
  ∃ y, Rk2 (Lv x v κ T (KK N ξ φ y) m) ∧ dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + ν ∧
    dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e ∧
    ∃ i < m, Lv x v κ T (KK N ξ φ y) (i + 1) ≠ ⊥ ∧ dl x v κ T (KK N ξ φ y) m + i ≤ m + θ

variable {x v κ T m}
section
variable (hT : Tr x T) (hc : κ + m ≤ T.card)
include hT hc
theorem ev_cases2 {θ ν e : ℕ} {N} {ξ : J → K} {φ : J → R → K} {y}
    (h1 : Rk2 (Lv x v κ T (KK N ξ φ y) m)) (h0 : dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + ν)
    (h2 : dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e)
    (h3 : 2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e) :
    EndThick x v κ T m θ ν N e ξ φ ∨ (GoThick x v κ T m θ N ∧ ∃ i, i < m ∧ Lv x v κ T (KK N ξ φ y) i = ⊥ ∧
      m + θ + 1 ≤ dl x v κ T (KK N ξ φ y) m + i) := by
  obtain ⟨i1, i2, a1, a2, a3, a4, a5, a6⟩ := heights hT hc h1
  by_cases g : m + θ + 1 ≤ dl x v κ T (KK N ξ φ y) m + i1
  · exact .inr ⟨⟨_, inf_le_left, i1, i2, a1, a2, a3, a5, a6, g⟩, i1, by omega, a3, g⟩
  · exact .inl ⟨y, h1, h0, h2, h3, i1, by omega, a4, by omega⟩

/-- the step: N1 depends on N and the first pin only -/
theorem step_pin [FiniteDimensional F K] {θ : ℕ} (ν : ℕ) (hθ : finrank F K ≤ θ) (N) (ξ0 : K) (φ0 : R → K) :
    ∃ N1, (N1 = NF N ξ0 φ0 ∨ ∃ y, N1 = N ⊓ Kth F ξ0 φ0 y) ∧ ∀ {l : ℕ} (ξ : Fin (l + 1) → K)
      (φ : Fin (l + 1) → R → K) (e : ℕ), ξ 0 = ξ0 → φ 0 = φ0 → EvThick x v κ T m θ ν N e ξ φ →
      EndThick x v κ T m θ ν N e ξ φ ∨ (GoThick x v κ T m θ N ∧
        ((∃ e', e' + rp x v κ T m N ξ0 φ0 = e ∧
            EvThick x v κ T m θ ν N1 e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)) ∨
         (∃ e', e' + (rp x v κ T m N ξ0 φ0 + 1) = e ∧
            EvThick x v κ T m θ ν (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)))) := by
  have mF : ∀ {π}, π ∈ NF N ξ0 φ0 ↔ π ∈ N ∧ aeval ξ0 π.1 = 0 ∧ ∑ i, φ0 i * aeval ξ0 (π.2 i) = 0 := by
    simp [NF, mem_Kp, mem_Kth, Fit, and_assoc]
  have Fy : ∀ y, NF N ξ0 φ0 ≤ N ⊓ Kth F ξ0 φ0 y := fun y π h =>
    ⟨(mF.1 h).1, mem_Kth.2 (by rw [Fit, (mF.1 h).2.1, (mF.1 h).2.2, mul_zero])⟩
  have yp : ∀ y π, π ∈ N → Fit ξ0 φ0 y π → aeval ξ0 π.1 = 0 → π ∈ NF N ξ0 φ0 := fun y π a b c =>
    mF.2 ⟨a, c, by rwa [Fit, c, mul_zero] at b⟩
  have m1 : ∀ y, _ := fun y => dl_mod (v := v) hT hc (A := N ⊓ Kth F ξ0 φ0 y) (B := N ⊓ Kp F R ξ0)
    inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (mem_Kp.1 h.2.2)
  have m2 : ∀ y y', y ≠ y' → _ := fun y y' e => dl_mod (v := v) hT hc (A := N ⊓ Kth F ξ0 φ0 y)
    (B := N ⊓ Kth F ξ0 φ0 y') inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (by
      have a : Fit ξ0 φ0 y π := h.1.2
      have b : Fit ξ0 φ0 y' π := h.2.2
      exact (mul_eq_mul_right_iff.1 (a.symm.trans b)).resolve_left e)
  have m3 := dl_mono (v := v) hT hc (A := NF N ξ0 φ0) (B := N ⊓ Kp F R ξ0) inf_le_left
  -- the free step, with any charge χ ≤ r
  have free : ∀ {l : ℕ} (ξ : Fin (l + 1) → K) (φ : Fin (l + 1) → R → K) (e χ i : ℕ) y, ξ 0 = ξ0 →
      φ 0 = φ0 → dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + ν → dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e →
      2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e → i < m →
      Lv x v κ T (KK N ξ φ y) i = ⊥ → m + θ + 1 ≤ dl x v κ T (KK N ξ φ y) m + i →
      2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m ≤ dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m →
      χ + dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m ≤ dl x v κ T N m →
      ∃ e', e' + χ = e ∧ EvThick x v κ T m θ ν (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j) := by
    rintro l ξ φ e χ i y rfl rfl h0 h2 h3 i1 i2 i3 r1 r2
    set κ' := KK (NF N (ξ 0) (φ 0)) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) fun j => y (Fin.succ j)
    have k1 : κ' ≤ KK N ξ φ y := fun π h => mem_KK.2 ⟨(mF.1 (mem_KK.1 h).1).1,
      Fin.forall_fin_succ.2 ⟨(Fy _ (mem_KK.1 h).1).2, (mem_KK.1 h).2⟩⟩
    have k2 := dl_mod (v := v) hT hc (A := KK N ξ φ y) (E := κ') (C := N ⊓ Kth F (ξ 0) (φ 0) (y 0))
      (fun π h => ⟨(mem_KK.1 h).1, (mem_KK.1 h).2 0⟩) (Fy (y 0))
      fun π h => mem_KK.2 ⟨h.2, fun j => (mem_KK.1 h.1).2 _⟩
    have k3 := dl_mono (v := v) hT hc (A := κ') (B := NF N (ξ 0) (φ 0)) inf_le_left
    have k4 := dl_Kp (v := v) hT hc (N ⊓ Kth F (ξ 0) (φ 0) (y 0)) (ξ 0)
    have k5 := dl_mono (v := v) hT hc (A := N ⊓ Kth F (ξ 0) (φ 0) (y 0) ⊓ Kp F R (ξ 0))
      fun π h => yp _ π h.1.1 h.1.2 (mem_Kp.1 h.2)
    refine ⟨e - χ, by omega, fun j => y (Fin.succ j), by_contra fun n => ?_, ?_, ?_, ?_⟩
    · have := dl_rank1 hT (le_bot_iff.1 (i2 ▸ Lv_mono le_rfl k1 : Lv x v κ T κ' i ≤ ⊥)) hc n
      omega
    · show _ ≤ dl x v κ T κ' m + _
      omega
    · show _ ≤ dl x v κ T κ' m + _
      omega
    · show _ ≤ 3 * dl x v κ T κ' m + _
      omega
  by_cases rich : ∃ y, dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m < 2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 y) m
  · obtain ⟨y1, hy⟩ := rich
    refine ⟨_, .inr ⟨y1, rfl⟩, ?_⟩
    rintro l ξ φ e e1 e2 ⟨y, h1, h0, h2, h3⟩
    refine (ev_cases2 hT hc h1 h0 h2 h3).imp_right fun ⟨g, i, i1, i2, i3⟩ => ⟨g, ?_⟩
    have a := m1 y1
    by_cases c : y 0 = y1
    · have k : KK (N ⊓ Kth F ξ0 φ0 y1) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) (fun j => y (Fin.succ j)) =
          KK N ξ φ y := by
        ext π
        simp only [mem_KK, Submodule.mem_inf, mem_Kth, Fin.forall_fin_succ, e1, e2, c, and_assoc]
      have k3 := dl_mono (v := v) hT hc (k.ge.trans inf_le_left)
      refine .inl ⟨e - rp x v κ T m N ξ0 φ0, ?_, fun j => y (Fin.succ j), ?_⟩
      · unfold rp; omega
      · rw [k]; unfold rp; exact ⟨h1, by omega, by omega, by omega⟩
    · have b := m2 _ _ c
      exact .inr (free ξ φ e _ i y e1 e2 h0 h2 h3 i1 i2 i3 (by omega) (by unfold rp; omega))
  · push Not at rich
    refine ⟨_, .inl rfl, ?_⟩
    rintro l ξ φ e e1 e2 ⟨y, h1, h0, h2, h3⟩
    refine (ev_cases2 hT hc h1 h0 h2 h3).imp_right fun ⟨g, i, i1, i2, i3⟩ => ⟨g, ?_⟩
    have a := m1 (y 0)
    exact .inl (free ξ φ e _ i y e1 e2 h0 h2 h3 i1 i2 i3 (rich _) (by unfold rp; omega))

end
variable [Fintype F] [Fintype K]
theorem thick_unpacked (hT : Tr x T) (hc : κ + m ≤ T.card) {e : R → ℕ} {be : R → K} (he : Function.Injective e)
    (hb : ∀ i, be i ≠ 0) {D : ℕ} (hD : 2 ≤ D) {ξ : K} (hξ : D ≤ (minpoly F ξ).natDegree) {N}
    (hS : Sat N ξ) (g : GoThick x v κ T m (2 * D - 2) N) :
    dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * D ≤ dl x v κ T N m := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨N', h0, i1, i2, a1, a2, a3, a4, a5, a6⟩ := g
  have s1 := dl_sub (v := v) hT hc (Nat.sub_le m D) h0
  have s2 : dl x v κ T N' (m - D) + 2 * D ≤ dl x v κ T N' m := by
    by_cases c : i2 + D ≤ m
    · have := dl_twos hT (l := m - D) (a5.mono (Lv_mono (by omega) le_rfl)) D (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · have := dl_rank1 hT a3 (j := m - D) (by omega) fun r => a4 (r.mono (Lv_mono (by omega) le_rfl))
      omega
  have irr := minpoly.irreducible (A := F) (x := ξ) (.of_finite F _)
  have s3 : dl x v κ T (N ⊓ Kev F e be ξ) m ≤ dl x v κ T N (m - D) := by
    have := Lv_fin (v := v) (N := N) (κ := κ) hT (j := m - D) (by omega)
    refine le_trans (Submodule.finrank_mono fun π h => ?_) (Submodule.finrank_map_le
      ((LinearMap.lsmul F[X] (PG F R) (minpoly F ξ)).restrictScalars F) _)
    obtain ⟨⟨v1, v2, v3⟩, n1, n2⟩ := h
    obtain ⟨k1, k2⟩ := mem_Kev.1 n2
    obtain ⟨p, hp⟩ := minpoly.dvd F ξ k1
    choose g hg using fun i => minpoly.dvd F ξ (p := π.2 i) (by
      have := k2 (e i)
      simp only [he.eq_iff, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at this
      exact (mul_eq_zero.1 this).resolve_left (hb i))
    have E : minpoly F ξ • (p, g) = π := Prod.ext hp.symm (funext fun i => (hg i).symm)
    refine ⟨(p, g), ⟨⟨fun n hn => coeff_div irr.ne_zero hξ (hp ▸ v1) n (by omega),
      fun i n hn => coeff_div irr.ne_zero hξ (hg i ▸ v2 i) n (by omega), fun s hs i => ?_⟩,
      hS _ (E ▸ n1)⟩, E⟩
    have u : (minpoly F ξ).eval (x s) ≠ 0 := fun z => by
      have : (minpoly F ξ).natDegree = 1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr z)
      omega
    have := v3 s hs i
    rw [hp, hg, eval_mul, eval_mul, mul_assoc] at this
    exact mul_left_cancel₀ u this
  omega

theorem thick_packed {e : R → ℕ} {be : R → K}
    (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) (hT : Tr x T) (hc : κ + m ≤ T.card)
    {D θ : ℕ} (hK : finrank F K = D) (hD : 2 ≤ D) (hθ : 2 * D * D ≤ θ + 2 * D)
    {N : Submodule F[X] (PG F R)} (h : GoThick x v κ T m θ N) :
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
