import Proof.Weil.Upper
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card

/-! # The character sum over the points of given trace -/
namespace HashToGroup.Proof.Weil.Data
open NistP Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K] [IsAlgClosed K] (d : Data K p)

omit [DecidableEq K] [IsAlgClosed K] in
theorem pow_pow_fixed {z : K} (hz : z ^ p = z) (k : ℕ) : z ^ p ^ k = z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, hz]

theorem exists_field_finset {k : ℕ} (hk : 0 < k) :
    ∃ F : Finset K, F.card = p ^ k ∧ ∀ x ∈ F, x ^ p ^ k = x := by
  have hp : p.Prime := Fact.out
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  have hsep : (X ^ p ^ k - X : K[X]).Separable := by
    have : derivative (X ^ p ^ k - X : K[X]) = -1 := by
      have h0 : ((p ^ k : ℕ) : K[X]) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hk.ne']
      rw [derivative_sub, derivative_X_pow, derivative_X, map_natCast, h0]; simp
    rw [Separable, this]
    exact isCoprime_one_right.neg_right
  have hdeg : (X ^ p ^ k - X : K[X]).natDegree = p ^ k := FiniteField.X_pow_card_sub_X_natDegree_eq K h1
  have hne : (X ^ p ^ k - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K h1
  refine ⟨(X ^ p ^ k - X : K[X]).roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep)]
    exact (IsAlgClosed.splits (X ^ p ^ k - X : K[X])).natDegree_eq_card_roots.symm.trans hdeg
  · intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne] at hx
    simpa [sub_eq_zero] using hx

theorem g_eval (x : K) : d.g.eval x = x ^ 3 + d.a * x + d.b := by simp [g]

theorem g_fixed {k : ℕ} {x : K} (hx : x ^ p ^ k = x) : (d.g.eval x) ^ p ^ k = d.g.eval x := by
  have ha : iterateFrobenius K p k d.a = d.a := pow_pow_fixed d.ha k
  have hb : iterateFrobenius K p k d.b = d.b := pow_pow_fixed d.hb k
  have hx' : iterateFrobenius K p k x = x := hx
  change iterateFrobenius K p k _ = _
  rw [g_eval]
  simp only [map_add, map_mul, map_pow, ha, hb, hx']

theorem Phi_fixed {k : ℕ} {x : K} (hx : x ^ p ^ k = x) :
    ((d.Phi d.c).eval x) ^ p ^ k = (d.Phi d.c).eval x := by
  have ha : iterateFrobenius K p k d.a = d.a := pow_pow_fixed d.ha k
  have hb : iterateFrobenius K p k d.b = d.b := pow_pow_fixed d.hb k
  have hc : iterateFrobenius K p k d.c = d.c := pow_pow_fixed d.hc k
  have hx' : iterateFrobenius K p k x = x := hx
  have hg : iterateFrobenius K p k (d.g.eval x) = d.g.eval x := d.g_fixed hx
  change iterateFrobenius K p k _ = _
  simp only [Phi, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, map_add, map_sub, map_mul, map_pow,
    map_ofNat, ha, hb, hc, hx', hg]

omit [DecidableEq K] [IsAlgClosed K] in
theorem root_pow {k : ℕ} {y z : K} (hy : y ^ 2 = z) (hz : z ^ p ^ k = z) :
    y ^ p ^ k = y ∨ y ^ p ^ k = -y := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← pow_mul, mul_comm, pow_mul, hy, hz]

omit [DecidableEq K] [IsAlgClosed K] in
theorem sign_pow {k : ℕ} {e : K} (he : e = 1 ∨ e = -1) (y : K) : (e * y) ^ p ^ k = e * y ^ p ^ k := by
  rcases he with rfl | rfl
  · simp
  · have := map_neg (iterateFrobenius K p k) y
    simpa [iterateFrobenius_def] using this

theorem lower_large : ∃ C j0 : ℕ, ∀ j, j0 ≤ j → p ^ (2 * j) ≤ (fix d.fr (2 * j)).ncard + C * p ^ j := by
  classical
  have G := d.good
  have h2 := d.two_ne
  have hne1 : (1 : K) ≠ -1 := by intro h; apply h2; linear_combination h
  obtain ⟨C1, j1, h1⟩ := bombieri (p := p) G (rx _ _) (-ry _ _) (rw _ _) 1
  obtain ⟨C2, j2, h2'⟩ := bombieri (p := p) G (rx _ _) (-ry _ _) (-rw _ _) 1
  have hgP : d.g * d.Phi d.c ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h; have := G.odd_g; rw [h] at this; simp at this
    · intro h; have := G.odd_h; rw [h] at this; simp at this
  choose sq hsq using fun z : K => IsAlgClosed.exists_pow_nat_eq z two_pos
  refine ⟨C1 + C2 + 2 * (d.g * d.Phi d.c).roots.toFinset.card, j1 + j2 + 1, fun j hj => ?_⟩
  obtain ⟨F, hF, hFx⟩ := exists_field_finset (K := K) (p := p) (k := 2 * j) (by omega)
  set q := p ^ (2 * j) with hq
  set Z := (d.g * d.Phi d.c).roots.toFinset with hZ
  set A := (F \ Z).filter (fun x => sq (d.g.eval x) ^ q = sq (d.g.eval x)) with hA
  set B := (F \ Z).filter (fun x => ¬ sq (d.g.eval x) ^ q = sq (d.g.eval x)) with hB
  have hnz : ∀ x ∈ F \ Z, sq (d.g.eval x) ≠ 0 ∧ sq ((d.Phi d.c).eval x) ≠ 0 := by
    intro x hx
    have hx2 := (Finset.mem_sdiff.1 hx).2
    rw [hZ, Multiset.mem_toFinset, mem_roots hgP, IsRoot, eval_mul, mul_eq_zero, not_or] at hx2
    constructor
    · intro h; apply hx2.1; rw [← hsq (d.g.eval x), h]; simp
    · intro h; apply hx2.2; rw [← hsq ((d.Phi d.c).eval x), h]; simp
  have hAB : A.card + B.card = (F \ Z).card := Finset.card_filter_add_card_filter_not _
  have hFZ : F.card ≤ (F \ Z).card + Z.card := Finset.card_le_card_sdiff_add_card
  set E : Finset K := {1, -1} with hE
  have hEc : E.card = 2 := Finset.card_pair hne1
  have hEm : ∀ e ∈ E, e = 1 ∨ e = -1 := by intro e he; simpa [hE] using he
  have hEsq : ∀ e ∈ E, ∀ y : K, (e * y) ^ 2 = y ^ 2 := by
    intro e he y; rcases hEm e he with rfl | rfl <;> ring
  -- points from A
  have hAc : 2 * A.card ≤ (fix d.fr (2 * j)).ncard := by
    let f : K × K → d.P := fun u =>
      if h : (u.2 * sq (d.g.eval u.1)) ^ 2 = u.1 ^ 3 + d.a * u.1 + d.b then
        .some _ _ (d.nonsingular_of_eq h) else 0
    have hf : ∀ u ∈ A ×ˢ E, IsAff (f u) u.1 (u.2 * sq (d.g.eval u.1)) := by
      intro u hu
      have h : (u.2 * sq (d.g.eval u.1)) ^ 2 = u.1 ^ 3 + d.a * u.1 + d.b := by
        rw [hEsq _ (Finset.mem_product.1 hu).2, hsq, g_eval]
      exact ⟨d.nonsingular_of_eq h, by simp only [f, dif_pos h]⟩
    have := Set.ncard_le_ncard_of_injOn (s := ((A ×ˢ E : Finset (K × K)) : Set (K × K))) f
      (t := fix d.fr (2 * j)) ?_ ?_ (d.fix_finite (by omega))
    · rw [Set.ncard_coe_finset, Finset.card_product, hEc] at this; omega
    · intro u hu
      have hu' := Finset.mem_coe.1 hu
      have hu1 := Finset.mem_filter.1 (Finset.mem_product.1 hu').1
      have := d.isAff_iterate (hf u hu') (2 * j)
      rw [sign_pow (hEm _ (Finset.mem_product.1 hu').2), ← hq, hu1.2,
        hFx _ (Finset.mem_sdiff.1 hu1.1).1] at this
      exact this.point_eq (hf u hu')
    · intro u hu v hv huv
      have hu' := Finset.mem_coe.1 hu
      have hv' := Finset.mem_coe.1 hv
      have h1 := hf u hu'
      rw [huv] at h1
      obtain ⟨e1, e2⟩ := h1.unique (hf v hv')
      rw [← e1] at e2
      have := mul_right_cancel₀ (hnz _ (Finset.mem_filter.1 (Finset.mem_product.1 hu').1).1).1 e2
      exact Prod.ext e1 this
  -- points from B
  let φ : K × K × K → K × K × K := fun u =>
    (u.1, u.2.1 * sq (d.g.eval u.1), u.2.2 * sq ((d.Phi d.c).eval u.1))
  set S := (B ×ˢ E ×ˢ E).image φ with hS
  have hSc : S.card = 4 * B.card := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, hEc]; · ring
    intro u hu v hv huv
    have hu' := Finset.mem_product.1 (Finset.mem_coe.1 hu)
    have hn := hnz _ (Finset.mem_filter.1 hu'.1).1
    simp only [φ, Prod.mk.injEq] at huv
    obtain ⟨e1, e2, e3⟩ := huv
    rw [← e1] at e2 e3
    exact Prod.ext e1 (Prod.ext (mul_right_cancel₀ hn.1 e2) (mul_right_cancel₀ hn.2 e3))
  have hSm : ∀ W ∈ S, OnY d.g (d.Phi d.c) W ∧ W.1 ^ q = W.1 ∧ W.2.1 ^ q = -W.2.1 ∧
      (W.2.2 ^ q = W.2.2 ∨ W.2.2 ^ q = -W.2.2) := by
    intro W hW
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hW
    have hu' := Finset.mem_product.1 hu
    have hu2 := Finset.mem_product.1 hu'.2
    have hB' := Finset.mem_filter.1 hu'.1
    have hx := hFx _ (Finset.mem_sdiff.1 hB'.1).1
    have o1 : (u.2.1 * sq (d.g.eval u.1)) ^ 2 = d.g.eval u.1 := by rw [hEsq _ hu2.1, hsq]
    have o2 : (u.2.2 * sq ((d.Phi d.c).eval u.1)) ^ 2 = (d.Phi d.c).eval u.1 := by rw [hEsq _ hu2.2, hsq]
    refine ⟨⟨o1, o2⟩, hx, ?_, root_pow o2 (d.Phi_fixed hx)⟩
    have := (root_pow (hsq _) (d.g_fixed hx)).resolve_left hB'.2
    simp only [φ]
    rw [hq, sign_pow (hEm _ hu2.1), this]; ring
  have hS1 := h1 j (by omega) (S.filter (fun W => W.2.2 ^ q = W.2.2)) (by
    intro W hW
    obtain ⟨hW1, hW2⟩ := Finset.mem_filter.1 hW
    obtain ⟨o, a1, a2, -⟩ := hSm W hW1
    exact ⟨o, by simp, by simpa [ev_rx] using a1, by simpa [ev_ry] using a2, by simpa [ev_rw] using hW2⟩)
  have hS2 := h2' j (by omega) (S.filter (fun W => ¬ W.2.2 ^ q = W.2.2)) (by
    intro W hW
    obtain ⟨hW1, hW2⟩ := Finset.mem_filter.1 hW
    obtain ⟨o, a1, a2, a3⟩ := hSm W hW1
    exact ⟨o, by simp, by simpa [ev_rx] using a1, by simpa [ev_ry] using a2,
      by simpa [ev_rw] using a3.resolve_left hW2⟩)
  have hS3 := Finset.card_filter_add_card_filter_not (s := S) (fun W => W.2.2 ^ q = W.2.2)
  have hs : 1 ≤ p ^ j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hz : Z.card ≤ Z.card * p ^ j := Nat.le_mul_of_pos_right _ hs
  rw [← hq] at hS1 hS2
  have e : (C1 + C2 + 2 * Z.card) * p ^ j = C1 * p ^ j + C2 * p ^ j + 2 * (Z.card * p ^ j) := by ring
  rw [e]
  omega

theorem lower : ∃ C : ℕ, ∀ j, 1 ≤ j → p ^ (2 * j) ≤ (fix d.fr (2 * j)).ncard + C * p ^ j := by
  obtain ⟨C, j0, h⟩ := d.lower_large
  obtain ⟨C', h'⟩ := absorb (Fact.out : p.Prime).pos (fun j => p ^ (2 * j))
    (fun j => (fix d.fr (2 * j)).ncard) C j0 h
  exact ⟨C', fun j _ => h' j⟩

/-- The trace of a point down to the prime field. -/
noncomputable def trHom (k : ℕ) : d.P →+ d.P :=
  AddMonoidHom.mk' (fun P => (orb d.fr k P).sum) (by
    intro P Q
    simp only [orb, d.iterate_add_pt, Multiset.sum_map_add])

/-- An iterate of Frobenius as a homomorphism. -/
noncomputable def itHom (k : ℕ) : d.P →+ d.P := AddMonoidHom.mk' (d.fr^[k]) (d.iterate_add_pt k)

theorem xf_iter_tw (P : d.P) (i : ℕ) : d.xf (d.fr^[i] P) = d.xf P ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', d.xf_fr, ih, ← pow_mul, pow_succ]

theorem zeros_finite : {P : d.P | d.xf P = 0}.Finite := by
  have key : ∀ P : d.P, d.xf P = 0 → ∃ y, IsAff P d.c y := by
    intro P hP
    cases P with
    | zero => exact absurd hP one_ne_zero
    | some x y h =>
      have : x = d.c := sub_eq_zero.1 hP
      subst this
      exact ⟨y, h, rfl⟩
  rcases Set.eq_empty_or_nonempty {P : d.P | d.xf P = 0} with h | ⟨P0, h0⟩
  · rw [h]; exact Set.finite_empty
  · refine (Set.toFinite ({P0, -P0} : Set d.P)).subset fun P hP => ?_
    obtain ⟨y, hy⟩ := key P hP
    obtain ⟨y0, hy0⟩ := key P0 h0
    simpa using (hy.x_eq_iff hy0).1 rfl

theorem chiD_cases (k : ℕ) (P : d.P) :
    d.chiD (orb d.fr k P) = 1 ∨ d.chiD (orb d.fr k P) = -1 ∨ (d.chiD (orb d.fr k P) = 0 ∧ d.xf P = 0) := by
  unfold chiD chi
  split_ifs with h h'
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rw [Multiset.prod_eq_zero_iff, orb, Multiset.map_map, Multiset.mem_map] at h
    obtain ⟨i, -, hi⟩ := h
    rw [Function.comp_apply, d.xf_iter_tw] at hi
    exact pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos i).ne' |>.1 hi
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem twisted (σ : d.P) : ∃ C : ℕ, ∀ j, 1 ≤ j →
    |∑ᶠ P ∈ {P ∈ fix d.fr (2 * j) | (orb d.fr (2 * j) P).sum = σ}, d.chiD (orb d.fr (2 * j) P)|
      ≤ (C : ℤ) * p ^ j := by
  classical
  obtain ⟨C0, h0⟩ := d.lower
  obtain ⟨C1, h1⟩ := d.upper σ 1 (Or.inl rfl)
  obtain ⟨C2, h2⟩ := d.upper σ (-1) (Or.inr rfl)
  have hf1 := d.fix_finite (k := 1) one_pos
  set N := (fix d.fr 1).ncard with hN
  set z := d.zeros_finite.toFinset.card with hz
  have hN1 : 1 ≤ N := (Set.ncard_pos hf1).2 ⟨0, d.iterate_zero_pt 1⟩
  refine ⟨C0 + C1 + C2 + N * z, fun j hj => ?_⟩
  have hf := d.fix_finite (k := 2 * j) (by omega)
  set k := 2 * j with hk
  set F := hf.toFinset with hF
  set T := F.filter (fun P => (orb d.fr k P).sum = σ) with hT
  have eT : {P ∈ fix d.fr k | (orb d.fr k P).sum = σ} = (T : Set d.P) := by
    ext P; simp [hT, hF]
  rw [eT, finsum_mem_coe_finset]
  rcases T.eq_empty_or_nonempty with hTe | ⟨P0, hP0⟩
  · rw [hTe]; simp only [Finset.sum_empty, abs_zero]; positivity
  obtain ⟨hP0F, hP0s⟩ := Finset.mem_filter.1 hP0
  have hP0F' : d.itHom k P0 = P0 := (Set.Finite.mem_toFinset hf).1 hP0F
  have hP0s' : d.trHom k P0 = σ := hP0s
  have hFT : F.card ≤ T.card * N := by
    rw [hN, Set.ncard_eq_toFinset_card _ hf1]
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun P => (orb d.fr k P).sum) ?_ _ ?_
    · intro P hP
      rw [Set.Finite.mem_toFinset]
      exact d.sum_fixed (orb_stable ((Set.Finite.mem_toFinset hf).1 hP)).1
    · intro τ _
      rcases (F.filter (fun P => (orb d.fr k P).sum = τ)).eq_empty_or_nonempty with he | ⟨Q, hQ⟩
      · rw [he]; simp
      obtain ⟨hQF, hQs⟩ := Finset.mem_filter.1 hQ
      have hQF' : d.itHom k Q = Q := (Set.Finite.mem_toFinset hf).1 hQF
      have hQs' : d.trHom k Q = τ := hQs
      refine Finset.card_le_card_of_injOn (fun P => P - Q + P0) ?_ ?_
      · intro P hP
        obtain ⟨hPF, hPs⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hP)
        have hPF' : d.itHom k P = P := (Set.Finite.mem_toFinset hf).1 hPF
        have hPs' : d.trHom k P = τ := hPs
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hf).2 ?_, ?_⟩)
        · change d.itHom k _ = _
          rw [map_add, map_sub, hPF', hQF', hP0F']
        · change d.trHom k _ = _
          rw [map_add, map_sub, hPs', hQs', hP0s', sub_self, zero_add]
      · intro P _ P' _ h
        simpa using h
  set w : d.P → ℤ := fun P => d.chiD (orb d.fr k P) with hw
  set Tp := T.filter (fun P => w P = 1) with hTp
  set Tm := T.filter (fun P => w P = -1) with hTm
  have e1 : ∀ e : ℤ, {P ∈ fix d.fr k | (orb d.fr k P).sum = σ ∧ d.chiD (orb d.fr k P) = e}.ncard
      = (T.filter (fun P => w P = e)).card := by
    intro e
    rw [← Set.ncard_coe_finset]; congr 1
    ext P; simp [hT, hF, hw, and_assoc]
  have b1 := h1 j hj
  have b2 := h2 j hj
  have b0 := h0 j hj
  rw [← hk, e1] at b1 b2
  rw [← hk, Set.ncard_eq_toFinset_card _ hf] at b0
  have hsum : ∑ P ∈ T, w P = (Tp.card : ℤ) - Tm.card := by
    rw [hTp, hTm, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rcases d.chiD_cases k P with h | h | ⟨h, -⟩ <;> simp [hw, h]
  have hcard : T.card ≤ Tp.card + Tm.card + z := by
    refine (Finset.card_le_card (t := Tp ∪ Tm ∪ d.zeros_finite.toFinset) ?_).trans ?_
    · intro P hP
      rcases d.chiD_cases k P with h | h | ⟨-, h⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hP, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hP, h⟩))
      · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h)
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  change |∑ P ∈ T, w P| ≤ _
  rw [hsum]
  have hs : 1 ≤ p ^ j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have b3 : p ^ k ≤ (Tp.card + Tm.card + z) * N + C0 * p ^ j :=
    b0.trans (Nat.add_le_add_right (hFT.trans (Nat.mul_le_mul_right _ hcard)) _)
  rw [← hTp] at b1
  rw [← hTm] at b2
  generalize Tp.card = m1 at *
  generalize Tm.card = m2 at *
  have hs' : (1 : ℤ) ≤ (p : ℤ) ^ j := by exact_mod_cast hs
  have c1 : (2 * N * m1 : ℤ) ≤ p ^ k + C1 * p ^ j := by exact_mod_cast b1
  have c2 : (2 * N * m2 : ℤ) ≤ p ^ k + C2 * p ^ j := by exact_mod_cast b2
  have c3 : ((p : ℤ) ^ k) ≤ (m1 + m2 + z) * N + C0 * p ^ j := by exact_mod_cast b3
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN1
  generalize (p : ℤ) ^ k = q at *
  generalize (p : ℤ) ^ j = s at *
  push_cast
  have n0 : (0 : ℤ) ≤ C0 := by positivity
  have n1 : (0 : ℤ) ≤ C1 * s := by positivity
  have n2 : (0 : ℤ) ≤ C2 * s := by positivity
  have n3 : (N * z : ℤ) ≤ N * z * s := le_mul_of_one_le_right (by positivity) hs'
  have n4 : (0 : ℤ) ≤ C0 * s := by positivity
  have n5 : (0 : ℤ) ≤ N * z := by positivity
  rcases le_total (m2 : ℤ) m1 with h | h
  · rw [abs_of_nonneg (by linarith)]
    have : (m1 - m2 : ℤ) ≤ N * (m1 - m2) := le_mul_of_one_le_left (by linarith) hN'
    nlinarith
  · rw [abs_of_nonpos (by linarith)]
    have : (m2 - m1 : ℤ) ≤ N * (m2 - m1) := le_mul_of_one_le_left (by linarith) hN'
    nlinarith

end HashToGroup.Proof.Weil.Data
