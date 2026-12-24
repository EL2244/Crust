import Extraction.RowSystems
import PolyMultipliers.GeneratorBounds
/-! Soundness of the node protocol for one slot, joined to the first-round bound of the multiplier; completeness. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.NodeRounds.Sys
variable {F B K' K J I A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K'] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ]
  [Fintype Q] {S : Sys F B K J I A1 A2 T2 E σ Q}
theorem imp_but {α : Type} [Fintype α] {e : ℝ} {p : Prop} {P : α → Prop} (e0 : 0 ≤ e) (h : p → AllBut e P) :
    AllBut e fun a => p → P a := by
  by_cases hp : p
  exacts [(h hp).mono fun _ h _ => h, .all e0 fun _ h => absurd h hp]
theorem e6_nn : 0 ≤ S.e6 := by unfold e6; positivity
theorem roots_but {p : K[X]} (p0 : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) (T : Finset K) :
    AllBut (n / Fintype.card K) (fun x => p.eval x ≠ 0) ∧ AllBut (n / #T) fun x : T => p.eval x.1 ≠ 0 := by
  have c : #p.roots.toFinset ≤ n := (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hn)
  refine ⟨.of_card p.roots.toFinset (by simp [p0]) (by exact_mod_cast c), ?_⟩
  rw [← Fintype.card_coe T]
  exact .of_card {x | p.eval x.1 = 0} (by simp) (Nat.cast_le.mpr ((card_le_card_of_injOn Subtype.val
    (fun x hx => by simpa [p0] using hx) Subtype.val_injective.injOn).trans c))
/-- A row as a polynomial. -/
noncomputable def vp {R : Type} [Field R] {k : ℕ} (v : Fin k → R) : R[X] := ∑ n, C (v n) * X ^ (n : ℕ)
theorem vp_deg {R : Type} [Field R] {k : ℕ} (v : Fin k → R) : (vp v).natDegree ≤ k - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun n _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt n.2)
/-- D̃ (v - u). -/
noncomputable def Del {ι : Type} [Fintype ι] {k : ℕ} (ν : F[X]) (num : ι → F[X]) (u : ι → K) (v : Fin k → K) : K[X] :=
  ν.map (algebraMap F K) * vp v - ∑ x, C (u x) * (num x).map (algebraMap F K)
/-- pp fixes v. -/
theorem pp_fix {ι : Type} [Fintype ι] {k : ℕ} {ν : F[X]} (hν : ν.Monic) {num : ι → F[X]} {u : ι → K} {v : Fin k → K}
    (z : Del ν num u v = 0) (n : Fin k) : v n = ∑ x, u x * algebraMap F K ((num x /ₘ ν).coeff n) := by
  have e : ∑ x, C (u x) * (num x %ₘ ν).map (algebraMap F K) =
      ν.map (algebraMap F K) * (vp v - ∑ x, C (u x) * (num x /ₘ ν).map (algebraMap F K)) := by
    rw [mul_sub, sub_eq_zero.mp z, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := congrArg (map (algebraMap F K)) (modByMonic_add_div (num x) ν)
    rw [Polynomial.map_add, Polynomial.map_mul] at this
    linear_combination C (u x) * this
  have ν0 := (hν.map (algebraMap F K)).ne_zero
  have := eq_zero_of_dvd_of_degree_lt ⟨_, e⟩ ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
    (bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp ν0))).mpr fun x _ => by
      rw [C_mul', degree_map ν]; exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt (degree_modByMonic_lt _ hν))))
  have := congrArg (coeff · n) (sub_eq_zero.mp ((mul_eq_zero.mp (e.symm.trans this)).resolve_left ν0))
  simpa [vp, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
variable (S) in
/-- The bit rows of the fractions: components of the polynomial parts, modulo X^k. -/
noncomputable def rowsOf (D : B[X]) (fh : I → B[X]) : S.Rows := fun x n => S.β.coord x.2 ((fh x.1 / D).coeff n)
theorem div_eq {D D' p p' : B[X]} (D0 : D ≠ 0) (D0' : D' ≠ 0) (e : D * p' = D' * p) : p / D = p' / D' := by
  have : D * D' * (p / D - p' / D') = D * (p' % D') - D' * (p % D) := by
    linear_combination D' * EuclideanDomain.div_add_mod p D - D * EuclideanDomain.div_add_mod p' D' - e
  refine sub_eq_zero.mp ((mul_eq_zero.mp (this.trans (eq_zero_of_dvd_of_degree_lt ⟨_, this.symm⟩ ((degree_sub_le _ _).trans_lt
    (max_lt ?_ ?_))))).resolve_left (mul_ne_zero D0 D0'))
  · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_left (mt degree_eq_bot.mp D0) (degree_mod_lt _ D0')
  · rw [degree_mul, degree_mul, add_comm D.degree]; exact WithBot.add_lt_add_left (mt degree_eq_bot.mp D0') (degree_mod_lt _ D0)
theorem pp_eq (l : B →ₗ[F] F) {D D' p : B[X]} {ν : F[X]} (D0 : D ≠ 0) (νm : ν.Monic) (nm : ν.map (algebraMap F B) = D * D') :
    cf l (D' * p) /ₘ ν = cf l (p / D) := by
  refine (div_modByMonic_unique _ (cf l (D' * (p % D))) νm ⟨?_, (cf_deg _ _).trans_lt ?_⟩).1
  · rw [← cf_mul, ← map_add, nm]; congr 1; linear_combination D' * EuclideanDomain.div_add_mod p D
  · rw [← degree_map ν (algebraMap F B), nm, degree_mul, degree_mul, add_comm D.degree]
    exact WithBot.add_lt_add_left (mt degree_eq_bot.mp fun z => (νm.map (algebraMap F B)).ne_zero (by rw [nm, z, mul_zero]))
      (degree_mod_lt _ D0)
variable (h : S.OK)
include h
set_option maxHeartbeats 400000 in
theorem sound_of {f : I → S.Dom → B} {ψ : I → K'[X]} {g : K'[X]} {D D' : B[X]} {fh : I → B[X]} {ν : F[X]} (D0 : D ≠ 0)
    (Dd : D.natDegree ≤ S.r) (hf : ∀ i, (fh i).degree < (S.k + S.r : ℕ) ∧ ∀ p, S.Fit f ψ g p → D.eval p.1 * f i p = (fh i).eval p.1)
    (νm : ν.Monic) (νd : ν.natDegree ≤ Fintype.card J * D.natDegree) (nm : ν.map (algebraMap F B) = D * D') (c Γ y) :
    S.Sound f ψ g (fun x n => (cf (S.β.coord x.2) (D' * fh x.1) /ₘ ν).coeff n) c Γ y := by
  set num := fun x : I × J => cf (S.β.coord x.2) (D' * fh x.1) with hnum
  set W : S.Rows := fun x n => (num x /ₘ ν).coeff n
  have k1 := h.k1; have Θ := h.Θ; have cb := c.2
  have fd : ∀ i, (fh i).natDegree ≤ S.k + S.r - 1 := fun i => natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    coeff_eq_zero_of_degree_lt ((hf i).1.trans_le (Nat.cast_le.mpr (by omega)))
  have νr := νd.trans (Nat.mul_le_mul_left _ Dd)
  have D'd : D'.natDegree + S.r ≤ Fintype.card J * S.r := by
    have e := congrArg natDegree nm
    rw [natDegree_map, natDegree_mul D0 fun z => (νm.map (algebraMap F B)).ne_zero (by rw [nm, z, mul_zero])] at e
    haveI := S.β.index_nonempty
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le Dd
    have := Nat.le_mul_of_pos_left t (Fintype.card_pos (α := J))
    rw [ht, mul_add]; omega
  have Δd : ∀ (u : I × J → K) (v : Fin S.k → K), (Del ν num u v).natDegree ≤ S.k + Fintype.card J * S.r - 1 := fun u v =>
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ((add_le_add natDegree_map_le (vp_deg v)).trans (by omega)))
      (natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
        ((natDegree_le_natDegree (cf_deg _ _)).trans (natDegree_mul_le.trans (by have := fd x.1; omega))))))
  have T0 : (0 : ℝ) < #S.Th := by exact_mod_cast h.Th_ne.card_pos
  have le5 : ∀ n m : ℕ, n + m ≤ max (2 * S.m - 2) (S.k + Fintype.card J * S.r + S.cb - 2) →
      (n : ℝ) / #S.Th + m / Fintype.card K ≤ S.e5 := fun n m hh => (add_le_add le_rfl (div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) T0 (by exact_mod_cast card_le_univ _))).trans (by rw [← add_div, e5]; gcongr; exact_mod_cast hh)
  refine (imp_but (p := ¬ S.Eqs W c Γ y) (by positivity) fun ne => mono_but S.mon h.mon_inj h.mon_deg (fun e =>
    ∑ a, ∑ b, S.form (Γ e a b) (S.U c e a b) (S.cell W c a b) - y e) (by simpa [Eqs, sub_eq_zero] using ne)).fst.mono
      fun ⟨s, a0, a'⟩ h2 P1 P' ω => ?_
  refine (imp_but (by positivity) fun p : _ ∧ _ ∧ _ => PF.but2 ((PF.poly (p := P1) p.1).sub (pfP1 h W c Γ s))
    ((PF.poly (p := P') p.2.1).sub (pfP' h W c a')) (by
      have := h.two; have := Nat.mul_le_mul h.d1 (show 1 ≤ Fintype.card A1 - 1 by omega); rw [add_mul]; omega) p.2.2).mono
    fun ⟨x1, x3⟩ h3 P2 => ?_
  refine (imp_but (by positivity) fun p : _ ∧ _ => PF.but ((PF.poly (p := P2) p.1).sub (pfP2 h W c Γ s a' x1 x3))
    p.2).mono fun x2 h4 v Jp => ?_
  let Δ := fun c' => Del ν num (fun x => S.ex2 (fun a b => S.co c' a b x) x1 x2) (v c')
  let Jd := Jp - S.Gh (S.G2 Γ s x1 x2) * S.Sh (v c)
  refine AllBut.mono (P := fun ρ5 : S.Th × K × K => (v c = S.rr W c x1 x2 → Jp.natDegree ≤ 2 * S.m - 2 ∧ Jd ≠ 0 →
    Jd.eval ρ5.2.2 ≠ 0) ∧ (v c ≠ S.rr W c x1 x2 → (vp fun c' => (Δ c').eval ρ5.1.1).eval ρ5.2.1 ≠ 0)) ?_
      fun ⟨θ, x5, x4⟩ h5 g' => ?_
  · by_cases hv : v c = S.rr W c x1 x2
    · exact ((((imp_but (by positivity) fun p : _ ∧ Jd ≠ 0 => (roots_but p.2 ((natDegree_sub_le _ _).trans
        (max_le p.1 (GS_deg _ _))) ∅).1).snd (by positivity)).snd (by positivity)).le (by
          simpa using le5 0 (2 * S.m - 2) (by omega))).mono fun _ r => ⟨fun _ => r, fun n => absurd hv n⟩
    · have Δ0 : Δ c ≠ 0 := fun z => hv (funext fun n => (pp_fix νm z n).trans (ex2_sum _ _ _ _).symm)
      refine ((AllBut.prod (by positivity) ((roots_but Δ0 (Δd _ _) S.Th).2.mono fun θ n => (roots_but
        (p := vp fun c' => (Δ c').eval θ.1) (fun z => n ?_) (vp_deg _) ∅).1.fst)).le (le5 _ _ (by omega))).mono
          fun _ r => ⟨fun e => absurd e hv, fun _ => r⟩
      simpa [vp, coeff_X_pow, Fin.val_inj] using congrArg (coeff · c) z
  let G' : Finset S.Dom := {p | S.Fit f ψ g p ∧ g'.eval p.1 = ∑ i, (S.ψh x1 x2 x5 θ i).eval p.1 * f i p}
  refine (imp_but S.e6_nn (small S.St h.disj G' (a := S.Θ))).mono fun ρ6 h6 acc => by_contra fun no => ?_
  have b3 := h3 ⟨acc.d1, acc.d', by
    by_contra z
    simp only [not_or, not_exists, not_not, sub_eq_zero] at z
    refine no ⟨not_not.mp fun ne => h2 ne ?_, ?_⟩
    · simp only [mul_sub, sum_sub_distrib]
      exact sub_eq_zero.mpr ((sumΦ h W c Γ s).symm.trans ((sum_congr rfl fun _ _ => (z.1 _).symm).trans acc.c1.1))
    · rw [← acc.c1.2, ← sumΦ' h]; exact sum_congr rfl fun _ _ => by rw [z.2]⟩
  have b4 := h4 ⟨acc.d2, by
    by_contra z
    simp only [not_exists, not_not, sub_eq_zero] at z
    have := acc.c2
    simp only [z, sum_add_distrib, ← mul_sum] at this
    exact b3 (by linear_combination -this)⟩
  by_cases hv : v c = S.rr W c x1 x2
  · refine h5.1 hv ⟨acc.dJ, fun z => b4 ?_⟩ (by simp only [Jd, eval_sub, eval_mul]; exact sub_eq_zero.mpr acc.c4)
    have := acc.c3
    rw [sub_eq_zero.mp z, coef, hv] at this
    simp only [← this, Φ, Φ', form, add_mul, sum_add_distrib, mul_sum, mul_assoc]; ring
  refine h5.2 hv ?_
  have e := eq_of_natDegree_lt_card_of_eval_eq (D * g') (∑ i, S.ψh x1 x2 x5 θ i * fh i) (f := fun p : G' => p.1.1)
    (Subtype.val_injective.comp Subtype.val_injective) (fun p => by
      have := (mem_filter.mp p.2).2
      simp only [eval_mul, this.2, eval_finset_sum, mul_sum, ← fun i => (hf i).2 _ this.1, mul_left_comm])
    (lt_of_le_of_lt (max_le (natDegree_mul_le.trans (by have := acc.dg'; omega)) (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_mul_le.trans (by have := fd i; have := ψ_deg h x1 x2 x5 θ i; omega)))
        ((not_le.mp fun le => h6 le fun q => mem_filter.mpr ⟨mem_univ _, acc.c6 q⟩).trans_eq (Fintype.card_coe _).symm))
  have e2 := tr_read h x1 x2 x5 θ fun i => D' * fh i
  rw [show ∑ i, S.ψh x1 x2 x5 θ i * (D' * fh i) = ν.map (algebraMap F B) * g' by
    rw [nm, mul_comm D, mul_assoc, e, mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _,
    cf_mul, map_mul, acc.c5, mul_sum] at e2
  simp only [vp, Δ, Del, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_map_algebraMap,
    mul_comm _ (x5 ^ _), hnum, mul_sub, sum_sub_distrib, ← e2]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
/-- One-slot soundness, rounds 2 to 6. -/
theorem sound {f : I → S.Dom → B} {ψ : I → K'[X]} (pin : S.Pinned f ψ) (g : K'[X]) :
    ∃ W, (∀ c Γ y, S.Sound f ψ g W c Γ y) ∧ (g.degree < (S.k + S.r : ℕ) → S.Θ < #{p | S.Fit f ψ g p} → ∃ D fh,
      W = S.rowsOf D fh ∧ D ≠ 0 ∧ D.natDegree ≤ S.r ∧
      ∀ i, (fh i).degree < (S.k + S.r : ℕ) ∧ ∀ p, S.Fit f ψ g p → D.eval p.1 * f i p = (fh i).eval p.1) := by
  by_cases big : g.degree < (S.k + S.r : ℕ) ∧ S.Θ < #{p | S.Fit f ψ g p}
  · obtain ⟨D, fh, D0, Dd, hf⟩ := pin g big.1 _ (fun p hp => (mem_filter.mp hp).2) big.2
    obtain ⟨ν, νm, νd, D', nm⟩ := norm S.β D0
    have hf' := fun i => And.intro (hf i).1 fun p hp => (hf i).2 p (mem_filter.mpr ⟨mem_univ _, hp⟩)
    exact ⟨_, sound_of h D0 Dd hf' νm νd nm, fun _ _ => ⟨D, fh, funext fun x => funext fun n => by
      rw [pp_eq _ D0 νm nm, cf_coeff, rowsOf], D0, Dd, hf'⟩⟩
  · refine ⟨0, fun c Γ y => .all (by positivity) fun _ _ _ _ => .all (by unfold e3; positivity) fun _ _ => .all
      (by unfold e4; positivity) fun _ _ _ => .all (by unfold e5; positivity) fun _ _ => (imp_but (by positivity)
        (small S.St h.disj {p | S.Fit f ψ g p})).mono fun _ h6 acc => absurd (fun q => mem_filter.mpr ⟨mem_univ _,
          (acc.c6 q).1⟩) (h6 (not_lt.mp fun lt => big ⟨acc.dg, lt⟩)), fun a b => absurd ⟨a, b⟩ big⟩
variable (S) in
omit h in
/-- f_i = Σ_j β_j φ_(i,j). -/
noncomputable def pack (W : S.Rows) (i : I) : B[X] := ∑ j, (vp fun n => W (i, j) n).map (algebraMap F B) * C (S.β j)
/-- Honest provers pass. -/
theorem complete (W : S.Rows) (ψ : I → K'[X]) (hψ : ∀ i, (ψ i).natDegree ≤ S.r) (c Γ y) (eq : S.Eqs W c Γ y) (ρ2) :
    ∃ P1 P' ω, ∀ ρ3, ∃ P2, ∀ ξ2, ∃ Jp, ∀ ρ5 ρ6, S.Accept c y ((S.Gh (S.G2 Γ ρ2.1 ρ3.1 ξ2)).eval ρ5.2.2)
      (fun i p => (S.pack W i).eval p.1) ψ (∑ i, ψ i * (S.pack W i).map (algebraMap B K')) ρ2 P1 P' ω ρ3 P2 ξ2
      (fun c' => S.rr W c' ρ3.1 ξ2) Jp ρ5 (∑ i, S.ψh ρ3.1 ξ2 ρ5.2.1 ρ5.1 i * S.pack W i) ρ6 := by
  have k1 := h.k1
  have pd : ∀ i, (S.pack W i).natDegree ≤ S.k - 1 := fun i => natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (vp_deg _))
  have pc : ∀ x : I × J, cf (S.β.coord x.2) (S.pack W x.1) = vp (W x) := fun x => by
    have : ∀ j, cf (S.β.coord x.2) (C (S.β j)) = if j = x.2 then 1 else 0 := fun j => by
      ext n; rw [cf_coeff, coeff_C]; split_ifs <;> simp [coeff_one, Finsupp.single_apply, *]
    simp [pack, cf_mul, this]
  obtain ⟨P1, a1, b1⟩ := pfP1 h W c Γ ρ2.1
  obtain ⟨P', a2, b2⟩ := pfP' h W c ρ2.2.2
  refine ⟨P1, P', ∑ a, ρ2.2.1 a * P'.eval (S.p1 a), fun ρ3 => ?_⟩
  obtain ⟨P2, a3, b3⟩ := pfP2 h W c Γ ρ2.1 ρ2.2.2 ρ3.1 ρ3.2
  refine ⟨P2, fun ξ2 => ⟨S.Gh (S.G2 Γ ρ2.1 ρ3.1 ξ2) * S.Sh (S.rr W c ρ3.1 ξ2), fun ρ5 ρ6 => ⟨degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans (add_le_add (hψ i) (natDegree_map_le.trans (pd i))))
      (by omega))), a1, a2, a3, GS_deg _ _, natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
        ((add_le_add (ψ_deg h _ _ _ _ i) (pd i)).trans_eq (add_comm _ _)), ⟨by simp only [b1, sumΦ h, eq _], rfl⟩,
    by simp only [b1, b2, b3, sum_add_distrib, mul_sum], ?_, eval_mul, ?_, fun q => ⟨?_, by simp only [eval_finset_sum, eval_mul]⟩⟩⟩⟩
  · simp only [coef, b3, Φ, Φ', form, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc]
  · rw [tr_read h]
    simp only [pc, rr, cell, ex2_sum, vp, map_sum, map_mul, aeval_C, map_pow, aeval_X, sum_mul, mul_sum, mul_assoc]
    exact sum_congr rfl fun _ _ => sum_comm
  · simp only [Fit, eval_finset_sum, eval_mul, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
omit h in
/-- The polynomial basis of Lin, Chung and Han: X_(2I+p) = X^p X_I(X^2 + X). -/
noncomputable def nov (K' : Type) [Field K'] : ℕ → K'[X]
  | 0 => 1
  | n + 1 => X ^ ((n + 1) % 2) * (nov K' ((n + 1) / 2)).comp (X ^ 2 + X)
omit h in
theorem nov_deg (K' : Type) [Field K'] : ∀ n, (nov K' n).degree = n
  | 0 => by simp [nov]
  | n + 1 => by
    have a := natDegree_eq_of_degree_eq_some (nov_deg K' ((n + 1) / 2))
    have z : nov K' ((n + 1) / 2) ≠ 0 := fun e => by simpa [e] using nov_deg K' ((n + 1) / 2)
    have q : (X ^ 2 + X : K'[X]).natDegree = 2 := by compute_degree!
    have c : (nov K' ((n + 1) / 2)).comp (X ^ 2 + X) ≠ 0 := fun e =>
      (comp_eq_zero_iff.mp e).elim z fun x => by rw [x.2, natDegree_C] at q; omega
    rw [nov, degree_mul, degree_X_pow, degree_eq_natDegree c, natDegree_comp, a, q, ← Nat.cast_add]
    congr 1; omega
omit h in
theorem nov_le {K' : Type} [Field K'] (n : ℕ) (c : K') : (C c * nov K' n).degree ≤ n :=
  (degree_mul_le _ _).trans ((add_le_add degree_C_le (nov_deg K' n).le).trans_eq (zero_add _))
omit h in
/-- ψ_i = Σ_j ψ'_(j,i1) ψ''_(j,i2) X_j. -/
noncomputable def psi {I1 I2 : Type} {r : ℕ} (ρ : Fin (r + 1) → (I1 → K') × (I2 → K')) (i : I1 × I2) : K'[X] :=
  ∑ j, C ((ρ j).1 i.1 * (ρ j).2 i.2) * nov K' j
omit h in
/-- The first-round bound of the multiplier. -/
theorem pinned [Fintype K'] {I1 I2 : Type} [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2]
    {S : Sys F B K J (I1 × I2) A1 A2 T2 E σ Q} (h : S.OK) (r1 : 1 ≤ S.r) (f : I1 × I2 → S.Dom → B) :
    AllBut ((2 / Fintype.card K') ^ (S.r + 1) * (#S.Dom).choose (S.k + 2 * S.r + 1) / (S.Θ - S.r).choose (S.k + S.r))
      fun ρ : Fin (S.r + 1) → (I1 → K') × (I2 → K') => S.Pinned f (psi ρ) := by
  have Θ := h.Θ; have k1 := h.k1
  haveI : Nonempty (univ : Finset K') := ⟨⟨0, mem_univ _⟩⟩
  haveI := Infinite.of_injective _ (RatFunc.algebraMap_injective K')
  have hX := PolyMultLevels.isBasis_graded (Xb := fun j => nov K' j) (fun j => nov_deg K' j) (S.r + 1)
  have q0 : (0 : ℝ) < Fintype.card K' := by exact_mod_cast Fintype.card_pos
  have key := PolyMultLevels.test_bound (RatFunc K') (r := S.r) (As := S.Θ + 1) (U₀ := 0) (U := fun i (_ : Unit) => f i) k1 (by omega) le_rfl hX id
    (fun _ _ _ => (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ =>
      (nov_le _ _).trans_lt (by exact_mod_cast j.2))) _
    (fun ν _ => PolyMultLevels.bound_lines (s := 1) (ν := ν) univ_nonempty (fun _ => PolyMultLevels.Gen.tensor I1 I2 univ) (η := 2 / Fintype.card K')
      (by positivity) fun _ π hπ => (PolyMultLevels.eta_one univ_nonempty (PolyMultLevels.delta_tensor _ _) π hπ).trans (by
        rw [card_univ, ← add_div]; gcongr; linarith [one_div_pos.mpr q0])) (by omega) (by omega) (by omega)
  let e : (Fin (S.r + 1) → (I1 → K') × (I2 → K')) ≃
      ∀ _ : (Fin 1 × Fin (S.r + 1)) × Fin 1, (PolyMultLevels.Gen.tensor I1 I2 (univ : Finset K')).Coins univ :=
    ⟨fun ρ l => (fun i => ⟨(ρ l.1.2).1 i, mem_univ _⟩, fun i => ⟨(ρ l.1.2).2 i, mem_univ _⟩),
      fun χ j => (fun i => (χ ((0, j), 0)).1 i, fun i => (χ ((0, j), 0)).2 i), fun _ => rfl, fun χ => funext fun ⟨⟨a, j⟩, b⟩ => by
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0]⟩
  rw [← PolyMultLevels.Pr_equiv e] at key
  refine (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mp (le_trans (le_of_eq (PolyMultLevels.Pr_def _).symm)
    ((PolyMultLevels.Pr_mono fun ρ np fa => np fun g dg G fit big => ?_).trans (key.trans_eq ?_)))
  swap
  · obtain ⟨D, hD⟩ := ((fa (fun _ _ => g) (fun _ _ => dg) G (fun p hp => by
      simpa [PolyMultLevels.agree, PolyMultLevels.ev, PolyMultLevels.Gen.vec, Matrix.mulVec, dotProduct, e, psi, Fit] using fit p hp) big).2 (Or.inr (by omega))).1
    choose P hP using hD
    exact ⟨D, fun i => P i (), (hP (Classical.arbitrary _)).ne, (hP (Classical.arbitrary _)).degD, fun i =>
      ⟨(hP i).degP (), (hP i).eq ()⟩⟩
  · rw [Nat.sub_self, sum_range_zero, add_zero, PolyMultLevels.bin, one_mul, show S.k + (S.r + 1) - 1 = S.k + S.r by omega,
      show S.k + S.r + (S.r + 1) = S.k + 2 * S.r + 1 by omega, Nat.add_sub_add_right]; ring
end TapeTheorems.NodeRounds.Sys
