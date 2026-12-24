import NodeHiding.BinarySpan
import NodeHiding.HidingDefinitions
import MaskedHiding.SeededTools
/-! the chance that an attempt stops -/
open Finset Classical Module
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2]

theorem eqn_eqv (n : ℕ) (r : ℕ → F) (p : ℕ) :
    eqn n r p = eqv (fun i : Fin n => r i) fun i => p.testBit i := by
  unfold eqn eqv; rw [Finset.prod_range]
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · linear_combination (CharTwo.two_eq_zero (R := F))
  · rw [CharTwo.sub_eq_add, add_zero]

theorem exists_eqn (n : ℕ) (r : ℕ → F) (b : Fin n → Bool) :
    ∃ p < 2 ^ n, eqv (fun i : Fin n => r i) b = eqn n r p :=
  ⟨Nat.ofBits b, Nat.ofBits_lt_two_pow b, by
    rw [eqn_eqv]; congr 1; funext i; rw [Nat.testBit_ofBits_lt _ _ i.2]⟩

theorem eqn_set (n : ℕ) (r : Fin n → F) : {v | ∃ p < 2 ^ n, v = eqn n (nat r) p} = Set.range (eqv r) := by
  have e : (fun i : Fin n => nat r i) = r := funext fun i => by simp [nat]
  ext v; constructor
  · rintro ⟨p, -, rfl⟩; exact ⟨_, by rw [eqn_eqv, e]⟩
  · rintro ⟨b, rfl⟩; have := exists_eqn n (nat r) b; rwa [e] at this

omit [CharP F 2] in
theorem eqn_top (n : ℕ) (r : ℕ → F) {p : ℕ} (h : p < 2 ^ n) : eqn (n + 1) r p = eqn n r p * (1 + r n) := by
  unfold eqn; rw [prod_range_succ, Nat.testBit_lt_two_pow h]; simp

omit [CharP F 2] in
theorem span_scale {n : ℕ} (U : Submodule K F) (r : Fin n → F) {a : F} (a0 : a ≠ 0)
    (h : ∀ b, eqv r b * a ∈ U) (ht : eqSpan K r = ⊤) : U = ⊤ := by
  have : eqSpan K r ≤ U.comap (LinearMap.mulRight K a) := Submodule.span_le.mpr fun _ ⟨b, e⟩ => e ▸ h b
  refine eq_top_iff.mpr fun v _ => ?_
  simpa [a0] using this (x := v * a⁻¹) (ht ▸ Submodule.mem_top)

theorem clo_scale {n : ℕ} (s : Set F) (r : Fin n → F) {a : F} (a0 : a ≠ 0) (h : ∀ b, eqv r b * a ∈ s)
    (ht : letI := ZMod.algebra F 2; eqSpan (ZMod 2) r = ⊤) : AddSubgroup.closure s = ⊤ := by
  letI := ZMod.algebra F 2
  have := span_scale (AddSubgroup.toZModSubmodule 2 (AddSubgroup.closure s)) r a0
    (fun b => AddSubgroup.subset_closure (h b)) ht
  exact eq_top_iff.mpr fun v _ => (show v ∈ AddSubgroup.toZModSubmodule 2 _ from this ▸ Submodule.mem_top)

theorem one_add {a : F} (h : a ≠ 1) : 1 + a ≠ 0 := fun e => h (by rw [CharTwo.add_eq_zero] at e; exact e.symm)

theorem spanTest_of (c : ℕ → Coin F) (h1 : lam1 c ≠ 0) (h2 : lam2 c ≠ 0) (h7 : ℓ c 7 ≠ 1)
    (ht : letI := ZMod.algebra F 2; eqSpan (ZMod 2)
      (Fin.append (fun i : Fin 7 => ℓ c i) fun i : Fin 3 => sh 8 (y c) i) = ⊤) : SpanTest c := by
  refine ⟨mul_ne_zero h1 h2, clo_scale _ _ (one_add h7) (fun b => ?_) ht⟩
  obtain ⟨j, hj, e⟩ := exists_eqn 7 (ℓ c) fun i => b (Fin.castAdd 3 i)
  obtain ⟨u, hu, e'⟩ := exists_eqn 3 (sh 8 (y c)) fun i => b (Fin.natAdd 7 i)
  refine ⟨16 + u, j, by omega, by omega, by omega, ?_⟩
  rw [mm, if_pos (by omega), eqn_top 7 _ hj, Nat.add_sub_cancel_left, ← e, ← e']
  simp only [eqv, Fin.prod_univ_add, Fin.append_left, Fin.append_right]; ring

theorem notBad_of (c : ℕ → Coin F) (h0 : ϑ c 0 ≠ 1) (h1 : ϑ c 1 ≠ 0) (h2 : ϑ c 2 ≠ 1) (h3 : ϑ c 3 ≠ 0)
    (h4 : ϑ c 4 ≠ 1) (h5 : ϑ c 5 ≠ 0) (h6 : ϑ c 5 ≠ 1) (ht : eqSpan K (fun i : Fin 4 => ϑ c i) = ⊤) :
    ¬ Bad K c := by
  rintro (h | h)
  · rw [eqn_eqv, eqv, Fin.prod_univ_six] at h
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, sub_eq_zero, h0.symm, h1, h2.symm, h3, h4.symm, h5] at h
  · refine h (span_scale _ _ (mul_ne_zero (one_add h4) (one_add h6)) (fun b => ?_) ht)
    obtain ⟨j, hj, e⟩ := exists_eqn 4 (ϑ c) b
    exact Submodule.subset_span ⟨j, hj, by rw [eqn_top 5 _ (by omega), eqn_top 4 _ hj, e, mul_assoc]⟩

omit [CharP F 2] in
theorem Pr_inj {I I' D : Type} [Finite I] [Finite I'] [Finite D] [Nonempty D] {ι : I → I'}
    (hι : Function.Injective ι) (p : (I → D) → Prop) :
    ((unif (I' → D)).Pr fun r => p fun i => r (ι i)) = (unif (I → D)).Pr p :=
  E_inj hι fun r => if p r then 1 else 0

variable [Finite K] [Finite F]
omit [CharP F 2] in
theorem span4 (hK : Nat.card K = 2 ^ 64) (hF : Nat.card F = 2 ^ 192) :
    ((unif (Fin 4 → F)).Pr fun r => eqSpan K r ≠ ⊤) ≤ 4 * (1 / 2 ^ 128) ^ 3 := by
  have h3 : finrank K F = 3 := rank_of_card (by norm_num) hK hF
  have a : ((unif F).Pr fun v => v ∈ Set.range (algebraMap K F)) = 1 / 2 ^ 128 := by
    rw [Pr_card, hF, show Nat.card {v // v ∈ Set.range (algebraMap K F)} = Nat.card K from
      Nat.card_range_of_injective (algebraMap K F).injective, hK]; norm_num
  have := Pr_ex (unif (Fin 4 → F)) (fun (e : Fin 4) r => ∀ j, r (e.succAbove j) ∈ Set.range (algebraMap K F))
    (x := (1 / 2 ^ 128) ^ 3) fun e => by
      rw [Pr_inj Fin.succAbove_right_injective fun r : Fin 3 → F => ∀ j, r j ∈ Set.range (algebraMap K F),
        Pr_all fun _ v => v ∈ Set.range (algebraMap K F)]
      simp only [a, prod_const, card_univ, Fintype.card_fin, le_refl]
  refine (Pr_le _ fun r hr => ?_).trans (this.trans (by simp))
  by_contra n; push Not at n
  obtain ⟨j, hj⟩ := n 0
  obtain ⟨j', hj'⟩ := n (Fin.succAbove 0 j)
  exact hr ((span_iff h3 r).mpr ⟨_, _, Fin.succAbove_ne _ _, hj', hj⟩)

theorem stops (S : Setup K F) (hK : Nat.card K = 2 ^ 64) (hF : Nat.card F = 2 ^ 192)
    (b : (Fin 41 → F) → ℕ → F) (t : (Fin 41 → F) → ℕ → Option (Fin 48 ↪ Fin n0)) :
    ((unif (Fin 41 → F)).Pr fun r => ¬ Live S (fun i => ⟨nat r i, b r i, t r i⟩) 41) < 81 / 2 ^ 192 := by
  letI := ZMod.algebra F 2
  have pt : ∀ (i : Fin 41) (v : F), ((unif (Fin 41 → F)).Pr fun r => r i = v) ≤ 1 / 2 ^ 192 := fun i v => by
    rw [Pr_coord i fun a => a = v, Pr_eq, hF]; norm_num
  have e1 := Pr_ex _ _ fun i : Fin 64 => pt 1 (algebraMap K F (S.ω i))
  have e2 := Pr_list _ _ (fun p : Fin 41 × F => pt p.1 p.2) [(0, 0), (22, 0), (32, 0), (40, 0), (31, 1), (34, 1),
    (35, 0), (36, 1), (37, 0), (38, 1), (39, 0), (39, 1)]
  have e3 := (Pr_inj (ι := (![24, 25, 26, 27, 28, 29, 30, 10, 11, 12] : Fin 10 → Fin 41)) (by decide) _).le.trans
    (span10 hF)
  have e4 := (Pr_inj (ι := (![34, 35, 36, 37] : Fin 4 → Fin 41)) (by decide) _).le.trans (span4 hK hF)
  refine (Pr_le_or _ (fun r hr => ?_) e1 (Pr_le_or _ (fun _ => id) e2 (Pr_le_or _ (fun _ => id) e3 e4))).trans_lt
    (by simp; norm_num)
  by_contra n
  simp only [not_or, not_exists, not_and, not_not, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at n
  obtain ⟨n1, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, n3, n4⟩ := n
  refine hr ⟨fun _ => ?_, fun _ => a0, fun _ => spanTest_of _ a1 a2 a4 ?_,
    fun _ => ⟨a3, notBad_of _ a5 a6 a7 a8 a9 a10 a11 ?_⟩, fun h => by omega⟩
  · exact Lagrange.eval_nodal_not_at_node fun i hi => n1 ⟨i, mem_range.mp hi⟩
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) n3
    fin_cases i <;> rfl
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) n4
    fin_cases i <;> rfl

omit [CharP F 2] in
theorem search (g : ℕ) : ((unif (Fin (2 ^ (g + 8)) → Fin (2 ^ g))).Pr fun h => ∀ i, h i ≠ 0) < Real.exp (-256) := by
  rw [Pr_all fun _ (v : Fin (2 ^ g)) => v ≠ 0]
  simp only [ne_eq, Pr_not, Pr_eq, prod_const, card_univ, Fintype.card_fin, Nat.card_eq_fintype_card]
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have o : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  refine (pow_lt_pow_left₀ (Real.one_sub_lt_exp_neg (by positivity)) ?_ (by positivity)).trans_le (le_of_eq ?_)
  · push_cast; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ o)
  · rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring

omit [CharP F 2] in
theorem tail (hK : Nat.card K = 2 ^ 64) (hF : Nat.card F = 2 ^ 192) {n : ℕ} (wd : F ≃ (Fin 3 → K))
    (at' : Fin 22 → Fin n) (i₀ : Fin n) (g g' : ℕ) :
    ((unif ((Fin n → F) × (Fin (2 ^ (g + 8)) → Fin (2 ^ g)) × (Fin (2 ^ (g' + 8)) → Fin (2 ^ g')))).Pr fun w =>
      wd (w.1 i₀) 2 = 0 ∨ (∃ i, w.1 (at' i) = 0 ∨ w.1 (at' i) = 1) ∨ (∀ i, w.2.1 i ≠ 0) ∨ ∀ i, w.2.2 i ≠ 0)
      < 1 / 2 ^ 64 + 44 / 2 ^ 192 + 2 * Real.exp (-256) := by
  have pt : ∀ (i : Fin n) (v : F), ((unif (Fin n → F)).Pr fun r => r i = v) ≤ 1 / 2 ^ 192 := fun i v => by
    rw [Pr_coord i fun a => a = v, Pr_eq, hF]; norm_num
  have e1 : ((unif (Fin n → F)).Pr fun r => wd (r i₀) 2 = 0) = 1 / 2 ^ 64 := by
    rw [Pr_coord i₀ fun a => wd a 2 = 0, Pr_equiv wd fun a => a 2 = 0, Pr_coord 2 fun a : K => a = 0, Pr_eq, hK]
    norm_num
  have e2 := Pr_ex _ _ fun i : Fin 22 => Pr_le_or _ (fun _ => id) (pt (at' i) 0) (pt (at' i) 1)
  have e3 := search g
  have e4 := search g'
  refine (Pr_le_or _ (fun _ => id) ((Pr_fst _).trans e1).le (Pr_le_or _ (fun _ => id) ((Pr_fst _).le.trans e2)
    ((Pr_snd fun w : (Fin (2 ^ (g + 8)) → Fin (2 ^ g)) × (Fin (2 ^ (g' + 8)) → Fin (2 ^ g')) =>
      (∀ i, w.1 i ≠ 0) ∨ ∀ i, w.2 i ≠ 0).le.trans (Pr_le_or _ (fun _ => id)
      (Pr_fst fun h : Fin (2 ^ (g + 8)) → Fin (2 ^ g) => ∀ i, h i ≠ 0).le
      (Pr_snd fun h : Fin (2 ^ (g' + 8)) → Fin (2 ^ g') => ∀ i, h i ≠ 0).le)))).trans_lt ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; push_cast; linarith
end NodeHiding
