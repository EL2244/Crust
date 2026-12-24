import BlockCiphers.SecretSBoxes.Constructions.FourBranch.Types

/-! Hardness of key recovery for the network with four branches gives a hard sample system. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)
open KeySearch (pbm pbu pbl pbp pbs)
variable {n u : ℕ} (L N : Fin 5 → Fin 2 → LinearLayer n u)

theorem gb_mx (li : LinearLayerStep) {τ : ℕ} (hu : u ≤ τ) (hn : n ≤ 2 ^ τ) (M : LinearLayer n u) : HasCirc (mx M) (2 ^ (4 * τ + 1)) ∧ len (Rw n u) ≤ 2 ^ (4 * τ + 1) := by
  have a := pbm hn (pbl hu)
  have l : len (Rw n u) = n * u := by simp
  refine ⟨(li.circ M).mono ?_, l ▸ pbu _ a⟩
  rw [pow_two]
  exact pbu _ (pbm (show 2 ≤ 2 ^ 1 from le_rfl) (pbm a a))
theorem gb_F (li : LinearLayerStep) {τ : ℕ} (hu : u ≤ τ) (hn : n ≤ 2 ^ τ) (r : Fin 5) (s : Fin 2) :
    HasCirc (fun q : GK n u × Rw n u => gnF L q.1 r s q.2) (3 * 2 ^ (4 * τ + 1)) := by
  have a (i : Fin n) : HasCirc (fun q : GK n u × Rw n u => q.1 r s i (q.2 i)) (2 ^ u * (3 * u)) :=
    (HasCirc.lookup (s := 0) (t := 0) (IsProj.hasCirc (f := fun q : GK n u × Rw n u => q.1 r s i) (by fun_prop))
      (IsProj.hasCirc (f := fun q : GK n u × Rw n u => q.2 i) (by fun_prop))).mono (by simp; omega)
  have b := HasCirc.pi_const (δ := fun _ : Fin n => V u) (f := fun (q : GK n u × Rw n u) i => q.1 r s i (q.2 i)) a
  rw [Fintype.card_fin] at b
  have c := pbu (4 * τ + 1 + 1) (pbm hn (pbm (pbp hu) (pbm (show 3 ≤ 2 ^ 2 by decide) (pbl hu))))
  rw [pow_succ] at c
  exact HasCirc.mono (f := fun q : GK n u × Rw n u => gnF L q.1 r s q.2) ((gb_mx li hu hn (L r s)).1.comp b) (by omega)
theorem gb_psi (li : LinearLayerStep) {τ : ℕ} (hu : u ≤ τ) (hn : n ≤ 2 ^ τ) (j : GJ n) :
    HasCirc (fun q : GK n u × (GI n → V u) => gnψ L N q.1 j q.2) (2 ^ (5 + (4 * τ + 1))) := by
  obtain ⟨m, l⟩ := gb_mx li hu hn (N (gm j.2.1) (j.1 + j.2.1))
  have a (e : Fin 2) : HasCirc (fun q : GK n u × (GI n → V u) => gnA L q.1 j.1 e q.2) (4 * 2 ^ (4 * τ + 1)) :=
    HasCirc.mono (f := fun q : GK n u × (GI n → V u) => gnA L q.1 j.1 e q.2)
      ((IsProj.hasCirc (s := 0) (f := fun q : GK n u × (GI n → V u) => (fun i => q.2 (e, 1, i) : Rw n u)) (by fun_prop)).add
        ((gb_F L li hu hn (ge e) j.1).comp_proj (f := fun q : GK n u × (GI n → V u) => (q.1, fun i => q.2 (e, 0, i))) (by fun_prop)))
      (show 0 + 3 * 2 ^ (4 * τ + 1) + len (Rw n u) ≤ _ by omega)
  have b (e : Fin 2) := (gb_F L li hu hn (gm e) (j.1 + e)).comp ((IsProj.hasCirc (s := 0) (f := fun q : GK n u × (GI n → V u) => q.1) (by fun_prop)).prodMk (a e))
  have c := HasCirc.sum Finset.univ fun e _ => b e
  rw [Finset.card_univ, Fintype.card_fin] at c
  have d := (IsProj.apply (δ := fun _ : Fin n => V u) j.2.2.1).comp_circ (m.comp c)
  exact HasCirc.mono (f := fun q : GK n u × (GI n → V u) => gnψ L N q.1 j q.2) d (pbs 5 (c := 32) (by omega))
theorem gb_cut (li : LinearLayerStep) {τ : ℕ} (hu : u ≤ τ) (hn : n ≤ 2 ^ τ) (j : GJ n) : HasCirc (fun t => gnCut N t j) (2 ^ (5 + (4 * τ + 1))) := by
  obtain ⟨m, l⟩ := gb_mx li hu hn (N (gm j.2.1) (j.1 + j.2.1))
  have p : IsProj (gnP (n := n) (u := u) j.1) := IsProj.pi fun ι => by
    unfold gnP
    by_cases h : ι.1 = 0
    · simp only [ite_eq_left h]; fun_prop
    · simp only [ite_eq_right h]; fun_prop
  have a := (IsProj.hasCirc (s := 0) (f := fun t : Bk 4 n u × Bk 4 n u => t.1 (gi0 (j.1 + 1))) (by fun_prop)).add
    (IsProj.hasCirc (s := 0) (f := fun t : Bk 4 n u × Bk 4 n u => t.2 (gi1 j.1)) (by fun_prop))
  have d := (p.hasCirc (s := 0)).prodMk ((IsProj.apply (δ := fun _ : Fin n => V u) j.2.2.1).comp_circ (m.comp a))
  exact HasCirc.mono (f := fun t => gnCut N t j) d (pbs 5 (c := 32) (by omega))
theorem gb_card : Fintype.card (GK n u) = 2 ^ (u * 2 ^ u * n * 2 * 5) := by
  have c : Fintype.card (V u) = 2 ^ u := by simp
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, c]
  simp only [Fintype.card_fin, ← pow_mul]

theorem fourBranchStep (li : LinearLayerStep) (fo : SumOfProductsStep) (gr : FourBranchKeyStep) : FourBranchStep := by
  obtain ⟨c, gr⟩ := gr
  refine ⟨2 * c + 20, fun n κ u μ Λ h6 hκ h0 hμ ⟨L, hL, fi⟩ => ?_⟩
  have t1 : u ≤ (κ + 1) * u := Nat.le_mul_of_pos_left _ κ.succ_pos
  have t2 : κ + 1 ≤ (κ + 1) * u := Nat.le_mul_of_pos_right _ h0
  have t3 : u * (2 + κ + 1) = (κ + 1) * u + 2 * u := by ring
  have t4 : (2 * c + 20) * (n * u + μ) = 20 * μ + (2 * c * μ + (2 * c + 20) * (n * u)) := by ring
  rw [t4] at fi
  generalize (κ + 1) * u = τ at *
  have t5 : c ≤ c * τ := Nat.le_mul_of_pos_right _ (by omega)
  have t6 : (2 * c + 20) * τ = 2 * (c * τ) + 20 * τ := by ring
  generalize (2 * c + 20) * τ = z at *
  have hn : n ≤ 2 ^ τ := pbu τ hκ
  obtain ⟨m, hm, B, hB, ok⟩ := gr n u τ L t1 hn hL
  choose N hN using fun r s => li.inv (hL r s)
  have hN1 := fun r s => (hN r s).1
  have two : 2 ≤ 2 ^ 1 := le_rfl
  have cJ : Fintype.card (GJ n) ≤ 2 ^ (1 + (1 + (τ + τ))) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]; simp only [Fintype.card_fin]
    exact pbm two (pbm two (pbm hn hn))
  have sz := pbm cJ (le_refl (2 ^ (5 + (4 * τ + 1))))
  refine ⟨_, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, u, u, gnFam L N,
    ⟨?_, pbu z cJ, ?_, by omega, pbl (by omega), ?_, fun j h => absurd (show (1 : Fin 2) = 0 from congrArg (·.2.1) h) (by decide), ?_,
      fun k j => law_bijective (gn_bij hL k.2 j.1), fun k j x => gn_val L N k.1 x j, fun k ι h => ?_, ⟨m, pbu z hm, ?_⟩,
      fun j b => (gn_form li fo (by omega) hκ j b).mono (by omega) (Nat.zero_le _)⟩, fun A hA => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [gb_card]
    exact pbp (pbu z (pbm (pbm (pbm (pbm (pbl t1) (pbp t1)) hn) two) (show 5 ≤ 2 ^ 3 by decide)))
  · rw [Fintype.card_prod, Fintype.card_prod]; simp only [Fintype.card_fin]
    exact pbu z (pbm two (pbm two hn))
  · have l : len (Bk 4 n u × Bk 4 n u) = 4 * (n * u) + 4 * (n * u) := by simp
    have a := pbm hn (pbl t1)
    rw [l]
    exact pbu z (pbs 3 (c := 8) (x := τ + τ) (by omega))
  · exact (HasCirc.pi_const (δ := fun _ : GJ n => (GI n → V u) × V u) (f := gnCut N) (gb_cut N li t1 hn)).mono (pbu z sz)
  · rw [gn_c li hN1] at h
    have a := Law.pr_not (unif (GI n → V u)) fun p => (gnFam L N).at k ι.1 ι.2.1 p = (gnFam L N).at k ι.1 ι.2.2 p
    have b := Law.pr_exists_le_card_mul_const (unif (GI n → V u)) (ι := Fin 0) (E := fun _ _ => True) (p := 0) fun i => i.elim0
    have d := le_trans (Law.pr_mono _ (E := fun p => (gnFam L N).at k ι.1 ι.2.1 p = (gnFam L N).at k ι.1 ι.2.2 p) fun p e =>
      absurd (h.symm.trans ((gn_iff li hN1 k ι p).1 e)) (by decide)) b
    have e : 1 / ((2 ^ z : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast Nat.two_pow_pos z)]
      exact_mod_cast Nat.two_pow_pos z
    refine e.trans (le_of_le_of_eq ?_ a.symm)
    rw [mul_zero] at d
    linarith
  · have a := HasCirc.pi_const (δ := fun _ : GJ n => V u) (f := fun (q : GK n u × (GI n → V u)) j => gnψ L N q.1 j q.2) (gb_psi L N li t1 hn)
    have b := a.comp ((hB.comp_proj (f := fun q : ((Sw (GJ n) u → F2) × (Fin m → Bk 4 n u × Bk 4 n u)) × (GI n → V u) => q.1) IsProj.id.fst).prodMk
      (IsProj.hasCirc (s := 0) IsProj.id.snd))
    have s1 := pbu (z - 1) sz
    have s2 := pbu (z - 1) (le_refl (2 ^ (c * τ + c)))
    refine ⟨_, b.mono (pbu z (pbs 1 (c := 2) (x := z - 1) (by omega))), fun k => (ok k.1 k.2).trans (Law.pr_mono _ fun x h p j => ?_)⟩
    rw [gn_c li hN1]
    exact gn_same hL k.2 h.2 j p
  · have mM : m ≤ 2 ^ μ := pbu μ hm
    have pj : IsProj fun (t : Fin (2 ^ μ) → Bk 4 n u × Bk 4 n u) (i : Fin m) => t (Fin.castLE mM i) := by fun_prop
    have s1 := pbu (Λ + μ) (le_refl (2 ^ Λ))
    have s2 := pbu (Λ + μ) (le_refl (2 ^ (c * τ + c)))
    obtain ⟨k, hk⟩ := fi.mono (pbp (Nat.le_succ μ)) le_rfl _ ((hB.comp (hA.prodMk (pj.hasCirc (s := 0)))).mono
      (pbu _ (pbs 1 (c := 2) (x := Λ + μ) (by omega))))
    refine ⟨k, ?_⟩
    have o := ok k.1 k.2
    rw [← SampleTests.so_restrict (Ω := Bk 4 n u) (Fin.castLE_injective mM), pr_law] at o
    refine lt_of_le_of_lt (le_trans (Law.pr_mono _ fun x h => ?_) (Law.pr_or_le _ _ _)) (lt_of_lt_of_le (add_lt_add_of_lt_of_le hk
      (le_of_eq_of_le (Law.pr_not _ _) (sub_le_sub_left o 1))) (by norm_num))
    have h' : (A fun i => (x i, gf L k.1 (x i))) = gc L k.1 := Eq.trans h (gn_c li hN1 k)
    dsimp only
    rw [h']
    exact Classical.em _

end BlockCiphers.SecretSBoxes
