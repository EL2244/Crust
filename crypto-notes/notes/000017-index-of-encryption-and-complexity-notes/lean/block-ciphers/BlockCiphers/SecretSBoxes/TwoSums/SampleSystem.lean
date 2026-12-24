import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! A function of two sums that is hard to compute from samples gives a hard sample system. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)
open KeySearch (pbm pbu pbl pbp pbs)

theorem tw_form (fo : SumOfProductsStep) {Ky X T Λ : Type} {n n' u w κ : ℕ} (D : TwoSums Ky X T Λ n n' u w) (hn : n + n' + 6 ≤ 2 ^ κ) (l : Λ) (b : Fin w) :
    IsSumOfProducts (fun k p => D.ψ k p l b) (n + n' + 6) (2 * ((κ + 1) * u) + u) 0 := by
  have cI : Fintype.card (I2 n n') = n + n' + 6 := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have : Nonempty (I2 n n') := ⟨.inl 0⟩
  let W : Ky → Unit → I2 n n' → V u → Fin u ⊕ Fin u → F2 := fun k _ i v =>
    i.elim (fun _ => Sum.elim (D.W k l i v) fun _ => 0) fun _ => Sum.elim (fun _ => 0) (D.W k l i v)
  have f := fo Ky (I2 n n') (Fin u ⊕ Fin u) Unit u κ 0 (fun k _ v => D.g k l (fun t => v (.inl t)) (fun t => v (.inr t)) b) W (cI.le.trans hn) (by simp)
  rw [cI, Fintype.card_sum, Fintype.card_fin] at f
  have e : (fun k p => D.ψ k p l b) = fun k (p : I2 n n' → V u) => ∑ η : Unit,
      D.g k l (fun t => (∑ i, W k η i (p i)) (.inl t)) (fun t => (∑ i, W k η i (p i)) (.inr t)) b := by
    funext k p
    rw [Fintype.sum_unique]
    refine congrFun (congr (congrArg (D.g k l) (funext fun t => ?_)) (funext fun t => ?_)) b
    · unfold TwoSums.a
      rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_sum_type]
      exact (add_zero _).symm.trans (congrArg _ (Finset.sum_eq_zero fun _ _ => rfl).symm)
    · unfold TwoSums.a'
      rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_sum_type]
      exact (zero_add _).symm.trans (congrArg (· + _) (Finset.sum_eq_zero fun _ _ => rfl).symm)
  rw [e]
  exact f.mono (le_of_eq (by ring)) le_rfl

theorem twoSumsStep (fo : SumOfProductsStep) (pe : PeriodsStep) (re : ReconstructionStep) : TwoSumsStep := by
  obtain ⟨c, re⟩ := re
  refine ⟨2 * c + 3, fun Ky X T Λ _ _ _ _ _ _ n n' u w D κ τ z M s ok u0 hn hκ hz hM de => ?_⟩
  have P := pe Ky X T Λ n n' u w D ok.inj
  have k1 : κ + 1 ≤ (κ + 1) * u := Nat.le_mul_of_pos_right _ u0
  have k2 : u ≤ (κ + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have k3 : c ≤ c * τ := Nat.le_mul_of_pos_right _ (by omega)
  have k4 : (2 * c + 3) * τ = 2 * (c * τ) + 3 * τ := by ring
  have hn' := pbu τ hn
  obtain ⟨m, hm, R, cR, hR⟩ := re Ky X T Λ n n' u w D τ ok P (by omega) hn'
  have cz : 2 ^ (c * τ + c) ≤ 2 ^ z := pbp (by omega)
  have tz : 2 ^ τ ≤ 2 ^ z := pbp (by omega)
  have mM : m ≤ M := (hm.trans cz).trans hM
  refine ⟨Ky, X, T, Λ × (Fin (n + 2) ⊕ Fin (n' + 2)), I2 n n', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    u, w, D.fam, ⟨ok.cK.trans (pbp tz), ?_, ?_, by omega, ok.cw.trans tz, ok.cT.trans tz, ?_, ?_, fun k j => ok.uni k j.1, fun k j => ok.val k j.1, fun k ι h => ?_,
      ⟨m, hm.trans cz, R, cR.mono cz, fun k => le_trans (by norm_num) (hR k)⟩, fun j b => (tw_form fo D hn j.1 b).mono (by omega) (Nat.zero_le _)⟩, fun A hA => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact pbu z (pbm ok.cΛ (show n + 2 + (n' + 2) ≤ 2 ^ τ by omega))
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · rintro ⟨l, i | i⟩ x
    · exact Fin.succ_ne_zero _ (Sum.inl.inj x).symm
    · exact Fin.succ_ne_zero _ (Sum.inr.inj x).symm
  · have pj : IsProj fun (y : Λ → (I2 n n' → V u) × V w) (j : Λ × (Fin (n + 2) ⊕ Fin (n' + 2))) => y j.1 := by fun_prop
    exact (pj.comp_circ ok.circ).mono tz
  · refine le_trans ?_ (P.gap k ι h)
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.two_pow_pos _)) (Nat.cast_pos.2 (Nat.two_pow_pos _)), one_mul, one_mul]
    exact Nat.cast_le.2 (pbp (by omega))
  have p1 : IsProj fun (x : (Fin M → T) × (I2 n n' → V u)) (i : Fin m) => x.1 (Fin.castLE mM i) := by fun_prop
  have p2 : IsProj fun (y : Λ × (Fin (n + 2) ⊕ Fin (n' + 2)) → V w) (l : Λ) => y (l, .inl 0) := by fun_prop
  have cc := p2.comp_circ (cR.comp (((hA.comp_proj (IsProj.id (α := (Fin M → T) × (I2 n n' → V u))).fst).prodMk (p1.hasCirc (s := 0))).prodMk
    ((IsProj.id (α := (Fin M → T) × (I2 n n' → V u))).snd.hasCirc (s := 0))))
  obtain ⟨k, hk⟩ := de _ (cc.mono (by omega))
  refine ⟨k, ?_⟩
  have r := hR k
  rw [← SampleTests.so_restrict (Ω := X) (Fin.castLE_injective mM), pr_law] at r
  have o := Law.pr_or_le (unif (Fin M → X))
    (fun x => ∀ q, (fun l => R ((A fun i => D.txt k (x i), fun i => D.txt k (x (Fin.castLE mM i))), q) (l, .inl 0)) = D.ψ k q)
    fun x => ¬∀ p j, R ((D.fam.c k, fun i => D.fam.txt k (x (Fin.castLE mM i))), p) j = D.fam.ψ k j p
  rw [Law.pr_not] at o
  have hk' : ((unif (Fin M → X)).pr fun x =>
    ∀ q, (fun l => R ((A fun i => D.txt k (x i), fun i => D.txt k (x (Fin.castLE mM i))), q) (l, .inl 0)) = D.ψ k q) < 17 / 32 := hk
  refine lt_of_le_of_lt (le_trans (Law.pr_mono _ fun x hx => ?_) o) (by linarith)
  by_cases g : ∀ p j, R ((D.fam.c k, fun i => D.fam.txt k (x (Fin.castLE mM i))), p) j = D.fam.ψ k j p
  · refine .inl fun q => funext fun l => ?_
    have hx' : (A fun i => D.txt k (x i)) = D.fam.c k := hx
    rw [hx']
    exact g q (l, .inl 0)
  · exact .inr g

end BlockCiphers.SecretSBoxes
