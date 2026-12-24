import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! Hardness of finding all tags of the authentication code gives a hard sample system. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)
open KeySearch (pbm pbu pbl pbp pbs)
variable {n u : ℕ}

theorem pm_sum : ∀ (N : Nat) (g : Fin N → F2), @Eq F2 (ThreeXors.sum N g) (∑ j, g j)
  | 0, g => by rw [Fin.sum_univ_zero]; exact Fin.foldl_zero ..
  | N + 1, g => by rw [Fin.sum_univ_castSucc, ← pm_sum N]; exact Fin.foldl_succ_last ..
def pm3 {α : Type} (a b c : α) (f : Fin n → α) : Fin (n + 3) → α := Fin.cases a (Fin.cases b (Fin.cases c f))
theorem pm_ind {P : I2 n 0 → Prop} (a : P (.inl 0)) (b : P (.inl (Fin.succ 0))) (c : P (.inl (Fin.succ 0).succ)) (d : ∀ i : Fin n, P (.inl i.succ.succ.succ))
    (e : ∀ i, P (.inr i)) : ∀ ι, P ι
  | .inl i => Fin.cases (motive := fun i => P (.inl i)) a (Fin.cases (motive := fun i => P (.inl i.succ)) b
      (Fin.cases (motive := fun i => P (.inl i.succ.succ)) c d)) i
  | .inr i => e i
abbrev PK (n u : ℕ) : Type := (Fin n → SBox u) × SBox u
def pmW (k : PK n u) : I2 n 0 → SBox u := Sum.elim (pm3 id id id k.1) fun _ => id
def pmψ (k : PK n u) (p : I2 n 0 → V u) : V u := k.2 (∑ i, pmW k (.inl i) (p (.inl i)) + ∑ i, pmW k (.inr i) (p (.inr i)))
def pmD (n u : ℕ) : TwoSums (PK n u) (I2 n 0 → V u) ((I2 n 0 → V u) × V u) (Fin 1) n 0 u u :=
  ⟨fun k p => (p, pmψ k p), fun t _ => t, fun k _ => pmW k, fun k _ a a' => k.2 (a + a')⟩
def pmP (x : Rw (n + 1) u) (r : Rw 5 u) : I2 n 0 → V u := Sum.elim (pm3 (x 0 + ∑ j, r j) (r 0) (r (Fin.succ 0)) fun i => x i.succ) fun i => r i.succ.succ
def pmE (k : PK n u) (x : Bk 1 (n + 1) u) : Bk 1 1 u := pmac k.1 k.2 x

theorem pm_val (k : PK n u) (x : Bk 1 (n + 1) u) (r : Rw 5 u) (a b : Fin 1) : pmE k x a b = pmψ k (pmP (x 0) r) := by
  have e : pmE k x a b = k.2 (x 0 0 + ∑ i, k.1 i (x 0 i.succ)) :=
    congrArg k.2 (funext fun t => congrArg (fun z : F2 => x 0 0 t + z) ((pm_sum n _).trans (Finset.sum_apply t univ fun i => k.1 i (x 0 i.succ)).symm))
  rw [e]
  refine congrArg k.2 ?_
  rw [Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
  show _ = x 0 0 + ∑ j, r j + (r 0 + (r (Fin.succ 0) + ∑ i, k.1 i (x 0 i.succ))) + ∑ i : Fin 3, r i.succ.succ
  rw [Fin.sum_univ_succ (n := 4), Fin.sum_univ_succ (n := 3)]
  generalize ∑ i : Fin 3, r i.succ.succ = y
  generalize ∑ i, k.1 i (x 0 i.succ) = z
  exact funext fun t => (show ∀ a b c y z : F2, a + z = a + (b + (c + y)) + (b + (c + z)) + y by decide) _ _ _ _ _
theorem pm_add (x x' : Rw (n + 1) u) (r r' : Rw 5 u) : pmP (x + x') (r + r') = pmP x r + pmP x' r' := by
  refine funext (pm_ind ?_ rfl rfl (fun _ => rfl) fun _ => rfl)
  show x 0 + x' 0 + ∑ j, (r j + r' j) = x 0 + ∑ j, r j + (x' 0 + ∑ j, r' j)
  rw [Finset.sum_add_distrib, add_add_add_comm]
theorem pm_onto (p : I2 n 0 → V u) : ∃ x r, pmP x r = p := by
  let r : Rw 5 u := Fin.cases (p (.inl (Fin.succ 0))) (Fin.cases (p (.inl (Fin.succ 0).succ)) fun i => p (.inr i))
  let x : Rw (n + 1) u := Fin.cases (p (.inl 0) + ∑ j, r j) fun i => p (.inl i.succ.succ.succ)
  exact ⟨x, r, funext (pm_ind (add_add_cancel_right (p (.inl 0)) (∑ j, r j)) rfl rfl (fun _ => rfl) fun _ => rfl)⟩
theorem pm_cI : Fintype.card (I2 n 0) = n + 6 := by simp
theorem pm_circ : HasCirc (fun q : Rw (n + 1) u × Rw 5 u => pmP q.1 q.2) ((n + 6) * (6 * u)) := by
  have l : len (V u) = u := by simp
  have a := HasCirc.sum Finset.univ fun (j : Fin 5) _ => IsProj.hasCirc (s := 0) (f := fun q : Rw (n + 1) u × Rw 5 u => q.2 j) (by fun_prop)
  have b := (IsProj.hasCirc (s := 0) (f := fun q : Rw (n + 1) u × Rw 5 u => q.1 0) (by fun_prop)).add a
  rw [l, Finset.card_univ, Fintype.card_fin] at b
  have c (j : Fin 5) : HasCirc (fun q : Rw (n + 1) u × Rw 5 u => q.2 j) (6 * u) := IsProj.hasCirc (by fun_prop)
  have d (j : Fin (n + 1)) : HasCirc (fun q : Rw (n + 1) u × Rw 5 u => q.1 j) (6 * u) := IsProj.hasCirc (by fun_prop)
  rw [← pm_cI]
  exact HasCirc.pi_const (δ := fun _ : I2 n 0 => V u) (pm_ind (P := fun ι => HasCirc (fun q : Rw (n + 1) u × Rw 5 u => pmP q.1 q.2 ι) (6 * u))
    (b.mono (by omega)) (c 0) (c (Fin.succ 0)) (fun i => d i.succ) fun i => c i.succ.succ)

def pmΦ {M : ℕ} (h : 5 ≤ n + 1) (x : Fin (M * 2) → Bk 1 (n + 1) u) (i : Fin M) : I2 n 0 → V u :=
  pmP (x (finProdFinEquiv (i, 0)) 0) fun j => x (finProdFinEquiv (i, 1)) 0 (Fin.castLE h j)
theorem pm_law {M : ℕ} (h : 5 ≤ n + 1) : law (pmΦ (u := u) (M := M) h) = unif _ := by
  refine law_of_surjective (AddMonoidHom.mk' (pmΦ (u := u) (M := M) h) fun x y => funext fun i => pm_add _ _ _ _) fun p => ?_
  choose x r e using fun i => pm_onto (p i)
  let f (q : Fin M × Fin 2) : Bk 1 (n + 1) u := fun _ => if q.2 = 0 then x q.1 else fun j => if c : j.1 < 5 then r q.1 ⟨j.1, c⟩ else 0
  refine ⟨fun k => f (finProdFinEquiv.symm k), funext fun i => ?_⟩
  show pmP (f (finProdFinEquiv.symm (finProdFinEquiv (i, 0))) 0) (fun j => f (finProdFinEquiv.symm (finProdFinEquiv (i, 1))) 0 (Fin.castLE h j)) = p i
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← e i]
  exact congrArg (pmP (x i)) (funext fun j => dite_eq_left j.2)

theorem pm_ded {M s : ℕ} (h : 5 ≤ n + 1) (d : CodebookHardAt (IsPmac n u) (M * 2) (s + (M + 1) * ((n + 6) * (6 * u)))) :
    HardToCompute (pmD n u).txt (pmD n u).ψ M s (17 / 32) := fun A hA => by
  have a (i : Fin M) : HasCirc (fun w : (Fin (M * 2) → Bk 1 (n + 1) u × Bk 1 1 u) × Bk 1 (n + 1) u =>
      (pmΦ h (fun k => (w.1 k).1) i, (w.1 (finProdFinEquiv (i, 0))).2 0 0)) ((n + 6) * (6 * u)) :=
    (pm_circ.comp_proj (f := fun w : (Fin (M * 2) → Bk 1 (n + 1) u × Bk 1 1 u) × Bk 1 (n + 1) u =>
      ((w.1 (finProdFinEquiv (i, 0))).1 0, fun j => (w.1 (finProdFinEquiv (i, 1))).1 0 (Fin.castLE h j))) (by fun_prop)).prodMk (IsProj.hasCirc (s := 0) (by fun_prop))
  have b := HasCirc.pi_const (δ := fun _ : Fin M => (I2 n 0 → V u) × V u)
    (f := fun (w : (Fin (M * 2) → Bk 1 (n + 1) u × Bk 1 1 u) × Bk 1 (n + 1) u) i => (pmΦ h (fun k => (w.1 k).1) i, (w.1 (finProdFinEquiv (i, 0))).2 0 0)) a
  rw [Fintype.card_fin] at b
  have c := pm_circ.comp_proj (f := fun w : (Fin (M * 2) → Bk 1 (n + 1) u × Bk 1 1 u) × Bk 1 (n + 1) u => (w.2 0, (0 : Rw 5 u)))
    (IsProj.prodMk (by fun_prop) (IsProj.const _))
  have pj : IsProj fun (y : Fin 1 → V u) => (fun _ => y : Bk 1 1 u) := IsProj.pi fun _ => IsProj.id
  obtain ⟨⟨E, S, g, rfl⟩, hk⟩ := d _ ((pj.comp_circ (hA.comp (b.prodMk c))).mono (by rw [Nat.add_mul M 1]; omega))
  refine ⟨(S, g), lt_of_le_of_lt ?_ (hk.trans (by norm_num))⟩
  rw [← pm_law h, pr_law]
  refine Law.pr_mono _ fun x ok q => funext fun a => funext fun b => ?_
  have e : (fun i => ((pmΦ h x i, pmE (S, g) (x (finProdFinEquiv (i, 0))) 0 0) : (I2 n 0 → V u) × V u)) = fun i => (pmD n u).txt (S, g) (pmΦ h x i) :=
    funext fun i => Prod.ext rfl (pm_val (S, g) (x (finProdFinEquiv (i, 0))) (fun j => x (finProdFinEquiv (i, 1)) 0 (Fin.castLE h j)) 0 0)
  exact ((congrArg (fun t => A (t, pmP (q 0) 0) b) e).trans (congrFun (ok _) b)).trans (pm_val (S, g) q 0 a b).symm

theorem pm_ok {t τ : ℕ} (h0 : 0 < t) (hu : u ≤ t) (hn : n + 6 ≤ 2 ^ t) (hτ : 8 * t ≤ τ) : (pmD n u).Valid τ := by
  have c : Fintype.card (V u) = 2 ^ u := by simp
  have a := pbm (pbl hu) (pbp hu)
  refine ⟨?_, ?_, pbl (by omega), ?_, IsProj.hasCirc (IsProj.pi fun _ => IsProj.id), fun _ _ => law_id, fun _ _ _ => rfl, fun k l =>
    pm_ind (fun _ => Function.injective_id) (fun _ => Function.injective_id) (fun _ => Function.injective_id)
      (fun i h => absurd (show i.1 + 1 + 1 + 1 < 3 from h) (by omega)) fun _ _ => Function.injective_id⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, c, Fintype.card_fin, ← pow_succ, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    exact pbp (pbu τ (pbm a (le_trans (by omega) hn)))
  · rw [Fintype.card_fin]; exact Nat.two_pow_pos τ
  · have l : len ((I2 n 0 → V u) × V u) = (n + 6) * u + u := by simp
    have b := pbm hn (pbl hu)
    have b' := pbu (t + t) (pbl hu)
    rw [l]
    exact pbu τ (pbs 1 (c := 2) (x := t + t) (by omega))

theorem pmacStep (tw : TwoSumsStep) : PmacStep := by
  obtain ⟨c, tw⟩ := tw
  refine ⟨8 * c + 8, fun K κ u μ L h6 hK hu hμ P => ?_⟩
  have t1 : u ≤ (κ + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have t2 : κ + 1 ≤ (κ + 1) * u := Nat.le_mul_of_pos_right _ hu
  have t3 : (κ + 1 + 1) * u = (κ + 1) * u + u := Nat.succ_mul _ _
  have t4 : (8 * c + 8) * ((κ + 1) * u) = c * (8 * ((κ + 1) * u)) + 8 * ((κ + 1) * u) := by ring
  have t5 : (8 * c + 8) * (K * u + μ) = 8 * c * (K * u + μ) + 8 * (K * u) + 8 * μ := by ring
  have k6 : K + 6 ≤ 2 ^ (κ + 1) := by rw [pow_succ]; omega
  refine tw _ _ _ _ _ _ _ _ (pmD K u) (κ + 1) (8 * ((κ + 1) * u)) ((8 * c + 8) * ((κ + 1) * u)) (2 ^ μ) (2 ^ L)
    (pm_ok (by omega) t1 (pbu _ k6) le_rfl) hu k6 (by omega) (by omega) (pbp hμ) (pm_ded (by omega) (HardToCompute.mono P (pow_succ 2 μ).ge ?_))
  rw [t5]
  have a0 := pbp hμ
  generalize (8 * c + 8) * ((κ + 1) * u) = z at a0 t4 hμ
  have p := Nat.two_pow_pos μ
  have a1 := pbu (L + 3 * μ + 4) a0
  have a2 : 2 ^ L ≤ 2 ^ (L + 3 * μ + 4) := pbp (by omega)
  have a3 : 2 ^ μ + 1 ≤ 2 ^ (1 + μ) := pbs 1 (c := 2) (by omega)
  have a4 := pbu (L + 3 * μ + 4) (pbm a3 (pbm (pbu μ k6) (pbm (show 6 ≤ 2 ^ 3 by decide) (pbl (show u ≤ μ by omega)))))
  exact pbu _ (pbs 2 (c := 4) (x := L + 3 * μ + 4) (by omega))

end BlockCiphers.SecretSBoxes
