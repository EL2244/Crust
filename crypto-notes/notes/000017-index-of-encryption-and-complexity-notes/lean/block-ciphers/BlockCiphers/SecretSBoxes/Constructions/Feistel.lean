import BlockCiphers.SecretSBoxes.Constructions.FeistelRound

/-! Hardness of codebook recovery for the Feistel network gives a hard sample system. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (SBox)
open KeySearch (pbm pbu pbl pbp pbs)

variable {K u : ℕ}
abbrev sp_K0 (K u : ℕ) : Type := (Fin 3 → Fin K → SBox u) × (Fin 3 → Fin K → SBox u) × (Fin 3 → LinearLayer K u)
def sp_ok (k : sp_K0 K u) : Prop := ∀ r, AllPermutations (k.1 r) ∧ AllPermutations (k.2.1 r) ∧ EntrywiseInvertible (k.2.2 r)
def sp_F (k : sp_K0 K u) (r : Fin 3) (x : Rw K u) : Rw K u := fun l => k.2.1 r l (mx (k.2.2 r) (fun j => k.1 r j (x j)) l)
def sp_E (k : sp_K0 K u) (x : Bk 2 K u) : Bk 2 K u := feistel k.1 k.2.1 k.2.2 x
theorem sp_fold {α : Type} (f : α → Fin 3 → α) (x : α) : Fin.foldl 3 f x = f (f (f x 0) 1) 2 := by
  rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
  rfl
def sp_R (k : sp_K0 K u) (x : Bk 2 K u) (r : Fin 3) : Bk 2 K u := fun b => if b = 0 then x 1 else x 0 + sp_F k r (x 1)
theorem sp_ER (k : sp_K0 K u) (x : Bk 2 K u) : sp_E k x = sp_R k (sp_R k (sp_R k x 0) 1) 2 := sp_fold (sp_R k) x
theorem sp_E0 (k : sp_K0 K u) (x : Bk 2 K u) : sp_E k x 0 = x 1 + sp_F k 1 (x 0 + sp_F k 0 (x 1)) := by
  rw [sp_ER]; rfl
theorem sp_E1 (k : sp_K0 K u) (x : Bk 2 K u) : sp_E k x 1 = x 0 + sp_F k 0 (x 1) + sp_F k 2 (sp_E k x 0) := by
  rw [sp_ER]; rfl
theorem sp_inj {k : sp_K0 K u} (h : sp_ok k) (r : Fin 3) : Function.Injective (sp_F k r) := fun x y e =>
  funext fun j => (h r).1 j _ _ (congrFun ((h r).2.2.1 _ _ (funext fun l => (h r).2.1 l _ _ (congrFun e l))) j)
theorem sp_two {x y : Bk 2 K u} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := funext fun b => match b with
  | 0 => h0
  | 1 => h1
theorem sp_x (a b : Rw K u) : a + (a + b) = b := funext fun _ => funext fun _ => (show ∀ a b : F2, a + (a + b) = b by decide) _ _
theorem sp_y (a b c : Rw K u) : a + (b + c) + c = a + b := funext fun _ => funext fun _ => (show ∀ a b c : F2, a + (b + c) + c = a + b by decide) _ _ _
theorem sp_law1 (G : Rw K u → Rw K u) : (law fun x : Bk 2 K u => x 0 + G (x 1)) = unif _ := by
  refine law_fst_of_bijective (e := fun x : Bk 2 K u => (x 0 + G (x 1), x 1)) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩)
  · have e1 : x 1 = y 1 := congrArg Prod.snd e
    have e0 : x 0 + G (x 1) = y 0 + G (y 1) := congrArg Prod.fst e
    rw [e1] at e0
    exact sp_two (add_right_cancel e0) e1
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_two]
theorem sp_law2 {k : sp_K0 K u} (h : sp_ok k) : (law fun x : Bk 2 K u => Sum.elim (x 1) (sp_E k x 0)) = unif (Fin K ⊕ Fin K → V u) := by
  refine law_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩)
  · have e1 : x 1 = y 1 := funext fun i => congrFun e (.inl i)
    have e0 : sp_E k x 0 = sp_E k y 0 := funext fun i => congrFun e (.inr i)
    rw [sp_E0, sp_E0, e1] at e0
    exact sp_two (add_right_cancel (sp_inj h 1 (add_left_cancel e0))) e1
  · rw [Fintype.card_fun, Fintype.card_fun (α := Fin K), Fintype.card_fun (α := Fin K ⊕ Fin K), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_two, pow_add]

def sp_two' (n u : ℕ) : TwoSums {k : sp_K0 (n + 3) u // sp_ok k} (Bk 2 (n + 3) u) (Bk 2 (n + 3) u × Bk 2 (n + 3) u) (Fin (n + 3)) n n u u :=
  ⟨fun k x => (x, sp_E k.1 x), fun t l => (Sum.elim (t.1 1) (t.2 0), t.1 0 l + t.2 1 l),
   fun k l i v => i.elim (fun j => blk (k.1.2.2 0) l j (k.1.1 0 j v)) fun j => blk (k.1.2.2 2) l j (k.1.1 2 j v), fun k l a a' => k.1.2.1 0 l a + k.1.2.1 2 l a'⟩
theorem sp_psi (li : LinearLayerStep) {n : ℕ} (k : {k : sp_K0 (n + 3) u // sp_ok k}) (a b : Rw (n + 3) u) :
    (sp_two' n u).ψ k (Sum.elim a b) = sp_F k.1 0 a + sp_F k.1 2 b := by
  funext l
  show _ = k.1.2.1 0 l _ + k.1.2.1 2 l _
  rw [li.sum, li.sum]
  rfl

theorem sp_Ok (li : LinearLayerStep) {n t : ℕ} (t0 : 0 < t) (hu : u ≤ t) (hK : n + 3 ≤ 2 ^ t) : (sp_two' n u).Valid (8 * t) := by
  have lV : len (V u) = u := by simp
  have a1 := pbm hK (pbl hu)
  refine ⟨?_, by rw [Fintype.card_fin]; exact pbu _ hK, pbu _ (pbl hu), ?_, ?_, fun k _ => sp_law2 k.2, fun k l x => ?_, fun k l i _ => ?_⟩
  · refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
    have c1 : Fintype.card (Fin 3 → Fin (n + 3) → SBox u) = 2 ^ (u * 2 ^ u * (n + 3) * 3) := by
      rw [pow_mul, pow_mul, pow_mul]; simp
    rw [Fintype.card_prod, Fintype.card_prod, c1, Fintype.card_fun, li.card, Fintype.card_fin, ← pow_mul, ← pow_add, ← pow_add]
    have a2 := pbu (4 * t) (pbm a1 a1)
    have a3 := pbu (4 * t) (pbm (pbm (pbl hu) (pbp hu)) hK)
    rw [pow_two]
    exact pbp (pbu _ (pbs 4 (c := 9) (x := 4 * t) (by omega)))
  · simp only [len_prod, len_fun, Fintype.card_fin, len_F2, Nat.mul_one]
    exact pbu _ (pbs 2 (c := 4) (x := t + t) (by omega))
  · have h := HasCirc.pi_const (δ := fun _ : Fin (n + 3) => (I2 n n → V u) × V u) (f := (sp_two' n u).cut) fun l =>
      (IsProj.hasCirc (s := 0) (f := fun t : Bk 2 (n + 3) u × Bk 2 (n + 3) u => Sum.elim (t.1 1) (t.2 0)) (by fun_prop)).prodMk
        ((IsProj.hasCirc (s := 0) (f := fun t : Bk 2 (n + 3) u × Bk 2 (n + 3) u => t.1 0 l) (by fun_prop)).add
          (IsProj.hasCirc (s := 0) (f := fun t : Bk 2 (n + 3) u × Bk 2 (n + 3) u => t.2 1 l) (by fun_prop)))
    rw [lV, Fintype.card_fin] at h
    exact h.mono (by simpa using pbu (8 * t) a1)
  · show (x 0 + sp_E k.1 x 1) l = (sp_two' n u).ψ k (Sum.elim (x 1) (sp_E k.1 x 0)) l
    rw [sp_psi li, sp_E1, add_assoc, sp_x]
  · cases i with
    | inl j => exact fun a b e => (k.2 0).1 j _ _ (li.inj (k.2 0).2.2 l j e)
    | inr j => exact fun a b e => (k.2 2).1 j _ _ (li.inj (k.2 2).2.2 l j e)

theorem sp_ded (li : LinearLayerStep) {n m M s g : ℕ} (hm : m ≤ M) {Z : (Fin m → Rw (n + 3) u × Rw (n + 3) u) × Rw (n + 3) u → Rw (n + 3) u} (hZ : HasCirc Z g)
    (lrn : ∀ (W : Fin (n + 3) → Fin (n + 3) → SBox u) (T : Fin (n + 3) → SBox u), (∀ l j, Function.Injective (W l j)) → (∀ l, Function.Injective (T l)) →
      ((unif (Fin m → Rw (n + 3) u)).pr fun x => ¬∀ q, Z (fun i => (x i, sp_f W T (x i)), q) = sp_f W T q) ≤ 1 / 32)
    (H : CodebookHardAt (IsFeistel (n + 3) u) M (g + (m + 2) * (s + 2 * ((n + 3) * u)))) : HardToCompute (sp_two' n u).txt (sp_two' n u).ψ M s (17 / 32) := fun A hA => by
  have lR : len (Rw (n + 3) u) = (n + 3) * u := by simp
  let β := (Fin M → Bk 2 (n + 3) u × Bk 2 (n + 3) u) × Bk 2 (n + 3) u
  let ap : β × Rw (n + 3) u → Rw (n + 3) u := fun b => b.1.2 0 + A (b.1.1, Sum.elim (b.1.2 1) b.2)
  have hap : HasCirc ap (0 + s + (n + 3) * u) := lR ▸ (IsProj.hasCirc (s := 0) (f := fun b : β × Rw (n + 3) u => b.1.2 0) (by unfold β; fun_prop)).add
    (hA.comp_proj (f := fun b : β × Rw (n + 3) u => (b.1.1, Sum.elim (b.1.2 1) b.2)) (by unfold β; fun_prop))
  let j := Fin.castLE hm
  let dt : β → Fin m → Rw (n + 3) u × Rw (n + 3) u := fun b i => (ap ((b.1, (b.1 (j i)).1), 0), (b.1 (j i)).1 1 + (b.1 (j i)).2 0)
  have hdt := HasCirc.pi_const (δ := fun _ : Fin m => Rw (n + 3) u × Rw (n + 3) u) (f := dt) fun i =>
    (hap.comp_proj (f := fun b : β => ((b.1, (b.1 (j i)).1), 0)) (by unfold β; fun_prop)).prodMk
      ((IsProj.hasCirc (s := 0) (f := fun b : β => (b.1 (j i)).1 1) (by unfold β; fun_prop)).add (IsProj.hasCirc (s := 0) (f := fun b : β => (b.1 (j i)).2 0) (by unfold β; fun_prop)))
  have h3 := (IsProj.hasCirc (s := 0) (f := fun b : β => b.2 1) (by unfold β; fun_prop)).add
    (hZ.comp (hdt.prodMk (hap.comp_proj (f := fun b : β => (b, 0)) (by fun_prop))))
  have pj : IsProj fun (p : (β × Rw (n + 3) u) × Rw (n + 3) u) (b : Fin 2) => if b = 0 then p.1.2 else p.2 := by fun_prop
  have h4 := h3.share (hap.share (pj.hasCirc (s := 0)))
  rw [lR, Fintype.card_fin] at h4
  obtain ⟨⟨E, S, T, L, ok, rfl⟩, w⟩ := H _ (h4.mono (by
    rw [Nat.add_mul m 2, show 0 + s + (n + 3) * u + (0 + 0 + (n + 3) * u) = s + 2 * ((n + 3) * u) by omega]; omega))
  let k : {k : sp_K0 (n + 3) u // sp_ok k} := ⟨(S, T, L), ok⟩
  refine ⟨k, ?_⟩
  let d := sp_F k.1 2 0
  let W : Fin (n + 3) → Fin (n + 3) → SBox u := fun l i v => blk (L 1) l i (k.1.1 1 i (v + d i))
  have ef (x : Rw (n + 3) u) : sp_f W (k.1.2.1 1) x = sp_F k.1 1 (x + d) := funext fun l => congrArg (k.1.2.1 1 l) (li.sum _ _ _).symm
  have b := lrn W (k.1.2.1 1) (fun l i a b e => add_right_cancel ((ok 1).1 i _ _ (li.inj (ok 1).2.2 l i e))) fun l a b e => (ok 1).2.1 l _ _ e
  rw [← law_pi_unif (K := fun _ : Fin m => Bk 2 (n + 3) u) fun _ => sp_law1 fun a => sp_F k.1 0 a + d, pr_law,
    ← SampleTests.so_restrict (Ω := Bk 2 (n + 3) u) (Fin.castLE_injective hm), pr_law] at b
  refine lt_of_le_of_lt (le_trans (Law.pr_mono _ fun x hx => ?_) (Law.pr_or_le _ _ _)) (lt_of_lt_of_le (add_lt_add_of_lt_of_le w b) (by norm_num))
  refine or_iff_not_imp_right.2 fun gd q => ?_
  replace gd := not_not.1 gd
  have e1 (y : Bk 2 (n + 3) u) (r : Rw (n + 3) u) : ap ((fun i => (x i, sp_E k.1 (x i)), y), r) = y 0 + (sp_F k.1 0 (y 1) + sp_F k.1 2 r) :=
    congrArg (y 0 + ·) ((hx _).trans (sp_psi li k _ _))
  have e2 : dt (fun i => (x i, sp_E k.1 (x i)), q) = fun i => (x (j i) 0 + (sp_F k.1 0 (x (j i) 1) + d), sp_f W (k.1.2.1 1) (x (j i) 0 + (sp_F k.1 0 (x (j i) 1) + d))) :=
    funext fun i => Prod.ext (e1 _ _) (by
      show x (j i) 1 + sp_E k.1 (x (j i)) 0 = sp_f W _ _
      rw [ef, sp_y, sp_E0, sp_x])
  have e3 : q 1 + Z (dt (fun i => (x i, sp_E k.1 (x i)), q), ap ((fun i => (x i, sp_E k.1 (x i)), q), 0)) = sp_E k.1 q 0 := by
    rw [e2, gd, e1, ef, sp_y, sp_E0]
  refine sp_two (y := sp_E k.1 q) e3 ?_
  show ap ((fun i => (x i, sp_E k.1 (x i)), q), q 1 + Z (dt (fun i => (x i, sp_E k.1 (x i)), q), ap ((fun i => (x i, sp_E k.1 (x i)), q), 0))) = _
  rw [e3, e1, sp_E1, add_assoc]

theorem feistelStep (li : LinearLayerStep) (hi : HittingStep) (pk : SelectionStep) (so : LinearSystemStep) (re : RelationStep) (tw : TwoSumsStep) : FeistelStep := by
  obtain ⟨c1, ln⟩ := sp_learn hi pk so re
  obtain ⟨c2, tw⟩ := tw
  refine ⟨2 * c1 + 8 * c2 + 8, fun K κ u μ L K6 hK u0 hμ H => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 3 := ⟨K - 3, by omega⟩
  have e0 : (κ + 1 + 1) * u = (κ + 1) * u + u := by ring
  have t1 : κ + 1 ≤ (κ + 1) * u := Nat.le_mul_of_pos_right _ u0
  have t2 : u ≤ (κ + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  generalize (κ + 1) * u = t at *
  have e1 : (2 * c1 + 8 * c2 + 8) * t = 2 * (c1 * t) + c2 * (8 * t) + 8 * t := by ring
  have t3 : c1 ≤ c1 * t := Nat.le_mul_of_pos_right _ (by omega)
  have hK' := pbu t hK
  obtain ⟨m, hm, Z, hZ, lrn⟩ := ln (n + 3) u t (by omega) t2 hK'
  have m0 := pbu μ hm
  have t4 : 8 * μ ≤ (2 * c1 + 8 * c2 + 8) * ((n + 3) * u + μ) := Nat.mul_le_mul (by omega) (by omega)
  have r := tw _ _ _ _ n n u u (sp_two' n u) (κ + 1) (8 * t) ((2 * c1 + 8 * c2 + 8) * t) (2 ^ μ) (2 ^ L) (sp_Ok li (by omega) t2 hK') u0
    (by rw [pow_succ]; omega) (by omega) (by omega) (pbp hμ) (sp_ded li m0 hZ lrn (HardToCompute.mono H (pbp (by omega)) (by
      have p0 := Nat.two_pow_pos μ
      have a1 : m + 2 ≤ 2 ^ (2 + μ) := pbs 2 (c := 3) (by omega)
      have a2 := pbu (L + μ) (le_refl (2 ^ L))
      have a3 := pbu (L + μ) (pbp hμ)
      have a4 := pbu (L + μ) (pbm hK' (pbl t2))
      have a5 : 2 ^ L + 2 ^ ((2 * c1 + 8 * c2 + 8) * t) + 2 * ((n + 3) * u) ≤ 2 ^ (2 + (L + μ)) := pbs 2 (c := 4) (by omega)
      have a6 := pbu (L + 2 * μ + 4) (pbm a1 a5)
      have a7 := pbu (L + 2 * μ + 4) (le_refl (2 ^ (c1 * t + c1)))
      exact pbu _ (pbs 1 (c := 2) (x := L + 2 * μ + 4) (by omega)))))
  show HardSampleSystemAt (2 * (n + 3)) _ _ _
  rwa [show 2 * (n + 3) = n + n + 6 by omega]

end BlockCiphers.SecretSBoxes
