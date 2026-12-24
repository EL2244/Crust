import BlockCiphers.LargeSBoxes.Equations.RunBackwards
import BlockCiphers.SecretSBoxes.Notions

/-! Hardness of codebook recovery for the AES-like cipher gives a hard sample system. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (SBox inverseTable tu_inv)
open KeySearch (pbm pbu pbl pbp pbs)
variable {m u : ℕ}

theorem ae_sur {S : SBox u} (h : Function.Injective S) (a : V u) : S (inverseTable S a) = a := by
  obtain ⟨x, rfl⟩ := Finite.injective_iff_surjective.1 h a
  rw [tu_inv h]
theorem ae_inj {S : SBox u} (h : Function.Injective S) : Function.Injective (inverseTable S) := fun a b e =>
  (ae_sur h a).symm.trans ((congrArg S e).trans (ae_sur h b))
theorem ae_cn (a b : V u) : a + b + b = a := funext fun t => (show ∀ a b : F2, a + b + b = a by decide) _ _

abbrev AeR (d u : ℕ) : Type := (Fin 3 → Fin d → Fin d → SBox u) × (Fin 2 → Fin d → LinearLayer d u) × (Fin d → LinearLayer d u)
def AeOk {d : ℕ} (k : AeR d u) : Prop := (∀ r c i, Function.Injective (k.1 r c i)) ∧ (∀ c, EntrywiseInvertible (k.2.1 0 c)) ∧
  ∀ c, (∀ x, mx (k.2.2 c) (mx (k.2.1 1 c) x) = x) ∧ (∀ x, mx (k.2.1 1 c) (mx (k.2.2 c) x) = x) ∧ EntrywiseInvertible (k.2.2 c)
abbrev AeK (m u : ℕ) : Type := {k : AeR (m + 4) u // AeOk k}
abbrev AeB (m u : ℕ) : Type := Bk (m + 4) (m + 4) u
abbrev AeL (m : ℕ) : Type := Fin (m + 4) × Fin (m + 4)
def aeMid (k : AeK m u) (x : AeB m u) : AeB m u := fun c => mx (k.1.2.1 0 c) fun r => k.1.1 0 (c + r) r (x (c + r) r)
def rcS (k : AeK m u) (x : AeB m u) : AeB m u := fun c i => k.1.1 1 (c + i) i (aeMid k x (c + i) i)
def aeE (k : AeK m u) (x : AeB m u) : AeB m u := fun c j => k.1.1 2 c j (mx (k.1.2.1 1 c) (rcS k x c) j)
def aeP (l : AeL m) (x : AeB m u) (v : Rw (m + 4) u) : I2 (m + 1) m → V u :=
  Sum.elim (fun r : Fin (m + 4) => x (l.1 + l.2 + r) r) fun j : Fin (m + 3) => v j.succ
def aeD (m u : ℕ) : TwoSums (AeK m u) (AeB m u) (AeB m u × AeB m u) (AeL m) (m + 1) m u u where
  txt k x := (x, aeE k x)
  cut t l := (aeP l t.1 (t.2 l.1), t.2 l.1 0)
  W k l := Sum.elim (fun (r : Fin (m + 4)) v => blk (k.1.2.1 0 (l.1 + l.2)) l.2 r (k.1.1 0 (l.1 + l.2 + r) r v))
    fun (j : Fin (m + 3)) v => blk (k.1.2.2 l.1) l.2 j.succ (inverseTable (k.1.1 2 l.1 j.succ) v)
  g k l a a' := k.1.1 2 l.1 0 (inverseTable (blk (k.1.2.2 l.1) l.2 0) (k.1.1 1 (l.1 + l.2) l.2 a + a'))

theorem ae_iff (li : LinearLayerStep) (k : AeK m u) (l : AeL m) (x : AeB m u) (v : Rw (m + 4) u) :
    (aeD m u).ψ k (aeP l x v) l = v 0 ↔ rcS k x l.1 l.2 = mx (k.1.2.2 l.1) (fun j => inverseTable (k.1.1 2 l.1 j) (v j)) l.2 := by
  have a : (aeD m u).a k l (aeP l x v) = aeMid k x (l.1 + l.2) l.2 := (li.sum _ _ _).symm
  have e : (aeD m u).ψ k (aeP l x v) l = k.1.1 2 l.1 0 (inverseTable (blk (k.1.2.2 l.1) l.2 0) (rcS k x l.1 l.2 +
      ∑ j : Fin (m + 3), blk (k.1.2.2 l.1) l.2 j.succ (inverseTable (k.1.1 2 l.1 j.succ) (v j.succ)))) := by
    unfold TwoSums.ψ
    rw [a]
    rfl
  have hb := li.inj (k.2.2.2 l.1).2.2 l.2 0
  have hs := k.2.1 2 l.1 0
  rw [li.sum, Fin.sum_univ_succ, e]
  constructor
  · intro h
    rw [← h, tu_inv hs, ae_sur hb, ae_cn]
  · intro h
    rw [h, ae_cn, tu_inv hb, ae_sur hs]

theorem ae_back (k : AeK m u) (x : AeB m u) (c : Fin (m + 4)) :
    rcS k x c = mx (k.1.2.2 c) fun j => inverseTable (k.1.1 2 c j) (aeE k x c j) := by
  have e : (fun j => inverseTable (k.1.1 2 c j) (aeE k x c j)) = mx (k.1.2.1 1 c) (rcS k x c) := funext fun j => tu_inv (k.2.1 2 c j) _
  rw [e, (k.2.2.2 c).1]
theorem ae_val (li : LinearLayerStep) (k : AeK m u) (l : AeL m) (x : AeB m u) : (aeD m u).ψ k (aeP l x (aeE k x l.1)) l = aeE k x l.1 0 :=
  (ae_iff li k l x _).2 (congrFun (ae_back k x l.1) l.2)
theorem ae_uniq (li : LinearLayerStep) (k : AeK m u) (c : Fin (m + 4)) (x : AeB m u) (v : Rw (m + 4) u)
    (h : ∀ i, (aeD m u).ψ k (aeP (c, i) x v) (c, i) = v 0) : v = aeE k x c := by
  have e : rcS k x c = mx (k.1.2.2 c) fun j => inverseTable (k.1.1 2 c j) (v j) := funext fun i => (ae_iff li k (c, i) x v).1 (h i)
  funext j
  unfold aeE
  rw [e, (k.2.2.2 c).2.1, ae_sur (k.2.1 2 c j)]

def aeQ (k : AeK m u) (l : AeL m) (x : AeB m u) (q : AeL m) : V u :=
  if q.1 = l.1 + l.2 then x (l.1 + l.2 + q.2) q.2 else if q.1 = l.1 + q.2 then aeE k x l.1 (if q.2 = 0 then l.2 else q.2) else aeMid k x q.1 q.2
def aeRho (i : Fin (m + 4)) (j : Fin (m + 3)) : Fin (m + 4) := if j.succ = i then 0 else j.succ
theorem ae_rho (i : Fin (m + 4)) (j : Fin (m + 3)) : aeRho i j ≠ i ∧ (if aeRho i j = 0 then i else aeRho i j) = j.succ := by
  have z := Fin.succ_ne_zero j
  unfold aeRho
  by_cases h : j.succ = i
  · rw [ite_eq_left h, ite_eq_left rfl]
    exact ⟨fun e => z (h.trans e.symm), h.symm⟩
  · rw [ite_eq_right h, ite_eq_right z]
    exact ⟨h, rfl⟩
def aeI (l : AeL m) : I2 (m + 1) m → AeL m :=
  Sum.elim (fun r : Fin (m + 4) => (l.1 + l.2, r)) fun j : Fin (m + 3) => (l.1 + aeRho l.2 j, aeRho l.2 j)
theorem ae_ne (l : AeL m) (j : Fin (m + 3)) : l.1 + aeRho l.2 j ≠ l.1 + l.2 := fun e => (ae_rho l.2 j).1 (by grind)
theorem aeI_inj (l : AeL m) : Function.Injective (aeI l) := by
  rintro (a | a) (b | b) e
  · exact congrArg Sum.inl (congrArg Prod.snd e)
  · exact absurd (congrArg Prod.fst e).symm (ae_ne l b)
  · exact absurd (congrArg Prod.fst e) (ae_ne l a)
  · have e2 : aeRho l.2 a = aeRho l.2 b := congrArg Prod.snd e
    have x := (ae_rho l.2 a).2
    rw [e2, (ae_rho l.2 b).2] at x
    exact congrArg Sum.inr (Fin.succ_inj.1 x).symm
theorem aeQ_I (k : AeK m u) (l : AeL m) (x : AeB m u) : (fun i => aeQ k l x (aeI l i)) = aeP l x (aeE k x l.1) := by
  funext i
  rcases i with r | j
  · exact ite_eq_left rfl
  · exact (ite_eq_right (ae_ne l j)).trans ((ite_eq_left rfl).trans (congrArg (aeE k x l.1) (ae_rho l.2 j).2))

theorem aeQ_inj (li : LinearLayerStep) (k : AeK m u) (l : AeL m) : Function.Injective (aeQ k l) := fun x y e => by
  have p : aeP l x (aeE k x l.1) = aeP l y (aeE k y l.1) := by rw [← aeQ_I, ← aeQ_I, e]
  have z : aeE k x l.1 0 = aeE k y l.1 0 := by rw [← ae_val li, ← ae_val li, p]
  have c : aeE k x l.1 = aeE k y l.1 := funext fun j => Fin.cases z (fun j => congrFun p (.inr j)) j
  have s : rcS k x l.1 = rcS k y l.1 := by rw [ae_back, ae_back, c]
  have md (a r : Fin (m + 4)) : aeMid k x a r = aeMid k y a r := by
    by_cases h1 : a = l.1 + l.2
    · have d : (fun r => k.1.1 0 (a + r) r (x (a + r) r)) = fun r => k.1.1 0 (a + r) r (y (a + r) r) :=
        funext fun r => congrArg _ (by rw [h1]; exact congrFun p (.inl r))
      unfold aeMid
      rw [d]
    · by_cases h2 : a = l.1 + r
      · rw [h2]
        exact k.2.1 1 _ _ (congrFun s r)
      · have f := congrFun e (a, r)
        unfold aeQ at f
        rwa [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2] at f
  funext a r
  have iv : ∀ p q : Rw (m + 4) u, mx (k.1.2.1 0 (a - r)) p = mx (k.1.2.1 0 (a - r)) q → p = q := (k.2.2.1 (a - r)).1
  have mm : aeMid k x (a - r) = aeMid k y (a - r) := funext (md (a - r))
  unfold aeMid at mm
  have i := congrFun (iv _ _ mm) r
  have j : x (a - r + r) r = y (a - r + r) r := k.2.1 0 _ _ i
  rwa [show a - r + r = a by grind] at j

theorem ae_uni (li : LinearLayerStep) (k : AeK m u) (l : AeL m) : (law fun x => aeP l x (aeE k x l.1)) = unif _ := by
  have b : law (aeQ k l) = unif _ := law_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨aeQ_inj li k l, by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun (α := AeL m), Fintype.card_prod, pow_mul]⟩)
  exact (law_congr fun x => (aeQ_I k l x).symm).trans ((law_comp b fun f i => f (aeI l i)).trans (law_restrict (aeI_inj l)))

theorem ae_proj {α : Type} [Bits α] (l : AeL m) {x : α → AeB m u} {v : α → Rw (m + 4) u} (hx : IsProj x) (hv : IsProj v) :
    IsProj fun a => aeP l (x a) (v a) := by
  unfold aeP
  exact IsProj.sumElim (by fun_prop) (by fun_prop)

theorem ae_ok (li : LinearLayerStep) {t : ℕ} (h0 : 0 < t) (hu : u ≤ t) (hm : m + 4 ≤ 2 ^ t) : (aeD m u).Valid (8 * t) where
  cK := by
    refine (Fintype.card_subtype_le _).trans ?_
    have c : Fintype.card (V u) = 2 ^ u := by simp
    simp only [Fintype.card_prod, Fintype.card_fun (β := LinearLayer (m + 4) u), Fintype.card_fun (β := Fin (m + 4) → LinearLayer (m + 4) u), li.card,
      Fintype.card_fun (β := SBox u), Fintype.card_fun (β := Fin (m + 4) → SBox u), Fintype.card_fun (β := Fin (m + 4) → Fin (m + 4) → SBox u),
      Fintype.card_fun (β := V u), c, Fintype.card_fin, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    have b1 := pbu (5 * t) (pbm (pbm (pbm (pbl hu) (pbp hu)) hm) hm)
    have b2 := pbm hm (pbl hu)
    have b3 := pbu (5 * t) (pbm (pbm b2 b2) hm)
    rw [pow_two]
    exact pbu _ (pbs 3 (c := 8) (x := 5 * t) (by omega))
  cΛ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact pbu _ (pbm hm hm)
  cw := pbu _ (pbl hu)
  cT := by
    have l : len (V u) = u := by simp
    rw [len_prod, len_fun, len_fun, l, Fintype.card_fin]
    have b := pbm hm (pbm hm (pbl hu))
    exact pbu _ (pbs 1 (c := 2) (x := t + (t + t)) (by omega))
  circ := IsProj.hasCirc (IsProj.pi fun l => IsProj.prodMk (ae_proj l (by fun_prop) (by fun_prop)) (by fun_prop))
  uni := ae_uni li
  val k l x := (ae_val li k l x).symm
  inj k l i _ := by
    rcases i with r | j
    · exact fun a b e => k.2.1 0 _ _ (li.inj (k.2.2.1 _) _ _ e)
    · exact fun a b e => ae_inj (k.2.1 2 _ _) (li.inj (k.2.2.2 _).2.2 _ _ e)

theorem ae_ded (li : LinearLayerStep) (pk : SelectionStep) {M s : ℕ}
    (h : CodebookHardAt (IsAesLike (m + 4) u) M ((m + 4) * (2 ^ (u * (m + 4)) * (3 * ((m + 4) * u) + 3) + 2 ^ (u * (m + 4)) * ((m + 4) * s + 2 * ((m + 4) * u))))) :
    HardToCompute (aeD m u).txt (aeD m u).ψ M s (17 / 32) := fun A hA => by
  obtain ⟨pk, pc, pk1⟩ := pk (Rw (m + 4) u) (Rw (m + 4) u)
  have l : len (V u) = u := by simp
  have c : Fintype.card (V u) = 2 ^ u := by simp
  have l2 : len (Rw (m + 4) u) = (m + 4) * u := by rw [len_fun, l, Fintype.card_fin]
  have c2 : Fintype.card (Rw (m + 4) u) = 2 ^ (u * (m + 4)) := by rw [Fintype.card_fun, c, Fintype.card_fin, ← pow_mul]
  let ts (c : Fin (m + 4)) (w : (Fin M → AeB m u × AeB m u) × AeB m u) (v : Rw (m + 4) u) : F2 :=
    if ((fun i => A (w.1, aeP (c, i) w.2 v) (c, i)) : Rw (m + 4) u) = fun _ => v 0 then 1 else 0
  have t1 (c : Fin (m + 4)) (v : Rw (m + 4) u) : HasCirc (fun w => ts c w v) ((m + 4) * s + 2 * ((m + 4) * u)) := by
    have a := HasCirc.pi_const (δ := fun _ : Fin (m + 4) => V u)
      (f := fun (w : (Fin M → AeB m u × AeB m u) × AeB m u) i => A (w.1, aeP (c, i) w.2 v) (c, i)) fun i =>
      (IsProj.apply (δ := fun _ : AeL m => V u) (c, i)).comp_circ
        (hA.comp_proj (IsProj.prodMk IsProj.id.fst (ae_proj (c, i) IsProj.id.snd (IsProj.const v))))
    have b := HasCirc.eqTest (t := 0) a (IsProj.const (fun _ => v 0 : Rw (m + 4) u)).hasCirc
    rw [l2, Fintype.card_fin] at b
    exact b
  have t2 (c : Fin (m + 4)) := pc.comp ((HasCirc.pi_const (δ := fun _ : Rw (m + 4) u => F2) (f := ts c) (t1 c)).prodMk
    (IsProj.hasCirc (s := 0) (IsProj.const (fun v => v : Rw (m + 4) u → Rw (m + 4) u))))
  have t3 := HasCirc.pi_const (δ := fun _ : Fin (m + 4) => Rw (m + 4) u) (f := fun w c => pk (ts c w, fun v => v)) t2
  rw [l2, c2, Fintype.card_fin] at t3
  obtain ⟨⟨E, S, Mx, hS, hM, rfl⟩, hE⟩ := h _ t3
  choose M' h1 h2 h3 using fun c => li.inv (hM 1 c).1.1
  let k : AeK m u := ⟨(S, Mx, M'), fun r c i a b e => hS r c i a b e, fun c => (hM 0 c).1, fun c => ⟨h1 c, h2 c, h3 c (hM 1 c)⟩⟩
  refine ⟨k, lt_of_le_of_lt (Law.pr_mono _ fun x hx q => ?_) (hE.trans (by norm_num))⟩
  funext c
  obtain ⟨v, hv, e⟩ := pk1 (ts c (fun i => (aeD m u).txt k (x i), q)) (fun v => v) ⟨aeE k q c,
    ite_eq_left (funext fun i => (congrFun (hx _) _).trans (ae_val li k (c, i) q))⟩
  refine e.trans (ae_uniq li k c q v fun i => ?_)
  by_contra n
  rw [show ts c _ v = 0 from ite_eq_right fun f => n ((congrFun (hx _) _).symm.trans (congrFun f i))] at hv
  exact absurd hv (by decide)

theorem aesLikeStep (li : LinearLayerStep) (pk : SelectionStep) (tw : TwoSumsStep) : AesLikeStep := by
  obtain ⟨c, tw⟩ := tw
  refine ⟨8 * c + 8, fun K κ u μ L h6 hK hu hμ P => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 4 := ⟨K - 4, by omega⟩
  have t1 : u ≤ (κ + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have t2 : κ + 1 ≤ (κ + 1) * u := Nat.le_mul_of_pos_right _ hu
  have t3 : (κ + 1 + 1) * u = (κ + 1) * u + u := Nat.succ_mul _ _
  have t4 : (8 * c + 8) * ((κ + 1) * u) = c * (8 * ((κ + 1) * u)) + 8 * ((κ + 1) * u) := by ring
  have t5 : (8 * c + 8) * ((m + 4) * u + μ) = 8 * c * ((m + 4) * u + μ) + 8 * (u * (m + 4)) + 8 * μ := by ring
  have r := tw _ _ _ _ _ _ _ _ (aeD m u) (κ + 1) (8 * ((κ + 1) * u)) ((8 * c + 8) * ((κ + 1) * u)) (2 ^ μ) (2 ^ L)
    (ae_ok li (by omega) t1 (pbu _ hK)) hu (by rw [pow_succ]; omega) (by omega) (by omega) (pbp hμ)
    (ae_ded li pk (HardToCompute.mono P (pbp (by omega)) ?_))
  · rw [show m + 1 + m + 6 = 2 * (m + 4) - 1 by omega] at r
    exact r
  rw [t5]
  have a0 := pbp hμ
  generalize (8 * c + 8) * ((κ + 1) * u) = z at a0 t4 hμ
  generalize u * (m + 4) = y
  have hm := pbu μ hK
  have a1 := pbu (L + μ) a0
  have a2 : 2 ^ L ≤ 2 ^ (L + μ) := pbp (by omega)
  have a3 : 2 ^ L + 2 ^ z ≤ 2 ^ (1 + (L + μ)) := pbs 1 (c := 2) (by omega)
  have a4 := pbu (L + 2 * μ + 1) (pbm hm a3)
  have a5 := pbu (L + 2 * μ + 1) (pbm hm (pbl (show u ≤ μ by omega)))
  have a6 := Nat.two_pow_pos (L + 2 * μ + 1)
  rw [← Nat.mul_add]
  exact pbu _ (pbm hm (pbm (le_refl (2 ^ y)) (pbs 4 (c := 16) (x := L + 2 * μ + 1) (by omega))))

end BlockCiphers.SecretSBoxes
