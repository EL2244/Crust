import BlockCiphers.SecretSBoxes.KeyFromCodebook.Notions
import BlockCiphers.SecretSBoxes.Constructions.Feistel

/-! A circuit computes an equivalent key of the Feistel network from the whole codebook. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (SBox)
open KeySearch (pbm pbu pbl pbp pbs)

theorem sk_pick (pk : SelectionStep) (I A O : Type) [Fintype I] [Bits A] [Faithful A] [Bits O] [Nonempty O] : ∃ Q : (I → A × O) × A → O,
    HasCirc Q (Fintype.card I * (3 * len O + 3) + Fintype.card I * (2 * len A)) ∧ ∀ t a, (∃ i, (t i).1 = a) → ∃ i, (t i).1 = a ∧ Q (t, a) = (t i).2 := by
  obtain ⟨P, hP, pick⟩ := pk I O
  have h := HasCirc.pi_const (δ := fun _ : I => F2) (f := fun (p : (I → A × O) × A) i => if (p.1 i).1 = p.2 then 1 else 0) fun i =>
    HasCirc.eqTest (IsProj.hasCirc (s := 0) (f := fun p : (I → A × O) × A => (p.1 i).1) (by fun_prop)) (IsProj.hasCirc (s := 0) (f := fun p : (I → A × O) × A => p.2) (by fun_prop))
  refine ⟨_, (hP.comp (h.prodMk (IsProj.hasCirc (s := 0) (f := fun (p : (I → A × O) × A) i => (p.1 i).2) (by fun_prop)))).mono (by simp), fun t a ⟨i, hi⟩ => ?_⟩
  obtain ⟨j, hj, e⟩ := pick (fun i => if (t i).1 = a then 1 else 0) (fun i => (t i).2) ⟨i, ite_eq_left hi⟩
  refine ⟨j, ?_, e⟩
  by_contra n
  exact absurd ((ite_eq_right n).symm.trans hj) (show ¬(0 : F2) = 1 by decide)

def sk_F {n u : ℕ} (M : LinearLayer n u) (S T : Fin n → SBox u) (x : Rw n u) : Rw n u := bx T (mx M (bx S x))

theorem sk_one (li : LinearLayerStep) (pk : SelectionStep) (co : OneLayerStep) : ∃ c, ∀ (n u : ℕ) (M : LinearLayer n u), 2 ≤ n → 0 < u → EntrywiseInvertible M → ∃ C : (Rw n u → Rw n u) → Fin 2 → Fin n → SBox u,
    HasCirc C (2 ^ (c * (n * u))) ∧ ∀ S T : Fin n → SBox u, (∀ i, Function.Injective (S i)) → (∀ i, Function.Injective (T i)) →
      (∀ b i, Function.Injective (C (sk_F M S T) b i)) ∧ sk_F M (C (sk_F M S T) 0) (C (sk_F M S T) 1) = sk_F M S T := by
  obtain ⟨c, co⟩ := co
  refine ⟨c + 10, fun n u M hn u0 hM => ?_⟩
  obtain ⟨B, hB, col⟩ := co n u M hn u0 hM
  obtain ⟨Q, hQ, pick⟩ := sk_pick pk (Rw n u) (V u) (V u)
  have cV : Fintype.card (V u) = 2 ^ u := by simp
  have lV : len (V u) = u := by simp
  have cR : Fintype.card (Rw n u) = 2 ^ (n * u) := by rw [Nat.mul_comm, pow_mul]; simp
  let r : (Rw n u → Rw n u) → Fin n × Rw n u × Rw n u → F2 := fun G q => (if G q.2.1 q.1 = G q.2.2 q.1 then 1 else 0) + 1
  have hr := HasCirc.pi_const (δ := fun _ : Fin n × Rw n u × Rw n u => F2) (f := r) fun q =>
    (HasCirc.eqTest (IsProj.hasCirc (s := 0) (f := fun G : Rw n u → Rw n u => G q.2.1 q.1) (by fun_prop))
      (IsProj.hasCirc (s := 0) (f := fun G : Rw n u → Rw n u => G q.2.2 q.1) (by fun_prop))).op (· + ·) ((IsProj.const (1 : F2)).hasCirc (s := 0))
  let β := (Rw n u → Rw n u) × (Fin n → SBox u)
  let tb : β → Fin n → SBox u := fun p l v => Q (fun x => (mx M (bx p.2 x) l, p.1 x l), v)
  have htb := HasCirc.pi_const (δ := fun _ : Fin n => SBox u) (f := tb) fun l => HasCirc.pi_const (δ := fun _ : V u => V u) (f := fun p => tb p l) fun v =>
    hQ.comp ((HasCirc.pi_const (δ := fun _ : Rw n u => V u × V u) (f := fun (p : β) x => (mx M (bx p.2 x) l, p.1 x l)) fun x =>
      ((IsProj.apply (δ := fun _ : Fin n => V u) l).comp_circ ((li.circ M).comp_proj (f := fun p : β => bx p.2 x) (by unfold bx β; fun_prop))).prodMk
        (IsProj.hasCirc (s := 0) (f := fun p : β => p.1 x l) (by unfold β; fun_prop))).prodMk ((IsProj.const v).hasCirc (s := 0)))
  have pj : IsProj fun (p : β × (Fin n → SBox u)) (b : Fin 2) => if b = 0 then p.1.2 else p.2 := by unfold β; fun_prop
  have all := (hB.comp hr).share (htb.share (pj.hasCirc (s := 0)))
  rw [Fintype.card_prod, Fintype.card_prod, cR, cV, lV, Fintype.card_fin] at all
  refine ⟨_, all.mono ?_, fun S T hS hT => ?_⟩
  · have t1 : n ≤ n * u := Nat.le_mul_of_pos_right _ u0
    have t2 : u ≤ n * u := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.add_mul, pow_two]
    generalize n * u = t at *
    generalize c * t = g
    have p0 := Nat.two_pow_pos t
    have a0 := pbl t2
    have tt := le_refl (2 ^ t)
    have a1 : 0 + 0 + 2 * u + 0 + 1 ≤ 2 ^ (2 + t) := pbs 2 (c := 3) (by omega)
    have a2 := pbu (g + 8 * t) (pbm (pbm (pbl t1) (pbm tt tt)) a1)
    have a3 := pbu (3 * t + 3) (pbm tt (show 3 * u + 3 ≤ 2 ^ (3 + t) from pbs 3 (c := 6) (by omega)))
    have a4 := pbu (3 * t + 3) (pbm tt (show 2 * u ≤ 2 ^ (1 + t) from pbs 1 (c := 2) (by omega)))
    have a5 := pbm (pbl (le_refl t)) (pbl (le_refl t))
    have a6 := pbu (3 * t + 3) (pbm tt (show 2 * (t * t) + 0 ≤ 2 ^ (1 + (t + t)) from pbs 1 (c := 2) (by omega)))
    have a7 : 2 ^ t * (3 * u + 3) + 2 ^ t * (2 * u) + (2 ^ t * (2 * (t * t) + 0) + 0) ≤ 2 ^ (2 + (3 * t + 3)) := pbs 2 (c := 3) (by omega)
    have a8 := pbu (g + 8 * t) (pbm (pbl t1) (pbm (pbp t2) a7))
    have a9 := pbu (g + 8 * t) (le_refl (2 ^ g))
    exact pbu _ (pbs 2 (c := 3) (x := g + 8 * t) (by omega))
  · have er : r (sk_F M S T) = rel M S := funext fun q => by
      show (if T q.1 (mx M (bx S q.2.1) q.1) = T q.1 (mx M (bx S q.2.2) q.1) then (1 : F2) else 0) + 1 = if _ then 0 else 1
      by_cases h : mx M (bx S q.2.1) q.1 = mx M (bx S q.2.2) q.1
      · rw [ite_eq_left h, ite_eq_left (congrArg _ h)]; decide
      · rw [ite_eq_right h, ite_eq_right fun e => h (hT _ e)]; decide
    simp only [er]
    obtain ⟨i1, γ, hγ, e⟩ := col S hS
    have e1 (x : Rw n u) (l : Fin n) : tb (sk_F M S T, B (rel M S)) l (mx M (bx (B (rel M S)) x) l) = sk_F M S T x l := by
      obtain ⟨y, hy, q⟩ := pick (fun x => (mx M (bx (B (rel M S)) x) l, sk_F M S T x l)) _ ⟨x, rfl⟩
      exact q.trans (congrArg (T l) (hγ l ((e y l).symm.trans (hy.trans (e x l)))))
    have sj : Function.Surjective fun x => mx M (bx (B (rel M S)) x) := Finite.injective_iff_surjective.1 fun x y h =>
      funext fun j => i1 j (congrFun (hM.1 _ _ h) j)
    refine ⟨fun b => match b with | 0 => i1 | 1 => fun l v w h => ?_, funext fun x => funext fun l => e1 x l⟩
    obtain ⟨x, hx⟩ := sj fun _ => v
    obtain ⟨y, hy⟩ := sj fun _ => w
    have a : mx M (bx (B (rel M S)) x) l = v := congrFun hx l
    have b : mx M (bx (B (rel M S)) y) l = w := congrFun hy l
    rw [← a, ← b] at h ⊢
    rw [e, e]
    exact congrArg (γ l) (hT l ((e1 x l).symm.trans (h.trans (e1 y l))))

def sk_p {n u : ℕ} (a b : Rw n u) : Bk 2 n u := fun i => if i = 0 then a else b
theorem sk_z {n u : ℕ} (a b c d : Rw n u) : a + (b + d) + (c + d) = a + b + c :=
  funext fun _ => funext fun _ => (show ∀ a b c d : F2, a + (b + d) + (c + d) = a + b + c by decide) _ _ _ _
theorem sk_w {n u : ℕ} (a b : Rw n u) : a + b + a = 0 + b := funext fun _ => funext fun _ => (show ∀ a b : F2, a + b + a = 0 + b by decide) _ _
theorem sk_v {n u : ℕ} (a b c : Rw n u) : a + (a + b + c) = c + b := funext fun _ => funext fun _ => (show ∀ a b c : F2, a + (a + b + c) = c + b by decide) _ _ _

theorem feistelKeyStep (li : LinearLayerStep) (pk : SelectionStep) (co : OneLayerStep) : FeistelKeyStep := by
  obtain ⟨c, one⟩ := sk_one li pk co
  refine ⟨c + 8, fun n u M hn u0 hM => ?_⟩
  choose C hC cor using fun r => one n u (M r) hn u0 (hM r)
  obtain ⟨Q, hQ, pick⟩ := sk_pick pk (Rw n u) (Rw n u) (Rw n u)
  have lR : len (Rw n u) = n * u := by simp
  have cR : Fintype.card (Rw n u) = 2 ^ (n * u) := by rw [Nat.mul_comm, pow_mul]; simp
  let α := Bk 2 n u → Bk 2 n u
  let G0 : α → Rw n u → Rw n u := fun E b => Q (fun a => (b + E (sk_p a b) 0, a), E (sk_p 0 0) 0)
  let G1 : α → Rw n u → Rw n u := fun E a => E (sk_p a 0) 0
  let G2 : α → Rw n u → Rw n u := fun E b => Q (fun a => (E (sk_p a 0) 0, a + E (sk_p a 0) 1), b)
  have pr (x : Bk 2 n u) (i : Fin 2) : HasCirc (fun E : α => E x i) 0 := IsProj.hasCirc (by fun_prop)
  have cs (x : Rw n u) : HasCirc (fun _ : α => x) 0 := (IsProj.const x).hasCirc
  have h0 := HasCirc.pi_const (δ := fun _ : Rw n u => Rw n u) (f := G0) fun b => hQ.comp
    ((HasCirc.pi_const (δ := fun _ : Rw n u => Rw n u × Rw n u) (f := fun (E : α) a => (b + E (sk_p a b) 0, a)) fun a => ((cs b).add (pr _ _)).prodMk (cs a)).prodMk (pr _ _))
  have h1 := HasCirc.pi_const (δ := fun _ : Rw n u => Rw n u) (f := G1) fun a => pr _ _
  have h2 := HasCirc.pi_const (δ := fun _ : Rw n u => Rw n u) (f := G2) fun b => hQ.comp
    ((HasCirc.pi_const (δ := fun _ : Rw n u => Rw n u × Rw n u) (f := fun (E : α) a => (E (sk_p a 0) 0, a + E (sk_p a 0) 1)) fun a => (pr _ _).prodMk ((cs a).add (pr _ _))).prodMk (cs b))
  rw [cR, lR] at h0 h2
  have t1 : n ≤ n * u := Nat.le_mul_of_pos_right _ u0
  have p0 := Nat.two_pow_pos (n * u)
  have a0 := pbl (le_refl (n * u))
  have tt := le_refl (2 ^ (n * u))
  have a1 := pbu (6 * (n * u)) (pbm tt (pbm tt (show 6 * (n * u) + 3 ≤ 2 ^ (4 + n * u) from pbs 4 (c := 9) (by omega))))
  let G : Fin 3 → α → Rw n u → Rw n u := fun r => if r = 0 then G0 else if r = 1 then G1 else G2
  have hG (r : Fin 3) : HasCirc (G r) (2 ^ (6 * (n * u))) := match r with
    | 0 => h0.mono (le_trans (le_of_eq (by ring)) a1)
    | 1 => h1.mono (Nat.zero_le _)
    | 2 => h2.mono (le_trans (le_of_eq (by ring)) a1)
  have all := HasCirc.pi_const (δ := fun _ : Fin 3 => Fin 2 → Fin n → SBox u) (f := fun (E : α) r => C r (G r E)) fun r => (hC r).comp (hG r)
  rw [Fintype.card_fin] at all
  refine ⟨_, all.mono ?_, fun S hS => ?_⟩
  · have t3 : (c + 8) * (n * u) ≤ (c + 8) * (n * n * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))
    rw [Nat.add_mul c 8 (n * u)] at t3
    have a2 := pbu (c * (n * u) + 6 * (n * u)) (le_refl (2 ^ (c * (n * u))))
    have a3 := pbu (c * (n * u) + 6 * (n * u)) (le_refl (2 ^ (6 * (n * u))))
    exact pbu _ (pbs 3 (c := 6) (x := c * (n * u) + 6 * (n * u)) (by omega))
  · let k : sp_K0 n u := (fun r => S r 0, fun r => S r 1, M)
    have ok : sp_ok k := fun r => ⟨fun i a b e => hS r 0 i e, fun i a b e => hS r 1 i e, hM r⟩
    let d := sp_F k 0 0
    have f0 (a b : Rw n u) : sp_E k (sk_p a b) 0 = b + sp_F k 1 (a + sp_F k 0 b) := sp_E0 _ _
    have f1 (a b : Rw n u) : sp_E k (sk_p a b) 1 = a + sp_F k 0 b + sp_F k 2 (sp_E k (sk_p a b) 0) := sp_E1 _ _
    have g0 (b : Rw n u) : G0 (sp_E k) b = sp_F k 0 b + d := by
      obtain ⟨a, ha, q⟩ := pick (fun a => (b + sp_E k (sk_p a b) 0, a)) (sp_E k (sk_p 0 0) 0) ⟨sp_F k 0 b + d, by
        show b + sp_E k _ 0 = _
        rw [f0, f0, sp_x, sk_w, zero_add (sp_F k 1 _)]⟩
      replace ha : b + sp_E k (sk_p a b) 0 = sp_E k (sk_p 0 0) 0 := ha
      rw [f0, f0, sp_x, zero_add (sp_F k 1 _), ← sk_w (sp_F k 0 b)] at ha
      exact q.trans (add_right_cancel (sp_inj ok 1 ha))
    have g1 (a : Rw n u) : G1 (sp_E k) a = sp_F k 1 (a + d) := (f0 a 0).trans (zero_add _)
    have g2 (b : Rw n u) : G2 (sp_E k) b = sp_F k 2 b + d := by
      obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 (sp_inj ok 1) b
      obtain ⟨a, ha, q⟩ := pick (fun a => (sp_E k (sk_p a 0) 0, a + sp_E k (sk_p a 0) 1)) b ⟨d + y, (g1 _).trans (by rw [sk_w, zero_add, hy])⟩
      replace ha : sp_E k (sk_p a 0) 0 = b := ha
      refine q.trans ?_
      show a + sp_E k (sk_p a 0) 1 = _
      rw [f1, ha, sk_v]
    have sh (r : Fin 3) : ∃ S' T' : Fin n → SBox u, (∀ i, Function.Injective (S' i)) ∧ (∀ i, Function.Injective (T' i)) ∧ G r (sp_E k) = sk_F (M r) S' T' := match r with
      | 0 => ⟨S 0 0, fun i v => S 0 1 i v + d i, hS 0 0, fun i a b e => hS 0 1 i (add_right_cancel e), funext g0⟩
      | 1 => ⟨fun i v => S 1 0 i (v + d i), S 1 1, fun i a b e => add_right_cancel (hS 1 0 i e), hS 1 1, funext g1⟩
      | 2 => ⟨S 2 0, fun i v => S 2 1 i v + d i, hS 2 0, fun i a b e => hS 2 1 i (add_right_cancel e), funext g2⟩
    let k' : sp_K0 n u := (fun r => C r (G r (sp_E k)) 0, fun r => C r (G r (sp_E k)) 1, M)
    have fin (r : Fin 3) : (∀ b i, Function.Injective (C r (G r (sp_E k)) b i)) ∧ sp_F k' r = G r (sp_E k) := by
      obtain ⟨S', T', x, y, e⟩ := sh r
      have q := cor r S' T' x y
      rw [← e] at q
      exact q
    refine ⟨fun r => (fin r).1, ?_⟩
    show sp_E k' = sp_E k
    have e0 (b : Rw n u) : sp_F k' 0 b = _ := (congrFun (fin 0).2 b).trans (g0 b)
    have e1 (b : Rw n u) : sp_F k' 1 b = _ := (congrFun (fin 1).2 b).trans (g1 b)
    have e2 (b : Rw n u) : sp_F k' 2 b = _ := (congrFun (fin 2).2 b).trans (g2 b)
    funext x
    have z : sp_E k' x 0 = sp_E k x 0 := by rw [sp_E0, sp_E0, e0, e1, sp_y]
    refine sp_two z ?_
    rw [sp_E1, sp_E1, z, e0, e2, sk_z]

end BlockCiphers.SecretSBoxes
