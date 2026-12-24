import TowerZeroKnowledge.ProverTrees
/-! The honest rounds R(m, d), Q2, Q1 and the top coins: they follow the verifier (fol), keep a true claim true (post), and their words fix their pads (sy). -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {K Msg Cell α β : Type} [Field K] [Fintype K] [CharP K 2]
def PT.sendK (n : ℕ) (h : ℕ → K) (k : (ℕ → K) → PT K Cell α) : PT K Cell α := .send (vec n h) (k (trunc n h))
theorem vec_getD (n) (h : ℕ → K) : (fun i => (vec n h).getD i 0) = trunc n h := funext fun i => by unfold trunc vec; split_ifs with x <;> simp [List.getD, x]
@[simp] theorem vec_len (n) (h : ℕ → K) : (vec n h).length = n := by simp [vec]
theorem vec_inj {n} {h g : ℕ → K} (e : vec n h = vec n g) : ∀ i < n, h i = g i := fun i l => by
  have := congrFun ((vec_getD n h).symm.trans (e ▸ vec_getD n g)) i; simpa [trunc, l] using this
theorem vec_tr {n} {h g : ℕ → K} (e : vec n h = vec n g) : trunc n h = trunc n g := (vec_getD n h).symm.trans (e ▸ vec_getD n g)
theorem dot_tr (n) (c h : ℕ → K) : dot n c (trunc n h) = dot n c h := sum_congr rfl fun i m => by rw [trunc, if_pos (mem_range.mp m)]
theorem sendK_bind (n h) (k : (ℕ → K) → PT K Cell α) (g : α → PT K Cell β) : (sendK n h k).bind g = sendK n h fun x => (k x).bind g := rfl
variable {enc : List K → Msg} {dK : Msg → ℕ → K}
theorem PT.Fol.sendK (hd : ∀ m, dK (enc m) = (m.getD · 0)) {φ : β → α → Prop} {n l h k} {k' : Msg → IP Msg Cell α} (e : l = 2 * n)
    (s : ∀ M, dK M = trunc n h → Fol enc φ (k (dK M)) (k' M)) : Fol enc φ (sendK n h k) (.send l k') :=
  .send (by simpa using e) (by have t := (hd _).trans (vec_getD n h); have := s _ t; rwa [t] at this)
/-- coefficient i of the polynomial function f of degree at most D -/
noncomputable def cof (D : ℕ) (f : K → K) (i : ℕ) : K := (if h : Deg D f then h.choose else 0).coeff i
theorem cof_eq {D f} (h : Deg D f) (x : K) : f x = cof D f 0 + ∑ i ∈ range D, x ^ (i + 1) * cof D f (i + 1) := by
  simp only [cof, dif_pos h]
  rw [← h.choose_spec.2 x, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h.choose_spec.1), sum_range_succ', add_comm]; simp [mul_comm]
section RR
variable (ch : ℕ → Cell → Option K) (R : Rad K) {ι κ : Type} (s : Finset ι) (G : ι → (κ → K) → K) (d : ℕ) (p : ℕ → K)
def fd (L : ℕ → K → ℕ → K) (m : ℕ) (x : K) (t : κ → ℕ → K) : κ → ℕ → K := fun k j => ∑ e ∈ range m, L m x e * t k (e + m * j)
noncomputable def rrP : List ℕ → (ι → ℕ → K) → (κ → ℕ → K) → K → List K → PT K Cell (List (ℕ × K) × K × List K)
  | [], _, _, v, l => .ret ([], v, l)
  | m :: ms, u, t, v, l => sendK (d * (m - 1)) (fun i => cof (d * (m - 1)) (fun x => ∑ j ∈ range ms.prod, ∑ k ∈ s, fd R.P m x u k j * G k (fd R.L m x t · j)) (i + 1) + p (l.length + i)) fun h =>
      chal (ch (d * (m - 1))) fun x => let c := fun i => x ^ (i + 1) + ∑ e ∈ range m, R.a m e * R.om e ^ (i + 1)
      (rrP ms (fd R.P m x u) (fd R.L m x t) (v + dot (d * (m - 1)) c h) (l ++ (List.range (d * (m - 1))).map c)).bind fun o => .ret ((m, x) :: o.1, o.2)
variable {ch R s G d p}
theorem rr_fol (hd : ∀ m, dK (enc m) = (m.getD · 0)) : ∀ ms u t v l, Fol enc Eq (rrP ch R s G d p ms u t v l) (rr dK ch R d ms v l)
  | [], _, _, _, _ => .ret rfl
  | _ :: ms, _, _, _, _ => .sendK hd (mul_assoc ..) fun _ _ => .chal fun _ => (rr_fol hd ms ..).beq fun _ => .ret rfl
def rn (d : ℕ) (ms : List ℕ) : ℕ := (ms.map fun m => d * (m - 1)).sum
theorem rr_plen : ∀ ms u t v l, Post (rrP ch R s G d p ms u t v l) fun o => o.2.2.length = l.length + rn d ms
  | [], _, _, _, _ => .ret rfl
  | _ :: ms, _, _, _, _ => .send (.chal fun _ => (rr_plen ms _ _ _ _).bind fun _ z => .ret (by simp [z, rn, add_assoc]))
theorem rr_post (hG : ∀ n k (f : κ → K → K), (∀ j, Deg n (f j)) → Deg (d * n) fun x => G k fun j => f j x) (c : K) : ∀ (ms : List ℕ) (_ : ∀ m ∈ ms, R.OK m) u t v l,
    v = pdot l p + c + ∑ i ∈ range ms.prod, ∑ k ∈ s, u k i * G k (t · i) → Post (rrP ch R s G (d + 1) p ms u t v l)
      fun o => o.2.1 = pdot o.2.2 p + c + ∑ k ∈ s, dot ms.prod (wt R.P o.1) (u k) * G k fun j => dot ms.prod (wt R.L o.1) (t j)
  | [], _, u, t, v, l, h => .ret (by simpa [dot, wt] using h)
  | m :: ms, o, u, t, v, l, h => .send (.chal fun x => (rr_post hG c ms (fun m h => o m (by simp [h])) _ _ _ _ (by
      obtain ⟨a1, a2⟩ := o m (by simp)
      generalize hT : (fun x => ∑ j ∈ range ms.prod, ∑ k ∈ s, fd R.P m x u k j * G k (fd R.L m x t · j)) = T
      have dT : Deg ((d + 1) * (m - 1)) T := hT ▸ Deg.sum _ fun j _ => Deg.sum _ fun k _ =>
        ((Deg.sum _ fun e he => by simpa only [Rad.P, div_eq_mul_inv] using ((a2 e (mem_range.mp he)).2.1.mulc _).mulc _).mul
        (hG _ k _ fun j => Deg.sum _ fun e he => (a2 e (mem_range.mp he)).2.1.mulc _)).le (by rw [add_mul, one_mul, add_comm])
      have e1 : ∑ i ∈ range (m :: ms).prod, ∑ k ∈ s, u k i * G k (t · i) = ∑ e ∈ range m, R.a m e * T (R.om e) := by
        rw [← hT, List.prod_cons, sum_split, sum_comm]
        refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        have q : ∀ f : ℕ → K, ∑ e ∈ range m, R.L m (R.om i) e * f e = f i := fun f => by
          rw [sum_congr rfl fun e he => by rw [(a2 e (mem_range.mp he)).2.2 i hi]]; simp [hi]
        simp only [fd, mul_sum, Rad.P, div_mul_eq_mul_div, mul_div_assoc, q]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by have := (a2 i hi).1; field_simp
      rw [e1, sum_congr rfl fun e _ => congrArg _ (cof_eq dT _)] at h
      simp only [mul_add, sum_add_distrib, ← sum_mul, a1, mul_sum (range (_ * _))] at h
      rw [sum_comm] at h
      rw [dot_tr, pdot_app, congrFun hT x, cof_eq dT x, h]
      generalize (d + 1) * (m - 1) = D
      simp only [dot, mul_add, add_mul, sum_add_distrib, sum_mul, mul_assoc]
      linear_combination (∑ i ∈ range D, ∑ e ∈ range m, R.a m e * (R.om e ^ (i + 1) * cof D T (i + 1))) * two0 (K := K))).bind
        fun b z => .ret (by simp only [List.prod_cons, dot_wt]; exact z))
/-- same coins and pad weights; equal words give equal values if the start values are equal, and equal pads if the tables are equal -/
def RS {γ : Type} (n : ℕ) (v v' : K) (l : List K) (p p' : ℕ → K) (E : Prop) (x y : List K) (a b : γ × K × List K) : Prop :=
  a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ x.length = n ∧ a.2.2.length = l.length + n ∧ (x = y → (v = v' → a.2.1 = b.2.1) ∧ (E → ∀ i < n, p (l.length + i) = p' (l.length + i)))
theorem RS.cons {γ γ' : Type} {n k v v' l} {p p' c h h' : ℕ → K} {E E' x y} {a b : γ × K × List K} (f : γ → γ') (e : E → h = h' ∧ E')
    (z : RS n (v + dot k c (trunc k fun i => h i + p (l.length + i))) (v' + dot k c (trunc k fun i => h' i + p' (l.length + i))) (l ++ (List.range k).map c) p p' E' x y a b) :
    RS (k + n) v v' l p p' E (vec k (fun i => h i + p (l.length + i)) ++ (x ++ [])) (vec k (fun i => h' i + p' (l.length + i)) ++ (y ++ [])) (f a.1, a.2) (f b.1, b.2) := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  refine ⟨congrArg f z1, z2, by simp [z3], by simp [z4, add_assoc], fun w => ?_⟩
  obtain ⟨w1, w2⟩ := List.append_inj w (by simp)
  obtain ⟨z5, z6⟩ := z5 (by simpa using w2)
  refine ⟨fun u => z5 (by rw [u, vec_tr w1]), fun u i m => ?_⟩
  by_cases q : i < k
  · have := vec_inj w1 i q; rw [(e u).1] at this; exact add_left_cancel this
  · have := z6 (e u).2 (i - k) (by omega); simp only [List.length_append, List.length_map, List.length_range] at this; rwa [show l.length + k + (i - k) = l.length + i by omega] at this
theorem rr_sy {p'} : ∀ ms u u' t t' v v' l, Sy (rrP ch R s G d p ms u t v l) (rrP ch R s G d p' ms u' t' v' l) (RS (rn d ms) v v' l p p' (u = u' ∧ t = t'))
  | [], _, _, _, _, _, _, _ => .ret ⟨rfl, rfl, rfl, rfl, fun _ => ⟨id, fun _ _ h => by cases h⟩⟩
  | m :: ms, _, _, _, _, _, _, _ => .send (by simp) (.chal fun c => (rr_sy ms _ _ _ _ _ _ _).bind fun _ _ _ _ _ z => .ret (RS.cons ((m, c) :: ·) (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩) z))
end RR
section QueryPart
variable (o : K) (c1 : Cell → Option K) (c2 : Cell → Option (K × K)) {κ : Type} (G : (κ → K) → K) (p : ℕ → K)
/-- coefficients of a quadratic from its values at 0, 1, o -/
def kcv (i : ℕ) (g : K → K) : K := let c := (g o - g 0 - o * (g 1 - g 0)) * (o ^ 2 - o)⁻¹; if i = 0 then g 0 else if i = 1 then g 1 - g 0 - c else c
def q2P : List K → (κ → ℕ → K) → K → List K → PT K Cell (List K × K × List K)
  | [], _, v, l => .ret ([], v, l)
  | [a], t, v, l => sendK 2 (fun i => kcv o (i + 1) (fun x => G fun k => fold x (t k) 0) + p (l.length + i)) fun h => chal c1 fun x =>
      .ret ([x], v + dot 2 (cw a 0 x 0) h, l ++ (List.range 2).map (cw a 0 x 0))
  | a :: b :: r, t, v, l => sendK 8 (fun i => kcv o ((i + 1) % 3) (fun x => kcv o ((i + 1) / 3) fun y => ∑ j ∈ range (2 ^ r.length), eqT r j * G fun k => fold y (fold x (t k)) j) + p (l.length + i)) fun h =>
      chal c2 fun z => (q2P r (fun k => fold z.2 (fold z.1 (t k))) (v + dot 8 (cw a b z.1 z.2) h) (l ++ (List.range 8).map (cw a b z.1 z.2))).bind fun q => .ret (z.1 :: z.2 :: q.1, q.2)
variable {o c1 c2 G p}
theorem kcv_eq (h : o ≠ 0 ∧ o ≠ 1) {g} (dg : Deg 2 g) (x : K) : g x = kcv o 0 g + x * kcv o 1 g + x ^ 2 * kcv o 2 g := by
  have e := cof_eq dg; have : o ^ 2 - o ≠ 0 := by rw [show o ^ 2 - o = o * (o - 1) by ring]; exact mul_ne_zero h.1 (sub_ne_zero.mpr h.2)
  generalize cof 2 g = c at e
  simp only [kcv, e, sum_range_succ, sum_range_zero, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  linear_combination (x * c 2 - x ^ 2 * c 2) * mul_inv_cancel₀ this
theorem kc_deg {n i} {g : K → K → K} (h : ∀ y, Deg n (g · y)) : Deg n fun x => kcv o i (g x) := by
  have c := (((h o).sub (h 0)).sub (((h 1).sub (h 0)).cmul o)).mulc (o ^ 2 - o)⁻¹
  simp only [kcv]; split_ifs; exacts [h 0, ((h 1).sub (h 0)).sub c, c]
theorem q2_fol (hd : ∀ m, dK (enc m) = (m.getD · 0)) : ∀ r t v l, Fol enc Eq (q2P o c1 c2 G p r t v l) (q2 dK c1 c2 r v l)
  | [], _, _, _ => .ret rfl
  | [_], _, _, _ => .sendK hd rfl fun _ _ => .chal fun _ => .ret rfl
  | _ :: _ :: r, _, _, _ => .sendK hd rfl fun _ _ => .chal fun _ => (q2_fol hd r ..).beq fun _ => .ret rfl
theorem q2_plen : ∀ r t v l, Post (q2P o c1 c2 G p r t v l) fun q => q.1.length = r.length
  | [], _, _, _ => .ret rfl
  | [_], _, _, _ => .send (.chal fun _ => .ret rfl)
  | _ :: _ :: r, _, _, _ => .send (.chal fun _ => (q2_plen r _ _ _).bind fun _ z => .ret (by simp [z]))
theorem q2_post (h : o ≠ 0 ∧ o ≠ 1) (hG : ∀ f : κ → K → K, (∀ m, Deg 1 (f m)) → Deg 2 fun x => G fun m => f m x) : ∀ r (t : κ → ℕ → K) v l,
    v = pdot l p + ∑ i ∈ range (2 ^ r.length), eqT r i * G (t · i) → Post (q2P o c1 c2 G p r t v l) fun q => q.2.1 = pdot q.2.2 p + G fun k => mle q.1 (t k)
  | [], t, v, l, e => .ret (by simpa [eqT, mle] using e)
  | [a], t, v, l, e => .send (.chal fun x => .ret (by
      have k := kcv_eq h (hG _ fun k => fold_deg (t k) 0)
      have e0 := k 0; have e1 := k 1; have ex := k x
      generalize (fun x => G fun k => fold x (t k) 0) = g at e0 e1 ex ⊢
      simp only [dot_tr, pdot_app]
      simp [sum_range_succ, cw, mle, eqT, dot] at e e0 e1 ⊢
      linear_combination e - ex + (1 - a) * e0 + a * e1 + a * (kcv o 1 g + kcv o 2 g) * two0 (K := K)))
  | a :: b :: r, t, v, l, e => .send (.chal fun z => (q2_post h hG r _ _ _ (by
      generalize hT : (fun x y => ∑ j ∈ range (2 ^ r.length), eqT r j * G fun k => fold y (fold x (t k)) j) = T
      have hx : ∀ x, (fun y => ∑ j ∈ range (2 ^ r.length), eqT r j * G fun k => fold y (fold x (t k)) j) = T x := congrFun hT
      have dx : ∀ y, Deg 2 (T · y) := hT ▸ fun y => Deg.sum _ fun i _ => (hG _ fun k => ff_x _ _ _).cmul _
      have dy : ∀ x, Deg 2 (T x) := hT ▸ fun x => Deg.sum _ fun i _ => (hG _ fun k => fold_deg _ _).cmul _
      have k := fun x y => kcv_eq h (dy x) y
      have k0 := kcv_eq h (kc_deg (o := o) (i := 0) dx); have k1 := kcv_eq h (kc_deg (o := o) (i := 1) dx); have k2 := kcv_eq h (kc_deg (o := o) (i := 2) dx)
      have q : ∀ i, (2 * i + 1) / 2 = i := fun i => by omega
      have s : ∑ i ∈ range (2 ^ (a :: b :: r).length), eqT (a :: b :: r) i * G (t · i) = (1 - a) * (1 - b) * T 0 0 + a * (1 - b) * T 1 0 + (1 - a) * b * T 0 1 + a * b * T 1 1 := by
        simp only [← hT, fold_zero, fold_one, List.length_cons, sum_pow, eqT, q, Nat.mul_mod_right, Nat.mul_add_mod, Nat.one_mod, if_true, one_ne_zero, if_false, Nat.mul_div_cancel_left _ two_pos, sum_add_distrib, mul_assoc, ← mul_sum]; ring
      rw [dot_tr, pdot_app, congrFun (hx z.1) z.2, e, s, k 0 0, k 1 0, k 0 1, k 1 1, k z.1 z.2, k0 0, k0 1, k0 z.1, k1 0, k1 1, k1 z.1, k2 0, k2 1, k2 z.1]
      simp only [hx]
      simp [sum_range_succ, cw, dot]
      generalize (fun x => kcv o 0 (T x)) = g0, (fun x => kcv o 1 (T x)) = g1, (fun x => kcv o 2 (T x)) = g2
      linear_combination (a * (kcv o 1 g0 + kcv o 2 g0) + b * (kcv o 0 g1 + kcv o 0 g2) + a * b * (kcv o 1 g1 + kcv o 2 g1 + kcv o 1 g2 + kcv o 2 g2)) * two0 (K := K))).bind fun _ y => .ret y)
def qn (n : ℕ) : ℕ := 8 * (n / 2) + 2 * (n % 2)
theorem q2_sy {G' p'} : ∀ r t t' v v' l, Sy (q2P o c1 c2 G p r t v l) (q2P o c1 c2 G' p' r t' v' l) (RS (qn r.length) v v' l p p' (G = G' ∧ t = t'))
  | [], _, _, _, _, _ => .ret ⟨rfl, rfl, by simp [qn], by simp [qn], fun _ => ⟨id, fun _ _ h => by simp [qn] at h⟩⟩
  | [a], _, _, _, _, l => .send (by simp) (.chal fun c => .ret (by
      rw [show qn [a].length = 2 + 0 by simp [qn]]
      refine RS.cons (K := K) (k := 2) (p := p) (p' := p') (l := l) (n := 0) (x := []) (y := []) (E' := True) (a := ([c], _, _)) (b := ([c], _, _)) (c := cw a 0 c 0) id ?_ ?_
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, trivial⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨fun e => e, fun _ _ h => by cases h⟩⟩))
  | a :: b :: r, _, _, _, _, _ => .send (by simp) (.chal fun c => (q2_sy r _ _ _ _ _).bind fun _ _ _ _ _ z => .ret (by
      rw [show qn (a :: b :: r).length = 8 + qn r.length by simp only [qn, List.length_cons]; omega]
      exact RS.cons (c.1 :: c.2 :: ·) (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩) z))
end QueryPart
def topsP {m} (ct : Cell → Option (Fin m → K)) : ℕ → PT K Cell (List K)
  | 0 => .ret []
  | t + 1 => chal ct fun c => (topsP ct t).bind fun l => .ret (List.ofFn c ++ l)
variable {m} {ct : Cell → Option (Fin m → K)}
theorem tops_fol : ∀ t, Fol enc Eq (topsP ct t) (tops ct t)
  | 0 => .ret rfl
  | t + 1 => .chal fun _ => (tops_fol t).beq fun _ => .ret rfl
theorem tops_plen : ∀ t, Post (topsP ct t) fun l => l.length = m * t
  | 0 => .ret rfl
  | t + 1 => .chal fun _ => (tops_plen t).bind fun _ z => .ret (by simp [z]; ring)
theorem tops_sy : ∀ t, Sy (topsP ct t) (topsP ct t) fun x y a b => x = [] ∧ y = [] ∧ a = b ∧ a.length = m * t
  | 0 => .ret ⟨rfl, rfl, rfl, rfl⟩
  | t + 1 => .chal fun _ => (tops_sy t).bind fun _ _ _ _ _ z => .ret ⟨by simp [z.1], by simp [z.2.1], by rw [z.2.2.1], by simp [z.2.2.2]; ring⟩
end TowerProofs
