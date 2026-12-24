import TowerZeroKnowledge.HonestRounds
/-! The honest prover of the layers. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {F K Msg Cell : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2]
/-- pads l.length .. l1.length are fixed by the words, given E -/
def PS {γ : Type} (n : ℕ) (l l1 l2 : List K) (p p' : ℕ → K) (E : Prop) (x y : List K) (a b : γ) : Prop :=
  l1 = l2 ∧ x.length = n ∧ l1.length = l.length + n ∧ (x = y → E → a = b ∧ ∀ i < n, p (l.length + i) = p' (l.length + i))
theorem pad_cat {p p' : ℕ → K} {a n k c} (e : c = a + n) (h : ∀ i < n, p (a + i) = p' (a + i)) (g : ∀ i < k, p (c + i) = p' (c + i)) : ∀ i < n + k, p (a + i) = p' (a + i) := fun i m => by
  by_cases q : i < n
  · exact h i q
  · have := g (i - n) (by omega); rwa [show c + (i - n) = a + i by omega] at this
namespace NL
variable (N : NL F K Cell) (o : K) (W : T3 K) (pd px : ℕ → K)
noncomputable def coreP (X G : T3 K) (r : List K) (U : ℕ → K) (v : K) (l : List K) : PT K Cell (Co K) :=
  (q2P o (N.ch 2) N.c2 (fun g : (ℕ → K) → K => dot 4096 U (fun p => g (X 0 · p) * g (X 1 · p) + g (X 2 · p)) + N.ws (fun y c => g (G · y c)) fun y c => g (W · y c)) pd r id v l).bind fun q =>
  (rrP N.ch N.R {0} (fun _ f => f 0 * f 1 + f 2) 3 pd [4, 4, 4, 4, 4, 4] (fun _ : ℕ => U) (fun (k : ℕ) p => mle q.1 (X k · p) + if k = 0 ∧ p = N.P0 then pd (q.2.2.length + 54) else 0) q.2.1 q.2.2).bind fun t =>
  check ((if N.P0 < 4096 then wt N.R.L t.1 N.P0 else 0) ≠ 0) <| sendK 1 (fun _ => dot 4096 (wt N.R.L t.1) (fun p => mle q.1 (X 0 · p)) + (if N.P0 < 4096 then wt N.R.L t.1 N.P0 else 0) * pd t.2.2.length) fun a =>
  chal N.ca fun c => let u := dot 4096 (wt N.R.P t.1) U
  .ret ⟨q.1, wt N.R.L t.1, ([c.2 0, u * a 0, u].getD · 0), fun i => (if i < 8 then c.2 2 else c.2 3) * ten (mon (List.ofFn c.1)) (i % 8), c.2 1, 1, t.2.1 + c.2 0 * a 0,
    t.2.2 ++ (List.range 1).map fun _ => c.2 0 * if N.P0 < 4096 then wt N.R.L t.1 N.P0 else 0⟩
noncomputable def downP : ℕ → List K → (ℕ → K) → T3 K → K → List K → PT K Cell (List K × T2 K × K × List K)
  | 0, r, U, G, v, l => (N.coreP o W pd (N.form W 0 · (N.low W 0)) G r U v l).bind fun a => .ret (a.r, fun y c => N.nW 0 a y c + mle a.r (G · y c), a.v, a.l)
  | n + 1, r, U, G, v, l => (N.coreP o W pd (N.form W (n + 1) · (N.low W (n + 1))) G r U v l).bind fun a =>
      downP n a.r (N.nU (n + 1) a) (fun _ y c => N.nW (n + 1) a y c + mle a.r (G · y c)) a.v a.l
def uT (c : List K) (p : ℕ) : K := ∑ h ∈ range (2 ^ (N.nc * N.nt - N.NI)), ten (mon (c.drop N.NI)) h * N.uw h p
def QT (c : List K) (q : ℕ → K) : Prop := ∀ η, mle (c.take N.NI) (fun I => dot 4096 (N.uT c) (N.top W η I)) = mY η * q 0 + mY η * η * q 1
noncomputable def layersP : PT K Cell (List K × T2 K × K × List K) :=
  (topsP N.ct N.nt).bind fun c => sendK 2 (fun i => epsilon (N.QT W c) i + pd i) fun Q => chal (N.ch 4) fun η =>
  (N.coreP o W pd (N.tform W η) 0 (c.take N.NI) (N.uT c) (mY η * Q 0 + mY η * η * Q 1) [mY η, mY η * η]).bind fun a =>
  check (∀ x ∈ a.r, x ≠ 0 ∧ x ≠ 1) <| N.downP o W pd N.dp a.r (N.nU (N.dp + 1) a) (fun I y c => N.nW (N.dp + 1) a y c +
    (∑ k ∈ range 3, a.k k * a.fd (fun J p => N.gl k η J p I y c) + a.c2 * ∑ i ∈ range 16, a.mo i * N.pf i I y c) / eqT a.r I) (a.v + a.c2 * ∑ i ∈ range 16, a.mo i * px i) a.l
variable {N o W pd px} {enc : List K → Msg} {dK : Msg → ℕ → K}
section Fol
variable (hd : ∀ m, dK (enc m) = (m.getD · 0))
include hd
theorem core_fol (X G r U v l) : Fol enc Eq (N.coreP o W pd X G r U v l) (N.core dK r U v l) :=
  (q2_fol hd ..).beq fun _ => (rr_fol hd ..).beq fun _ => .test fun _ => .sendK hd rfl fun _ _ => .chal fun _ => .ret rfl
theorem down_fol : ∀ n r U G v l, Fol enc Eq (N.downP o W pd n r U G v l) (N.down dK n r U G v l)
  | 0, _, _, _, _, _ => (core_fol hd ..).beq fun _ => .ret rfl
  | n + 1, _, _, _, _, _ => (core_fol hd ..).beq fun _ => down_fol n ..
theorem layers_fol : Fol enc Eq (N.layersP o W pd px) (N.layers dK px) :=
  (tops_fol _).beq fun _ => .sendK hd rfl fun _ _ => .chal fun _ => (core_fol hd ..).beq fun _ => .test fun x => .check x (down_fol hd ..)
end Fol
theorem core_plen (X G r U v l) : Post (N.coreP o W pd X G r U v l) fun a => a.r.length = r.length :=
  (q2_plen _ _ _ _).bind fun _ z => (rr_plen _ _ _ _ _).bind fun _ _ => .check fun _ => .send (.chal fun _ => .ret z)
theorem core_sy {W' pd'} (X X' G G' r U U' v v' l) : Sy (N.coreP o W pd X G r U v l) (N.coreP o W' pd' X' G' r U' v' l) fun x y a b => a.r = b.r ∧ a.r.length = r.length ∧
    PS (qn r.length + 55) l a.l b.l pd pd' (W = W' ∧ X = X' ∧ G = G' ∧ U = U' ∧ v = v') x y a b := by
  refine Sy.bind (φ := fun x y a b => a.1.length = r.length ∧ _) (fun cs h h' e => (q2_sy r id id v v' l cs h h' e).imp_right fun ⟨x, y, a, b, e1, e2, k, k', z⟩ =>
    ⟨x, y, a, b, e1, e2, k, k', q2_plen _ _ _ _ _ _ _ e1, z⟩) ?_
  rintro x y ⟨q, v1, l1⟩ ⟨_, v2, _⟩ xy ⟨z0, rfl, rfl, z3, z4, z5⟩
  refine (rr_sy _ _ _ _ _ _ _ _).bind ?_
  rintro x' y' ⟨t, v3, l3⟩ ⟨_, v4, _⟩ xy' ⟨rfl, rfl, w3, w4, w5⟩
  have r54 : rn 3 [4, 4, 4, 4, 4, 4] = 54 := rfl
  simp only [r54] at *
  refine .check fun ne => .send (by simp) (.chal fun c => .ret ⟨rfl, z0, rfl, by simp [z3, w3], by simp [w4, z4]; omega, ?_⟩)
  rintro e ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, e1⟩ := List.append_inj e xy
  obtain ⟨rfl, e2⟩ := List.append_inj e1 xy'
  simp only [List.append_nil] at e2
  have p0 := mul_left_cancel₀ ne (add_left_cancel (vec_inj e2 0 one_pos))
  obtain rfl := (z5 rfl).1 rfl
  obtain rfl := (w5 rfl).1 rfl
  refine ⟨by rw [p0], pad_cat z4 ((z5 rfl).2 ⟨rfl, trivial⟩) (pad_cat (n := 54) (k := 1) w4 ((w5 rfl).2 ⟨rfl, by rw [← w4, p0]⟩) fun i m => by rwa [show i = 0 by omega])⟩
theorem HonestLayers.cat {γ γ' : Type} {n k l l1 l2 l3} {p p' : ℕ → K} {E E' x y x' y'} {a b : γ} {c d : γ'} (xy : x.length = y.length) (z : PS n l l1 l1 p p' E x y a b) (e : E → a = b → E')
    (w : PS k l1 l2 l3 p p' E' x' y' c d) : PS (n + k) l l2 l3 p p' E (x ++ x') (y ++ y') c d :=
  ⟨w.1, by simp [z.2.1, w.2.1], by rw [w.2.2.1, z.2.2.1, add_assoc], fun u t =>
    have u := List.append_inj u xy; have s := z.2.2.2 u.1 t; have g := w.2.2.2 u.2 (e t s.1); ⟨g.1, pad_cat z.2.2.1 s.2 g.2⟩⟩
theorem down_sy {W' pd'} : ∀ n r U U' G G' v v' l, Sy (N.downP o W pd n r U G v l) (N.downP o W' pd' n r U' G' v' l) fun x y a b => a.1 = b.1 ∧ a.1.length = r.length ∧
    PS ((n + 1) * (qn r.length + 55)) l a.2.2.2 b.2.2.2 pd pd' (W = W' ∧ G = G' ∧ U = U' ∧ v = v') x y a b
  | 0, _, _, _, _, _, _, _, _ => (core_sy _ _ _ _ _ _ _ _ _ _).bind fun _ _ _ _ _ z => .ret ⟨z.1, z.2.1, z.2.2.1, by simpa using z.2.2.2.1, by simpa using z.2.2.2.2.1, by
      rintro e ⟨rfl, rfl, rfl, rfl⟩; obtain ⟨rfl, w⟩ := z.2.2.2.2.2 (by simpa using e) ⟨rfl, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, by simpa using w⟩⟩
  | n + 1, r, _, _, _, _, _, _, _ => (core_sy _ _ _ _ _ _ _ _ _ _).bind fun _ _ a b xy z => by
      obtain ⟨z1, z2, z3⟩ := z
      have z4 := z3.1; rw [← z4] at z3; rw [← z1, ← z4]
      refine (down_sy n _ _ _ _ _ _ _ _).mono fun _ _ _ _ w => ⟨w.1, w.2.1.trans z2, ?_⟩
      rw [add_mul, one_mul, add_comm, ← z2]
      refine HonestLayers.cat xy (a := a) (b := b) ⟨rfl, z2 ▸ z3.2.1, z2 ▸ z3.2.2.1, fun e t => z2 ▸ z3.2.2.2 e (by obtain ⟨rfl, rfl, rfl, rfl⟩ := t; simp)⟩ ?_ w.2.2
      rintro ⟨rfl, rfl, rfl, rfl⟩ rfl; simp
def n0 (N : NL F K Cell) : ℕ := 2 + (N.dp + 2) * (qn N.NI + 55)
theorem layers_sy {W' pd'} (ni : N.NI ≤ N.nc * N.nt) : Sy (N.layersP o W pd px) (N.layersP o W' pd' px) fun x y a b => a.1 = b.1 ∧ a.1.length = N.NI ∧
    PS N.n0 [] a.2.2.2 b.2.2.2 pd pd' (W = W') x y a b := by
  refine (tops_sy _).bind ?_
  rintro _ _ c _ _ ⟨rfl, rfl, rfl, lc⟩
  have tl : (c.take N.NI).length = N.NI := by simp; omega
  refine .send (by simp) (.chal fun η => (core_sy _ _ _ _ _ _ _ _ _ _).bind fun _ _ a b xy z => ?_)
  obtain ⟨z1, z2, z3⟩ := z
  have z4 := z3.1; rw [← z4] at z3; rw [← z1, ← z4]; rw [tl] at z2 z3
  refine .check fun _ => (down_sy _ _ _ _ _ _ _ _ _).mono fun _ _ _ _ w => ⟨w.1, w.2.1.trans z2, ?_⟩
  rw [z2] at w
  rw [n0, show (N.dp + 2) * (qn N.NI + 55) = qn N.NI + 55 + (N.dp + 1) * (qn N.NI + 55) by ring, List.nil_append, List.nil_append]
  refine HonestLayers.cat (l1 := [mY η, mY η * η]) (a := trunc 2 _) (b := trunc 2 _) (by simp) ⟨rfl, by simp, rfl, fun e t => ⟨vec_tr e, fun i m => ?_⟩⟩ ?_ (HonestLayers.cat xy z3 ?_ w.2.2)
  · subst t; simpa using vec_inj e i m
  · rintro rfl e; simp [e]
  · rintro ⟨rfl, -⟩ rfl; simp
variable [Fintype Cell] {ε : ℝ} (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1)
include h ho
theorem core_post {r U v l} (X G : T3 K) (hU : U N.P0 = 0) (b : v = pdot l pd + mle r fun I => dot 4096 U (fun p => X 0 I p * X 1 I p + X 2 I p) + N.ws (G I) (W I)) :
    Post (N.coreP o W pd X G r U v l) fun a => a.v = pdot a.l pd + ∑ k ∈ range 3, a.k k * a.fd (X k) + N.ws (fun y c => mle a.r (G · y c)) fun y c => mle a.r (W · y c) := by
  have p6 : [4, 4, 4, 4, 4, 4].prod = 4096 := by norm_num
  refine (q2_post ho (fun f a => (Deg.sum _ fun _ _ => Deg.cmul _ (((a _).mul (a _)).add ((a _).le one_le_two))).add (Deg.sum _ fun _ _ => (a _).mul (a _))) r id v l
    (by simpa only [mle_eq, ip, id] using b)).bind fun q x => ?_
  simp only [id] at x
  generalize hg : N.ws (fun y c => mle q.1 (G · y c)) (fun y c => mle q.1 (W · y c)) = g at x
  refine ((rr_post (d := 2) (fun n _ f a => by rw [two_mul]; exact ((a 0).mul (a 1)).add ((a 2).le (by omega))) g _ (fun m l => by rw [show m = 4 by simpa using l]; exact (h.R 4 (by simp)).1)
    _ _ _ _ ?_).and (rr_plen _ _ _ _ _)).bind fun t z => .check fun _ => .send (.chal fun c => .ret ?_)
  · rw [x, p6, add_assoc, add_comm g, dot]
    exact congrArg (_ + ·) (congrArg (· + g) (sum_congr rfl fun p _ => by by_cases c : p = N.P0 <;> simp [c, hU]))
  have := z.1; rw [p6, show q.2.2.length + 54 = t.2.2.length from z.2.symm] at this
  replace this : t.2.1 = pdot t.2.2 pd + g + dot 4096 (wt N.R.P t.1) U * ((dot 4096 (wt N.R.L t.1) (fun p => mle q.1 (X 0 · p)) +
    (if N.P0 < 4096 then wt N.R.L t.1 N.P0 else 0) * pd t.2.2.length) * dot 4096 (wt N.R.L t.1) (fun p => mle q.1 (X 1 · p)) + dot 4096 (wt N.R.L t.1) fun p => mle q.1 (X 2 · p)) := by
    simpa only [sum_singleton, dot, mul_add, sum_add_distrib, true_and, one_ne_zero, false_and, if_false, add_zero, OfNat.ofNat_ne_zero, mul_ite, mul_zero, sum_ite_eq', mem_range, ite_mul, zero_mul] using this
  simp only [Co.fd, hg, pdot_app, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, add_zero, this, trunc, zero_lt_one, if_true]
  ring
omit h ho in
theorem fd_zero (a : Co K) {T : T2 K} (z : ∀ I < 2 ^ a.r.length, ∀ p < 4096, T I p = 0) : a.fd T = 0 := by
  unfold Co.fd dot; generalize 4096 = n at *
  exact sum_eq_zero fun p m => by beta_reduce; rw [mle_eq, ip, sum_eq_zero fun I i => by rw [z I (mem_range.mp i) p (mem_range.mp m), mul_zero], mul_zero]
theorem down_post : ∀ n r U G v l, U N.P0 = 0 → r.length = N.NI → (∀ j ≤ n, ∀ I < 2 ^ N.NI, ∀ p < 4096, N.Rt W j I p = 0) →
    v = pdot l pd + mle r (fun I => dot 4096 U (N.low W (n + 1) I) + N.ws (G I) (W I)) →
    Post (N.downP o W pd n r U G v l) fun q => q.2.2.1 = pdot q.2.2.2 pd + N.ws q.2.1 fun y c => mle q.1 (W · y c) := by
  intro n; induction n with
  | zero => exact fun r U G v l u e _ b => (core_post h ho (N.form W 0 · (N.low W 0)) G u b).bind fun a z => .ret (by
      have := N.pull W 0 a (N.low W 0)
      rw [fd_zero a (T := fun I p => if N.chk 0 p then N.low W 0 I p else 0) fun _ _ _ _ => by simp [low], mul_zero, add_zero] at this
      simp only [ws_add]; rw [z, ← this]; simp [low, dot, ws_mle, add_assoc])
  | succ n ih => exact fun r U G v l u e R b => ((core_post h ho (N.form W (n + 1) · (N.low W (n + 1))) G u b).and (core_plen _ _ _ _ _ _)).bind fun a z => ih _ _ _ _ _ (nU0 h _ _) (z.2.trans e) (fun j m => R j (by omega)) (by
      have := N.pull W (n + 1) a (N.low W (n + 1))
      rw [fd_zero a (T := fun I p => if N.chk (n + 1) p then N.low W (n + 1) I p else 0) (by rw [z.2, e]; exact R _ le_rfl), mul_zero, add_zero] at this
      rw [z.1, ← this, ← ws_mle]
      simp only [ws_add, mle, mle_add]; ring)
theorem layers_post (n : N.Rel W px) : Post (N.layersP o W pd px) fun q => q.2.2.1 = pdot q.2.2.2 pd + N.ws q.2.1 fun y c => mle q.1 (W · y c) := by
  refine (tops_plen _).bind fun c x => .send (.chal fun η => ?_)
  have tl : (c.take N.NI).length = N.NI := by have := h.ni.2.1; simp; omega
  have Q : N.QT W c (epsilon (N.QT W c)) := by
    choose! a b e using n.1
    refine epsilon_spec ⟨fun i => ∑ I ∈ range (2 ^ N.NI), eqT (c.take N.NI) I * ∑ g ∈ range (2 ^ (N.nc * N.nt - N.NI)), ten (mon (c.drop N.NI)) g * if i = 0 then a I g else b I g, fun η => ?_⟩
    simp only [mle_eq, ip, tl, mul_sum, ← sum_add_distrib, uT, dot, sum_mul]
    refine sum_congr rfl fun I m => sum_comm.trans (sum_congr rfl fun g k => ?_)
    have := e I (mem_range.mp m) g (mem_range.mp k) η
    simp only [mul_assoc, ← mul_sum, if_true, one_ne_zero, if_false]; rw [← dot, this]; ring
  refine ((core_post h ho _ 0 (by simp [uT, h.p0.1]) ?_).and (core_plen _ _ _ _ _ _)).bind fun a z => .check fun ne =>
    down_post h ho _ _ _ _ _ _ (nU0 h _ _) (z.2.trans tl) (fun j m => n.2.1 j (by omega)) ?_
  · have := Q η
    simp only [ws, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    refine Eq.trans ?_ (congrArg _ this.symm)
    simp [pdot, dot, sum_range_succ, trunc]; ring
  have l := z.2.trans tl
  have q : ∀ Z : T3 K, mle a.r (fun I => N.ws (fun y c => Z I y c / eqT a.r I) (W I)) = N.gv W Z := fun Z => by
    rw [mle_eq, ip, gv, ← l]
    refine sum_congr rfl fun I m => ?_
    have := eqT_ne _ ne I (mem_range.mp m)
    simp only [ws, mul_sum]; exact sum_congr rfl fun _ _ => by field_simp
  have e := z.1
  simp only [ws_add, ← add_assoc]
  rw [mle, mle_add, ← mle, ← mle, pull, q, fd_zero a (T := fun I p => if N.chk (N.dp + 1) p then N.low W (N.dp + 1) I p else 0) (by rw [l]; exact n.2.1 _ le_rfl),
    sum_congr rfl fun i m => congrArg (a.mo i * ·) (CharTwo.add_eq_zero.mp (n.2.2 i (mem_range.mp m))).symm]
  unfold tform at e
  simp only [fd_add, fd_gv] at e
  simp only [mul_add, sum_add_distrib, mul_sum _ _ a.c2, ← mul_assoc, gv, ws_add, ws_sum] at e ⊢
  rw [sum_comm (s := range (2 ^ N.NI)), sum_comm (s := range (2 ^ N.NI))]
  simp only [← mul_sum (range (2 ^ N.NI))]
  rw [show N.ws (fun y c => mle a.r fun I => (0 : T3 K) I y c) (fun y c => mle a.r (W · y c)) = 0 by simp [ws, mle_eq, ip]] at e
  linear_combination e
end NL
end TowerProofs
