import NextBlock.Proofs.EncoderFolds
/-! An inner level fits. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealLevels
open XP PP _root_.Seal
theorem vals_eq (L : XL) (co : V) {i} {T : V} (s : T.size ≤ 2 ^ (L.sc - i)) :
    vals L co i T = tab 7 fun p => ∑ x ∈ range T.size, eqN (fun b => co[p * L.sc + i + b]!) (L.sc - i) x * T[x]! :=
  tab_congr fun _ _ => (dot_eq ..).trans (sum_congr rfl fun _ m => by rw [eqt_N _ ((mem_range.1 m).trans_le s)])
theorem move_vals (L : XL) (co : V) {i n h} {T : V} (e : L.sc = i + 1 + n) (s : T.size = 2 * h) (l : h ≤ 2 ^ n) (x : F) :
    L.move co i x (vals L co i T) (vals L co (i + 1) (dif T)) = vals L co (i + 1) (PP.fold x T) := by
  have a : L.sc - i = 1 + n := by omega
  have b : L.sc - (i + 1) = n := by omega
  have c : (dif T).size = h := by simp [dif, s]
  have d : (PP.fold x T).size = h := by simp [PP.fold, s]
  rw [vals_eq L co (by rw [a, pow_add]; omega), vals_eq L co (by rwa [b, c]), vals_eq L co (by rwa [b, d]), a, b, c, d, s]
  refine tab_congr fun p u => ?_
  rw [tab_get _ u, tab_get _ u, sum_mul_range, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j m => ?_
  have := mem_range.1 m
  rw [fold_get _ _ _ (by omega), dif, tab_get _ (by omega), sum_range_succ, sum_range_one, eqN_add, eqN_add, pow_one, mod_of two_pos, div_of two_pos, mod_of one_lt_two, div_of one_lt_two]
  simp only [Nat.add_assoc, Nat.add_zero]
  generalize eqN _ n j = E
  simp only [eqN, tenN, prod_range_one, Nat.zero_testBit, Nat.testBit_one_zero, if_true, Bool.false_eq_true, if_false, Nat.add_zero]
  linear_combination (E * co[p * L.sc + i]! * T[2 * j + 1]!) * CharTwo.two_eq_zero (R := F)
variable {v M : Lv} {co : V}
theorem tk : (toX v).k = v.k := rfl
theorem tN : (toX v).N = v.n := rfl
theorem tw : (toX v).w = v.w := rfl
theorem tm : (toX v).lm = v.lm := rfl
theorem tH : (toX v).H = v.H := rfl
theorem tt : (toX v).t = v.t := rfl
theorem t3 : (toX v).t3 = v.t3 := rfl
theorem tn' : PP.nw (toX v) = nw v := rfl
theorem k_le : v.k ≤ 2 ^ (v.lm + lg v.H) := (Nat.mul_le_mul_left _ (le_lg _)).trans_eq (pow_add ..).symm
theorem ft_folds (s : Small v) : ∀ h i (W T : V) c, h + i = 3 → W.size = 2 * (2 ^ h * v.k) → T.size = 2 * (2 ^ h * v.k) → c = ∑ x ∈ range (2 * (2 ^ h * v.k)), W[x]! * T[x]! →
    Ft (fun f o => f.2.1 = o.1 ∧ (o.2.1.size = v.k ∧ o.2.2.size = v.k) ∧ f.2.2 = (vals (toX v) co 4 o.2.2, ∑ x ∈ range v.k, o.2.1[x]! * o.2.2[x]!) ∧
      ∀ j < v.k, o.2.1[j]! = fo (f.1.toArray[·]!) (1 + h) (W[·]!) j ∧ o.2.2[j]! = fo (f.1.toArray[·]!) (1 + h) (T[·]!) j)
      ((toX v).folds co h i (ipMsg W T) (vals (toX v) co i T) (vals (toX v) co (i + 1) (dif T)) c) (foldsP (toX v) co h i W T) (16 + 25 * h) := by
  have k : ∀ {h} {W T : V} (x : F), W.size = 2 * h → T.size = 2 * h → (ipMsg W T)[0]! + (∑ x ∈ range (2 * h), W[x]! * T[x]! + (ipMsg W T)[1]!) * x + (ipMsg W T)[1]! * (x * x) =
    ∑ i ∈ range h, (PP.fold x W)[i]! * (PP.fold x T)[i]! := fun x a b => Eq.trans (by ring) (ip_step x a b)
  have m : ∀ h {i} {T : V} (x : F), h + i = 3 → T.size = 2 * (2 ^ h * v.k) → _ := fun h i T x e b => move_vals (toX v) co (i := i) (n := h + (v.lm + lg v.H))
    (by show 4 + (v.lm + lg v.H) = _; omega) b ((Nat.mul_le_mul_left _ k_le).trans_eq (pow_add ..).symm) x
  have f : ∀ {h j} {a : V} (x : F) (l : List F), j < v.k → a.size = 2 * (2 ^ h * v.k) → fo (l.toArray[·]!) h ((PP.fold x a)[·]!) j = fo ((x :: l).toArray[·]!) (1 + h) (a[·]!) j :=
    fun x l u b => Eq.trans (by simp [Nat.add_comm 1]) (fo_succ (y := ((x :: l).toArray[·]!)) rfl (b ▸ Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt u))))
  intro h
  induction h with
  | zero =>
    rintro i W T _ e a b rfl
    obtain rfl : i = 3 := by omega
    refine .round ⟨s.g.1, (by have := s.n; omega : 1 + v.t3 < 1022), le_rfl⟩ fun x _ _ => .pure ⟨rfl, ⟨by simp [PP.fold, a], by simp [PP.fold, b]⟩,
      Prod.ext (m 0 _ e b) ((k _ a b).trans (by simp)), fun j u => ⟨Eq.trans ?_ (f _ [] u a), Eq.trans ?_ (f _ [] u b)⟩⟩ <;> simp [fo, eqN, tenN]
  | succ h ih =>
    rintro i W T _ e a b rfl
    refine Ft.le (n := 16 + (2 + (7 + (16 + 25 * h)))) (.round ⟨s.g.1, by decide⟩ fun x _ _ => .send rfl (.send (tab_size _ _) ?_)) (by omega)
    have z : 2 ^ (h + 1) * v.k = 2 * (2 ^ h * v.k) := by ring
    rw [m _ _ e b]
    refine (ih (i + 1) _ _ _ (by omega) (by simp [PP.fold, a, z]) (by simp [PP.fold, b, z]) ((k _ a b).trans (by rw [z]))).fin fun r o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun j u => ?_⟩
    rw [Nat.add_comm 1 h] at h4
    exact ⟨(h4 j u).1.trans (f _ _ u a), (h4 j u).2.trans (f _ _ u b)⟩
theorem ft_tail (s : Small v) {chi eY W T : V} {ev : V → V → V → F} (b : T.size = v.k) (e : ∀ y h, ev eY y h = ∑ j ∈ range v.H, fo (y[·]!) v.lm (W[·]!) j * h[j]!) :
    Ft (fun t o => (t.1 = o.1 ∧ t.2.2.2 = o.2) ∧ (t.1.size = v.lm ∧ offSub o.2 0 1) ∧ (∀ s < v.t3, ∀ i < 4, t.2.2.1[4 * s + i]! = (nv v.k (T[·]!)).eval (chi[1 + s]!.frob (32 * i))) ∧
      ∀ j < v.H, t.2.1[j]! = fo (t.1[·]!) v.lm (T[·]!) j) ((toX v).tail co eY (vals (toX v) co 4 T) (∑ x ∈ range v.k, W[x]! * T[x]!) ev) (tailP (toX v) co chi W T)
      (4 * v.t3 + (16 + (18 * v.lm + (v.H + (16 + 0))))) := by
  have c : (toX v).sc - 4 = v.lm + lg v.H := Nat.add_sub_cancel_left ..
  refine .send (tab_size _ _) (.round (by decide) fun wt _ _ => ?_)
  dsimp only [tk, tm, tH, t3]
  generalize eW : tab v.k _ = W'
  have w : ∀ I < v.k, W'[I]! = W[I]! + ∑ p ∈ range 7, wt[p]! * eqN (fun b => co[p * (toX v).sc + 4 + b]!) (v.lm + lg v.H) I := fun I u => by
    rw [← eW, tab_get _ u, sum_eq]
    exact congrArg _ (sum_congr rfl fun p m => by rw [tab_get _ (mem_range.1 m), c, eqt_N _ (u.trans_le k_le)])
  refine (ft_sums v.H v.lm (eW ▸ tab_size _ _) b ?_).bind ?_
  · rw [vals_eq _ _ (by rw [c, b]; exact k_le), dot_eq, c, b, show 2 ^ v.lm * v.H = v.k from rfl, sum_congr rfl fun I m => congrArg (· * T[I]!) (w I (mem_range.1 m)),
      sum_congr rfl fun p m => congrArg (wt[p]! * ·) (tab_get _ (mem_range.1 m))]
    simp only [add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    exact congrArg _ sum_comm
  rintro ⟨y, _⟩ ⟨_, W2, g⟩ ⟨⟨b0, b1⟩, ⟨-, b2⟩, rfl, b3⟩
  refine .send b2 (.test (beq_iff_eq.2 ?_) (.round ⟨s.g.2.1, by decide⟩ fun zz _ u => .pure ⟨⟨b0, rfl⟩, ⟨b1, u⟩, fun s l i m => ?_, fun j l => (b3 j l).2⟩))
  · have z : ∀ a : ℕ → F, ByteValidator.prod v.lm (fun b => 1 + a b + y[b]!) = ∑ u ∈ range (2 ^ v.lm), eqN (y[·]!) v.lm u * eqN a v.lm u := fun a => by
      simp only [prod_eq, eqN, tenN_mul, sum_ten]
      exact prod_congr rfl fun b _ => by linear_combination (a b + y[b]! - a b * y[b]!) * CharTwo.two_eq_zero (R := F)
    rw [e, sum_eq, sum_congr rfl fun j m => congrArg (· * g[j]!) ((b3 j (mem_range.1 m)).1.trans (fo_congr (mem_range.1 m) w))]
    simp only [z, dot_eq, fo, mul_add, add_mul, sum_add_distrib, sum_mul, mul_sum]
    refine congrArg _ (sum_comm.trans (sum_congr rfl fun j l => sum_comm.trans (sum_congr rfl fun u m => sum_congr rfl fun p _ => ?_)))
    rw [eqt_N _ (lt_lg (mem_range.1 l)), eqN_add, mod_of (mem_range.1 m), div_of (mem_range.1 m)]; ring
  · dsimp only
    rw [tab_get _ (lt_mul l m), div_of m, mod_of m, colW_get _ _ _ _ one_pos]; simp [rowE]
variable (h : Fine v)
include h
theorem at_zeta {ζ : F} (z : ζ ∈ ZZ) (Z) (a : ℕ → F) (u : Cube v.lm) :
    aeval ζ ((spl v.lm).cmp (trX B32 ((lvl v h).Lam ζ Z * nv v.k a)) u) = (nv v.H fun j => a (2 ^ v.lm * j + Nat.ofBits u)).eval ζ := by
  have hs : ∀ {ι : Type} (s : Finset ι) (p : ι → B32[X]), (lvl v h).σ.cmp (∑ i ∈ s, p i) u = ∑ i ∈ s, (lvl v h).σ.cmp (p i) u := fun s p =>
    map_sum (AddMonoidHom.mk' ((lvl v h).σ.cmp · u) fun p q => BlockRowProofs.cmp_add (lvl v h) p q u) p s
  have := fun i => congrFun (BlockRowProofs.psi_eq (lvl v h) x4 (ZZ_gen _ z) Z) i
  show aeval ζ ((lvl v h).σ.cmp _ u) = _
  rw [BlockRowProofs.trX_split x4, ← part_ev]
  simp only [← this, PolyMultLevels.lateMult, add_mul, mul_assoc, hs, show ∀ p q, (spl v.lm).cmp (p + q) u = _ from fun p q => BlockRowProofs.cmp_add (lvl v h) p q u,
    show ∀ q p, (spl v.lm).cmp (aeval (spl v.lm).sg q * p) u = _ from fun q p => BlockRowProofs.cmp_semi (lvl v h) q p u, map_add, map_mul, map_sum (aeval ζ) _ univ, minpoly.aeval, zero_mul, add_zero, BlockRowProofs.Lz_at (ZZ_gen _ z)]
  refine sum_congr rfl fun i _ => congrArg _ (congrArg _ ?_)
  have l := Nat.ofBits_lt_two_pow u
  rw [nv, BlockRowProofs.lx_sum, hs, Lv.k, sum_mul_range]
  refine sum_congr rfl fun j _ => (sum_congr rfl fun t m => ?_).trans ((sum_ite_eq' (range (2 ^ v.lm)) (Nat.ofBits u) fun t => C (x4.repr (a (2 ^ v.lm * j + t)) i) * XB j).trans
    (if_pos (mem_range.2 l)))
  rw [mul_comm, ← map_B, BlockRowProofs.lx_mul, BlockRowProofs.lx_C, mul_comm, ← C_comp (p := (lvl v h).σ.sg), comp_eq_aeval, BlockRowProofs.cmp_semi]
  refine (congrArg _ (cmp_XB (h := h) _ u)).trans ?_
  rw [mod_of (mem_range.1 m), div_of (mem_range.1 m), mul_ite, mul_zero]; rfl
omit h in
theorem sum_lay {B} (fit : nw v ≤ M.k * B) (f : V) (g : ℕ → ℕ → F) : ∑ x ∈ range (B * M.k), (lay (toX v) (toX M) B f)[x]! * g (x % B) (x / B) =
    ∑ J ∈ range (nw v), f[J]! * g (J / M.k) (J % M.k) := by
  rw [← sum_congr rfl fun J m => congrArg (· * g (J / M.k) (J % M.k)) (if_pos (mem_range.1 m) : (if J < nw v then f[J]! else 0) = _),
    sum_subset (range_subset_range.2 fit) fun J _ n => by rw [if_neg (by simpa using n), zero_mul], sum_mul_range, sum_mul_range, sum_comm]
  refine sum_congr rfl fun r a => sum_congr rfl fun I b => ?_
  rw [lay, tk, tab_get _ (lt_mul (mem_range.1 b) (mem_range.1 a)), mod_of (mem_range.1 a), div_of (mem_range.1 a), mod_of (mem_range.1 b), div_of (mem_range.1 b)]; rfl
omit h in
theorem wt_get {n m} (l : n ≤ 2 ^ m) (y : V) {c} (u : c < n) : ∀ Q : List Eqn, (∀ E ∈ Q, 2 ^ E.f ≤ n) →
    (Q.foldr (fun E o => vadd (tens (E.p y) (E.q y) E.c m) o n) (tab n fun _ => 0))[c]! = (Q.map fun E => E.wt y c).sum
  | [], _ => tab_get _ u
  | E :: Q, f => by
    rw [List.foldr_cons, vadd, tab_get _ u, wt_get l y u Q fun E m => f E (.tail _ m), tens_get _ _ _ (u.trans_le l), List.map_cons, List.sum_cons,
      E.wt_eq y ((Nat.pow_le_pow_iff_right one_lt_two).1 ((f E (.head _)).trans l)) (u.trans_le l), tenN]
attribute [local irreducible] ifft fft lay in
theorem fa_hand (s : Small v) {R} (fit : nw v ≤ M.k * 2 ^ R) {Us} {t t' : Tb} (t1 : t.l = List.length Us + 1 ∧ t.nb = 16 * v.w ∧ t.N = v.n) {x eY T : V} {a : V × V × V × V} (b : T.size = v.k)
    (hW : ∀ q, (nv v.k (T[·]!)).eval (om q) = ByteValidator.sum v.w fun r => eY[r]! * word v.w (t.tr.at q) r) (a1 : a.1.size = v.lm ∧ offSub a.2.2.2 0 1)
    (a2 : ∀ s < v.t3, ∀ i < 4, a.2.2.1[4 * s + i]! = (nv v.k (T[·]!)).eval (x[1 + s]!.frob (32 * i))) (a3 : ∀ j < v.H, a.2.1[j]! = fo (a.1[·]!) v.lm (T[·]!) j) :
    let ψ := upW (toX v) a.2.2.2 T; FA (Us ++ [t] ++ [t']) ((toX v).hand (toX M) Us.length eY a.1 a.2.1 x a.2.2.1 a.2.2.2) (handP (toX v) (toX M) (2 ^ R) a.1 x a.2.2.2 ψ)
      (16 + (116 * v.t + (17 * 2 + 0))) (TC R M.lm M.k (lay (toX v) (toX M) (2 ^ R) ψ)) := by
  intro ψ K σ d hσ hd k
  have n0 : 0 < v.n := Nat.zero_lt_of_lt h.n.1
  have n1 := h.n
  have mu := Nat.two_pow_pos v.lm
  have mk : 2 ^ v.lm ≤ v.k := Nat.le_mul_of_pos_right _ (by have := h.H; omega)
  have e4 : v.k + 4 * 2 ^ v.lm + 8 = 4 * nw v := by
    have : 2 ^ 2 ∣ v.k := (pow_dvd_pow 2 h.lm).mul_right _
    unfold nw; omega
  have zz := toZ_off a1.2 le_rfl one_pos
  let o : (lvl v h).End := ⟨(0, 0), fun j => x[1 + j.1]!, fun j i => a.2.2.1[4 * j.1 + i]!, (fun i => a.1[i.1]!, 0, 0), nv v.H (a.2.1[·]!), a.2.2.2[0]!, novE 9 fun i => a.2.2.2[1 + i.1]!⟩
  have tr : TR x a o := ⟨rfl, Array.ext (by simp [a1.1]) fun i l _ => by simp [o, l], rfl, fun _ _ => rfl, rfl, (poly_novE _).trans (nv_congr fun i l => ofFn_get _ l), fun _ => rfl⟩
  obtain ⟨G, eG⟩ : ∃ G, G = trX B32 ((lvl v h).Lam o.ζ o.Z * nv v.k (T[·]!)) := ⟨_, rfl⟩
  have dG : G.degree < (4 * nw v : ℕ) := eG ▸ BlockRowProofs.lx_deg _ (by
    rw [mul_comm, mul_comm (nv _ _)]; exact PolyMultLevels.deg_mul_lt (BlockRowProofs.Lam_deg (lvl v h) (by decide : 0 < 9) _ _) (nv_deg _ _) (by rw [rank32]; show _ ≤ 4 * nw v; dsimp only; omega))
  have gq : ∀ q, algebraMap B32 F (G.eval (omB q)) = trB ((toX v).lam a.2.2.2 (om q) * (nv v.k (T[·]!)).eval (om q)) := fun q => by
    rw [eG, BlockRowProofs.trX_eq, BlockRowProofs.lx_eval, trB_eq, eval_mul, ← lam_eq tr.Z]; rfl
  have m32 : lg (4 * nw v) ≤ 32 := lg_le' (by omega)
  have ψJ : ∀ J < nw v, ψ[J]! = ∑ l : Fin 4, cf B32 (4 * J + l) G • x4 l := fun J u => (tab_get _ u).trans (ifft_G m32 (dG.trans_le (Nat.cast_le.2 (le_lg _))) (fun q l => by
    have := fft_pad (c := 0) (b.trans (Nat.one_mul _).symm) (le_trans (by omega) (le_lg (4 * nw v))) ((Nat.mul_one _).trans_le (Nat.pow_le_pow_right two_pos m32)) l one_pos
    simp only [rowE, Nat.one_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at this
    exact (congrArg (fun z => trB (_ * z)) this).trans (gq q).symm) (le_trans (by omega) (le_lg (4 * nw v))))
  refine .round (by omega) ⟨s.g.2.2, (by have := s.n; omega : v.t + (v.t + 1) / 2 + v.t3 < 1022), Nat.zero_le _⟩ fun q _ _ => ?_
  have cs : ∀ {k p}, Fits K (k ((pts q v.t v.t v.n).map t.tr.at)) p (Us ++ [t] ++ [t']) 0 (d - 16 - 116 * v.t) →
      Fits K (.cols Us.length (Us.length + 1) (16 * v.w) v.n (pts q v.t v.t v.n) k) p (Us ++ [t] ++ [t']) 0 (d - 16) := fun y => by
    have := Fits.cols (t := t) (Us := Us ++ [t] ++ [t']) (j := Us.length) (qs := pts q v.t v.t v.n) (d := d - 16) (by rw [pts_len]; omega) (by simp) (List.forall_mem_map.2 fun _ _ => (Nat.mod_lt _ n0).trans_eq t1.2.2.symm) (by rwa [pts_len])
    rwa [t1.1, t1.2.1, t1.2.2] at this
  dsimp only [tk, tN, tw, tm, tH, tt, t3, tn']
  generalize eQ : (⟨1, a.2.2.2[0]!, v.lm⟩ :: _ : List Eqn) = Q
  have fQ : ∀ E ∈ Q, 2 ^ E.f ≤ 4 * nw v := fun E m => by
    simp only [← eQ, List.mem_cons, List.mem_append, List.mem_map] at m
    rcases m with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
  generalize eA : tab 4 (fun i => tab (nw v) _) = A
  have hA : ∀ i < 4, ∀ J < nw v, (A[i]! : V)[J]! = ∑ j ∈ range 4, THS[j]! * (Q.map fun E => E.wt a.1 (4 * J + j)).sum ^ (2 ^ 32) ^ (4 - i) := fun i l J u => by
    rw [← eA, tab_get _ l, tab_get _ u, sum_eq]
    exact sum_congr rfl fun j m => by rw [app_frobT, wt_get (le_lg _) _ (lt_mul u (mem_range.1 m)) Q fQ, pow_mul]
  refine cs (Ft.fits (Ft.bind (m := 0) (R := TC R M.lm M.k (lay (toX v) (toX M) (2 ^ R) ψ)) (ft_switch 2 32 _ _ rfl ?_) fun s sg ⟨e1, e2⟩ => .pure ⟨by unfold lay; exact tab_size _ _, ?_, fun eY y g => ?_⟩) 0 _ zero_le_one (by omega)
    fun a b σ' d' x y z => k a b σ' d' x y (by omega))
  · have lf := left_XB tr q (v.t + (v.t + 1) / 2) (pts q v.t v.t v.n)
    generalize eγ : (fun z : Fin v.t3 ⊕ Fin v.t => q[Sum.elim (v.t + (v.t + 1) / 2 + ·.1) (·.1) z]!) = γ at lf
    refine Eq.trans (?_ : _ = o.left (fun i : Fin v.t => omB (pts q v.t v.t v.n)[i.1]!) γ G) ?_
    · rw [Lvl.End.left, dot_Xt', sum_eq, sum_eq, sum_range, sum_range, ← eγ]
      refine congrArg₂ _ ?_ (congrArg₂ _ (sum_congr rfl fun (s : Fin v.t3) _ => congrArg _ ?_) (sum_congr rfl fun (i : Fin v.t) _ => congrArg _ ?_))
      · rw [nv_congr a3, fo_eval, ← sum_ofBits, eG]
        exact sum_congr rfl fun u _ => congrArg₂ _ (eqw_N (fun _ => rfl) u).symm (at_zeta h (zz ▸ (toZ _).2) _ _ u).symm
      · rw [eG, BlockRowProofs.trX_at, rank32, sum_eq]
        exact sum_congr rfl fun i m => by rw [a2 s s.2 i (mem_range.1 m), conj_eq, conj_eq, eval_mul, ← lam_eq tr.Z]
      · rw [gq, hW, show ((pts q v.t v.t v.n).map t.tr.at)[i.1]! = t.tr.at (pts q v.t v.t v.n)[i.1]! by simp [pts]]
    have sw := BlockRowProofs.switch_identity x4 (fun j : Fin 4 => THS[j.1]!) (fun j j' => by convert x4_dual j j') (fun j (J : Fin (nw v)) => (Q.map fun E => E.wt a.1 (4 * J + j)).sum)
      fun j J => cf B32 (4 * J + j) G
    rw [card32, rank32] at sw
    refine Eq.trans ?_ (sw.trans (sum_congr rfl fun i m => congrArg (· ^ _) ?_))
    · conv_lhs => rw [nov_expand dG, sum_mul_range, sum_range]
      refine (map_sum (BlockRowProofs.leftL o _ γ) _ _).trans (Eq.trans (sum_congr rfl fun J _ => ?_) sum_comm)
      rw [sum_range, map_sum]
      exact sum_congr rfl fun j _ => by rw [← smul_eq_C_mul, map_smul, Algebra.smul_def, mul_comm, ← eQ]; exact congrArg (· * _) (lf _)
    · beta_reduce
      rw [tab_get (n := 4) _ (mem_range.1 m), dot_eq, sum_range, firstW, LinearMap.sum_apply]
      exact sum_congr rfl fun J _ => by rw [hA i (mem_range.1 m) J J.2, ψJ J J.2, sum_range]; rfl
  · refine e2.trans (Eq.trans ?_ (sum_congr rfl fun x m => congrArg _ (by unfold lay; exact (tab_get _ (mem_range.1 m)).symm)))
    refine Eq.trans ?_ (sum_lay fit _ fun r I => if M.k * r + I < nw v then ψ[M.k * r + I]! else 0).symm
    refine (sum_congr rfl fun i m => by rw [tab_get (n := 4) _ (mem_range.1 m), dot_eq]).trans ?_
    simp only [mul_sum]
    exact sum_comm.trans (sum_congr rfl fun J m => by rw [Nat.div_add_mod, if_pos (mem_range.1 m), tab_get _ (mem_range.1 m), sum_eq, sum_mul]; simp only [mul_assoc]; rfl)
  · refine (evUp_eq (nw := nw v) fQ _ _ _ _ _).trans (Eq.trans ?_ (sum_lay fit _ _).symm)
    simp only [mul_sum (range (nw v))]
    exact sum_comm.trans (sum_congr rfl fun J m => by
      rw [tab_get _ (mem_range.1 m), sum_eq, sum_mul, e1]; exact sum_congr rfl fun i l => by rw [hA i (mem_range.1 l) J (mem_range.1 m), mul_assoc]; rfl)
attribute [local irreducible] treeP upW handP XL.hand in
theorem inner_fits (s : Small v) (w : v.w ≤ 16) {R} (np : M.w ≤ 2 ^ R) (fit : v.k + 4 * 2 ^ v.lm + 8 ≤ 4 * (M.w * M.k)) {x xp n} (hup : RunsF M R x xp n) :
    RunsF v 4 (fun j cl => (toX v).inner (toX M) j cl (x (j + 1))) (fun j T cl => innerP (toX v) (toX M) (2 ^ R) j T cl (xp (j + 1))) (n + 7000) := by
  intro Us cl cp T m σ Z hZ ⟨sT, zT⟩ hcl hσ
  have := s.n
  have : lg v.H ≤ 8 := lg_le' s.n.2.2.2.2
  obtain ⟨t4, ht⟩ := treeP_ok h w (Us.length + 1) sT
  have t1 : (treeP (toX v) 16 (Us.length + 1) T).l = Us.length + 1 := by unfold treeP; rfl
  refine Fz.le (n := 32 + (16 + (7 + (7 + (m + (2 + (16 + 25 * 3 + (4 * v.t3 + (16 + (18 * v.lm + (v.H + (16 + 0)))) +
    (16 + (116 * v.t + (17 * 2 + 0)) + n))))))))) ?_ (by omega)
  refine .root t1 hσ t4 (.round ⟨s.g.1, (by omega : 7 * (4 + (v.lm + lg v.H)) < 1022), Nat.zero_le _⟩ fun co _ _ => .send (tab_size _ _) (.send (tab_size _ _) (.bind (hcl _) le_rfl ?_)))
  generalize treeP _ _ _ _ = t at *
  rintro a W σ ⟨c1, c2, c3⟩ hσ
  have z : 2 ^ 4 * v.k = 2 * (2 ^ 3 * v.k) := by omega
  refine .send rfl (.bind (ft_folds s 3 0 W T _ rfl (c1.trans z) (sT.trans z) (z ▸ c2)).fa (max_le hσ le_rfl) ?_)
  rintro ⟨Y, χ, _⟩ ⟨_, W1, T1⟩ σ ⟨a0, ⟨-, a2⟩, a1, a3⟩ hσ
  dsimp only at a0 a1 a2 a3
  subst a0 a1
  refine .bind (ft_tail s a2 fun y g => (c3 ..).trans ((ev_fold ..).trans (sum_congr rfl fun j l => congrArg (· * _) (fo_congr (mem_range.1 l) fun i u => (a3 i u).1.symm)))).fa hσ ?_
  rintro b ⟨_, _⟩ σ ⟨⟨b4, b5⟩, b1, b2, b3⟩ hσ
  dsimp only at b4 b5 b1
  subst b4 b5
  have f1 := Nat.mul_le_mul_right M.k np
  have := hup (Us ++ [t]) _ _ _ _ σ (fun l => Z ((toX v).tree 1 (tab 10 (b.2.2.2[·]!) ++ eqt (Y.toArray[·]!) 1 4) :: l))
    (fun t' Os _ _ _ u => (List.append_assoc Us _ _).symm ▸ hZ t (t' :: Os) _ _ ht (congrArg (· + 1) u)) ⟨tab_size _ _, fun x u => (tab_get' ..).trans (by
      have := Nat.mul_le_mul_right M.k u
      exact ite_eq_right_iff.2 fun _ => if_neg (show ¬ M.k * (x % 2 ^ R) + x / 2 ^ R < nw v by rw [nw, Nat.mul_comm M.k]; generalize x / 2 ^ R = y; omega))⟩
    (fun t' => fa_hand h s (by rw [Nat.mul_comm, nw]; omega) (t' := t') ⟨t1, ht.1.2, ht.1.1⟩ (eY := eqt (Y.toArray[·]!) 1 4) a2 (fun q => by
      rw [nv_congr fun j l => (a3 j l).2.trans (fo_rows w zT _ _), sum_eq, sum_congr rfl fun r l => congrArg₂ (· * ·) (eqt_N _ ((mem_range.1 l).trans_le w)) (ht.2 q r (mem_range.1 l))]
      simp only [rowE, eval_nv, sum_mul, mul_sum, mul_assoc]; exact sum_comm) b1 b2 b3) hσ
  rw [List.length_append] at this
  exact this.fin _
end ByteValidator.SealLevels
