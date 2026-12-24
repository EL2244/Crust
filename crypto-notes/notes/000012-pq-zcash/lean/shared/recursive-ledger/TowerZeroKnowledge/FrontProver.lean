import TowerZeroKnowledge.LayerProver
/-! The honest prover of the front steps; the whole front follows NL.front and is perfectly complete. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {F K Msg Cell β : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2]
/-- what the coins alone fix -/
structure Md (K : Type) where
  r : List K
  (a b c : List (ℕ × K))
  z : (Fin 4 → K) × (Fin 4 → K)
  l : List K
namespace NL
local notation "ι" => algebraMap F K
variable (N : NL F K Cell) (o : K) (px : ℕ → K) (w : ℕ) (T1 : List K → List (ℕ × K) → Prop) (T2' : Md K → Prop)
def sF (W : T3 K) (r : List K) (a : List (ℕ × K)) (c : ℕ) : K := dot N.RD.prod (wt N.R.L a) fun y => mle r (W · y c)
noncomputable def midP (W : T3 K) (Y : T2 K) (pd : ℕ → K) (k : Md K × K → PT K Cell β) : PT K Cell β := (N.layersP o W pd px).bind fun q =>
  (rrP N.ch N.R (range 16) (fun k f => f k) 2 pd N.RD (fun c y => q.2.1 y c) (fun c y => mle q.1 (W · y c)) q.2.2.1 q.2.2.2).bind fun a =>
  check (T1 q.1 a.1) <| sendK 16 (N.sF W q.1 a.1) fun s => chal N.cs fun z => let sg := fun j => z.1 (.ofNat 4 j) * z.2 (.ofNat 4 (j / 4))
  (rrP N.ch N.R (range 16) (fun k f => f k) 2 pd N.RD (fun j y => sg j * wt N.R.L a.1 y ^ 2 ^ j) (fun j y => ∑ I ∈ range (2 ^ N.NI), eqT q.1 I ^ 2 ^ j * Y I y)
    (a.2.1 + ∑ c ∈ range 16, dot N.RD.prod (wt N.R.P a.1) (q.2.1 · c) * s c + ∑ j ∈ range 16, sg j * ∑ c ∈ range 16, N.bs c * s c ^ 2 ^ j) a.2.2).bind fun b =>
  (rrP N.ch N.R (range 16) (fun k f => f k) 2 pd N.MU (fun j u => dot N.RD.prod (wt N.R.P b.1) (fun y => sg j * wt N.R.L a.1 y ^ 2 ^ j) * eqT (q.1.take N.cb) u ^ 2 ^ j)
    (fun j u => ∑ k ∈ range (2 ^ (N.NI - N.cb)), eqT (q.1.drop N.cb) k ^ 2 ^ j * dot N.RD.prod (wt N.R.L b.1) fun y => Y (u + 2 ^ N.cb * k) y) b.2.1 b.2.2).bind fun c =>
  k (⟨q.1, a.1, b.1, c.1, z, c.2.2⟩, c.2.1)
noncomputable def Lw (m : Md K) : ℕ → K := push (range m.l.length) (m.l.getD · 0) fun i => some (N.pc i)
noncomputable def Aw (m : Md K) : ℕ → K := push (range (2 ^ (N.NI - N.cb))) (fun k => ∑ j ∈ range 16, dot N.MU.prod (wt N.R.P m.c) (fun u => dot N.RD.prod (wt N.R.P m.b)
  (fun y => m.z.1 (.ofNat 4 j) * m.z.2 (.ofNat 4 (j / 4)) * wt N.R.L m.a y ^ 2 ^ j) * eqT (m.r.take N.cb) u ^ 2 ^ j) * eqT (m.r.drop N.cb) k ^ 2 ^ j) fun k => some (N.off + k)
def g0 (m : Md K) (e : ℕ → F) : K := dot (2 ^ N.cb) (wt N.R.L m.c) fun u => dot N.RD.prod (wt N.R.L m.b) fun y => ι (N.sy w e u y)
variable (f : ℕ → ℕ → F)
def pdF (i : ℕ) : K := trunc N.kd (fun c => N.cell w N.rp (f · c)) (N.pc i)
noncomputable def e2 (m : Md K) : K := dot N.kd (N.Lw m) fun c => N.g0 w m (f · c)
noncomputable def e1 (m : Md K) : K := dot N.kd (N.Lw m) (fun c => N.cell w N.rm (f · c)) + dot N.kd (N.Aw m) fun c => N.cell w N.rp (f · c)
noncomputable def e3 (m : Md K) : K := dot N.kd (N.Aw m) fun c => N.cell w N.rm (f · c)
noncomputable def eP (m : Md K × K) : PT K Cell (Md K × K × K) := check (T2' m.1) <| sendK 3 ([N.e2 w f m.1, N.e1 w f m.1, N.e3 w f m.1].getD · 0) fun e => chal (N.ch 3) fun x =>
  check (x ≠ 0) <| .ret (m.1, x, e 0 + x * m.2 + x ^ 2 * e 1 + x ^ 3 * e 2)
noncomputable def mid (k : Md K × K → PT K Cell β) := N.midP o px T1 (N.bits w f) (fun I y => ι (N.sym w f I y)) (N.pdF w f) k
noncomputable def frontP : PT K Cell (Md K × K × K) := N.mid o px w T1 f (N.eP w T2' f)
noncomputable def outF (b : Md K × K × K) : (ℕ → K) × (ℕ → K) × K := (N.co b.1.b b.1.c b.2.1, fun k => N.Lw b.1 k + b.2.1 * N.Aw b.1 k, b.2.2)
variable {N o px w T1 T2' f} {enc : List K → Msg} {dK : Msg → ℕ → K}
theorem mid_bind (W Y pd) (k : Md K × K → PT K Cell β) : N.midP o px T1 W Y pd k = (N.midP o px T1 W Y pd .ret).bind k := by
  simp only [midP, PT.bind_assoc, check_bind, sendK_bind, chal_bind, PT.bind]
theorem front_fol (hd : ∀ m, dK (enc m) = (m.getD · 0)) : Fol enc (fun b a => a = N.outF b) (N.frontP o px w T1 T2' f) (N.front dK px) :=
  (layers_fol hd).beq fun _ => (rr_fol hd ..).beq fun _ => .test fun _ => .sendK hd rfl fun _ _ => .chal fun _ => (rr_fol hd ..).beq fun _ => (rr_fol hd ..).beq fun _ =>
    .test fun _ => .sendK hd rfl fun _ _ => .chal fun _ => .test fun _ => .ret rfl
def n1 (N : NL F K Cell) : ℕ := N.n0 + rn 2 N.RD
def n2 (N : NL F K Cell) : ℕ := rn 2 N.RD + rn 2 N.MU
theorem mid_sy (ni : N.NI ≤ N.nc * N.nt) (W W' Y Y' pd pd') : Sy (N.midP o px T1 W Y pd .ret) (N.midP o px T1 W' Y' pd' .ret) fun x y a b => a.1 = b.1 ∧ T1 a.1.r a.1.a ∧ a.1.r.length = N.NI ∧
    a.1.l.length = N.n1 + N.n2 ∧ ∃ x1 x2 y1 y2, x = x1 ++ (vec 16 (N.sF W a.1.r a.1.a) ++ x2) ∧ y = y1 ++ (vec 16 (N.sF W' a.1.r a.1.a) ++ y2) ∧ x1.length = N.n1 ∧ y1.length = N.n1 ∧ x2.length = N.n2 ∧
      (W = W' → Y = Y' → x1 = y1 → x2 = y2 → ∀ i < N.n1 + N.n2, pd i = pd' i) := by
  refine (layers_sy ni).bind ?_
  rintro x0 y0 ⟨r, U, v, l⟩ ⟨_, U', v', _⟩ k0 ⟨rfl, lr, rfl, z1, z2, z3⟩
  refine (rr_sy _ _ _ _ _ _ _ _).bind ?_
  rintro x1 y1 ⟨a, v1, l1⟩ ⟨_, v1', _⟩ k1 ⟨rfl, rfl, a1, a2, a3⟩
  refine .check fun t => .send (by simp) (.chal fun z => (rr_sy _ _ _ _ _ _ _ _).bind ?_)
  rintro x2 y2 ⟨b, v2, l2⟩ ⟨_, v2', _⟩ k2 ⟨rfl, rfl, b1, b2, b3⟩
  refine (rr_sy _ _ _ _ _ _ _ _).bind ?_
  rintro x3 y3 ⟨c, v3, l3⟩ ⟨_, v3', _⟩ k3 ⟨rfl, rfl, c1, c2, c3⟩
  simp only [List.length_nil, zero_add] at *
  refine .ret ⟨rfl, t, lr, by simp only [n1, n2]; omega, x0 ++ x1, x2 ++ x3, y0 ++ y1, y2 ++ y3, by simp, by simp, by simp [n1, z1, a1], by simp [n1, ← k0, ← k1, z1, a1], by simp [n2, b1, c1], ?_⟩
  rintro rfl rfl u1 u2
  obtain ⟨u0, u1⟩ := List.append_inj u1 k0
  obtain ⟨u2, u3⟩ := List.append_inj u2 k2
  obtain ⟨e, p0⟩ := z3 u0 rfl
  obtain rfl : U = U' := congrArg (·.2.1) e
  have := pad_cat (a := 0) (n := N.n0 + rn 2 N.RD) (c := l1.length) (by omega) (pad_cat (a := 0) (n := N.n0) (by omega) (by simpa using p0) ((a3 u1).2 (by simp))) (pad_cat b2 ((b3 u2).2 (by simp)) ((c3 u3).2 (by simp)))
  simpa only [zero_add, n1, n2] using this
variable [Fintype Cell] {ε : ℝ} (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1)
include h ho
/-- perfect completeness of the front, for every mask and coin -/
theorem front_post (n : N.Rel (N.bits w f) px) : Post (N.frontP o px w T1 T2' f) fun b => b.2.2 = dot N.kd (N.outF b).2.1 fun c => ∑ i : Fin w, (N.outF b).1 i * ι (f i c) := by
  have rs := fun ms q u t v l => rr_post (ch := N.ch) (R := N.R) (s := range 16) (d := 1) (G := fun k f => f k) (p := N.pdF w f) (fun n k f a => by simpa using a k) 0 ms q u t v l
  simp only [add_zero] at rs
  refine ((layers_post h ho n).and (ψ := fun q => q.1.length = N.NI) fun S u q e => ?_).bind fun q x => (rs _ (fun m i => (rad h (.inl rfl) m i).1) _ _ _ _ (by simpa only [ws, sum_product] using x.1)).bind
    fun a x1 => .check fun _ => .send (.chal fun z => ?_)
  · show q.2.1.length = N.NI
    have e' := play_congr (S' := fx fun n => S (q.1.take n)) _ q (fun g y => by simp only [fx, ← List.prefix_iff_eq_take.mp y]) _ e
    rcases layers_sy (o := o) (px := px) (W' := 0) (pd' := 0) h.ni.2.1 _ u u rfl with y | ⟨_, _, _, _, y, _, _, _, _, k, _⟩
    · cases e'.symm.trans y.1
    · cases e'.symm.trans y; exact k
  obtain ⟨r, U, v, l⟩ := q
  have hr : r.length = N.NI := x.2
  have tr : ∀ c ∈ range 16, trunc 16 (N.sF (N.bits w f) r a.1) c = N.sF (N.bits w f) r a.1 c := fun c m => if_pos (mem_range.mp m)
  refine (rs _ (fun m i => (rad h (.inl rfl) m i).1) _ _ _ _ ?_).bind fun b x2 => ?_
  · have : ∀ j, ∑ c ∈ range 16, N.bs c * trunc 16 (N.sF (N.bits w f) r a.1) c ^ 2 ^ j = ∑ y ∈ range N.RD.prod, wt N.R.L a.1 y ^ 2 ^ j * ∑ I ∈ range (2 ^ N.NI), eqT r I ^ 2 ^ j * ι (N.sym w f I y) := fun j => by
      rw [sum_congr rfl fun c m => by rw [tr c m]]
      simp only [sF, dot, mle_eq, ip, hr, fr_sum, mul_pow, bits, (h.cd.1 _ _).pow, h.cd.2, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [sum_comm (s := range N.RD.prod), sum_congr rfl fun c m => congrArg (_ * ·) (tr c m)]
    simp only [this, mul_sum (range N.RD.prod), ← mul_assoc, sF]
    linear_combination x1 + (∑ c ∈ range 16, dot N.RD.prod (wt N.R.P a.1) (U · c) * dot N.RD.prod (wt N.R.L a.1) fun y => mle r (N.bits w f · y c)) * two0 (K := K)
  refine (rs _ (fun m i => (rad h (.inr rfl) m i).1) _ _ _ _ (x2.trans (congrArg _ (Eq.symm ?_)))).bind fun c y => .check fun _ => .send (.chal fun x => .check fun _ => .ret ?_)
  · generalize hg : (fun j => dot N.RD.prod (wt N.R.P b.1) fun y => z.1 (.ofNat 4 j) * z.2 (.ofNat 4 (j / 4)) * wt N.R.L a.1 y ^ 2 ^ j) = g
    simp only [fun j => congrFun hg j]
    rw [sum_comm, h.ni.2.2]; refine sum_congr rfl fun j _ => ?_
    simp only [mul_assoc, ← mul_sum]; congr 1
    simp only [dot, mul_sum]
    rw [sum_comm (s := range N.RD.prod), show 2 ^ N.NI = 2 ^ N.cb * 2 ^ (N.NI - N.cb) by rw [← pow_add, Nat.add_sub_cancel' h.ni.1], sum_split, sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun u m => sum_congr rfl fun y _ => ?_
    have := eqT_add (r.take N.cb) (r.drop N.cb) (by have := h.ni.1; simp; omega) (mem_range.mp m) k
    rw [List.take_append_drop] at this; rw [this]; ring
  generalize hm : (⟨r, a.1, b.1, c.1, z, c.2.2⟩ : Md K) = m
  have e : c.2.1 = dot N.kd (N.Lw m) (fun k => N.cell w N.rp (f · k)) + dot N.kd (N.Aw m) fun k => N.g0 w m (f · k) := by
    subst hm
    refine y.trans (Eq.symm ?_)
    simp only [Lw, Aw, dot_push, Option.elim_some, sum_mul]
    refine congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun j _ => ?_))
    simp only [mul_assoc, ← mul_sum]; congr 1
    rw [dot, h.ni.2.2]; simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun u m => by
      have m := mem_range.mp m
      simp only [sym, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt m, zero_add, mul_left_comm (wt _ _ _)]; rfl]
    unfold trunc; split_ifs <;> simp [g0, dot, mul_sum]
  simp only [outF, fun k => co_sum N w m.b m.c x (f · k), e, trunc, e1, e2, e3, List.getD_cons_succ, List.getD_cons_zero, show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, if_true]
  rw [dot, dot, dot, dot, dot, dot, dot]
  simp only [mul_sum (range N.kd), ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by simp only [g0]; ring
end NL
end TowerProofs
