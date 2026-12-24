import TowerZeroKnowledge.LeafHiding
/-! The tail as on the wire (two rounds, h, g2, five rounds, columns); it meets TlOK, and the verifier of NL.sound accepts every released run. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT SeededPinCounts
variable {F K Sd Q Msg Cell S α β γ δ : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
local notation "ι" => algebraMap F K
/-- on the run against St with the table T, the verifier never rejects; the last list (the opened columns) is what it reads -/
inductive Acp (es : List (List K → Msg)) (St : List (List K) → Cell) (T : ℕ → S) : PT K Cell β → List (List K) → IOP Msg Cell S α → Prop
  | ret {m b h a} : Acp es St T (.send m (.ret b)) h (.ret a)
  | abort {h V} : Acp es St T .abort h V
  | send {e m k h n k'} : e ∈ es → Acp es St T k (h ++ [m]) (k' (e m)) → Acp es St T (.send m k) h (.send n k')
  | coin {k h n k'} : Acp es St T (k (St h)) h (k' (St h)) → Acp es St T (.coin k) h (.coin n k')
  | commit {p h n k} : Acp es St T p h k → Acp es St T p h (.commit n k)
  | read {p h l i k} : Acp es St T p h (k (T i)) → Acp es St T p h (.read l i k)
variable {es : List (List K → Msg)} {St : List (List K) → Cell} {T : ℕ → S} {enc : List K → Msg}
theorem andThen_bind (p : IP Msg Cell α) (f : α → IP Msg Cell β) (g : β → IOP Msg Cell S γ) : (p.bind f).andThen g = p.andThen fun a => (f a).andThen g := by
  induction p <;> simp_all [IP.bind, IP.andThen]
theorem PT.Fol.acc (e : enc ∈ es) {φ : β → α → Prop} {p : PT K Cell β} {V} {f : β → PT K Cell γ} {g : α → IOP Msg Cell S δ} (s : Fol enc φ p V) :
    ∀ h, (∀ h' b a, play St p h = some (h', b) → φ b a → Acp es St T (f b) h' (g a)) → Acp es St T (p.bind f) h (V.andThen g) := by
  induction s with
  | ret z => exact fun h t => t _ _ _ rfl z
  | abort => exact fun _ _ => .abort
  | send _ _ ih => exact fun h t => .send e (ih _ t)
  | coin _ ih => exact fun h t => .coin (ih _ _ t)
theorem Acp.chal (e : enc ∈ es) {C} {π : Cell → Option C} {k : C → PT K Cell β} {k' : C → IP Msg Cell α} {g : α → IOP Msg Cell S δ} {h} (s : ∀ c h, Acp es St T (k c) h ((k' c).andThen g)) :
    Acp es St T (chal π k) h ((IP.chal π k').andThen g) := .send e (.coin (by beta_reduce; cases π (St (h ++ [[]])); exacts [.abort, s _ _]))
theorem Acp.readF {p : PT K Cell β} {h l} : ∀ t x (k : (Fin t → S) → IOP Msg Cell S α), Acp es St T p h (k fun j => T (x j)) → Acp es St T p h (readF l t x k)
  | 0, _, _, a => by rwa [show (fun j => T _) = Fin.elim0 from funext (·.elim0)] at a
  | t + 1, x, k, a => .read (Acp.readF t _ _ (by rwa [show Fin.cons _ _ = fun j => T (x j) from funext (Fin.cases rfl fun _ => rfl)]))
namespace SP
variable (P : SP F K Sd Q Msg Cell S) (eG eF : List K → Msg) (eS : List K → S)
noncomputable def g2F (o : List (ℕ × K)) (ζ : K) (y : ℕ → K) : ℕ → F :=
  epsilon fun g => ∑ a, desc (P.crd ζ a) (P.uh o * cmb P.BK (16 * P.H) y) * (X ^ 16 + X) ^ (a : ℕ) = cmb P.B (16 * P.H + 127) g
noncomputable def tA (a : (ℕ → K) × (ℕ → K) × K) (y : ℕ → K) (k : List K × Q × K → PT K Cell β) : PT K Cell β :=
  (rrP P.ch P.R (range P.H) (fun k f => f k) 2 0 [4, 4] (fun i j => a.2.1 (sw j + 16 * i)) (fun i j => y (sw j + 16 * i)) a.2.2 []).bind fun o =>
  sendK P.H (fun i => dot 16 (wt P.R.L o.1) fun j => y (sw j + 16 * i)) fun _ => chal (P.ch (P.r + P.H)) fun ζ => check (P.good ζ) <|
  .send (vec (16 * P.H + 127) fun i => ι (P.g2F o.1 ζ y i)) <| chal P.qch fun q => k (vec (16 * P.H + 127) fun i => ι (P.g2F o.1 ζ y i), q)
noncomputable def tB (s : Fin (P.r + 1) → Sd × Sd) (g g2 : List K) (q : Q × K) (c : Fin P.t → List K) : PT K Cell Unit :=
  (rrP P.ch P.R (univ ×ˢ univ ×ˢ range P.nh) (fun k f => f k) 2 0 [4, 4, 4, 4, 4] (P.pu s q.2 fun j => P.pt (P.ps q.1 j)) (P.wi (eG g) (eF g2) fun j => eS (c j)) 0 []).bind fun _ =>
  .send (List.ofFn c).flatten (.ret ())
noncomputable def wire : P.Tl := fun s g a y c => P.tA a (y.getD · 0) fun z => P.tB eG eF eS s g z.1 z.2 fun j => c (P.ps z.2.1 j)
variable {P eG eF eS}
theorem wire_ok : P.TlOK (P.wire eG eF eS) := fun cs n s => by
  have b : ∀ a y (k : _ → PT K Cell Unit), P.tA a y k = (P.tA a y .ret).bind k := fun a y k => by simp only [tA, PT.bind_assoc, check_bind, sendK_bind, chal_bind, PT.bind]
  have sa : ∀ a y a' y', Sy (P.tA a y .ret) (P.tA a' y' .ret) fun _ _ u v => u.2 = v.2 := fun a y a' y' => (rr_sy _ _ _ _ _ _ _ _).bind fun _ _ _ _ _ _ =>
    .send (by simp) (.chal fun _ => .check fun _ => .send (by simp) (.chal fun _ => .ret rfl))
  refine (Classical.em _).imp id fun y => ?_
  push Not at y
  obtain ⟨h0, g0, a0, y0, c0, l0, y⟩ := y
  simp only [wire, b _ _ (fun z => P.tB eG eF eS s _ z.1 z.2 _), play_bind] at y ⊢
  obtain ⟨⟨h1, z0⟩, e0⟩ : ∃ u, play (fx cs) (P.tA a0 (y0.getD · 0) .ret) h0 = some u := Option.ne_none_iff_exists'.mp fun e => y (by rw [e]; rfl)
  refine ⟨z0.2.1, fun h g a y' c l => ?_⟩
  rcases sa a (y'.getD · 0) a0 (y0.getD · 0) cs h h0 (l.trans l0.symm) with u | ⟨x, x0, z, _, u, u0, k, _, w⟩
  · cases e0.symm.trans u.2
  cases e0.symm.trans u0
  rw [u0] at y; rw [u]
  simp only [Option.bind_some, w] at y ⊢
  refine ⟨fun e => y ?_, fun c' e => by rw [funext e]⟩
  simp only [tB, play_bind] at e ⊢
  rcases rr_sy _ _ _ _ _ _ _ _ cs (h ++ x) (h0 ++ x0) (by simp [k, l, l0]) with v | ⟨_, _, _, _, v, _⟩
  · rw [v.2]; rfl
  · rw [v] at e; cases e
variable [Fintype Cell] {ε : ℝ} (h : P.OK ε)
include h
theorem g2_spec (o ζ y) : ∑ a, desc (P.crd ζ a) (P.uh o * cmb P.BK (16 * P.H) y) * (X ^ 16 + X) ^ (a : ℕ) = cmb P.B (16 * P.H + 127) (P.g2F o ζ y) := by
  have mK : Mon P.BK := h.mon.map ι
  refine epsilon_spec (cmb_ex h.mon _ _ ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ => ?_)))
  rw [mul_comm]
  exact deg_mul_lt (d := 7 * 16) (natDegree_pow_le.trans (Nat.mul_le_mul (by omega) (by compute_degree))) ((desc_deg _ _).trans_lt
    (deg_mul_lt (d := 15) (natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (cmb_deg mK 16 _))) (cmb_deg mK _ _) le_rfl)) (by omega)
theorem zeta_ok (o) {ζ} (gd : P.good ζ) (y) : ∑ a ∈ range (P.H + 7), ι (P.g2F o ζ y (15 + 16 * a)) * (P.BK a).eval ζ = (cmb P.BK P.H fun a => dot 16 (wt P.R.L o) fun j => y (sw j + 16 * a)).eval ζ := by
  have mK : Mon P.BK := h.mon.map ι
  have e := congrArg (fun q => lam ζ (q.map ι)) (g2_spec h o ζ y).symm
  rw [← lam_cmb h]
  refine Eq.trans ?_ (e.trans (lam_mod _ ?_))
  · have : ∀ a j, j < 16 → lam ζ (P.BK (j + 16 * a)) = if j = 15 then (P.BK a).eval ζ else 0 := fun a j l => by
      rw [BK, h.comp a j l, Polynomial.map_mul, map_comp]
      simp only [Polynomial.map_add, Polynomial.map_pow, map_X]
      rw [lam_comp, ← BK, ← BK, lam_low _ ((mK j).2.trans_lt l)]
      split_ifs with y
      · rw [← y]; nth_rw 2 [← (mK j).2]; rw [(mK j).1.coeff_natDegree, mul_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [(mK j).2]; omega), mul_zero]
    rw [show 16 * P.H + 127 = 16 * (P.H + 7) + 15 by ring]
    simp only [cmb, Polynomial.map_sum, Polynomial.map_mul, map_C, map_sum (lam ζ)]
    simp only [← smul_eq_C_mul, map_smul, smul_eq_mul, ← BK.eq_1]
    rw [sum_range_add _ (16 * _), sum_split, sum_eq_zero (s := range 15) fun j m => by
      have l := mem_range.mp m; rw [add_comm, this _ j (by omega), if_neg (by omega), mul_zero], add_zero]
    exact sum_congr rfl fun a _ => by rw [sum_congr rfl fun j m => by rw [this a j (mem_range.mp m)]]; simp
  · generalize P.uh o * _ = q
    have : q = ∑ a, (desc (P.crd ζ a) q).map ι * C ζ ^ (a : ℕ) := by
      ext n; simp only [finsetSum_coeff, ← C_pow, coeff_mul_C, coeff_map, desc_coeff, h.crd ζ gd]
    nth_rw 2 [this]
    rw [Polynomial.map_sum, ← sum_sub_distrib]
    exact dvd_sum fun a _ => by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_X, ← mul_sub]; exact (sub_dvd_pow_sub_pow _ _ _).mul_left _
/-- Perfect completeness: whatever the masks, coins and hash, the verifier of NL.sound accepts what the honest prover releases. -/
theorem complete {N : NL F K Cell} (kd : N.kd = 16 * P.H) (hN : N.OK ε) {o : K} (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m, P.dK (enc m) = (m.getD · 0))
    (hG : ∀ g : ℕ → P.kk, ∀ i < P.K1, P.dG (eG (vec P.K1 (g ·))) i = g i) (hF : ∀ g : ℕ → F, ∀ i < 16 * P.H + 127, P.dF (eF (vec (16 * P.H + 127) fun i => ι (g i))) i = g i)
    (hS : ∀ (e : ℕ → F) (z : K), z ∈ P.kk → P.d0 (eS (vec P.w (fun i => ι (e i)) ++ [z])) = z ∧ ∀ i < P.w, P.dU (eS (vec P.w (fun i => ι (e i)) ++ [z])) i = e i)
    {px J1 J2 f u} (R : N.Rel (N.bits P.w f) px) (hT : ∀ x : Fin P.n, T x = eS (P.colF N f u (P.pt x))) :
    Acp [enc, eG, eF] St T (P.prover N o px J1 J2 (P.wire eG eF eS) f u) [] (P.V (N.front P.dK px)) := by
  have e0 : enc ∈ [enc, eG, eF] := by simp
  have r4 : ∀ l : List ℕ, (∀ m ∈ l, m = 4) → ∀ m ∈ l, P.R.OK m := fun l a m b => a m b ▸ h.R.1
  refine .commit (.chal e0 fun s _ => .send (e := eG) (by simp) ?_)
  rw [andThen_bind]
  refine (NL.front_fol hd).acc e0 _ ?_
  rintro h1 ⟨m, x, v⟩ _ p rfl
  have ev : v = dot N.kd (N.outF (m, x, v)).2.1 (N.yF P.w m x f) := (NL.front_post hN ho R _ _ _ p).trans (by simp only [NL.outF, fun k => NL.co_sum N P.w m.b m.c x (f · k)]; rfl)
  have ey : ∀ a : F, (cmb P.BK (16 * P.H) (trunc N.kd (N.yF P.w m x f))).eval (ι a) = ∑ i : Fin P.w, (N.outF (m, x, v)).1 i * ι ((cmb P.B N.kd (f i)).eval a) := fun a => by
    rw [← kd, cmb_congr (f := trunc _ _) _ fun i l => if_pos l]
    simp only [NL.outF, NL.yF, NL.g0, fun k => (NL.co_sum N P.w m.b m.c x (f · k)).symm, cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_hom, map_sum, map_mul, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  replace ev : (N.outF (m, x, v)).2.2 = dot (16 * P.H) (N.outF (m, x, v)).2.1 (trunc N.kd (N.yF P.w m x f)) := by rw [← kd, dot_tr]; exact ev
  rw [wire, vec_getD]
  generalize N.outF (m, x, v) = a, trunc N.kd (N.yF P.w m x f) = y at *
  simp only [tA, gad, andThen_bind]
  refine (rr_fol hd _ _ _ _ _).acc e0 _ ?_
  rintro h2 b _ p2 rfl
  have c1 := rr_post (d := 1) (fun n k f a => by simpa using a k) 0 _ (r4 _ (by simp)) _ _ _ _ (by rw [ev, dot, sum_split, sum_comm (s := range P.H), ← sum_sw]; simp [pdot, dot]) _ _ _ p2
  have dh := (hd _).trans (vec_getD P.H fun i => dot 16 (wt P.R.L b.1) fun j => y (sw j + 16 * i))
  refine .send e0 ?_
  beta_reduce; rw [IP.check, if_pos (by rw [dh, ← dot, dot_tr]; simpa [pdot, dot] using c1)]
  refine .chal e0 fun ζ h3 => ?_
  unfold check; split_ifs with gd; swap; exact .abort
  rw [IP.check, if_pos gd]
  refine .send (e := eF) (by simp) ?_
  beta_reduce; rw [IP.check, if_pos (by rw [dh, cmb_congr (f := trunc _ _) _ fun i l => if_pos l, ← zeta_ok h _ gd]; exact sum_congr rfl fun i l => by rw [hF _ _ (by have := mem_range.mp l; omega)])]
  refine .chal e0 fun q h4 => ?_
  rw [andThen_bind]
  refine (rr_fol hd _ _ _ _ _).acc e0 _ ?_
  rintro h5 d _ p3 rfl
  refine Acp.readF _ _ _ ?_
  simp only [hT]
  rw [if_pos]; · exact .ret
  generalize hg : eG _ = g, hg2 : eF _ = g2, hc : (fun j => eS (P.colF N f u (P.pt (P.ps q.1 j)))) = c at p3 ⊢
  simp only [fun j => congrFun hc j]
  have := rr_post (d := 1) (fun n k f a => by simpa using a k) (∑ j : Fin P.t, q.2 ^ (j.1 + 1) * (P.d0 (c j) + P.χ * ι (P.es b.1 a.1 ζ (P.pt (P.ps q.1 j)) (c j)))) _ (r4 _ (by simp)) _ _ _ _ ?_ _ _ _ p3
  · simpa [pdot, dot] using this
  let er := fun (x : Fin P.n) c => (cmb P.BK (16 * P.H + P.r) (P.dG g)).eval (ι (P.pt x)) + (P.d0 c + ∑ i : Fin P.w, zv P.B P.e s i (P.pt x) * ι (P.dU c i)) +
    P.χ * ι ((cmb P.B (16 * P.H + 127) (P.dF g2)).eval (P.pt x) + P.es b.1 a.1 ζ (P.pt x) c)
  refine Eq.trans (b := ∑ j : Fin P.t, q.2 ^ (j.1 + 1) * er (P.ps q.1 j) (c j)) (sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_).symm ?_
  · have k := hS (fun i => (cmb P.B N.kd (f i)).eval (P.pt (P.ps q.1 j))) ((cmb P.BK P.K1 (u ·)).eval (ι (P.pt (P.ps q.1 j)))) (by
      simp only [cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_hom]; exact sum_mem fun i _ => mul_mem (u i).2 (h.kk.2.1 _))
    rw [← colF, congrFun hc j] at k
    simp only [er, es, ← hg, ← hg2, cmb_congr _ (hG _), cmb_congr _ (hF _), k.1, fun i : Fin P.w => k.2 i i.2, ← epsilon_spec (gz_ex h kd s f) _, ← g2_spec h, ← ey, eval_finsetSum, eval_mul, desc_eval,
      eval_pow, eval_add, eval_X, map_add, CharTwo.add_self_eq_zero, mul_zero, add_zero]
    simp only [gF, Subfield.coe_add, cmb, map_add, add_mul, sum_add_distrib, eval_add, CharTwo.add_self_eq_zero]
  have tr : ∀ n ≤ 1024 * P.nh, ∀ a f : ℕ → K, ∑ b ∈ range P.nh, ∑ i ∈ range 1024, a (P.ix i + 1024 * b) * trunc n f (P.ix i + 1024 * b) = ∑ i ∈ range n, a i * f i := fun n l a f => by
    rw [sum_congr rfl fun b _ => h.ix fun i => a (i + 1024 * b) * trunc n f (i + 1024 * b), ← sum_split 1024 P.nh fun i => a i * trunc n f i,
      ← sum_subset (range_mono l) fun i _ m => by simp [trunc, mt mem_range.mpr m]]
    exact sum_congr rfl fun i m => by rw [trunc, if_pos (mem_range.mp m)]
  have it : ∀ n (f : ℕ → F) i, ι (trunc n f i) = trunc n (fun i => ι (f i)) i := fun n f i => by unfold trunc; split_ifs <;> simp
  rw [sum_comm, show [4, 4, 4, 4, 4].prod = 1024 by norm_num, sum_product, pdot, dot, List.length_nil, sum_range_zero, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_product, Fintype.sum_bool, pu, wi, if_true, Bool.false_eq_true, if_false, mul_assoc, ← mul_sum, it, mul_add _ (trunc _ _ _), sum_add_distrib, mul_left_comm _ P.χ]
  rw [tr _ h.nh.1 fun i => ι ((P.B i).eval _), tr _ h.nh.2.1 fun i => ι ((P.B i).eval _), tr _ h.nh.2.2.1 fun i => if P.zm i then zv P.B P.e s i _ else 0, sum_range (n := P.w)]
  simp only [er, h.nh.2.2.2 _ (Fin.is_lt _), if_true, cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply, map_add, map_sum, map_mul, coe_aeval_eq_eval, mul_comm (ι (eval _ _))]
  ring
end SP
#print axioms SP.complete
end TowerProofs
