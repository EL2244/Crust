import SignerRow.DeviceUnforgeability
import SignerRow.ProverStops
/-! The device releases: a run refuses (a stop, or no nonce under the cap) with probability at most (34 + LR) 2^-126, for any function off its steps. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding PT SlotPrograms CompiledCircuits.BlakeRowVerifier TowerField
open LedgerRules.ChainCircuits (W4)
attribute [local irreducible] instFintypeQ fK fD pr
variable {α β : Type} {c : Par} {t : ℕ} {E : α → Prop} {a : ℝ}
/-- steps from the counter t on are read from ω, all else from f -/
noncomputable def up (t : ℕ) (f ω : ro.Ω) (z : In) : Out := if kind z = 1 ∧ t ≤ z.1.toNat then ω z else f z
def Bnd (t : ℕ) (p : OP In Ent α) (E : α → Prop) (b : ℝ) : Prop := ∀ f, pr (fun ω => E (p.run (ro.ans (up t f ω)))) ≤ b
theorem up_up {t'} (l : t ≤ t') (f) (P : ro.Ω → Prop) : pr (fun ω => P (up t f ω)) = av fun ω => pr fun ω' => P (up t' (up t f ω) ω') := by
  let e : ro.Ω × ro.Ω ≃ ro.Ω × ro.Ω := Function.Involutive.toPerm (fun p => (up t' p.1 p.2, up t' p.2 p.1)) fun p => Prod.ext (funext fun x => by simp only [up]; split <;> rfl) (funext fun x => by simp only [up]; split <;> rfl)
  refine .trans ?_ ((congrArg pr (funext fun p => congrArg P (funext fun z => ?_))).trans (pr_avg fun p : ro.Ω × ro.Ω => P (up t' (up t f p.1) p.2)) : pr (fun p => P (up t f (e p).1)) = _)
  · rw [pr_equiv e fun p => P (up t f p.1), pr_swap, pr_avg]; exact (av_const _).symm
  · show up t f (up t' p.1 p.2) z = _; unfold up; split_ifs <;> first | rfl | omega
theorem ans_up {z} (n : ¬ (kind z = 1 ∧ t ≤ z.1.toNat)) (f ω) : ro.ans (up t f ω) z = ro.ans f z := by
  have s : ∀ d, ∀ j < 3, up t f ω (SQ.sq z d j) = f (SQ.sq z d j) := fun d j l => if_neg fun x => absurd (x.1.symm.trans (SQ.is z d j l).1) (by omega)
  simp only [Sq.cell, show up t f ω z = f z from if_neg n, s _ 0, s _ 1, s _ 2, Nat.reduceLT]
attribute [local irreducible] av
theorem Bnd.mono {t' b p} (h : Bnd t' p E a) (l : t ≤ t') (u : a ≤ b) : Bnd t p E b := fun f => (up_up l f fun g => E (p.run (ro.ans g))).trans_le ((av_le fun _ => (h _).trans u).trans (av_const _).le)
theorem Bnd.only {n} {p : OP In Ent β} {k} (o : Only (kind · ≠ 1) p n) (h : ∀ x, Bnd t (k x) E a) : Bnd t (p.bind k) E a := by
  induction o with
  | ret => exact h _
  | ask z _ ih => exact fun f => (congrArg pr (funext fun ω => by rw [OP.bind, OP.run, ans_up fun x => z x.1])).trans_le (ih _ f)
theorem Bnd.ask {z k} {φ : Out → ℝ} (u : kind z = 1) (h : ∀ y : Cell, Bnd (z.1.toNat + 1) (k (z, y)) E (φ y.1)) : Bnd z.1.toNat (.ask z k) E (av φ) := fun f => by
  rw [up_up (Nat.le_succ _) f fun g => E ((OP.ask z k).run (ro.ans g))]
  refine (av_le (g := fun ω => φ (ω z)) fun ω => ?_).trans_eq ((by convert av_upd z fun ω : In → Out => φ (ω z) : _ = _).trans (by simp only [Function.update_self, av_const]))
  exact (congrArg pr (funext fun ω => by rw [OP.run, ans_up fun x => Nat.not_succ_le_self _ x.2])).trans_le ((h _ _).trans_eq (congrArg φ (if_pos (And.intro u le_rfl))))
theorem pd {X : Type} [Fintype X] (p : X → Prop) {_ : DecidablePred p} : (av fun x => if p x then 1 else 0) = pr p := by convert (pr_eq p).symm
theorem gr_pr {b} (l : b ≤ 32) (B : Q → Prop) : let γ := pr fun y : Out => gr b (y, (default : Out × Out × Out)); 1 / 2 ^ b ≤ γ ∧ pr (fun y : Out => gr b (y, (default : Out × Out × Out)) ∧ B (eQ.el (y, (default : Out × Out × Out)) 2)) = γ * pr B := by
  let e : Out ≃ (K × K × Leaf.Dg) × K × K := ⟨fun y => ((y.2.d, y.2.c, y.1), y.2.a, y.2.b), fun x => (x.1.2.2, ⟨x.2.1, x.2.2, x.1.2.1, x.1.1⟩), fun _ => rfl, fun _ => rfl⟩
  let G := fun x : K => x &&& .ofNat 64 ((2 ^ b - 1) * 2 ^ 32) = 0
  have k := fun B : Q → Prop => ((pr_equiv e fun x => G x.1.1 ∧ B (eQ.k x.2)).trans (pr_and (fun x : K × K × Leaf.Dg => G x.1) fun x => B (eQ.k x))).trans (congrArg (_ * ·) (pr_equiv (eQ.kE card_Q) B))
  have p1 : ∀ {X : Type} [Fintype X] [Nonempty X], pr (fun _ : X => True) = 1 := by intros; rw [pr_eq]; simp [av_const]
  have g := k fun _ => True; have u := pr_and G fun _ : K × Leaf.Dg => True; simp only [and_true, p1, mul_one] at g u
  refine ⟨le_of_le_of_eq ?_ (g.trans u).symm, (k B).trans (congrArg (· * _) g.symm)⟩
  have := (pr_equiv HiddenFolds.eb _).trans (HiddenFolds.pr_comp (g := fun j : Fin b => (⟨32 + j, by omega⟩ : Fin 64)) (fun _ _ z => by simpa [Fin.ext_iff] using z) (· = fun _ => false))
  refine le_trans (le_of_eq (.trans ?_ this.symm)) (pr_mono fun x h => BitVec.eq_of_getLsbD_eq fun i m => ?_)
  · rw [pr_eq, av, sum_ite_eq' univ, if_pos (mem_univ _)]; simp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases u : 32 ≤ i ∧ i - 32 < b
  · rw [show x.getLsbD i = false from (congrArg _ (by simp; omega)).trans (congrFun h ⟨_, u.2⟩)]; simp
  · simp; omega
theorem cap_le {γ : ℝ} {b} (l : 1 / 2 ^ b ≤ γ) (u : γ ≤ 1) : (1 - γ) ^ 2 ^ (b + 7) ≤ 1 / 2 ^ 128 := by
  have g : 0 ≤ γ := le_trans (by positivity) l
  rw [pow_add, pow_mul, ← one_div_pow]; refine pow_le_pow_left₀ (pow_nonneg (by linarith) _) ((le_div_iff₀ two_pos).2 ?_) _
  have := (div_le_iff₀ (by positivity)).1 l; have h := one_add_mul_le_pow (show -2 ≤ γ by linarith) (2 ^ b); push_cast at h
  exact (mul_le_mul_of_nonneg_left (show 2 ≤ (1 + γ) ^ 2 ^ b by linarith) (pow_nonneg (by linarith) _)).trans ((mul_pow ..).ge.trans (pow_le_one₀ (by nlinarith) (by nlinarith)))
attribute [local irreducible] tg in
theorem Bnd.absorb {l b} {B : Q → Prop} {k : Cell → OP In Ent α} (a0 : 0 ≤ a) (bl : b ≤ 25) (hB : pr B ≤ 3 / Fintype.card Q) : ∀ r i z d, z + r < 255 → (∀ y, gr b y → ¬ B (eQ.el y 2) → Bnd (tg 1 (z + r + 1) 0) (k y) E a) →
    Bnd (tg 1 z 0) ((absorb l b r i z d).bind k) E (a + 1 / 2 ^ 126)
  | r + 1, i, z, d, u, h => by
    have e := pnt_tag (k := 1) (by omega) z 0 d
    exact (Bnd.ask (e _).2 fun y => (absorb a0 bl hB r _ (z + 1) _ (by omega) (add_right_comm z 1 r ▸ h)).mono (by rw [(e _).1]; unfold tg; omega) le_rfl).mono (by rw [(e _).1]; unfold tg; omega) (av_const _).le
  | 0, j, z, d, u, h => by
    obtain ⟨g1, g2⟩ := gr_pr (b := b) (by omega) B; generalize e : pr (fun y : Out => gr b (y, (default : Out × Out × Out))) = γ at g1 g2
    have g0 : γ ≤ 1 := e ▸ pr_le_one _; have b0 := pr_nonneg B
    have st : ∀ n i (p : Cell → OP In Ent α), i < 2 ^ 32 → (∀ y, gr b y → p y = k y) → (∀ y, ¬ gr b y → Bnd (tg 1 z (i + 1)) (p y) E (a + (pr B + (1 - γ) ^ n))) → Bnd (tg 1 z i) (.ask (stp d l j z i) (p ·.2)) E (a + (pr B + (1 - γ) ^ (n + 1))) := fun n i p v w x => by
      have s := pnt_tag (k := 1) (by omega) z i d; rw [Nat.mod_eq_of_lt v, Nat.mod_eq_of_lt (by omega)] at s
      refine (Bnd.ask (φ := fun y => a + (pr B + (1 - γ) ^ n) + (if gr b (y, (default : Out × Out × Out)) ∧ B (eQ.el (y, (default : Out × Out × Out)) 2) then 1 else 0) + -(pr B + (1 - γ) ^ n) * if gr b (y, (default : Out × Out × Out)) then 1 else 0) (s _).2 fun y => ?_).mono (s _).1.ge ?_
      · simp only [(s _).1, show gr b (y.1, (default : Out × Out × Out)) = gr b y from rfl, show eQ.el (y.1, (default : Out × Out × Out)) 2 = eQ.el y 2 from rfl]
        by_cases g : gr b y; swap; · simpa only [g, false_and, if_false, mul_zero, add_zero, tg, add_assoc] using x y g
        rw [w y g]; by_cases q : B (eQ.el y 2)
        · exact fun f => (pr_le_one _).trans (by simp only [g, q, and_self, if_true]; linarith)
        · exact (h y g q).mono (by unfold tg; omega) (by simp only [g, q, and_false, if_true, if_false]; linarith)
      · rw [av_add, av_add, av_const, av_mul, pd, pd, g2, e]; exact le_of_eq (by ring)
    have : ∀ n i, i + n < 2 ^ 32 → Bnd (tg 1 z i) ((srch (stp d l j z) b n i).bind k) E (a + (pr B + (1 - γ) ^ (n + 1))) := fun n => by
      induction n with
      | zero => exact fun i v => st 0 i k v (fun _ _ => rfl) fun _ _ _ => (pr_le_one _).trans (by rw [pow_zero]; linarith)
      | succ n ih => exact fun i v => st _ i (fun y => (if gr b y then .ret y else srch _ b n (i + 1)).bind k) (by omega) (fun _ g => by rw [if_pos g]; rfl) fun _ g => by rw [if_neg g]; exact ih _ (by omega)
    have p := Nat.pow_le_pow_right two_pos (show b + 7 ≤ 32 by omega); have p0 := Nat.two_pow_pos (b + 7)
    refine (this _ 0 (by omega)).mono le_rfl (add_le_add_right ((add_le_add hB (Nat.sub_add_cancel p0 ▸ cap_le g1 g0 :)).trans_eq ?_) _)
    rw [card_Q]; norm_num
/-- each coin that passes its test has at most three values from which the prover may stop; (elements, ground bits) -/
inductive Liv : PT Q Cell β → List (ℕ × ℕ) → Prop
  | last {m q} : Liv (.send m (.ret q)) []
  | msg {m k b l} (B : Q → Prop) : pr B ≤ 3 / Fintype.card Q → (∀ y, gr b y → ¬ B (eQ.el y 2) → Liv (k y) l) → Liv (.send m (.send [] (.coin k))) ((m.length, b) :: l)
theorem Liv.ch {n f b l} {ψ : Cell → α} {_ : DecidablePred (gr b)} {k : α → PT Q Cell β} (B) {j : ℝ} (u : pr B ≤ j / Fintype.card Q) (v : j ≤ 3) (h : ∀ y, ¬ B (eQ.el y 2) → Liv (k (ψ y)) l) :
    Liv (.send (vec n f) (chal (fun y => if gr b y then some (ψ y) else none) k)) ((n, b) :: l) :=
  cast (congrArg (fun n => Liv _ ((n, b) :: l)) (by simp [vec] : (vec n f).length = n)) (.msg B (u.trans (by gcongr)) fun y g q => by beta_reduce; rw [if_pos g]; exact h y q)
theorem Liv.c0 {n f b l} {ψ : Cell → α} {_ : DecidablePred (gr b)} {k : α → PT Q Cell β} (h : ∀ t, Liv (k t) l) : Liv (.send (vec n f) (chal (fun y => if gr b y then some (ψ y) else none) k)) ((n, b) :: l) :=
  .ch (fun _ => False) (j := 0) ((pr_false fun _ => id).trans_le (by simp)) (by norm_num) fun _ _ => h _
theorem Liv.rP {L b l st} {M : List Q → ℕ → Q} {_ : DecidablePred (gr b)} {k : _ → PT Q Cell β} (I : ℕ → List Q → Prop) {j : ℝ} (s : ∀ n rs, I (n + 1) rs → (pr fun r => ¬ I n (rs ++ [r])) ≤ j / Fintype.card Q) (v : j ≤ 3) :
    ∀ n rs u, I n rs → (∀ a, I 0 a.1 ∧ a.1.length = rs.length + n → Liv (k a) l) → Liv ((rP (fun y => if gr b y then some (eQ.el y 2) else none) st (fun rs => vec L (M rs)) n rs u).bind k) (.replicate n (L, b) ++ l)
  | 0, _, _, i, h => h _ ⟨i, rfl⟩
  | n + 1, rs, _, i, h => cast (congrArg (fun n => Liv _ ((n, b) :: _)) (by simp [vec] : (vec L (M rs)).length = L)) (.msg _ ((s n rs i).trans (by gcongr)) fun y g q => by
    beta_reduce; rw [if_pos g]; exact Liv.rP I s v n _ _ (not_not.1 q) fun a x => h a (by simpa [add_assoc, add_comm 1] using x))
theorem ex_of {p : Q → Prop} (h : pr (¬ p ·) ≤ 2 / Fintype.card Q) : ∃ x, p x := by_contra fun q => absurd (h.trans' (pr_mono (p := fun _ => True) fun x _ y => q ⟨x, y⟩)) (by rw [pr_eq, card_Q]; simp [av_const]; norm_num)
theorem gp_liv (o : c.ok = true) (z : c.hz = true) (m : c.s.m < 62 + 2 * c.s.LR) (x) (M : Ms (CC c x)) : ∃ p, (FF c x).gp M = .coin p ∧ ∀ y, Liv (p y) c.fr := by
  have h := ho o z x; replace m : (FF c x).m < (FF c x).L + 61 := by show c.s.m < 1 + 2 * c.s.LR + 61; omega
  refine ⟨_, rfl, fun _ => (show (c.s.K0 + c.s.r, _) :: (.replicate 9 (2, _) ++ (.replicate 6 (2, _) ++ (2, _) :: (.replicate 7 (2, _) ++ (.replicate 7 (1, c.s.x + 0) ++ (.replicate c.s.LR (2, _) ++ _))))) = c.fr from rfl) ▸
    .c0 fun t => .rP (fun _ rs => N0 (ew ((FF c x).ta t) rs)) (fun _ _ => ew_step) (by norm_num) _ _ _ nofun fun a i => .rP (fun _ => N01) (fun _ _ => n01_step) (by norm_num) _ _ _ nofun fun b y => let w := M.m 3 ⟨(FF c x).ta t, a.1, b.1, [], [], [], 0, 0, 0, 0⟩; .ch _ (root2 (w 1) (w 0)) (by norm_num) fun th w =>
    .rP (fun _ => N01) (fun _ _ => n01_step) (by norm_num) _ _ _ nofun fun r u => .rP (fun _ => N0) (fun _ _ => n0_step) (by norm_num) _ _ _ nofun fun s v => ?_⟩
  have g := fun o => (⟨⟨⟨⟨i.1, y.1⟩, not_not.1 w⟩, u.1⟩, v.1⟩ : Fr.GSeal ⟨_, a.1, b.1, r.1, s.1, o, _, _, _, 0⟩)
  refine .rP (fun k rs => N01 rs ∧ ∃ i < 2 ^ k, folds rs _ i ≠ 0) (fun _ _ => u_step) le_rfl _ _ _ (Fr.aT_nz h m (g []) ⟨i.2, y.2, u.2, v.2⟩) fun o w => ?_
  have e := Fr.be_step h m (g o.1) ⟨i.2, y.2, u.2, v.2⟩ (w.2.trans (zero_add _)) w.1
  obtain ⟨_, q, -⟩ := ex_of e
  rw [PT.check, if_pos (by exact q)]
  exact .ch _ e (by norm_num) fun y q => by rw [PT.check, if_pos (by exact (not_not.1 q).2)]; exact .c0 fun _ => .last
theorem Liv.bnd {x h l} {p : PT Q Cell β} (v : Liv p l) : ∀ H y, H.length % 2 = 0 → c.fr.drop (H.length / 2) = l → (∀ n ∈ l, 0 < n.1 ∧ n.2 ≤ 25) → 1 + c.nc + nbs (H.map enc) + (l.map (nb <| 2 * ·.1)).sum < 256 →
    Bnd (tg 1 (1 + c.nc + nbs (H.map enc)) 0) (plO (coB c x h) p H y) (· = none) (l.length * (1 / 2 ^ 126)) := by
  induction v with
  | last => intro H y a _ _ _ f; rw [plO, (co_msg x h a ..).1]; exact (pr_false nofun).trans_le (by simp)
  | @msg m k b l B u _ ih =>
    intro H y a e s w; have := s _ (.head _); rw [List.map_cons, List.sum_cons] at w; dsimp only at w
    have z : nb (2 * m.length) - 1 + 1 = nb (2 * m.length) := by unfold nb; omega
    have n : nbs ((H ++ [m] ++ [[]]).map enc) = nbs (H.map enc) + nb (2 * m.length) := by simp [nbs, enc_len, show nb 0 = 0 from rfl]
    rw [plO, (co_msg x h a ..).1, OP.bind, plO, (co_msg x h a ..).2, List.getD_eq_getElem?_getD, ← List.head?_drop, e, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine .absorb (by positivity) this.2 u _ _ _ _ (by omega) fun y g q => ?_
    rw [add_assoc, z, add_assoc, ← n]
    exact ih y g q _ _ (by simp; omega) (by rw [show _ / 2 = H.length / 2 + 1 by simp, ← List.drop_drop, e]; rfl) (fun n m => s n (.tail _ m)) (by omega)
attribute [local irreducible] Fr.gp Fr.hon Par.fr
theorem pub_bnd (o : c.ok = true) (z : c.hz = true) (y : c.nr < 256 ∧ c.s.m < 62 + 2 * c.s.LR ∧ c.s.x ≤ 22 ∧ c.s.gq ≤ 25) (x h M) : Bnd 0 ((coB c x h [] default).bind (plO (coB c x h) ((FF c x).gp (C := CC c x) M) [])) (· = none) ((34 + c.s.LR) / 2 ^ 126) := by
  obtain ⟨s1, s2⟩ := fr_le o; have el := (Par.el o).1
  have nr : c.nr = 1 + c.nc + (c.fr.map (nb <| 2 * ·.1)).sum := by rw [Par.nr, Par.sf, List.map_map]; rfl
  have nc : c.nc = (c.s.t + 1) / 2 := rfl
  have as : ∀ {α β γ} (p : OP In Ent α) (f : α → OP _ _ β) (g : β → OP _ _ γ), (p.bind f).bind g = p.bind fun a => (f a).bind g := fun p _ _ => by induction p <;> simp only [OP.bind, *]
  obtain ⟨q, eq, lv⟩ := gp_liv o z y.2.1 x M; have s := pnt_tag (k := 1) (by omega) 0 0 (CompiledCircuits.dg c.DK 0)
  rw [eq, show coB c x h [] default = OP.bind _ _ from rfl, as]
  refine (Bnd.ask (s _).2 fun u => ?_).mono (Nat.zero_le _) (av_const _).le
  rw [OP.bind, as]
  exact .only ((lev_only ..).mono (by omega) le_rfl) fun g => (Bnd.absorb (B := fun _ => False) (by positivity) (Nat.zero_le _) ((pr_false fun _ => id).trans_le (by positivity)) _ _ _ _ (by omega)
    fun v _ _ => ((lv v).bnd [] v rfl rfl (fun n m => by have := s1 n m; omega) (by simp only [nbs, List.map_nil, List.sum_nil]; omega)).mono (by simp only [nbs, tg]; omega) le_rfl).mono (by rw [(s _).1]; simp [tg]) (by rw [s2]; push_cast; exact le_of_eq (by ring))
attribute [local irreducible] coB plO
theorem Dev.bnd {Key Tk Rq M} {d : Dev c Key Tk Rq M} (K : d.OK) (co : d.co = coB c) (y : c.nr < 256 ∧ c.s.m < 62 + 2 * c.s.LR ∧ c.s.x ≤ 22 ∧ c.s.gq ≤ 25) (a r k) : Bnd 0 (d.sgn.run a r k) (·.1 = none) ((34 + c.s.LR) / 2 ^ 126) :=
  .only (.askL _ fun _ _ => ne_of_eq_of_ne (pnt_tag (k := 5) (by omega) ..).2 (by omega)) fun g => .only (.askL _ fun _ _ => ne_of_eq_of_ne (colP_is two_pos ..).1 (by omega)) fun u =>
    .only (.askL _ fun _ _ => ne_of_eq_of_ne (colP_is one_lt_two ..).1 (by omega)) fun h f => (congrArg pr (funext fun ω => by rw [show d.sgn.pub _ _ _ _ = OP.bind _ _ from rfl, run_bnd, co]; rfl)).trans_le (pub_bnd K.num.1 K.num.2.1 y _ _ _ f)
/-- THE DEVICE RELEASES, on any ask, request and k, for any function f off the steps -/
theorem releases {net chw m} (t : okD c net chw m = true) (y : c.nr < 256 ∧ c.s.m < 62 + 2 * c.s.LR ∧ c.s.x ≤ 22 ∧ c.s.gq ≤ 25) (a r k f) :
    pr (fun ω => (((signerB c net chw m).sgn.run a r k).run (ro.ans (up 0 f ω))).1 = none) ≤ (34 + c.s.LR) / 2 ^ 126 := Dev.bnd (signerB_ok t) rfl y a r k f
#print axioms releases
end TowerProofs.SqueezeOracle
