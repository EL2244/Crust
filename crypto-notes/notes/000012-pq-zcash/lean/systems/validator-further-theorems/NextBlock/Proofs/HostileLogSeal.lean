import NextBlock.Proofs.HostileLog
import NextBlock.Proofs.SealRounds
import Acceptance.AcceptanceProofs.Top
import Mathlib.Analysis.Complex.ExponentialBounds
/-! The closer under a hostile log. -/
open Finset Classical PolyMultLevels
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core SealLevels
def gbits (x : Str) : ℕ := min 24 (x[0]!.1 - 32)
/-- Some round of some seal: 150 2^b nonces were asked, and none grinds with all coins admitted. -/
def DeadG (g : Log) : Prop := ∃ x : Wd 88, ∀ j < 2 ^ gbits x.1 * 150, ∃ a, g (x.1 ++ (le 8 j ++ zero 32)) = some a ∧
  ¬ (ground a (gbits x.1) && offSub (coins a 1021) 0 1021) = true
theorem DeadG.mono (g h : Log) (l : g.Le h) : DeadG g → DeadG h := .imp fun _ x j u => (x j u).imp fun _ => .imp_left (l _ _)
namespace SealLevels
theorem bad_coin' {n f0 f1 : ℕ} (hn : n < 1022) (hf : f1 ≤ n) : PolyMultLevels.Pr (fun x : Fin n → F => ¬ offSub (.ofFn x) f0 f1) ≤ 1 / 150 := by
  have one : ∀ i : Fin n, PolyMultLevels.Pr (fun x : Fin n → F => x i ∈ Sub 64) ≤ 1 / 2 ^ 64 := fun i => by
    have := Pr_inj (σ := fun _ : Unit => i) (fun _ _ _ => rfl) fun x : Unit → F => x () ∈ Sub 64
    refine ((Pr_inst _ _ _).trans (this.trans ((Pr_inst _ _ _).trans (PolyMultLevels.Pr_equiv (Equiv.funUnique Unit F) (· ∈ Sub 64))))).trans_le
      ((PolyMultLevels.Pr_le_of_card (n := 2 ^ 64) (le_of_eq ?_)).trans_eq (by rw [F.card]; norm_num))
    rw [← card64, Fintype.card_subtype]
  refine (PolyMultLevels.Pr_mono fun x u => ?_).trans ((PolyMultLevels.Pr_union univ (fun (i : Fin n) (x : Fin n → F) => x i ∈ Sub 64) fun i _ => one i).trans ?_)
  · simp only [offSub, List.all_eq_true, List.mem_range, not_forall, bne_iff_ne, ne_eq, not_not, frob_eq] at u
    obtain ⟨i, l, e⟩ := u
    have : f0 + i < n := by omega
    rw [getElem!_pos _ _ (by simpa), Array.getElem_ofFn] at e
    exact ⟨⟨_, this⟩, mem_univ _, mem_Sub.2 e⟩
  · have : (n : ℝ) ≤ 1022 := by exact_mod_cast hn.le
    rw [card_fin]; norm_num; linarith
theorem good_coin' {b n f0 f1 : ℕ} (hb : b < 32) (hn : n < 1022) (hf : f1 ≤ n) :
    1 / 2 ^ b * (149 / 150) ≤ (U Ans).P fun a => (ground a b && offSub (coins a n) f0 f1) = true := by
  have x : 1 / 2 ^ b ≤ PolyMultLevels.Pr fun a : Ans => ground a b := by
    have := Pr_slice (σ := fun t : Fin 8 => (0, ⟨48 + t, by omega⟩)) (fun x y e => by simpa [Fin.ext_iff] using e) (i := inferInstance)
      fun x => val (List.ofFn x) % 2 ^ b = 0
    refine le_trans (by simp) ((Pr_mod_ge (N := 256 ^ 8) (m := 2 ^ b) ((pow_dvd_pow 2 (by omega : b ≤ 8 * 8)).trans (by rw [pow_mul]; rfl))
      (by positivity)).trans_eq (((PolyMultLevels.Pr_congr fun a => ?_).trans this).trans (PolyMultLevels.Pr_equiv (valE 8) fun x => x.1 % 2 ^ b = 0)).symm)
    rw [ground, slice_eq _ (by rw [(a 0).2]; decide), beq_iff_eq]; rfl
  have y := (coin_law hb hn fun x => ¬ offSub (.ofFn x) f0 f1).trans (mul_le_mul_of_nonneg_left (bad_coin' hn hf) (by positivity))
  simp only [← coins_eq] at y
  have z := (PolyMultLevels.Pr_mono (E := fun a : Ans => ground a b) fun a u => by by_cases v : offSub (coins a n) f0 f1 <;> simp [u, v]).trans
    (PolyMultLevels.Pr_or_le (fun a => (ground a b && offSub (coins a n) f0 f1) = true) fun a => ground a b ∧ ¬ offSub (coins a n) f0 f1)
  rw [P_unif]
  linarith
theorem _root_.ByteValidator.deadG_rare : Rare DeadG fun T => T * (1 / 2 ^ 200) := by
  have b : ∀ x, 2 ^ gbits x ≤ 2 ^ 24 := fun x => Nat.pow_le_pow_right two_pos (min_le_left _ _)
  refine rare_fam _ _ _ (fun x => Real.exp (-(1 / 2 ^ gbits x.1 * (149 / 150)))) (fun _ => by positivity) (fun x => ((U Ans).P_not _).trans_le
    ((sub_le_sub_left (good_coin' ((min_le_left _ _).trans_lt (by decide)) (by decide) le_rfl) _).trans (Real.one_sub_le_exp_neg _))) (fun x => ?_) (by positivity)
    fun x y i u j v e => ?_
  · rw [← Real.exp_nat_mul, show ((2 ^ gbits x.1 * 150 : ℕ) : ℝ) * -(1 / 2 ^ gbits x.1 * (149 / 150)) = -((149 : ℕ) * 1) by push_cast; field_simp, Real.exp_neg,
      Real.exp_nat_mul, one_div]
    exact inv_anti₀ (by positivity) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _))
  · have := List.append_inj e (x.2.trans y.2.symm)
    exact ⟨Subtype.ext this.1, le_inj (by have := b x.1; omega) (by have := b y.1; omega) (List.append_cancel_right this.2)⟩
theorem off_le {a n f0 f1} (hn : n < 1022) (hf : f1 ≤ n) (x : offSub (coins a 1021) 0 1021) : offSub (coins a n) f0 f1 := List.all_eq_true.2 fun i m => by
  have l := List.mem_range.1 m
  have := List.all_eq_true.1 x (f0 + i) (List.mem_range.2 (by omega))
  rwa [Nat.zero_add, show (coins a 1021)[f0 + i]! = (coins a n)[f0 + i]! by
    rw [coins, coins, tab_get _ (by omega), tab_get _ (by omega), tab_get _ (by omega), tab_get _ (by omega)]] at this
variable {α : Type} {P : α → List Tr → Prop} {sid : Str} {g h : Log}
theorem s_grind {b n f1} (hb : b ≤ 24) (hn : n < 1022) (hf : f1 ≤ n) (f0 ix st buf) : Reach Gp (fun h => DeadG h ∨ ∃ j < 2 ^ b * 150,
    (∃ a, h (rpt b ix st buf j) = some a ∧ (ground a b && offSub (coins a n) f0 f1) = true) ∧
      ∀ i < j, ∃ a, h (rpt b ix st buf i) = some a ∧ ¬ (ground a b && offSub (coins a n) f0 f1) = true) (2 ^ b * 150) g 0 := by
  refine ((Reach.all (P := fun j h => ∃ a, h (rpt b ix st buf j) = some a) (fun _ _ _ l => .imp (l _)) (.range (2 ^ b * 150)) g fun j _ _ _ =>
    (Reach.call _).mono (fun _ e => e ▸ gp_G (by omega) ..) fun _ _ => id).imp fun h _ x => or_iff_not_imp_left.2 fun d => ?_).le (by simp) le_rfl
  have e : ∃ j < 2 ^ b * 150, ∃ a, h (rpt b ix st buf j) = some a ∧ (ground a b && offSub (coins a n) f0 f1) = true := by_contra fun u => by
    have c : gbits (Fin.ofNat 256 (b + 32) :: le 4 ix ++ [2, 0, 0] ++ fit 32 st ++ fit 48 buf) = b := by show min 24 ((b + 32) % 256 - 32) = b; omega
    refine d ⟨⟨Fin.ofNat 256 (b + 32) :: le 4 ix ++ [2, 0, 0] ++ fit 32 st ++ fit 48 buf, by simp [fit_len]⟩, fun j l => ?_⟩
    rw [c] at l ⊢
    refine (x j (List.mem_range.2 l)).imp fun a y => ⟨Eq.trans (congrArg h ?_) y, fun z => u ⟨j, l, a, y, ?_⟩⟩
    · rw [rpt, gp, fit_eq (n := 88) (by simp [fit_len])]; simp [fit_len]
    · exact Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 z).imp_right (off_le hn hf))
  refine ⟨_, (Nat.find_spec e).1, (Nat.find_spec e).2, fun i l => ?_⟩
  have := l.trans (Nat.find_spec e).1
  exact (x i (List.mem_range.2 this)).imp fun a y => ⟨y, fun z => Nat.find_min e l ⟨this, a, y, z⟩⟩
theorem nonce_ex' {b j} (hb : b ≤ 24) (hj : j < 2 ^ b * 150) : ∃ (l : List Bool) (c : ℕ), (l ≠ [] ∧ l.length ≤ 317 ∧ c ≤ j ∧ j < c + min (2 ^ (b - 1)) 64) ∧
    ∀ r, nonce b (l ++ r) = some (c, r) := by
  have p := Nat.two_pow_pos (b - 1)
  have q := Nat.mod_lt j p
  have a : 2 ^ b ≤ 2 ^ (b - 1) * 2 ^ 1 := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have c : 2 ^ (b - 1) ≤ 2 ^ 6 * 2 ^ (b - 7) := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have d : j / 2 ^ (b - 1) < 300 := Nat.div_lt_of_lt_mul (by omega)
  have e := Nat.div_add_mod' j (2 ^ (b - 1))
  obtain ⟨l, u, v⟩ := num_ex (b - 7) (j % 2 ^ (b - 1) / 64) (by omega)
  refine ⟨.replicate (j / 2 ^ (b - 1)) true ++ false :: l, j / 2 ^ (b - 1) * 2 ^ (b - 1) + 64 * (j % 2 ^ (b - 1) / 64), ⟨by simp, by simp; omega, by omega, by omega⟩, fun r => ?_⟩
  rw [nonce, List.append_assoc, List.cons_append, ones_ex, Option.bind_some]
  simp only [List.take_left' u, List.drop_left' u, u, v, and_true, if_pos (show j / 2 ^ (b - 1) ≤ 511 by omega)]
theorem run_sure (hs : sid.length = 32) (e : XP α) : ∀ Us σ d g st (buf : Str) ix rs (ro : Bool) m, e.Comp (fun a Us σ _ => σ = 0 ∧ P a Us) Us σ d →
    List.Forall₂ (fun t r => t.Ok ∧ Built g sid t r) Us rs → e.Rp (fun _ => True) m → (16 ∣ buf.length ∧ buf.length ≤ 48 ∧ (σ = 0 → buf = []) ∧ (σ ≤ 1 → ro = false)) →
    Reach Gp (fun h => DeadG h ∨ ∃ (s : Str) (nb : List Bool), ∃ a st' ix' rs' Us', (P a Us' ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us' rs' ∧ 8 * s.length + nb.length ≤ 128 * d ∧
      nb.length ≤ 317 * m ∧ (σ ≠ 0 → nb ≠ [])) ∧ ∀ pad : List Bool, pad.length < 8 → pad.all (!·) →
      e.run h sid ⟨s, nb ++ pad, st, buf, ix, rs, ro⟩ = some (a, ⟨[], pad, st', [], ix', rs', false⟩)) (2 ^ 28 * d) g 0 := by
  have bm : ∀ {g h : Log} {Us rs}, g.Le h → List.Forall₂ (fun t r => t.Ok ∧ Built g sid t r) Us rs → List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us rs :=
    fun u => .imp fun _ _ => .imp_right (.mono u)
  induction e with
  | pure a =>
    rintro Us _ d g st buf ix rs ro m ⟨rfl, p⟩ b - ⟨-, -, u, v⟩
    refine (Reach.here (.inr ⟨[], [], a, st, ix, rs, Us, ⟨p, b, by simp, by simp, fun x => absurd rfl x⟩, fun pad x y => ?_⟩)).le (Nat.zero_le _) le_rfl
    rw [u rfl, v zero_le_one, XP.run, if_pos (by simpa [x] using y)]; rfl
  | fail => exact fun _ _ _ _ _ _ _ _ _ _ => False.elim
  | send n c k ih =>
    rintro Us σ d g st buf ix rs ro m ⟨l, s0, e0, x⟩ b nw ⟨u, v, -, w⟩
    have t : (buf ++ (s0 ++ zero c)).length = buf.length + 16 * n := by simp [e0]
    refine ((r_drain ((buf ++ (s0 ++ zero c)).length / 64) st ix (buf ++ (s0 ++ zero c)) g).sure (fun _ => And.left) le_rfl fun h y ⟨st1, e1⟩ =>
      (ih _ Us _ _ h st1 ((buf ++ (s0 ++ zero c)).drop (64 * ((buf ++ (s0 ++ zero c)).length / 64))) (ix + (buf ++ (s0 ++ zero c)).length / 64) rs ro m x (bm y.1 b) (nw _)
        ⟨by rw [List.length_drop]; omega, by rw [List.length_drop]; omega, by omega, fun z => w (by omega)⟩).imp
        fun h' z => .imp_right fun ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ⟨s0 ++ s, nb, a, st', ix', rs', Us',
          ⟨p1, p2, by rw [List.length_append]; omega, by omega, fun _ => p5 (by omega)⟩, fun pad i j => ?_⟩).le (by omega) le_rfl
    have o : s0.length = 16 * n - c := by omega
    simp only [XP.run, List.take_left' o, List.drop_left' o]
    rw [if_pos (by simp [e0]), (Sq.drain' _ _ _ _).mono z.1 e1]
    exact q pad i j
  | round b n f0 f1 k ih =>
    rintro Us σ d g st buf ix rs ro o ⟨⟨l, hb, hn, hf⟩, x⟩ bt ⟨o0, nw⟩ ⟨-, v, -, -⟩
    have M : 2 ^ b ≤ 2 ^ 24 := Nat.pow_le_pow_right two_pos hb
    refine ((s_grind hb hn hf f0 ix st buf).sure (n' := 2 ^ 28 * (d - 16)) (fun _ => id) le_rfl fun h y => Or.rec (fun u => (Reach.here (.inl u)).le (Nat.zero_le _) le_rfl)
      fun ⟨j, hj, ⟨a0, e1, e2⟩, e3⟩ => (ih _ Us _ _ h (lab a0) [] (ix + 1) rs false _ (x (coins a0 n) (tab_size _ _) (Bool.and_eq_true_iff.1 e2).2) (bm y.1 bt) (nw _)
        (by simp)).imp fun h' z => .imp_right fun ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, _⟩, q⟩ => ?_).le (by omega) le_rfl
    · obtain ⟨m, c, ⟨m1, m2, m3, m4⟩, m5⟩ := nonce_ex' hb hj
      refine ⟨s, m ++ nb, a, st', ix', rs', Us', ⟨p1, p2, by rw [List.length_append]; omega, by rw [List.length_append]; omega, by simp [m1]⟩, fun pad i j => ?_⟩
      simp only [XP.run]
      rw [if_pos ⟨by omega, hn, v⟩, List.append_assoc, m5, Option.bind_some, (Sq.grind' _ _ _ _ _ _ _ _ _).mono z.1 (grind_ex e1 e2 e3 _ _ m3 m4)]
      exact q pad i j
  | root l lN k ih =>
    rintro Us σ d g st buf ix rs ro m ⟨⟨l, s1⟩, t, o, rfl, x⟩ b nw ⟨-, v, -, w⟩
    obtain rfl := w s1
    refine ((r_tree hs o).sure (fun _ => And.left) le_rfl fun h1 y1 ⟨rt, r1, r2⟩ =>
      (r_drain ((buf.length + 63) / 64) st ix (fit (64 * ((buf.length + 63) / 64)) buf) h1).sure (fun _ => And.left) le_rfl fun h2 y2 ⟨st1, e1⟩ =>
      (r_dig (k := 9) (by omega) 0 0 (ix + (buf.length + 63) / 64) st1 (rt ++ le 8 (5 + 16 * t.l + 256 * lN))).sure (fun _ => And.left) le_rfl fun h3 y3 ⟨st2, e2⟩ =>
      (ih () _ _ _ h3 st2 [] (ix + (buf.length + 63) / 64 + 1) (rs ++ [rt]) true m x (bm (y2.1.trans y3.1) (List.rel_append (bm y1.1 b) (.cons ⟨o, r2⟩ .nil)))
        nw (by simp)).imp
        fun h' z => .imp_right fun ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ⟨rt ++ s, nb, a, st', ix', rs', Us',
          ⟨p1, p2, by rw [List.length_append]; omega, by omega, fun _ => p5 (by omega)⟩, fun pad i j => ?_⟩).le (by omega) le_rfl
    simp only [XP.run, List.take_left' r1, List.drop_left' r1]
    rw [if_pos (by simp [r1]), (Sq.drain' _ _ _ _).mono (y3.1.trans z.1) e1, Option.bind_some, (Sq.sd _).mono z.1 e2]
    exact q pad i j
  | cols j l nb N qs k ih =>
    rintro Us σ d g st buf ix rs ro m ⟨t, e, ⟨l, rfl, rfl, rfl, u⟩, x⟩ b nw v
    obtain ⟨jl, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have jr := jl.trans_eq b.length_eq
    refine ((ih _ Us σ _ g st buf ix rs ro m x b (nw _) v).imp fun h' z => .imp_right fun ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ?_).le (by omega) le_rfl
    obtain ⟨o, bt⟩ := (List.forall₂_iff_get.1 (bm z.1 b)).2 j jl jr
    obtain ⟨s0, e1, e2⟩ := open_ex o bt u
    refine ⟨s0 ++ s, nb, a, st', ix', rs', Us', ⟨p1, p2, by rw [List.length_append]; omega, by omega, p5⟩, fun pad i j => ?_⟩
    simp only [XP.run]
    rw [List.getElem?_eq_getElem jr, Option.bind_some]
    exact (congrArg (Option.bind · _) (e2 s)).trans (q pad i j)
/-- **The closer**, from any log and on all answers. -/
theorem frame_sure {e : XP α} {D} (x : e.Comp (fun a Us σ _ => σ = 0 ∧ P a Us) [] 1 D) (hs : sid.length = 32) (nw : e.Rp (fun _ => True) 1600) :
    Reach Gp (fun h => DeadG h ∨ ∃ s r, s.length ≤ 16 * D + 3 ∧ e.verify h sid s = some r ∧
      ∃ Us, P r.1 Us ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us r.2.1) (2 ^ 28 * D) g 0 := by
  refine (run_sure hs e [] 1 D g sid [] 0 [] false _ x .nil nw (by simp)).imp
    fun h _ => .imp_right fun ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ?_
  have := List.length_pos_iff.2 (p5 one_ne_zero)
  obtain ⟨y, u, v⟩ := bits_ex ((nb.length + 7) / 8) (nb ++ .replicate (8 * ((nb.length + 7) / 8) - nb.length) false) (by simp; omega)
  have w : val (le 2 y.length) = y.length := (val_le _ _).trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨le 2 y.length ++ (y ++ s), (a, rs', st' ++ le 8 (ix' - 1)), by simp; omega, ?_, Us', p1, p2⟩
  rw [bitsOf] at v
  simp only [XP.verify, List.take_left' (le_len 2 _), ← List.drop_drop, List.drop_left' (le_len 2 _), w, List.take_left', List.drop_left', v]
  rw [if_pos ⟨by omega, by simp [hs]⟩, q _ (by simp; omega) (by simp)]; rfl
end SealLevels
/-- **The seal closes** from any log, on all answers, or DeadG. -/
theorem seal_sure {sites front In sid g} (l : sites ≤ 2 ^ 21) (p : ∀ s, sites ≤ s → In s = padIn) (f : FrontC sites front In) (hs : List.length sid = 32)
    (r : (back sites front).Rn 1600) : Reach Gp (fun h => DeadG h ∨ Closed sites front In sid h) (2 ^ 44) g 0 :=
  ((frame_sure (back_full l p f) hs r).imp fun _ _ => .imp_right closed_of).le (by norm_num) le_rfl
end ByteValidator
#print axioms ByteValidator.seal_sure
#print axioms ByteValidator.deadG_rare
