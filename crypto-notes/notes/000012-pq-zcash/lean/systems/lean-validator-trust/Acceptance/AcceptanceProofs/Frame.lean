import Acceptance.AcceptanceProofs.Tree
import Validator.ValidatorProofs.Gen
import PolyMultipliers.GeneratorDeltas
/-! A complete tree gives a program on G that writes an accepted seal. -/
open Finset Classical PolyMultLevels
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator.SealLevels
open TapeTheorems _root_.ByteValidator.Core
def Rnd (ix : ℕ) (p : Pt) : Prop := Gp p ∧ p[5]! = 2 ∧ ix ≤ val ((p.drop 1).take 4)
theorem Pr_mod_ge {N m : ℕ} (d : m ∣ N) (h : 0 < N) : 1 / m ≤ PolyMultLevels.Pr (fun x : Fin N => x.1 % m = 0) := by
  obtain ⟨k, rfl⟩ := d
  have p := Nat.pos_of_mul_pos_right h
  have : #(univ : Finset (Fin k)) ≤ #{x : Fin (m * k) | x.1 % m = 0} := card_le_card_of_injOn (fun j => ⟨m * j, Nat.mul_lt_mul_of_pos_left j.2 p⟩)
    (fun j _ => by simp) fun a _ b _ e => Fin.ext (Nat.eq_of_mul_eq_mul_left p (Fin.mk.inj e))
  rw [PolyMultLevels.Pr_def, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [card_fin] at this
  exact_mod_cast (Nat.mul_comm m k).trans_le (Nat.mul_le_mul_right m this)
theorem bad_coin {n f0 f1 : ℕ} (hn : n < 1022) (hf : f1 ≤ n) : PolyMultLevels.Pr (fun x : Fin n → F => ¬ offSub (.ofFn x) f0 f1) ≤ 1 / 2 := by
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
theorem good_coin {b n f0 f1 : ℕ} (hb : b < 32) (hn : n < 1022) (hf : f1 ≤ n) :
    1 / 2 ^ (b + 1) ≤ (U Ans).P fun a => (ground a b && offSub (coins a n) f0 f1) = true := by
  have x : 1 / 2 ^ b ≤ PolyMultLevels.Pr fun a : Ans => ground a b := by
    have := Pr_slice (σ := fun t : Fin 8 => (0, ⟨48 + t, by omega⟩)) (fun x y e => by simpa [Fin.ext_iff] using e) (i := inferInstance)
      fun x => val (List.ofFn x) % 2 ^ b = 0
    refine le_trans (by simp) ((Pr_mod_ge (N := 256 ^ 8) (m := 2 ^ b) ((pow_dvd_pow 2 (by omega : b ≤ 8 * 8)).trans (by rw [pow_mul]; rfl))
      (by positivity)).trans_eq (((PolyMultLevels.Pr_congr fun a => ?_).trans this).trans (PolyMultLevels.Pr_equiv (valE 8) fun x => x.1 % 2 ^ b = 0)).symm)
    rw [ground, slice_eq _ (by rw [(a 0).2]; decide), beq_iff_eq]; rfl
  have y := (coin_law hb hn fun x => ¬ offSub (.ofFn x) f0 f1).trans (mul_le_mul_of_nonneg_left (bad_coin hn hf) (by positivity))
  simp only [← coins_eq] at y
  have z := (PolyMultLevels.Pr_mono (E := fun a : Ans => ground a b) fun a u => by by_cases v : offSub (coins a n) f0 f1 <;> simp [u, v]).trans
    (PolyMultLevels.Pr_or_le (fun a => (ground a b && offSub (coins a n) f0 f1) = true) fun a => ground a b ∧ ¬ offSub (coins a n) f0 f1)
  rw [P_unif, pow_succ, ← one_div_mul_one_div]
  linarith
theorem rpt_ix (b ix st buf c) : val (((rpt b ix st buf c).drop 1).take 4) = ix % 256 ^ 4 := by
  rw [← val_le]; simp [rpt, gp, le]
theorem rpt_inj {b ix st buf i j} (hi : i < 256 ^ 8) (hj : j < 256 ^ 8) (e : rpt b ix st buf i = rpt b ix st buf j) : i = j := by
  have := congrArg (·.drop 40) e
  simp only [rpt, gp_40] at this
  rw [fit_eq (n := 88) (by simp [fit_len]), fit_eq (n := 88) (by simp [fit_len]), List.append_assoc, List.append_assoc] at this
  exact le_inj hi hj (List.append_inj_left (List.append_cancel_left this) (by simp))
theorem grind_ex {h : Log} {b n f0 f1 ix st buf j a} (x : h (rpt b ix st buf j) = some a) (y : (ground a b && offSub (coins a n) f0 f1) = true)
    (z : ∀ i < j, ∃ a, h (rpt b ix st buf i) = some a ∧ ¬ (ground a b && offSub (coins a n) f0 f1) = true) :
    ∀ m c, c ≤ j → j < c + m → grind h b n f0 f1 ix st buf m c = some a
  | 0, _, _, _ => by omega
  | m + 1, c, u, v => by
    rcases u.eq_or_lt with rfl | u
    · rw [grind, x, Option.bind_some, if_pos y]
    · obtain ⟨a', p, q⟩ := z c u
      rw [grind, p, Option.bind_some, if_neg q, grind_ex x y z m _ u (by omega)]
theorem ones_ex (l) : ∀ r, ones (List.replicate r true ++ false :: l) = some (r, l)
  | 0 => rfl
  | r + 1 => by rw [List.replicate_succ, List.cons_append, ones, ones_ex l r]; rfl
theorem num_ex : ∀ k x, x < 2 ^ k → ∃ l : List Bool, l.length = k ∧ SealLevels.num l = x
  | 0, _, h => ⟨[], rfl, by rw [SealLevels.num]; omega⟩
  | k + 1, x, h => let ⟨l, u, v⟩ := num_ex k (x / 2) (by omega)
    ⟨(x % 2 == 1) :: l, congrArg (· + 1) u, by rw [SealLevels.num, v]; rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e] <;> omega⟩
theorem nonce_ex {b j} (hb : b ≤ 24) (hj : j < 2 ^ (b + 1) * 24) : ∃ (l : List Bool) (c : ℕ), (l ≠ [] ∧ l.length ≤ 113 ∧ c ≤ j ∧ j < c + min (2 ^ (b - 1)) 64) ∧
    ∀ r, nonce b (l ++ r) = some (c, r) := by
  have p := Nat.two_pow_pos (b - 1)
  have q := Nat.mod_lt j p
  have a : 2 ^ (b + 1) ≤ 2 ^ (b - 1) * 2 ^ 2 := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have c : 2 ^ (b - 1) ≤ 2 ^ 6 * 2 ^ (b - 7) := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have d : j / 2 ^ (b - 1) < 96 := Nat.div_lt_of_lt_mul (by omega)
  have e := Nat.div_add_mod' j (2 ^ (b - 1))
  obtain ⟨l, u, v⟩ := num_ex (b - 7) (j % 2 ^ (b - 1) / 64) (by omega)
  refine ⟨.replicate (j / 2 ^ (b - 1)) true ++ false :: l, j / 2 ^ (b - 1) * 2 ^ (b - 1) + 64 * (j % 2 ^ (b - 1) / 64), ⟨by simp, by simp; omega, by omega, by omega⟩, fun r => ?_⟩
  rw [nonce, List.append_assoc, List.cons_append, ones_ex, Option.bind_some]
  simp only [List.take_left' u, List.drop_left' u, u, v, and_true, if_pos (show j / 2 ^ (b - 1) ≤ 511 by omega)]
def bitsOf (s : Str) : List Bool := s.flatMap fun b => (List.range 8).map b.1.testBit
theorem byte_ex : ∀ x : Fin 8 → Bool, (List.range 8).map (Fin.ofNat 256 (Nat.ofBits x)).1.testBit = List.ofFn x := by decide +kernel
theorem bits_ex : ∀ n (l : List Bool), l.length = 8 * n → ∃ s : Str, s.length = n ∧ bitsOf s = l
  | 0, l, h => ⟨[], rfl, (List.length_eq_zero_iff.1 h).symm⟩
  | n + 1, l, h => by
    obtain ⟨s, u, v⟩ := bits_ex n (l.drop 8) (by simp; omega)
    refine ⟨.ofNat 256 (Nat.ofBits fun i : Fin 8 => l[i.1]'(by omega)) :: s, congrArg (· + 1) u, ?_⟩
    rw [bitsOf, List.flatMap_cons, byte_ex, ← bitsOf, v]
    refine Eq.trans (congrArg (· ++ _) (List.ext_getElem (by simp; omega) fun i _ _ => by rw [List.getElem_ofFn, List.getElem_take])) (List.take_append_drop 8 l)
variable {α : Type} {P : α → List Tr → Prop} {sid : Str} {g h : Log}
theorem quiet {i j} (n : New (Rnd i) g) (x : Grow Qt g h) (l : i ≤ j) : New (Rnd j) h := fun p y =>
  n.ext x (fun p u v => v.2 (by rw [kd, u.2.1]; rfl)) p ⟨y.1, y.2.1, l.trans y.2.2⟩
theorem run_ex (hs : sid.length = 32) (e : XP α) : ∀ Us σ d g st (buf : Str) ix rs (ro : Bool), e.Comp (fun a Us σ _ => σ = 0 ∧ P a Us) Us σ d →
    List.Forall₂ (fun t r => t.Ok ∧ Built g sid t r) Us rs → New (Rnd ix) g → ix + d ≤ 256 ^ 4 → (16 ∣ buf.length ∧ buf.length ≤ 48 ∧ (σ = 0 → buf = []) ∧ (σ ≤ 1 → ro = false)) →
    Reach Gp (fun h => ∃ (s : Str) (nb : List Bool), ∃ a st' ix' rs' Us', (P a Us' ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us' rs' ∧ 8 * s.length + nb.length ≤ 128 * d ∧
      16 * nb.length ≤ 113 * d ∧ (σ ≠ 0 → nb ≠ [])) ∧ ∀ pad : List Bool, pad.length < 8 → pad.all (!·) →
      e.run h sid ⟨s, nb ++ pad, st, buf, ix, rs, ro⟩ = some (a, ⟨[], pad, st', [], ix', rs', false⟩)) (2 ^ 27 * d) g (d / 2 ^ 28) := by
  have bm : ∀ {g h : Log} {Us rs}, g.Le h → List.Forall₂ (fun t r => t.Ok ∧ Built g sid t r) Us rs → List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us rs :=
    fun u => .imp fun _ _ => .imp_right (.mono u)
  have em : ∀ d n : ℕ, ((d - n : ℕ) : ℝ) / 2 ^ 28 ≤ d / 2 ^ 28 := fun d n => by gcongr; omega
  induction e with
  | pure a =>
    rintro Us _ d g st buf ix rs ro ⟨rfl, p⟩ b - - ⟨-, -, u, v⟩
    refine (Reach.here ⟨[], [], a, st, ix, rs, Us, ⟨p, b, by simp, by simp, fun x => absurd rfl x⟩, fun pad x y => ?_⟩).le (Nat.zero_le _) (by positivity)
    rw [u rfl, v zero_le_one, XP.run, if_pos (by simpa [x] using y)]; rfl
  | fail => exact fun _ _ _ _ _ _ _ _ _ => False.elim
  | send n c k ih =>
    rintro Us σ d g st buf ix rs ro ⟨l, s0, e0, x⟩ b nw bd ⟨u, v, -, w⟩
    have t : (buf ++ (s0 ++ zero c)).length = buf.length + 16 * n := by simp [e0]
    refine ((r_drain ((buf ++ (s0 ++ zero c)).length / 64) st ix (buf ++ (s0 ++ zero c)) g).sure (fun _ => And.left) (by positivity) fun h y ⟨st1, e1⟩ =>
      (ih _ Us _ _ h st1 ((buf ++ (s0 ++ zero c)).drop (64 * ((buf ++ (s0 ++ zero c)).length / 64))) (ix + (buf ++ (s0 ++ zero c)).length / 64) rs ro x (bm y.1 b) (quiet nw y (Nat.le_add_right _ _)) (by omega)
        ⟨by rw [List.length_drop]; omega, by rw [List.length_drop]; omega, by omega, fun z => w (by omega)⟩).imp
        fun h' z ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ⟨s0 ++ s, nb, a, st', ix', rs', Us',
          ⟨p1, p2, by rw [List.length_append]; omega, by omega, fun _ => p5 (by omega)⟩, fun pad i j => ?_⟩).le (by omega) (em _ _)
    have o : s0.length = 16 * n - c := by omega
    simp only [XP.run, List.take_left' o, List.drop_left' o]
    rw [if_pos (by simp [e0]), (Sq.drain' _ _ _ _).mono z.1 e1]
    exact q pad i j
  | round b n f0 f1 k ih =>
    rintro Us σ d g st buf ix rs ro ⟨⟨l, hb, hn, hf⟩, x⟩ bt nw bd ⟨-, v, -, -⟩
    have M : 2 ^ (b + 1) ≤ 2 ^ 25 := Nat.pow_le_pow_right two_pos (by omega)
    have ri : ∀ j, val (((rpt b ix st buf j).drop 1).take 4) = ix := fun j => (rpt_ix ..).trans (Nat.mod_eq_of_lt (by omega))
    refine ((Reach.grind (b + 1) 24 (rpt b ix st buf) _ (good_coin (by omega) hn hf) (fun i _ j _ => rpt_inj (by omega) (by omega))
      fun j _ => nw _ ⟨gp_G (by omega) .., by simp [rpt, gp, le], (ri j).ge⟩).bind (by rintro _ ⟨_, -, rfl⟩; exact gp_G (by omega) ..) (by positivity)
      fun h y ⟨j, hj, ⟨a0, e1, e2⟩, e3⟩ => (ih _ Us _ _ h (lab a0) [] (ix + 1) rs false (x (coins a0 n) (tab_size _ _) (Bool.and_eq_true_iff.1 e2).2) (bm y.1 bt)
        (fun p z => (y.2 p (by rintro ⟨_, -, rfl⟩; have := z.2.2; rw [ri] at this; omega)).trans (nw p ⟨z.1, z.2.1, by have := z.2.2; omega⟩)) (by omega)
        (by simp)).imp fun h' z ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, _⟩, q⟩ => ?_).le (by omega) (by rw [Nat.cast_sub l]; norm_num; linarith)
    · obtain ⟨m, c, ⟨m1, m2, m3, m4⟩, m5⟩ := nonce_ex hb hj
      refine ⟨s, m ++ nb, a, st', ix', rs', Us', ⟨p1, p2, by rw [List.length_append]; omega, by rw [List.length_append]; omega, by simp [m1]⟩, fun pad i j => ?_⟩
      simp only [XP.run]
      rw [if_pos ⟨by omega, hn, v⟩, List.append_assoc, m5, Option.bind_some, (Sq.grind' _ _ _ _ _ _ _ _ _).mono z.1 (grind_ex e1 e2 e3 _ _ m3 m4)]
      exact q pad i j
  | root l lN k ih =>
    rintro Us σ d g st buf ix rs ro ⟨⟨l, s1⟩, t, o, rfl, x⟩ b nw bd ⟨-, v, -, w⟩
    obtain rfl := w s1
    refine ((r_tree hs o).sure (fun _ => And.left) (by positivity) fun h1 y1 ⟨rt, r1, r2⟩ =>
      (r_drain ((buf.length + 63) / 64) st ix (fit (64 * ((buf.length + 63) / 64)) buf) h1).sure (fun _ => And.left) (by positivity) fun h2 y2 ⟨st1, e1⟩ =>
      (r_dig (k := 9) (by omega) 0 0 (ix + (buf.length + 63) / 64) st1 (rt ++ le 8 (5 + 16 * t.l + 256 * lN))).sure (fun _ => And.left) (by positivity) fun h3 y3 ⟨st2, e2⟩ =>
      (ih () _ _ _ h3 st2 [] (ix + (buf.length + 63) / 64 + 1) (rs ++ [rt]) true x (bm (y2.1.trans y3.1) (List.rel_append (bm y1.1 b) (.cons ⟨o, r2⟩ .nil)))
        (quiet nw (y1.trans (y2.trans y3)) (by omega)) (by omega) (by simp)).imp
        fun h' z ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ⟨rt ++ s, nb, a, st', ix', rs', Us',
          ⟨p1, p2, by rw [List.length_append]; omega, by omega, fun _ => p5 (by omega)⟩, fun pad i j => ?_⟩).le (by omega) (em _ _)
    simp only [XP.run, List.take_left' r1, List.drop_left' r1]
    rw [if_pos (by simp [r1]), (Sq.drain' _ _ _ _).mono (y3.1.trans z.1) e1, Option.bind_some, (Sq.sd _).mono z.1 e2]
    exact q pad i j
  | cols j l nb N qs k ih =>
    rintro Us σ d g st buf ix rs ro ⟨t, e, ⟨l, rfl, rfl, rfl, u⟩, x⟩ b nw bd v
    obtain ⟨jl, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have jr := jl.trans_eq b.length_eq
    refine ((ih _ Us σ _ g st buf ix rs ro x b nw (by omega) v).imp fun h' z ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ?_).le (by omega) (em _ _)
    obtain ⟨o, bt⟩ := (List.forall₂_iff_get.1 (bm z.1 b)).2 j jl jr
    obtain ⟨s0, e1, e2⟩ := open_ex o bt u
    refine ⟨s0 ++ s, nb, a, st', ix', rs', Us', ⟨p1, p2, by rw [List.length_append]; omega, by omega, p5⟩, fun pad i j => ?_⟩
    simp only [XP.run]
    rw [List.getElem?_eq_getElem jr, Option.bind_some]
    exact (congrArg (Option.bind · _) (e2 s)).trans (q pad i j)
/-- **The closer.** -/
theorem frame_full {e : XP α} {D} (hD : D ≤ 2 ^ 16) (x : e.Comp (fun a Us σ _ => σ = 0 ∧ P a Us) [] 1 D) (hs : sid.length = 32) (nw : New (Rnd 0) g) :
    Reach Gp (fun h => ∃ s r, s.length ≤ 16 * D + 3 ∧ e.verify h sid s = some r ∧
      ∃ Us, P r.1 Us ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us r.2.1) (2 ^ 27 * D) g (D / 2 ^ 28) := by
  refine (run_ex hs e [] 1 D g sid [] 0 [] false x .nil nw (by omega) (by simp)).imp
    fun h _ ⟨s, nb, a, st', ix', rs', Us', ⟨p1, p2, p3, p4, p5⟩, q⟩ => ?_
  have := List.length_pos_iff.2 (p5 one_ne_zero)
  obtain ⟨y, u, v⟩ := bits_ex ((nb.length + 7) / 8) (nb ++ .replicate (8 * ((nb.length + 7) / 8) - nb.length) false) (by simp; omega)
  have w : val (le 2 y.length) = y.length := (val_le _ _).trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨le 2 y.length ++ (y ++ s), (a, rs', st' ++ le 8 (ix' - 1)), by simp; omega, ?_, Us', p1, p2⟩
  rw [bitsOf] at v
  simp only [XP.verify, List.take_left' (le_len 2 _), ← List.drop_drop, List.drop_left' (le_len 2 _), w, List.take_left', List.drop_left', v]
  rw [if_pos ⟨by omega, by simp [hs]⟩, q _ (by simp; omega) (by simp)]; rfl
theorem frame_done {e : XP α} {D} (hD : D ≤ 2 ^ 16) (x : e.Comp (fun _ Us σ _ => σ = 0 ∧ Us ≠ []) [] 1 D) (hs : sid.length = 32) (nw : New (Rnd 0) g) :
    Reach Gp (fun h => ∃ s r, s.length ≤ 16 * D + 3 ∧ e.verify h sid s = some r ∧ r.2.1 ≠ []) (2 ^ 27 * D) g (D / 2 ^ 28) :=
  (frame_full (P := fun _ Us => Us ≠ []) hD x hs nw).imp fun _ _ ⟨s, r, a, b, _, p, q⟩ => ⟨s, r, a, b, fun z => p (List.forall₂_nil_right_iff.1 (z ▸ q))⟩
end ByteValidator.SealLevels
#print axioms ByteValidator.SealLevels.frame_done
