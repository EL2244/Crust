import Acceptance.AcceptanceProofs.PaymentBlock
import Acceptance.AcceptanceProofs.LedgerTree
import Acceptance.AcceptanceProofs.Solve
import Authority.AuthorityProofs.TableTest
/-! The wallet's witness meets the whole relation. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option exponentiation.threshold 300
set_option maxRecDepth 4000
namespace ByteValidator.LedgerBytes
open ExecLedger
attribute [local irreducible] H name fmd lk aes sw fldB
theorem cat_drop : ∀ i (l : List (ℕ × ℕ)), cat l / 2 ^ ((l.take i).map (·.1)).sum = cat (l.drop i)
  | 0, _ => Nat.div_one _
  | _ + 1, [] => Nat.div_one _
  | i + 1, z :: l => by
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, pow_add, ← Nat.div_div_eq_div_mul, cat, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), zero_add, cat_drop i l, List.drop_succ_cons]
theorem cat_at (i n) {x l} (e : x = cat l) (h : ((l.take i).map (·.1)).sum = n) : x / 2 ^ n = cat (l.drop i) := e ▸ h ▸ cat_drop i l
theorem cat_mod (n v l) : cat ((n, v) :: l) % 2 ^ n = v % 2 ^ n := by rw [cat, Nat.add_mul_mod_self_left, Nat.mod_mod]
theorem cat_lt : ∀ l : List (ℕ × ℕ), cat l < 2 ^ (l.map (·.1)).sum
  | [] => Nat.one_pos
  | z :: l => by
    rw [cat, List.map_cons, List.sum_cons, pow_add]
    exact (Nat.add_lt_add_right (Nat.mod_lt _ (Nat.two_pow_pos _)) _).trans_le ((Nat.add_comm _ _).trans_le (Nat.mul_le_mul_left _ (cat_lt l)))
theorem cat_le {k} {s : Str} (h : s.length = k) (l) : le k (cat ((8 * k, val s) :: l)) = s :=
  val_inj (by simp [h]) (by rw [ExecLedger.val_le, show 256 = 2 ^ 8 from rfl, ← pow_mul, cat_mod, pow_mul]; exact Nat.mod_eq_of_lt (h ▸ ExecLedger.val_lt s))
attribute [local irreducible] cat le
theorem po_gen {y0 y1 y2 y3 B nu pc : Str} {p x P : ℕ} (e : P = cat [(512, val (H y0)), (512, val (H y1)), (512, p * val (H y2)), (512, p * val (H y3)), (512, val (H B)), (512, val (H B)),
    (256, val nu), (10176, x), (64, 0), (896, val pc)]) (l : nu.length = 32 ∧ pc.length = 112) : let q := portsOf P
    (q.y0 0 = H y0 ∧ q.y0 1 = H y1) ∧ (p = 1 → q.y1 0 = H y2 ∧ q.y1 1 = H y3) ∧ (p = 0 → P / 2 ^ 1024 % 2 ^ 1024 = 0) ∧ (q.B = H B ∧ q.B' = H B) ∧ le 112 (P / 2 ^ 13568) = pc ∧
    le 32 (P / 2 ^ 3072) = nu ∧ P / 2 ^ 13504 % 2 ^ 64 = 0 ∧ (∀ n < 10176, P.testBit (3328 + n) = x.testBit n) ∧ P < 2 ^ 14464 := by
  have d := fun i n => cat_at i n e
  have a : ∀ y l, le 64 (cat ((512, val (H y)) :: l)) = H y := fun y l => cat_le (H_len _) l
  simp only [portsOf]
  rw [d 0 (512 * 0) (by simp), d 1 (512 * 1) (by simp), d 2 (1024 + 512 * 0) (by simp), d 3 (1024 + 512 * 1) (by simp), d 4 2048 (by simp), d 5 2560 (by simp), d 9 13568 (by simp), d 6 3072 (by simp), d 8 13504 (by simp)]
  simp only [List.drop_succ_cons, List.drop_zero, a]
  refine ⟨⟨trivial, trivial⟩, fun h => by simp only [h, one_mul, a, and_self], fun h => ?_, ⟨trivial, trivial⟩, cat_le l.2 _, cat_le l.1 _, cat_mod _ _ _, fun n m => ?_,
    e.trans_lt ((cat_lt _).trans_eq (congrArg (2 ^ ·) (by simp)))⟩
  · rw [h, zero_mul, zero_mul, cat, cat, Nat.zero_mod, zero_add, zero_add, ← mul_assoc, ← pow_add, show (512, 0).1 + (512, 0).1 = 1024 from rfl, Nat.mul_mod_right]
  · have := congrArg (·.testBit n) (cat_mod 10176 x [(64, 0), (896, val pc)])
    simp only [Nat.testBit_mod_two_pow, m, decide_true, Bool.true_and] at this
    rw [add_comm, ← Nat.testBit_div_two_pow, d 7 3328 (by simp)]; exact this
theorem climbs {t p y} (l : y.length = 64) : ∀ n, (∀ i < n, (p i).2.length = 64) → (climb t p y n).length = 64 ∧ Climbs (fun _ => True) t y n (climb t p y n)
  | 0, _ => ⟨l, rfl⟩
  | n + 1, h => by
    have a := climbs (t := t) l n fun i m => h i (by omega)
    have b := h n (by omega)
    refine ⟨H_len _, _, _, ?_, ?_, trivial, rfl, ?_⟩ <;> unfold pairOf <;> split <;> simp only [a, b, true_or, or_true]
theorem emp_len : ∀ n, (emp n).length = 64
  | 0 => rfl
  | _ + 1 => H_len _
theorem pad_len : ∀ n, (padN n).length = 64
  | 0 | _ + 1 => H_len _
theorem up_idle (y) : ∀ n ≤ 19, upL 25 (padT.getD · []) y n = climb 25 idle.p y n
  | 0, _ => rfl
  | n + 1, l => by rw [upL, up_idle y n (by omega), padT_get (by omega)]; rfl
theorem name_in (y) : 0 < val (name y) ∧ val (name y) < 2 ^ 256 - 1 := by
  have := ExecLedger.val_lt ((H (two 12 0 y [])).take 32)
  rw [List.length_take, H_len] at this
  rw [name, nmf, ExecLedger.val_le]; omega
theorem seat_up {a : Acct} (f : a.Fits) {p} (l : p < 16) : ∀ n ≤ 4, (a.node n (p / 2 ^ n)).length = 64 ∧ (n < 4 → (a.node n (p / 2 ^ n ^^^ 1)).length = 64) ∧
    upAt p (fun n => a.node n (p / 2 ^ n ^^^ 1)) (a.node 0 p) n = a.node n (p / 2 ^ n) ∧ ClimbsAt (fun _ => True) p (a.node 0 p) n (a.node n (p / 2 ^ n))
  | 0, _ => ⟨(f.2.2.2 _ (by omega)).1, fun _ => (f.2.2.2 _ (Nat.xor_lt_two_pow (n := 4) (by omega) (by decide))).1, by simp [upAt], by simp [ClimbsAt]⟩
  | n + 1, h => by
    obtain ⟨a1, a2, a3, a4⟩ := seat_up f l n (by omega)
    have := (by decide : ∀ p < 16, ∀ n < 4, 2 * (p / 2 ^ (n + 1)) = (if p.testBit n then p / 2 ^ n ^^^ 1 else p / 2 ^ n) ∧
      2 * (p / 2 ^ (n + 1)) + 1 = if p.testBit n then p / 2 ^ n else p / 2 ^ n ^^^ 1) p l n h
    refine ⟨H_len _, fun _ => H_len _, by rw [upAt, a3, Acct.node, this.2, this.1]; split <;> rfl, _, _, ?_, ?_, trivial, rfl, ?_⟩ <;> (try rw [this.2]) <;> (try rw [this.1]) <;> split <;>
      first | exact a1 | exact a2 h | exact a4
variable {c : Cfg} {W : Wal} {X : Type} {fl : Nets X} {L : ℕ} (ok : W.Ok c fl L) (hm : Str)
theorem two01 {P : ℕ → Prop} (a : P 0) (b : P 1) : ∀ j < 2, P j := fun j l => by interval_cases j; exacts [a, b]
include ok
theorem has (zd y z) : W.Has c hm (W.stmt c fl.net zd y z) := by
  refine And.elim Wal.Has.mk ?_
  have v := ok.val; have t := ok.time; have l := ok.len.1; have er := era_mono (c := c) (s := c.delay) (t := W.t + c.delay); unfold Wal.Time at t
  simp only [List.map, List.cons.injEq] at l
  obtain ⟨f, t1, ps, ky⟩ := ok.acct
  have kl := (f.2.2.2 _ ps).2 _ _ ky
  have su := seat_up f ps
  have s4 := su 4 le_rfl
  rw [show W.ps / 2 ^ 4 = 0 by omega, show W.a.node 0 W.ps = H (two 2 0 (H (vkc W.Y)) W.uw) by rw [Acct.node, ky]; rfl] at s4
  have nf : W.note.Fits := ⟨H_len _, l.2.1, l.2.2.1, by simp [Wal.note], Nat.two_pow_pos _, v.1⟩
  obtain ⟨d0, d1, d2, ⟨b1, b2⟩, d3, d4, d5, d6, d7⟩ := po_gen (P := W.po c hm) rfl ⟨l.2.2.2.2.2.2.2.2.2.2.1, by unfold lk; exact (ApprovalWords.flat_get _ (fun _ => bytes_len _) 7).1⟩
  have B : two 13 (2 + 4096 * 0) (W.th ++ le 8 0 ++ (le 2 (2 ^ W.ps) ++ le 2 0 ++ zero 20)) (H (W.plan c).D3) = (W.plan c).B := by
    simp [Plan.B, two, Wal.plan, l, (by decide +kernel : le 8 0 = zero 8), (by decide : zero 0 = [])]
  have al : (W.stmt c fl.net zd y z).al = (H (bn (2 ^ 39) (H (bn 1 (name (H (W.plan c).B)))))).take 32 := by simp [Wal.stmt, Core.grp, Core.A, Wal.core, Wal.form]
  have p1 : (W.stmt c fl.net zd y z).p = 1 ↔ c.pb W.l := Bool.toNat_eq_one
  generalize W.po c hm = P at *
  have y0 : ∀ j < 2, (portsOf P).y0 j = H (((W.wit c).ins j).yc c (c.ix W.l)) := two01 d0.1 d0.2
  have y1 : c.pb W.l → ∀ j < 2, (portsOf P).y1 j = H (((W.wit c).ins j).yc c (c.ix W.l + 1)) := fun p => two01 (d1 (p1.2 p)).1 (d1 (p1.2 p)).2
  have rd : ∀ f, c.era c.delay ≤ f → f < c.ix W.l → let r := (recs0 (c.ix W.l)).getD f []
      ntops r = 1 ∧ climb 25 idle.p (H (frame 24 0 idle.leaf)) 19 = topAt r 0 := fun f a b => by
    have r := rec_one f (k := []) (by decide)
    rw [show (recs0 (c.ix W.l)).getD f [] = record f [] by simp [recs0, b]]
    exact ⟨r.2.1, by rw [r.2.2, up_idle _ _ le_rfl, Gap.leaf, show idle.k 0 = le 32 0 by decide +kernel]; rfl⟩
  have kk : ∀ t < 4, (idle.k t).length = 32 := fun t _ => by simp only [idle]; split <;> simp
  have gp : ∀ f, val (idle.k 0) < val (W.note.nf c f) ∧ val (W.note.nf c f) < val (idle.k (0 + 1)) := fun f => by
    rw [show val (idle.k 0) = 0 by decide, show val (idle.k (0 + 1)) = 2 ^ 256 - 1 from (ExecLedger.val_le _ _).trans (by decide)]; exact name_in _
  have ac : 2 ^ W.ps < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) ps
  refine ⟨⟨⟨⟨two01 (fun _ => ⟨nf, fun _ _ => trivial, (by omega : c.era _ < _), (climbs (by simp) _ fun _ _ => emp_len _).2, fun f a b => ⟨idle.k, kk, ⟨0, by decide, gp f⟩, trivial, _,
      .inl ⟨0, (rd f a b).1.ge, (rd f a b).2⟩, (climbs (H_len _) _ fun _ _ => pad_len _).2⟩⟩) nofun, two01 nofun fun _ => ⟨rfl, l.2.2.2.2.1⟩, fun j m => ⟨trivial, y0 j m⟩,
      fun p j m => ⟨trivial, y1 (p1.1 p) j m⟩, two01 ⟨l.2.2.2.2.2.1, (by omega : W.v - W.v1 - W.fee < _), trivial, by rw [Wit.out, al]; rfl⟩
        ⟨l.2.2.2.2.2.2.1, (by omega : W.v1 < _), trivial, by rw [Wit.out, al]; rfl⟩,
      congrArg (· % _) (by omega : 0 + (W.v - W.v1 - W.fee) + W.v1 + W.fee + 0 = 0 + W.v + 0 + 0), ⟨by simp [Wal.wit, Wal.plan, l], Nat.two_pow_pos _, Nat.two_pow_pos _⟩,
      fun _ _ => trivial, b1.trans (congrArg H B.symm), by rw [b2, Wit.Bc', show prev (W.stmt c fl.net zd y z).n (W.stmt c fl.net zd y z).g = 0 from (by decide : prev 2 0 = 0)]; exact congrArg H B.symm⟩, two01 (fun _ => ⟨f.2.2.1, trivial, rfl⟩) nofun, ⟨trivial, rfl⟩,
      ⟨(by omega : W.v - W.v1 - W.fee + W.fee = W.v - W.v1), v.2.2.2.1, v.2.2.2.2.2.1, (by omega : W.cap < _), (by omega : W.lmax < _)⟩,
      ⟨⟨rfl, rfl⟩, ac, Nat.two_pow_pos _, ac, Nat.two_pow_pos _, (by decide : 1 < 2 ^ 16)⟩, ⟨H_len _, trivial, rfl⟩,
      ⟨s4.1, f.2.1, trivial, show H W.a.po = _ by rw [Acct.po, t1]; rfl⟩, fun _ => rfl, fun h => absurd rfl h, (by decide : 0 = 1 / 2),
      fun _ => ⟨Nat.one_pos, ps, fun h => absurd rfl h, Nat.testBit_two_pow_self, ⟨kl.1, kl.2, trivial, trivial⟩, s4.2.2.2, l.2.2.2.2.2.2.2.2.1, trivial⟩⟩,
    two01 ⟨nf, f.2.2.1, rfl, nofun, fun _ _ => emp_len _, fun _ => rfl⟩ ⟨⟨nf.1, nf.2.1, nf.2.2.1, nf.2.2.2.1, nf.2.2.2.2.1, Nat.two_pow_pos _⟩, f.2.2.1, rfl, fun _ => rfl, fun _ _ => emp_len _, nofun⟩,
    two01 (fun _ f a b => ⟨kk, (by decide : 0 < 3), (by decide : 0 < 342), gp f, fun _ _ => pad_len _, (rd f a b).2.trans (if_pos (rd f a b).1.ge).symm⟩) nofun, fun p => d2 (by rw [Bool.eq_false_iff.2 (mt p1.2 p)]; rfl),
    ⟨(by omega : W.cap ≤ W.v - W.v1), (by omega : W.v - W.v1 < _), v.2.2.2.2.2.2, rfl, (Nat.xor_zero _).symm, nofun⟩, ⟨by simp [Wal.seat, Wal.more, kl, l], fun t m => (su t m.le).2.1 m⟩,
    fun _ => s4.2.2.1, d3, d4, d5, fun n m => ?_⟩, ⟨fun j m => ⟨trivial, ?_⟩, fun p j m => ⟨trivial, ?_⟩, ⟨trivial, congrArg _ b1.symm⟩, trivial, by simp [b2, Wal.stmt, Core.grp, Wal.core, Wal.form, prev]⟩,
    d7, fun p => by simp [Wal.stmt, Core.grp, Wal.core, Bool.eq_false_iff.2 (mt p1.2 p)]⟩
  · rw [d6 n m, Nat.testBit_xor]
    refine congrArg (· ^^ _) (b2_inj ?_)
    exact (congrArg (tb · n) (fldB_eq ..)).trans ((tb_fld m).trans (by rw [zero_add]; rfl))
  · rw [y0 j m]; interval_cases j <;> rfl
  · rw [y1 (p1.1 p) j m]
    interval_cases j <;> simp [Stmt.nf, Wal.stmt, Core.grp, Wal.core, Wal.form, Wal.names, p1.1 p, Wal.wit, InW.yc, Note.nf]
end ByteValidator.LedgerBytes
