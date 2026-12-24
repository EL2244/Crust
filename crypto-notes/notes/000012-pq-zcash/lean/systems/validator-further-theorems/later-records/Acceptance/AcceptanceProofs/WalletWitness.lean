import Acceptance.AcceptanceProofs.PaymentBlock
import Acceptance.WalletRows.PaymentStatement
import Acceptance.AcceptanceProofs.JoinWords
import Acceptance.AcceptanceProofs.Solve
import Authority.AuthorityProofs.TableTest
/-! Ports, paths and seats of a witness. -/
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
theorem two01 {P : ℕ → Prop} (a : P 0) (b : P 1) : ∀ j < 2, P j := fun j l => by interval_cases j; exacts [a, b]
end ByteValidator.LedgerBytes
