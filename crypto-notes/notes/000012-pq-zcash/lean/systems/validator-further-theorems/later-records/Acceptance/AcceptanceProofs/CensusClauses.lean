import Acceptance.AcceptanceProofs.CellSolution
import Acceptance.WalletRows.CensusEquations
import Authority.AuthorityProofs.RowsRelation
/-! From the facts of the three censuses to the clauses of RelFull. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 4000
namespace ByteValidator
variable {ν : Row → ℕ → F2} {Kn : Str → Prop} {c : Cfg} {x : Stmt} {po : ℕ}
theorem Climbs.path {t y} : ∀ {n r}, Climbs Kn t y n r → ∃ p : ℕ → Bool × Str, (∀ i, (p i).2.length = 64) ∧ ∀ q, (∀ i < n, q i = p i) → climb t q y n = r
  | 0, _, h => ⟨fun _ => (false, zero 64), fun _ => rfl, fun _ _ => h⟩
  | n + 1, _, ⟨a, b, la, lb, _, e, h⟩ => by
    obtain ⟨s, h⟩ : ∃ s : Bool, Climbs Kn t y n (if s then b else a) := h.elim (⟨false, ·⟩) (⟨true, ·⟩)
    obtain ⟨p, l, g⟩ := h.path
    refine ⟨fun i => if i < n then p i else (s, if s then a else b), fun i => ?_, fun q u => ?_⟩
    · dsimp only; split_ifs <;> simp [*]
    · rw [climb, g q fun i m => (u i (by omega)).trans (if_pos m), (u n (by omega)).trans (if_neg (by omega)), e]; cases s <;> rfl
theorem six_of {L V} (h : List.Forall₂ (SegOk ν) L V) : ∀ p, (∀ l ∈ sixB L p, ev ν l = 0) → ∀ m < (L.map (·.1)).sum,
    ν .port (3328 + (p + m)) + ν (bx (118 + (p + m) / 1088) 3) ((p + m) % 1088) = tb (cat V) m := by
  induction h with
  | nil => exact fun _ _ => nofun
  | @cons a v L V e _ ih =>
    intro p g m l
    simp only [sixB, List.forall_mem_append, List.forall_mem_map, List.mem_range] at g
    rw [cat, add_comm (v.2 % _), tb, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), ← e.2, ← e.1]
    split
    · rename_i u
      have := g.1 m u
      rw [ev_cons, ev_cons, ← add_assoc] at this
      rw [c2 this, ← tb]
      cases a.2 with
      | none => simp [ev, tb, b2]
      | some y => simp [ev, tb_fld u]
    · rw [← tb, ← ih _ g.2 (m - a.1) (by rw [List.map_cons, List.sum_cons] at l; omega), show p + a.1 + (m - a.1) = p + m by omega]
theorem hot {D : ℕ → F2} (h : ∀ j < 16, D (512 + j) * ∑ i ∈ range j, D (512 + i) = 0) (pl : ∀ d < 5, D (528 + d) = ∑ n ∈ range 16, tb (n + 16) d * D (512 + n)) :
    fld D 512 16 = (if D 532 = 1 then 2 ^ fld D 528 4 else 0) ∧ (D 532 ≠ 1 → fld D 528 4 = 0) := by
  obtain ⟨a, b⟩ := onehot (e := fun i => D (512 + i)) h
  have s : ∑ i ∈ range 16, D (512 + i) = D 532 :=
    (sum_congr rfl fun n m => by rw [(by decide +kernel : ∀ n < 16, tb (n + 16) 4 = 1) n (mem_range.1 m), one_mul]).symm.trans (pl 4 (by omega)).symm
  have e : ∀ j < 16, D (512 + j) = ∑ n ∈ range 16, (if n = j then 1 else 0) * D (512 + n) := fun j l => by simp [l]
  have z := fun u => a (s.trans ((by decide : ∀ p : F2, p ≠ 1 → p = 0) _ u))
  refine ⟨?_, fun u => fld_zero fun d m => (pl d (by omega)).trans (z u _)⟩
  split
  · obtain ⟨i, l, q⟩ := b (s.trans ‹_›)
    rw [show fld D 528 4 = i from (fld_k (w := i + 16) fun d m => (pl d (by omega)).trans (q _)).trans (by omega)]
    exact (fld_k (w := 2 ^ i) fun j m => by rw [e j m, q, tb, Nat.testBit_two_pow]; by_cases i = j <;> simp [*, b2]).trans
      (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) l))
  · exact fld_zero fun j m => (e j m).trans (z ‹_› _)
variable (P : Pubs (ν .pub) c x) (B : ∀ b < 118, Box Kn (ν (bx b 0)) (ν (bx b 3))) (A : ∀ r < 29, And8 (ν (an r)))
include B A
theorem seat_at {j b y} (l : j < 4) (F : ∀ f ∈ seatF j b, Holds ν f) (h : upAt (seat ν).ps (fun t => bs (ν (bx (3 + t) 3)) 512 64) y j = bs (ν (bx b 0)) 1088 64) :
    upAt (seat ν).ps (fun t => bs (ν (bx (3 + t) 3)) 512 64) y (j + 1) = bs (ν (bx (3 + j) 0)) 1088 64 := by
  simp only [seatF, List.forall_mem_cons] at F
  have k : ∀ s o u : F2, (s = 1 → u = o + s * (o + u) ∧ o = u + s * (o + u)) ∧ (¬ s = 1 → o = o + s * (o + u) ∧ u = u + s * (o + u)) := by decide
  have g : ∀ n < 512, ν (an j) (1024 + n) = ν (bx 2 3) (528 + j) * (ν (bx b 0) (1088 + n) + ν (bx (3 + j) 3) (512 + n)) := fun n m => by
    rw [A j (by omega) n m, F.2.1.hd n m, ← zero_add n, F.1.hd n m]; simp [Src.ev]
  have u := fun n m => F.2.2.1.hd n m; have v := fun n m => F.2.2.2.1.hd n m
  simp only [Src.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at u v
  rw [upAt, h]
  refine ((B (3 + j) (by omega)).1.two (by split <;> simp) (by split <;> simp) ?_ ?_ (F.2.2.2.2.1.pad (by omega)) (by omega)).2 <;>
    split <;> rename_i t <;> rw [show (seat ν).ps.testBit j = true ↔ _ from bit_fld l] at t <;> refine (val_bs ..).trans (fld_ext fun n m => ?_)
  exacts [by rw [u n m, g n m]; exact ((k ..).1 t).1, by rw [u n m, g n m]; exact ((k ..).2 t).1, by rw [v n m, g n m]; exact ((k ..).1 t).2,
    by rw [v n m, g n m]; exact ((k ..).2 t).2]
include P
/-- The key of a real input, and the words of its names. -/
theorem key_ok {j o a} (ho : o ≤ 56) (ha : a ≤ 9) (F : ∀ f ∈ inF j o a, Holds ν f) (cw : val ((inw ν o).cw c) = fld (ν (an a)) 1024 512) (re : (inw ν o).real = true) :
    let i := (inw ν o).o; val (i.kx c) = fld (ν (bx (o + 7) 0)) 0 256 ∧ val (i.kx c ++ c.pid) = fld (ν (bx (o + 7) 0)) 0 512 ∧
      val (wd (i.cm c) 0) = fld (ν (bx (o + 7) 0)) 512 512 := by
  intro i
  simp only [inF, List.forall_mem_append] at F
  obtain ⟨F, w5, w6, wa, -⟩ := F
  simp only [List.forall_mem_cons] at F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e0, e1, e2, f0, f1, f2, g0, g1, g2, -, -, -, h0, h1, h2, -⟩ := F
  have r := of_decide_eq_true re
  have bc : ∀ {r n}, Holds ν (n, [.cp r 0, .bc (bx (o + 7) 3) 512]) → ∀ j < n, ν r j = 1 := fun h j l => (c2 (by simpa [Src.ev] using h j l)).trans r
  rw [InW.cw, if_pos re] at cw
  have e := cw.trans ((gate (A a (by omega)) le_rfl (bc g0)).trans ((if_pos rfl).trans (wrd_ok wa).symm))
  have lw : (wd (i.cm c) 0).length = 64 := by simp [wd, Note.cm]
  have q1 := ((B (o + 5) (by omega)).1.two (t := 8) (i := 0) (a := i.nk) (by simp [i, inw]) lw.le
    (((val_bs ..).trans e0.cp.symm).trans (fld_pad (m := 256) (n := 256) e1.z).symm) (e.trans (wrd_ok w5)) (e2.pad (by omega)) (by omega)).2
  have q2 := ((B (o + 6) (by omega)).1.two (t := 9) (i := 0) (a := i.rcm) (by simp [i, inw]) lw.le
    (((val_bs ..).trans f0.cp.symm).trans (fld_pad (m := 256) (n := 256) f1.z).symm) (e.trans (wrd_ok w6)) (f2.pad (by omega)) (by omega)).2
  refine (fun k => ⟨k, val_cat (m := 256) (n := 256) (by simp [Note.kx]) k (P.pid.1.symm.trans g1.cp.symm), cw.trans g2.cp.symm⟩) ?_
  rw [Note.kx, val_take, val_xor _ _ (by simp), q1, q2, val_bs, val_bs, p256]
  refine (fld_k fun n l => ?_).symm
  have := h0 n l
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero] at this
  rw [gate0 (A _ (by omega)) (by omega) (bc h1) h2.z l, zero_add] at this
  rw [tb_xor, tb_fld (by omega), tb_fld (by omega), c2 this]
omit B in
theorem dum_ok {o a} (ha : a < 29) (F : ∀ f ∈ dumF o a, Holds ν f) (z : Holds ν (64, [.cp (an a) 1088])) (re : (inw ν o).real = false) : (inw ν o).b = x.e := by
  simp only [dumF, List.forall_mem_cons] at F
  refine (num_cut (by omega : 12 ≤ 64)).symm.trans (((Holds.num (l := [_]) (l' := [_]) fun n l => ?_).trans num_cp).trans P.e.2.1)
  have a := A a ha (64 + n) (by have : n < 64 := l; omega)
  rw [← add_assoc, ← add_assoc, z.hd n l, F.2.2.1.hd n l, F.2.2.2.1.hd n l] at a
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero, tb_ones l,
    (by decide : ∀ p : F2, p ≠ 1 → p = 0) _ (of_decide_eq_false re), zero_add, one_mul] at a
  simpa [Src.ev] using a.symm
end ByteValidator
