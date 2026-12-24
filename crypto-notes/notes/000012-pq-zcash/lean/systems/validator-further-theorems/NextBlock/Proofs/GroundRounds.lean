import NextBlock.Proofs.FailedNonces
import Acceptance.AcceptanceProofs.GroundRounds
import Acceptance.AcceptanceProofs.TreeMachine
/-! Seven ground rounds from any log. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.SealProver
open CallFormat Q.Sure Tables
theorem go_swap {g a} {t t' : Str} (l : t.length = 64) (l' : t'.length = 64) : ∀ k i f r c p (d : Str) o z, d.length = 80 * k + 16 →
    gbGo g a (k + 1) i f r c p (d ++ t) o = some z → (z.1.take 64).length = 64 ∧ gbGo g a (k + 1) i f r c p (d ++ t') o = some (z.1.take 64 ++ t', z.2)
  | k, i, f, r, c, p, d, o, z, e, h => by
    obtain ⟨y, u, v⟩ := Option.bind_eq_some_iff.1 h
    rw [gbGo, u, Option.bind_some]
    cases k with
    | zero =>
      have w : ∀ s : Str, s.length = 64 → gpt a 2 0 0 ((y 0).1.take 40) ((d ++ s).take 80) = (le 1 a ++ le 1 2 ++ le 2 0 ++ le 4 0 ++ (y 0).1.take 40 ++ d) ++ s := fun s m => by
        rw [List.take_of_length_le (l := d ++ s) (by simp; omega), gpt, zf_self (by simp; omega), List.append_assoc _ d]
      have n : (le 1 a ++ le 1 2 ++ le 2 0 ++ le 4 0 ++ (y 0).1.take 40 ++ d).length = 64 := by simp [(y 0).2, e]
      rw [← Option.some.inj v, gbGo, w t l, w t' l', List.take_left' n]
      exact ⟨n, rfl⟩
    | succ k =>
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at v ⊢
      exact go_swap l l' k _ _ _ _ _ _ _ _ (by simp; omega) v
theorem gb_swap {g a ro z} {s t t' : Str} (l : t.length = 64) (l' : t'.length = 64) (ls : 16 < s.length) (h : gb g a ro (s ++ t) = some z) :
    (z.1.take 64).length = 64 ∧ gb g a ro (s ++ t') = some (z.1.take 64 ++ t', z.2) := by
  simp only [gb, List.length_append, l, l'] at h ⊢
  obtain ⟨k, e⟩ : ∃ k, (s.length + 64 - 1) / 80 = k + 1 := ⟨(s.length + 64 - 1) / 80 - 1, by omega⟩
  rw [e, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at h ⊢
  exact go_swap l l' k _ _ _ _ _ _ _ _ (by simp; omega) h
attribute [local irreducible] H good two frame
theorem tl_len (no i s) : (tl no i s).length = 64 := by simp [tl]
variable {T : Tables} (k : T.Ok) (nO : T.nO ≤ 160) {N no : ℕ} (lN : 0 < N ∧ N ≤ 2 ^ 32) (ln : no < 256)
include k nO lN ln
theorem tries' {i} (li : i < 7) {l r pre : Str} (ll : l.length = 64 ∧ r.length = 64) (lp : 16 < pre.length ∧ pre.length ≤ 512) : ∀ f n g ms, n + f = N →
    (∀ m < n, (∃ u ∈ ms, tip i l r m = u.c1) ∧ ∃ z a, gb g 4 rQ (pre ++ tl no i (tip i l r m)) = some z ∧ g z.1 = some a ∧ ¬ good T i a) →
    (tryO T no i l r pre f n).Sure (DryN N) (fun u h _ => ∃ m < N, ∃ a z, u = some (m, a) ∧ gb h 4 rQ (pre ++ tl no i (tip i l r m)) = some z ∧ h z.1 = some a ∧ good T i a) (8 * f) g ms
  | 0, n, g, ms, b, inv => by
    obtain rfl : n = N := b
    obtain ⟨z, -, e, -⟩ := (inv 0 lN.1).2
    have s := fun m => gb_swap (tl_len ..) (tl_len no i (tip i l r m)) lp.1 e
    refine stop (or_iff_not_imp_left.2 fun c => ⟨(![⟨_, (s 0).1⟩, ⟨l, ll.1⟩, ⟨r, ll.2⟩], ⟨no, ln⟩, ⟨i, li⟩, ⟨T.be, by have := k.n; omega⟩, ⟨T.nO, by omega⟩), ?_, fun x mx => ?_⟩) _ _
    · refine (Finset.card_image_of_injOn fun a u b v w => by_contra fun q => ?_).trans (Finset.card_range _)
      rw [Finset.mem_coe, Finset.mem_range] at u v
      refine c ⟨_, _, (inv a u).1, (inv b v).1, fun y => ?_, List.append_cancel_right (List.append_cancel_left w)⟩
      have := (ExecLedger.two_inj (by unfold shw; omega) (by unfold shw; omega) y).1
      omega
    · obtain ⟨m, u, rfl⟩ := Finset.mem_image.1 mx
      obtain ⟨y, a, v, w, t⟩ := (inv m (Finset.mem_range.1 u)).2
      obtain rfl := Option.some.inj (v.symm.trans (s m).2)
      exact ⟨a, w, T, k, rfl, rfl, t⟩
  | f + 1, n, g, ms, b, inv => by
    refine (whole (n := 8 * f) fun h z a gr e u => ?_).le (by rw [List.length_append, tl_len]; omega)
    split_ifs with o
    · exact here ⟨n, by omega, a, z, rfl, e, u, o⟩
    refine tries' li ll lp f (n + 1) _ _ (by omega) fun m c => ?_
    by_cases q : m = n
    · subst q; exact ⟨⟨_, List.mem_append_right _ (.head _), rfl⟩, z, a, e, u, o⟩
    · obtain ⟨⟨v, w, t⟩, y, d, x1, x2, x3⟩ := inv m (by omega)
      exact ⟨⟨v, List.mem_append_left _ w, t⟩, y, d, (Sq.gb' ..).mono gr x1, gr _ _ x2, x3⟩
omit k nO lN ln
theorem qs_app' {s : Str} (t) : ∀ i, 60 * i ≤ s.length → qs (s ++ t) no i = qs s no i ∧ (qs s no i).length = 64 * i
  | 0, _ => ⟨rfl, rfl⟩
  | i + 1, l => by
    have := qs_app' (s := s) t i (by omega)
    rw [qs, qs, this.1, qd, qd, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    exact ⟨rfl, by simp [this.2]; omega⟩
variable (T) in
/-- Coins, stub, link, nonces; lf co i gives the eight words of round i. -/
def grind (N no : Nat) (hd : Str) (lf : Str → Nat → Nat → Str) : Nat → Q (Str × Str × Str × (Nat → Nat))
  | 0 => .done ([], [], zero 32, fun _ => 0)
  | i + 1 => (grind N no hd lf i).bind fun s => let l := nd i (lf s.1 i) 2 0; let r := nd i (lf s.1 i) 2 1
    (tryO T no i l r (hd ++ (s.2.2.1 ++ qs s.2.1 no i)) N 0).bind fun u => .done (u.elim s fun z =>
      (s.1 ++ (T.coin i z.2).getD [], s.2.1 ++ (H (tip i l r z.1)).take 60, lnk z.2, fun j => if j = i then z.1 else s.2.2.2 j))
theorem keep_eq (s i) (y : Gr) : y.keep s i = y := congrArg (Gr.mk _ _ _ _) (funext₂ fun _ _ => ite_eq_right_iff.2 (by rintro ⟨rfl, rfl⟩; rfl))
theorem grindA_eq (hd Y) : ∀ i, grindA T no hd Y i = (grind T (2 ^ 32) no hd (lfA T Y) i).bind fun s => .done (s, Y)
  | 0 => rfl
  | i + 1 => by simp only [grindA, grind, grindA_eq hd Y i, Q.bind_assoc, Q.bind, keep_eq, Array.map_id', ite_self]
variable (T no) (hd : Str) (lf : Str → ℕ → ℕ → Str)
def RO (i : ℕ) (s : Str × Str × Str × (ℕ → ℕ)) (h : Log) : Prop := (s.1.length = upto T i ∧ s.2.1.length = 60 * i ∧ s.2.2.1.length = 32 ∧ ∀ j, s.2.2.2 j < 2 ^ 32) ∧
  ∃ a : ℕ → Ans, (∀ d0 t, ∃ rs d, rnds h hd (s.2.1 ++ t) no d0 i = some (rs, s.2.2.1, d) ∧ rs.map (·.ans) = (List.range i).map a) ∧
    T.coins 0 ((List.range i).map a) = some s.1 ∧ ∀ j < i, good T j (a j) ∧ ∀ t, let w := nd j (lf (s.1.take (upto T j)) j) 2
      sl (s.2.1 ++ t) (60 * j) 60 = (H (tip j (w 0) (w 1) (s.2.2.2 j))).take 60
variable {T no hd lf}
theorem RO.mono {i s} {g h : Log} (l : g.Le h) : RO T no hd lf i s g → RO T no hd lf i s h :=
  .imp_right (.imp fun _ => .imp_left fun x d t => (x d t).imp fun _ => .imp fun _ => .imp_left ((Sq.rnds' ..).mono l))
attribute [local irreducible] tryO
include k nO lN ln
theorem grind_sure (lx : hd.length = 96) {g ms} : ∀ i ≤ 7, (grind T N no hd lf i).Sure (DryN N) (fun s h _ => RO T no hd lf i s h) (i * (8 * N)) g ms
  | 0, _ => here ⟨⟨rfl, rfl, zero_len _, fun _ => Nat.two_pow_pos 32⟩, default, fun _ _ => ⟨[], _, rfl, rfl⟩, rfl, nofun⟩
  | i + 1, li => by
    refine ((grind_sure lx i (by omega)).bind (n' := 8 * N) ?_).le (Nat.succ_mul _ _).ge
    rintro ⟨co, st, lk, ns⟩ h ms - - ⟨⟨l1, l2, l3, l4⟩, a, r1, r3, r4⟩
    dsimp only at *
    have q := fun t => qs_app' (no := no) t i l2.ge
    refine (tries' k nO lN ln li ⟨H_len _, H_len _⟩ (by simp only [List.length_append, lx, l3, (q []).2]; omega) N 0 h ms (Nat.zero_add _) nofun).bind (n' := 0) ?_
    rintro _ h' _ gr - ⟨m, lm, b, z, rfl, e1, e2, e3⟩
    have e4 := e3
    unfold good at e4
    simp only [Bool.and_eq_true] at e4
    obtain ⟨w, e5⟩ := Option.isSome_iff_exists.1 e4.1.2
    have up : (List.range (i + 1)).map (Function.update a i b) = (List.range i).map a ++ [b] := by
      rw [List.range_succ, List.map_append, List.map_congr_left fun j l => Function.update_of_ne (List.mem_range.1 l).ne _ _]; simp
    have ld : ∀ s, ((H s).take 60).length = 60 := by simp
    refine here ⟨⟨by simp [e5, l1, upto_succ li e5], by simp [l2]; omega, lnk_len _, fun j => by dsimp only [Option.elim]; split; exacts [by omega, l4 j]⟩, Function.update a i b,
      fun d0 t => ?_, by rw [up, Option.elim_some, e5]; exact coins_snoc r3 (by simpa using e5), fun j l => ?_⟩ <;> simp only [Option.elim_some, List.append_assoc st]
    · obtain ⟨rs, d, r1, r2⟩ := r1 d0 _
      refine ⟨rs ++ [⟨z.1, z.2 ++ d, b⟩], z.1 :: (z.2 ++ d), ?_, by simp [up, r2]⟩
      rw [rnds, (Sq.rnds' ..).mono gr r1, Option.bind_some, qs, (q _).1, qd, List.drop_left' l2, List.take_left' (ld _), ← List.append_assoc lk, ← List.append_assoc hd]
      erw [e1]
      rw [Option.bind_some, e2, Option.bind_some, if_pos e4.1.1]
    · rw [List.take_append_of_le_length (l1 ▸ upto_le (by omega))]
      by_cases c : j = i
      · subst c
        exact ⟨by rwa [Function.update_self], fun t => by rw [if_pos rfl, List.take_of_length_le l1.le, sl, List.drop_left' l2, List.take_left' (ld _)]⟩
      · exact ⟨by rw [Function.update_of_ne c]; exact (r4 j (by omega)).1, fun t => by rw [if_neg c]; exact (r4 j (by omega)).2 _⟩
end ByteValidator.SealProver
