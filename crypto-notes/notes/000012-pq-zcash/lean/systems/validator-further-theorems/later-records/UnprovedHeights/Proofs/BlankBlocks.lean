import Hiding.Proofs.OweSealed
import NextBlock.Proofs.FormReadBack
import ClearCoins.Proofs.ClearSideTests
import ClearCoins.ClearCoins
import UnprovedHeights.Code.LaxValidator
/-! Columns 8-10 move no reader of the rules; a block that V takes is taken blank. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.TakenAlike
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc tq grow shut zid
variable {α : Type} {c : Cfg} {A : ℕ → Prop} {b b' : Str} {u u' : List Str} {t : ℕ}
def E (A : ℕ → Prop) (s s' : List Str) : Prop := ∀ j, A j → at' s' j = at' s j
macro "prs" : tactic => `(tactic| repeat' first | exact .pure _ | exact .num (by decide) _ | exact .leb (by decide) _ | exact .get (by decide) _ | refine .many ?_ _ | refine .mapM (fun _ => ?_) _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_)
theorem run_inv {p : Rd α} {s a} (h : p.run' s = some a) : ∃ t, p s = some (a, t) := let ⟨⟨_, t⟩, x, e⟩ := Option.map_eq_some_iff.1 h; ⟨t, e ▸ x⟩
theorem form14 : Prs (fun j => 0 < j ∧ j < 5) (form c t) := by unfold form; dsimp only; prs
theorem forms_e (h : ∀ j, 0 < j ∧ j < 5 → A j) : ∀ {n n' s s' l r}, forms c t n s = some (l, r) → l.length < n → l.length ≤ n' → E A s s' →
    ∃ r', forms c t n' s' = some (l, r') ∧ E A r r' ∧ E (4 < ·) s' r'
  | n + 1, n', s, s', _, _, x, a, d, e => by
    rw [forms] at x
    beta_reduce at x
    split_ifs at x with z
    · cases x; exact ⟨_, forms_nil _ _ _ ((e 1 (h 1 (by decide))).trans z), e, fun _ _ => rfl⟩
    · obtain ⟨f, _, p, x⟩ := bind_inv x; obtain ⟨l, _, w, ⟨⟩⟩ := bind_inv x
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt d)
      obtain ⟨_, q, y⟩ := ((form14.mono h).all p).2 s' e
      exact (forms_e h w (Nat.lt_of_succ_lt_succ a) (Nat.le_of_succ_le_succ d) y).imp fun _ => .imp (fun o => (if_neg (mt (e 1 (h 1 (by decide))).symm.trans z)).trans
        ((bind_eq q).trans (bind_eq o))) (.imp_right fun o j l => (o j l).trans (((form14.all q).1 j).2 (by omega)))
theorem col_ok (h : cols b = some u) : (at' u 1).length < b.length ∧ u.length = 12 ∧ 196 ≤ b.length := by
  have n : b.drop 196 ≠ [] := fun e => by rw [cols, e] at h; cases h
  obtain ⟨⟨_, _⟩, a, rfl⟩ := Option.map_eq_some_iff.1 h
  have := (at_le _ 1).trans (cols_len a)
  simp only [at', List.getD_cons_zero, List.length_drop, ne_eq, List.drop_eq_nil_iff] at *
  exact ⟨by omega, LaxLedger.many_len a, by omega⟩
section
variable (h : ∀ j < 8, A j) (x : cols b = some u) (y : cols b' = some u') (e : E A u u')
include h x y e
theorem then_e {p : Rd α} (q : Prs (· = 0) p) {a s l r} (z : p u = some (a, s)) (w : forms c t b.length s = some (l, r)) :
    ∃ s' r', p u' = some (a, s') ∧ forms c t b'.length s' = some (l, r') ∧ E A r r' ∧ E (4 < ·) u' r' := by
  obtain ⟨s', o, k⟩ := ((q.mono fun j i => h j (by omega)).all z).2 u' e
  have := forms_len w; have := ((q.all z).1 1).1; have := col_ok x; have := e 1 (h 1 (by decide)) ▸ col_ok y
  obtain ⟨r', w1, w2, w3⟩ := forms_e (n' := b'.length) (fun j i => h j (by omega)) w (by omega) (by omega) k
  exact ⟨_, _, o, w1, w2, fun j l => (w3 j l).trans (((q.all o).1 j).2 (by omega))⟩
theorem rd_e {z r} (w : rdBlk c t b.length u = some (z, r)) : ∃ r', rdBlk c t b'.length u' = some (z, r') ∧ E A r r' ∧ E (4 < ·) u' r' := by
  obtain ⟨_, _, p, w⟩ := bind_inv w; obtain ⟨_, _, q, ⟨⟩⟩ := bind_inv w
  obtain ⟨_, _, o, k, l⟩ := then_e h x y e (by unfold mints; prs) p q
  exact ⟨_, (bind_eq o).trans (bind_eq k), l⟩
theorem moves_e (d : b'.take 164 = b.take 164) {l} (w : (moves c b t).run' u = some l) : (moves c b' t).run' u' = some l := by
  obtain ⟨_, w⟩ := run_inv w
  obtain ⟨_, _, b1, w⟩ := bind_inv w; obtain ⟨f, _, b2, w⟩ := bind_inv w; obtain ⟨_, _, b3, ⟨⟩⟩ := bind_inv w
  obtain ⟨_, _, p1, p2, q, -⟩ := then_e h x y e (by prs) b1 b2
  obtain ⟨_, p3, -⟩ := ((Prs.mapM (fun f => (prs 0 f).2.1.mono h) _).all b3).2 _ q
  rw [StateT.run', moves, show b'.take 4 = b.take 4 by simpa [List.take_take] using congrArg (List.take 4) d, bind_eq p1, bind_eq p2, bind_eq p3]; rfl
end
def Off (j : ℕ) : Prop := j < 8 ∨ 10 < j
def Like (b b' : Str) : Prop := ∃ u u', cols b = some u ∧ cols b' = some u' ∧ b'.take 164 = b.take 164 ∧ E Off u u'
theorem Like.symm : Like b b' → Like b' b := fun ⟨_, _, x, y, d, e⟩ => ⟨_, _, y, x, d.symm, fun j o => (e j o).symm⟩
theorem Like.add : Like b b' → ∀ ch z, Chain.add c ch b = some z → Chain.add c ch b' = some z := fun ⟨_, _, x, y, d, e⟩ ch z w => by
  obtain ⟨_, p, w⟩ := Option.bind_eq_some_iff.1 w; obtain ⟨_, q, w⟩ := Option.bind_eq_some_iff.1 w; obtain ⟨_, o, ⟨⟩⟩ := Option.bind_eq_some_iff.1 w
  cases x.symm.trans p
  obtain ⟨_, q⟩ := run_inv q
  rw [x] at o
  exact add_of y (rd_e (fun _ => .inl) x y e q).choose_spec.1 (moves_e (fun _ => .inl) x y e d o) ch rfl
theorem Like.announce : Like b b' → ∀ s z, announce c s b = some z → announce c s b' = some z := fun ⟨u, u', x, y, d, e⟩ s z w => by
  have B := @Option.bind_eq_some_iff
  obtain ⟨_, p, w⟩ := B.1 w; obtain ⟨_, q, a⟩ := B.1 w
  cases x.symm.trans p
  have k : u'[11]! = u[11]! := by
    simp only [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]; exact e 11 (.inr (by decide))
  exact B.2 ⟨_, y, B.2 ⟨_, moves_e (fun _ => .inl) x y e d q, k ▸ a⟩⟩
theorem Like.ev : Like b b' → ∀ z, (cols b >>= (forms c t b.length >>= (·.mapM Form.ev)).run') = some z → (cols b' >>= (forms c t b'.length >>= (·.mapM Form.ev)).run') = some z :=
  fun ⟨u, u', x, y, _, e⟩ z w => by
  rw [x] at w; rw [y]
  obtain ⟨_, w⟩ := run_inv w
  obtain ⟨_, _, p, w⟩ := bind_inv w
  obtain ⟨_, _, ⟨⟩, q, o, -⟩ := then_e (fun _ => .inl) x y e (.pure ()) rfl p
  obtain ⟨_, m, -⟩ := (Prs.all (A := (· = 7)) (by unfold Form.ev; prs) w).2 _ fun j i => o j (.inl (by omega))
  exact Option.map_eq_some_iff.2 ⟨_, (bind_eq q).trans m, rfl⟩
theorem fold_like {f : α → Str → Option α} (h : ∀ {b b'}, Like b b' → ∀ s z, f s b = some z → f s b' = some z) {bs bs'} (l : List.Forall₂ Like bs bs') :
    ∀ s z, bs.foldlM f s = some z → bs'.foldlM f s = some z := by
  induction l with
  | nil => exact fun _ _ => id
  | cons a _ ih => exact fun s z w => let ⟨_, p, q⟩ := Option.bind_eq_some_iff.1 w; Option.bind_eq_some_iff.2 ⟨_, h a _ _ p, ih _ _ q⟩
theorem at3 (n : u.length = 12) (x y z j) : at' (put3 u x y z) j = if j = 10 then z else if j = 9 then y else if j = 8 then x else at' u j := by
  rw [put3, at_set, at_set, at_set] <;> simp [n]
theorem e3 (n : u.length = 12) (x y z) : E Off u (put3 u x y z) ∧ (put3 u x y z).length = 12 :=
  ⟨fun j o => by unfold Off at o; rw [at3 n, if_neg, if_neg, if_neg] <;> omega, by simp [put3, n]⟩
theorem fit (l : 196 ≤ b.length) (n : u.length = 12) (z : ∀ x ∈ u, x.length < 2 ^ 28) : cols (refit b u) = some u ∧ (refit b u).take 164 = b.take 164 :=
  (built (c := default) (net := ⟨[]⟩) (g := fun _ => none) (v := ⟨0, [], ∅, [], [], [], #[], (∅, 0), 0⟩) (k := ⟨0, [], [], [], [], []⟩) l n z).imp_right And.left
theorem like_blank (x : cols b = some u) (z : ∀ x ∈ blank c t (put3 u [] [] []), x.length < 2 ^ 28) : let w := blank c t (put3 u [] [] [])
    cols (refit b w) = some w ∧ (refit b w).take 164 = b.take 164 ∧ E Off u w := by
  obtain ⟨-, n, l⟩ := col_ok x
  obtain ⟨p, q⟩ := e3 n [] [] []
  have : E Off u (blank c t (put3 u [] [] [])) ∧ (blank c t (put3 u [] [] [])).length = 12 := by
    rw [blank]; split
    exacts [⟨p, q⟩, (e3 q ..).imp_left fun o j i => (o j i).trans (p j i)]
  exact ⟨(fit l this.2 z).1, (fit l this.2 z).2, this.1⟩
end ByteValidator.TakenAlike
