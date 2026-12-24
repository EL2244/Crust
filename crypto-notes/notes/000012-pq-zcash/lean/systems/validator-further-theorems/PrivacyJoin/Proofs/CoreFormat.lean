import PrivacyJoin.JoinStatement
import Hiding.Proofs.OweBack
import NextBlock.Proofs.NextBlockCalls
/-! Cores in format; total logs. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ColumnReadings
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc name fmd
variable {c : Cfg} {k : Core}
def All (w n : ℕ) (l : List Str) : Prop := l.length = n ∧ ∀ y ∈ l, y.length = w
structure Wf (c : Cfg) (k : Core) : Prop where
  num : (k.n < 256 ^ 2 ∧ k.R < 256 ^ 2 ∧ k.l < 256 ^ 4 ∧ k.ex < 256 ^ 4) ∧ (-2 ^ 63 ≤ k.vbal ∧ k.vbal < 2 ^ 63) ∧ k.fee < 256 ^ 8 ∧ k.tp.length < 256 ^ 2
  len : k.bd.length = 32 ∧ All 32 ((k.n + 1) / 2) k.as ∧ All 36 k.n k.ll
  cm : All 62 (k.n - 1 + 1) k.cms ∧ All 32 (if c.pb k.l then 2 * k.n else k.n) k.nf
theorem many_all {j w} : ∀ {n l s t}, many (get j w) n s = some (l, t) → All w n l
  | 0, _, _, _, h => by cases h; exact ⟨rfl, nofun⟩
  | _ + 1, _, _, _, h => by
    obtain ⟨_, _, a, h⟩ := bind_inv h; obtain ⟨_, _, b, ⟨⟩⟩ := bind_inv h
    exact ⟨congrArg (· + 1) (many_all b).1, List.forall_mem_cons.2 ⟨(get_inv a).2.1, (many_all b).2⟩⟩
theorem num_lt {j n x s t} (h : num j n s = some (x, t)) : x < 256 ^ n := by
  obtain ⟨⟨_, _⟩, a, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  exact (get_inv a).2.1 ▸ ExecLedger.val_lt _
theorem wf_of {s} (e : coreOf c s = k) (n : 0 < k.n) : Wf c k ∧ k.rt.length = 64 ∧ k.zid.length = 32 := by
  rw [coreOf, StateT.run'] at e
  rcases h : Core.dec c [s] with _ | ⟨k', t⟩ <;> rw [h] at e <;> cases e
  · cases n
  obtain ⟨_, _, a1, h⟩ := bind_inv h; obtain ⟨_, _, a2, h⟩ := bind_inv h; obtain ⟨_, _, a3, h⟩ := bind_inv h; obtain ⟨_, _, a4, h⟩ := bind_inv h
  obtain ⟨_, _, a5, h⟩ := bind_inv h; obtain ⟨_, _, a6, h⟩ := bind_inv h; obtain ⟨_, _, a7, h⟩ := bind_inv h; obtain ⟨_, _, a8, h⟩ := bind_inv h
  obtain ⟨_, _, a9, h⟩ := bind_inv h; obtain ⟨_, _, b1, h⟩ := bind_inv h; obtain ⟨_, _, b2, h⟩ := bind_inv h; obtain ⟨_, _, b3, h⟩ := bind_inv h
  obtain ⟨_, _, b4, h⟩ := bind_inv h; obtain ⟨_, _, b5, h⟩ := bind_inv h; obtain ⟨_, _, b6, h⟩ := bind_inv h; obtain ⟨_, _, b7, ⟨⟩⟩ := bind_inv h
  have := num_lt a6
  exact ⟨⟨⟨⟨num_lt a1, num_lt a2, num_lt a3, num_lt a4⟩, by simp only [Functor.map, Option.map_some, Option.getD_some]; split <;> omega, num_lt a7, (get_inv a9).2.1.trans_lt (num_lt a8)⟩,
    ⟨(get_inv a5).2.1, many_all b1, many_all b3⟩, ⟨congrArg (· + 1) (many_all b2).1, List.forall_mem_cons.2 ⟨(get_inv b4).2.1, (many_all b2).2⟩⟩, many_all b5⟩, (get_inv b6).2.1, (get_inv b7).2.1⟩
theorem dec_enc (w : Wf c k) (l : k.rt.length = 64 ∧ k.zid.length = 32) (r : Str) : coreOf c (k.enc ++ r) = k := by
  obtain ⟨n, R, l', ex, fee, v, bd, tp, rt, zd, as, _ | ⟨c0, cm⟩, ll, nf⟩ := k
  · cases w.cm.1.1
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, c3⟩ := w
  dsimp only at *
  rw [List.forall_mem_cons] at c2
  have e : le 4 (n + 65536 * R) = le 2 n ++ le 2 R := by simp only [le, List.cons_append, List.nil_append, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true]; omega
  obtain ⟨w, p, q, u⟩ : ∃ w : ℕ, w < 256 ^ 8 ∧ (v % 2 ^ 64).toNat = w ∧ v = if w < 2 ^ 63 then (w : ℤ) else w - 2 ^ 64 := ⟨_, by omega, rfl, by split <;> omega⟩
  refine (fun {s k} (h : Core.dec c [s] = some (k, [r])) => (by rw [coreOf, StateT.run', h]; rfl : coreOf c s = k)) ?_
  simp only [Core.enc, Core.vb, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil, List.take_succ_cons, List.take_zero, List.tail_cons, e, q]
  subst u
  exact Num _ rfl a1 <| Num _ rfl a2 <| Num _ rfl a3 <| Num _ rfl a4 <| Get _ _ rfl b1 <| Num _ rfl p <| Num _ rfl a6 <| Num _ rfl a7 <| Get _ _ rfl rfl <|
    Many as _ Nat.one_pos rfl b2.1 b2.2 <| Many cm _ Nat.one_pos rfl (Nat.succ.inj c1) c2.2 <| Many ll _ Nat.one_pos rfl b3.1 b3.2 <| Get _ _ rfl c2.1 <|
    Many nf _ Nat.one_pos rfl c3.1 c3.2 <| Get _ _ rfl l.1 <| Get _ _ rfl l.2 rfl
def hd (k : Core) : Str := Core.enc {k with rt := [], zid := []}
theorem enc_hd (k : Core) (a b) : Core.enc {k with rt := a, zid := b} = hd k ++ (a ++ b) := by simp [Core.enc, hd, Core.vb]
theorem hd_dec (w : Wf c k) {s : Str} (l : 96 ≤ s.length) : coreOf c (hd k ++ s) = {k with rt := s.take 64, zid := sl s 64 32} := by
  have := dec_enc (k := {k with rt := s.take 64, zid := sl s 64 32}) ⟨w.1, w.2, w.3⟩ (by simp [sl]; omega) ((s.drop 64).drop 32)
  rwa [enc_hd, sl, List.append_assoc, List.append_assoc, List.take_append_drop, List.take_append_drop] at this
theorem fmt_in {κ} (h : Fmt c κ) : let k := coreOf c (κ ++ zero 96); Wf c k ∧ hd k = κ := by
  intro k
  have w := wf_of (k := k) rfl (Nat.zero_lt_of_lt h.2.1)
  exact ⟨w.1, (List.append_inj' ((enc_hd k k.rt k.zid).symm.trans h.1) (by simp [w.2])).1⟩
theorem fmt_of (w : Wf c k) (r : 2 ≤ k.n ∧ k.n < 4096 ∧ k.R ≤ 16 ∧ k.l < 2 ^ 25 ∧ k.fee < 2 ^ 51 ∧ k.vbal.natAbs < 2 ^ 51) : Fmt c (hd k) := by
  rw [Fmt, hd_dec w (by simp)]; exact ⟨enc_hd .., r⟩
theorem free {a b} (x : Fmt c a) (y : Fmt c b) (p : a <+: b) : a = b := by
  obtain ⟨s, rfl⟩ := p
  have := (fmt_in y).2
  rw [← (fmt_in x).2, List.append_assoc, hd_dec (fmt_in x).1 (by simp)] at this
  exact (fmt_in x).2.symm.trans (this.trans (by rw [(fmt_in x).2]))
theorem stm_pre {fl g bs κ κ'} (a : Fmt c κ) (b : Fmt c κ') : ∀ x ∈ stm c fl g bs κ, κ' <+: x.pre ↔ κ' = κ := List.forall_mem_map.2 fun _ _ => by
  have : ∀ u v, κ <+: Core.enc {coreOf c (κ ++ zero 96) with rt := u, zid := v} := fun _ _ => by rw [enc_hd, (fmt_in a).2]; exact List.prefix_append _ _
  exact ⟨fun p => (List.prefix_or_prefix_of_prefix p (this _ _)).elim (free b a) (free a b · |>.symm), fun e => e ▸ this _ _⟩
theorem two_eq {f : Form} {x z s s' t t'} (p : c.pid.length = 31) (h : ext c f s = some (x, t)) (h' : f.clear c s' = some (z, t')) (e : Agr s s') : Agr t t' ∧ ∀ rt zd,
    f.core z.1 ++ (rt ++ zd) = Core.enc ⟨f.n, x.R, f.l, f.ex, f.fee, f.vbal, (c.br f.t).bd, x.tp, rt, zd, f.as, f.cms, x.ll, f.nf⟩ := by
  have fin : ∀ {tp R ps a b d} rt zd, f.core ⟨a, R, b, d, c.pid ++ 0 :: (c.br f.t).bd, tp, f.as, f.cms.tail, ps⟩ ++ (rt ++ zd) = Core.enc ⟨f.n, R, f.l, f.ex, f.fee, f.vbal, (c.br f.t).bd, tp, rt, zd,
      f.as, f.cms, ps.map fun p => le 4 p.length ++ fmd p.length p, f.nf⟩ := fun rt zd => by
    rw [Core.enc, List.flatten_append, Form.core, List.append_cons c.pid, List.drop_left' (by simp [p])]; simp [Core.vb]
  obtain ⟨ps, _, q', h'⟩ := bind_inv h'; obtain ⟨_, _, a1, h'⟩ := bind_inv h'; obtain ⟨_, _, a2, h'⟩ := bind_inv h'; obtain ⟨_, _, a2, a3⟩ := bind_inv a2
  obtain ⟨_, _, a4, h'⟩ := bind_inv h'; obtain ⟨_, _, a4, a5⟩ := bind_inv a4; obtain ⟨_, _, a6, ⟨⟩⟩ := bind_inv h'
  replace a1 := num_inv a1; replace a2 := num_inv a2; replace a4 := num_inv a4
  obtain ⟨rfl, a1⟩ := a1; obtain ⟨rfl, a2⟩ := a2; obtain ⟨rfl, a4⟩ := a4; obtain ⟨-, -, a6⟩ := get_inv a6
  obtain ⟨c1, c2, a3⟩ := many_inv a3; obtain ⟨d1, d2, a5⟩ := many_inv a5
  rw [c1] at a6
  rw [c1, c2, d1, d2]
  rw [ext] at h
  by_cases o : f.tl = 0
  · simp only [o, if_true, pure_bind] at h
    obtain ⟨_, _, q, h⟩ := bind_inv h; obtain ⟨_, _, b8, ⟨⟩⟩ := bind_inv h
    obtain ⟨rfl, x2, x3, x4⟩ := parts q q' e.1
    obtain ⟨-, -, b8⟩ := get_inv b8
    simp only [o, Nat.zero_min, List.take_zero, show val [] = 0 from rfl] at *
    exact ⟨by simp [Agr, b8, a6, a5, a4, a3, a2, a1, x2, x3, x4, e.2], fin⟩
  · simp only [o, if_false, bind_assoc, pure_bind] at h
    obtain ⟨_, _, b1, h⟩ := bind_inv h; obtain ⟨_, _, b2, h⟩ := bind_inv h; obtain ⟨_, _, b3, h⟩ := bind_inv h; obtain ⟨_, _, b4, h⟩ := bind_inv h
    obtain ⟨_, _, b5, h⟩ := bind_inv h; obtain ⟨_, _, b6, h⟩ := bind_inv h; obtain ⟨_, _, b7, h⟩ := bind_inv h; obtain ⟨_, _, q, h⟩ := bind_inv h
    obtain ⟨_, _, b8, ⟨⟩⟩ := bind_inv h
    replace b1 := num_inv b1; replace b2 := num_inv b2; replace b3 := get_inv b3; replace b4 := num_inv b4; replace b5 := get_inv b5
    obtain ⟨rfl, b1⟩ := b1; obtain ⟨rfl, b2⟩ := b2; obtain ⟨rfl, -, b3⟩ := b3; obtain ⟨rfl, b4⟩ := b4
    obtain ⟨rfl, -, b5⟩ := b5; obtain ⟨-, -, b6⟩ := get_inv b6; obtain ⟨-, -, b7⟩ := get_inv b7; obtain ⟨-, -, b8⟩ := get_inv b8
    obtain ⟨rfl, x2, x3, x4⟩ := parts q q' (by simp only [b7, b6, b5, b4, b3, b2, b1, e.1, Nat.reduceEqDiff, if_false, and_self])
    simp only [Agr, show min f.tl 1 = 1 by omega, b8, x3, b7, b6, b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, x2, x4, e.2, Nat.reduceEqDiff, if_false, if_true, and_self, true_and]
    exact fin
/-! Total logs -/
variable {Φ : Pt → Ans}
theorem go_tot {α : Type} (a) (e : Ans → α) : ∀ n i f r c p d o, ∃ z, gbGo (some ∘ Φ) a n i f r c p d o = some z ∧ (chainQ a none (.done <| e ·) n i f r c p d).run (some ∘ Φ) = e (Φ z.1)
  | 0, _, _, _, _, _, _, _ => ⟨_, rfl, rfl⟩
  | n + 1, _, _, _, _, _, _, _ => go_tot a e n ..
theorem dig_tot (a ro d n) : ∃ y, ByteValidator.dig (some ∘ Φ) a ro d n = some y := let ⟨_, h, _⟩ := go_tot (Φ := Φ) a id ..; ⟨_, Option.bind_eq_some_iff.2 ⟨_, h, rfl⟩⟩
theorem dig_len {g a ro d n y} (h : ByteValidator.dig g a ro d n = some y) (l : n ≤ 64) : y.1.length = n := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact List.length_take_of_le (l.trans_eq (u 0).2.symm)
theorem nx_tot (d) : (callQ 1 "nx" d none (.done <| ·.out 32 0)).run (some ∘ Φ) = (ByteValidator.dig (some ∘ Φ) 1 rNx d).get!.1 := by
  obtain ⟨_, h, e⟩ := go_tot (Φ := Φ) 1 (·.out 32 0) ..
  exact e.trans (by rw [ByteValidator.dig, gb]; erw [h]; simp [Ans.out])
theorem zc_tot (r p d) : ∃ y, zc (some ∘ Φ) r p d = some y := let ⟨_, h⟩ := dig_tot (Φ := Φ) ..; ⟨_, congrArg _ h⟩
theorem zid_tot (l a b) : ∃ y, zid (some ∘ Φ) l a b = some y ∧ y.length = 32 := let ⟨_, h⟩ := zc_tot (Φ := Φ) ..; ⟨_, congrArg _ h, List.length_take_of_le (zc_len h ▸ by decide)⟩
end ByteValidator.ColumnReadings
