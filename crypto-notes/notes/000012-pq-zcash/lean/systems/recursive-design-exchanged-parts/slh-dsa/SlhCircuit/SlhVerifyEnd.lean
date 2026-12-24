import SlhCircuit.ChainClimb
import SlhCircuit.StandardForm
namespace SlhRows
open Fast
open TowerField
variable {E : Env} {w : Nat → K}
theorem outB_f4 (s) : bitsL (evs w (f4 s)) = outB (stE w s) := by rw [outB_st]; simp [f4, bitsL]
theorem outB_len (s) : (outB s).length = 256 := by simp [outB]
theorem front_ok (S : SS E w) (ctx) : OK (front E ctx) fun o => Bits w o.2.1 ∧ Bits w o.2.2.1 ∧ Bits w o.2.2.2.2 ∧ o.2.1.length = 256 ∧ o.2.2.1.length = 256 ∧ Mid ((vb w o.2.1).take 128) (stE w o.2.2.2.1) ∧
    vb w o.2.2.2.2 = hmsg (vb w o.1) (vb w o.2.1) (nb 8 0 ++ nb 8 (ctx.length / 8) ++ ctx ++ vb w o.2.2.1) := by
  have Z := S.toS0'
  have iv : stE w (fun i => ck E (ivK i)) = IV := by simp only [stE, ev_ck Z]; decide
  refine .bind (bits_ok Z _ _) fun r hr => .bind (bits_ok Z _ _) fun pk hp => .bind (bits_ok Z _ _) fun y hy => .bind (sha_ok S _ _ ((hp.1.take _).app (.kb _))) fun h ⟨_, U, u1, u2⟩ => ?_
  refine .bind (sha_ok S _ _ (((hr.1.app hp.1).app ((Bits.kb _).app hy.1)).app (.kb _))) fun t ⟨l1, V, v1, v2⟩ => .bind (split_ok Z _ _) fun tb ht => ?_
  refine .bind (sha_ok S _ _ ((hr.1.app (hp.1.take _)).app ht.1)) fun s ⟨l2, X, x1, x2⟩ => .bind (sha_ok S _ _ (.kb _)) fun a ⟨l3, A, a1, a2⟩ => .bind (sha_ok S _ _ (.kb _)) fun b ⟨l4, B, b1, b2⟩ => .bind (split_ok Z _ _) fun md hm => .pure ?_
  rw [iv] at u2 v2 x2
  refine ⟨hp.1, hy.1, hm.1.take _, hp.2, hy.2, ⟨by simp [hp.2], U, by simpa [List.map_take] using u1, u2⟩, ?_⟩
  generalize nb 8 0 ++ nb 8 (ctx.length / 8) ++ ctx = c at *
  have em : vb w (r ++ pk ++ (kb c ++ y)) = vb w r ++ vb w pk ++ (c ++ vb w y) := by simp
  rw [vb, List.map_append, vb_kb, ← List.length_map (bv w)] at v1; rw [List.length_append, kb_len, ← List.length_map (bv w), ← List.length_append] at l1
  have e1 : vb w tb = sha256 (vb w r ++ vb w pk ++ (c ++ vb w y)) := by
    rw [ht.2, outB_f4, v2, ← em]; exact (sha_split (U := []) (pre := []) (k := 0) (.inr rfl) rfl v1 l1).symm
  have ep : vb w (r ++ pk.take 128 ++ tb) = vb w r ++ (vb w pk).take 128 ++ sha256 (vb w r ++ vb w pk ++ (c ++ vb w y)) := by rw [← e1]; simp [List.map_take]
  have lp : (vb w (r ++ pk.take 128 ++ tb)).length = 512 * 1 := by rw [List.length_map, l2]
  have q : ∀ i, (vb w (r ++ pk.take 128 ++ tb) ++ nb 32 i).length = 544 := fun i => by rw [List.length_append, lp, nb_len]
  rw [vb, vb_kb] at a1 b1; rw [kb_len] at l3 l4
  rw [hmsg, ← ep, sha_split (.inl x1) lp (q 0 ▸ a1) (q 0 ▸ l3), sha_split (.inl x1) lp (q 1 ▸ b1) (q 1 ▸ l4), ← x2, ← a2, ← b2, vb, List.map_take, show List.map _ md = _ from hm.2, evs, List.map_append, bitsL_app, show bitsL _ = _ from outB_f4 a,
    outB_st fun i => ev w (b i), List.append_assoc (b64 _), ← List.append_assoc (outB _), List.take_append_of_le_length (l₁ := outB _ ++ b64 _) (by rw [List.length_append, outB_len, b64_len]; omega)]
  simp [bitsL]
theorem chunks_fl : ∀ g : List B, (∀ x ∈ g, x.length = 128) → chunks g.length g.flatten = g ∧ g.flatten.length = 128 * g.length
  | [], _ => ⟨rfl, rfl⟩
  | x :: g, h => by
    have a := h x List.mem_cons_self; have b := chunks_fl g fun y m => h y (List.mem_cons_of_mem _ m)
    rw [List.length_cons, List.flatten_cons, chunks, List.take_left' a, List.drop_left' a, b.1, List.length_append, a, b.2]; exact ⟨rfl, by omega⟩
def lsOf (w : Nat → K) (ln : List Lane) := ln.map fun l => (ev3 w l.i, b64 (w l.a) ++ b64 (w l.b))
theorem start_ok {P : T → B → Prop} {ln : List Lane} (h : ∀ l ∈ ln, P (ev3 w l.i) (b64 (w l.a) ++ b64 (w l.b))) {i} (e : ∃ l ∈ ln, ev3 w l.i = ev3 w i) : P (ev3 w i) (start w (lsOf w ln) i) := by
  unfold start; dsimp only; split
  · next l k =>
    obtain ⟨x, m, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some k)
    have := List.find?_some k; rw [← of_decide_eq_true this]; exact h x m
  · next k => obtain ⟨l, m, e⟩ := e; exact absurd (decide_eq_true e) (List.find?_eq_none.1 k _ (List.mem_map_of_mem m))
theorem start_len (ln i) : (start w (lsOf w ln) i).length = 128 := by
  unfold start; dsimp only; split
  · next l k => obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some k); simp
  · simp
theorem rd_len (ln) (p : Pc) : (rd w (start w (lsOf w ln)) p).length = p.len := by
  cases p <;> simp only [rd, Pc.len, start_len, b2]
  · simp
  · simp
  · split <;> simp
/-- little-endian words of a string -/
def leW (x : B) (i : Nat) : K := BitVec.ofNat 64 (toN (leB ((x.drop (64 * i)).take 64)))
def Concl (E : Env) (ctx : B) (cv : List K) (w : Nat → K) (o : Out) : Prop :=
  verify (vb w o.y) (o.sig w) ctx (vb w o.pk) = true ∧ (vb w o.y).length = 256 ∧
  (List.range 14).map (fun i => w (256 * E.blk + 166 + i)) = 0#64 :: 0x100000a00000040 :: ((List.range 8).map (leW (vb w o.pk ++ vb w o.y)) ++ cv)
theorem body_ok (S : SS E w) (ctx cv R) : OK (body E ctx cv) fun o => R = start w (lsOf w o.ln) → Concl E ctx cv w o := by
  have Z := S.toS0'
  refine .bind (front_ok S ctx) fun ⟨r, pk, y, h, dg⟩ ⟨hp, hy, hd, lp, ly, M, e⟩ => ?_
  have ht := ((hd.drop 200).take 64).drop 1; have hl := ((hd.drop 264).take 8).drop 5
  refine .bind (eqk_ok Z) fun _ tr => .bind (each_ok (fun _ => eqs_ok Z _ _) _) fun _ al => .bind (addr_ok Z _ _ ht hl) fun e3 A3 => .bind (forsG_ok R S M A3.1 _ _ _ (hd.take _)) fun f hf => ?_
  rw [ev_var, msb_ev Z ht] at tr
  have eT : toN (vb w (((dg.drop 200).take 64).drop 1)) = (w (E.aux 1216)).toNat / 2 ^ (3 * 0) := by
    rw [tr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (toN_lt _) (Nat.pow_le_pow_right (by omega) (by simp)))]; simp
  have HT : ∀ q < E.nc, stW (fun i => w (col E q (1 + i))) = stE w h ∧ w (col E q 5) = w (E.aux 1216) := fun q c => by
    have := al q (List.mem_range.2 c); simp only [evs, f4, List.map_cons, List.cons_append, List.nil_append, ev_var, List.cons.injEq] at this
    exact ⟨stW_congr this.1 this.2.1 this.2.2.1 this.2.2.2.1, this.2.2.2.2.1⟩
  refine .bind (addr_ok Z _ _ ht hl) fun e4 A4 => .bind (thG_ok S M A4.1 (w2_ev Z 0 Bits.nil (by simp)) _) fun x hx => .bind (layers_ok R S M _ _ _ _ _ ht hl eT) fun l L => .bind (eqs_ok Z _ _) fun _ rt => ?_
  refine .bind (route_ok Z _ _ _) fun z hz => .bind (pairs_ok S M HT _ _ _) fun ln hn => .bind need_ok fun _ c => .bind (eqs_ok Z _ _) fun _ bl => .pure fun eR => ⟨?_, by simpa using ly, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at c
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := c
    dsimp only at eR e lp M
    have L := L fun i m => eR ▸ start_ok hn (by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
      obtain ⟨j, hj, u⟩ := hz k (by simpa using hk)
      have := List.mem_of_getElem? (List.getElem?_toArray ▸ c1 j hj)
      obtain ⟨a, b, d⟩ := List.mem_map.1 this
      exact ⟨a, b, by rw [d, u]; simp [hk]⟩)
    have k := chunks_fl ((Pc.bits r :: (f.1 ++ l.1)).map (rd w R)) fun x m => by obtain ⟨p, q, rfl⟩ := List.mem_map.1 m; rw [eR, rd_len, c6 p q]
    rw [show ((Pc.bits r :: (f.1 ++ l.1)).map (rd w R)).length = 1068 by simp [c2, c3]] at k
    have rt := (congrArg bitsL rt).trans (words_ev Z 2 (hp.drop 128) (by simp [lp]))
    rw [b2_bits, L, hx.2, hx.1.some, hf (l.1.map (rd w R))] at rt
    have sg : Out.sig ⟨pk, y, Pc.bits r :: (f.1 ++ l.1), ln⟩ w = ((Pc.bits r :: (f.1 ++ l.1)).map (rd w R)).flatten := by rw [eR]; rfl
    rw [sg, verify_eq_fast, Fast.verify, rawVerify, k.1, k.2]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; refine ⟨by rw [vb, List.length_map, ly]; omega, ⟨⟨trivial, by simpa using lp⟩, c4.1⟩, ?_⟩
    rw [inner, beq_iff_eq, List.map_cons, List.headD_cons, rd, ← e, List.map_append, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, List.drop_left' (by simpa using c2),
      ← toN_drop _ 1 63 (by simp [c5]), show ∀ n, n % 8 = n % 2 ^ 3 from fun _ => rfl, ← toN_drop _ 5 3 (by simp [c5])]
    simp only [vb, List.map_drop, List.map_take] at rt ⊢; exact rt
  · simp only [evs, List.map_map, List.map_cons, List.map_append, Function.comp_def, ev_var, ev_ck Z, List.map_id'] at bl
    rw [bl]; congr 3; refine List.map_congr_left fun i _ => ?_
    rw [msb_ev Z, leW]
    · simp [leB, List.map_flatten, Function.comp_def, List.map_take, List.map_drop]
    · intro b m; obtain ⟨_, m, q⟩ := List.mem_flatten.1 m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m
      exact (((((hp.app hy).drop _).take _).drop _).take _) b q
/-- If the checker takes the circuit, every table that meets it holds a key, a message and a signature that FIPS 205 slh_verify accepts, and key and message are the block of the call that makes the root. -/
theorem rows_verify {ctx cv o} (c : check E ctx cv = some o) (s : Sat E w) : Concl E ctx cv w o := by
  obtain ⟨s1, s2, s3, s4⟩ := s; have Z : S0' E w := ⟨s2, s3, s4⟩
  unfold check at c; split at c
  · next a b p q =>
    cases c
    refine (Ok.bind (each_ok (fun _ => eqk_ok Z) _) (fun _ u => body_ok ⟨Z, fun k hk => ?_⟩ ctx cv _) _ b.1 b.2 trivial q).1 rfl
    have := u k (List.mem_range.2 hk); rw [ev_var, ev_ck Z] at this
    exact (region_ok (ρ := fun c => w (131072 * k + c)) E.lay this _ a.1 a.2 (s1 k hk) p).1
  · cases c
end SlhRows
#print axioms SlhRows.rows_verify
