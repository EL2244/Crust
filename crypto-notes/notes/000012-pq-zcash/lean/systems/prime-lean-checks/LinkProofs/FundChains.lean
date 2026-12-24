import LinkProofs.FundGadgets
/-! Sums, packs and chains of the funds rows. -/
namespace PrimeDesign.CircuitLink.FundsRows
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
theorem der_acts {a n n' A A' p q} (h : Der E C base (.loose (.act a n A) p)) (h' : Der E C base (.loose (.act a n' A') q)) (hn : p.length + q.length ≤ 64) :
    Der E C base (.loose (.act a (n + n') 0) (p ++ q)) :=
  h.two h' (wt := .merge ⟨0, [], [], [], 0⟩) (ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_bind.mpr ⟨_, cat_ok hn, ok_pure.mpr rfl⟩⟩)
theorem der_fee {a n A p o au fee vb e em cap f} (h : Der E C base (.loose (.act a n A) p)) (hf : Ok E C (dFee cf o au fee vb e em cap n) f) : Der E C base (.loose (.bun a 0 0) (p ++ [.word f])) :=
  h.one (wt := .feeJoin o au fee vb e em cap ⟨0, [], [], [], 0⟩) (ok_bind.mpr ⟨_, hf, ok_pure.mpr rfl⟩)
theorem der_ouh {r p v} (h : v ≤ MAX) : Der E C base (.ouh r p v) := .n0 (.outputAttach r p v) (ok_bind.mpr ⟨(), ok_need.mpr h, ok_pure.mpr rfl⟩)
theorem der_bind {id e a pk v mk n0 n1} (h1 : Der E C base (.liveHd id e a)) (h2 : Der E C base (.secret id pk v mk)) (hv : v ≤ MAX)
    (h : e < cf.emax ∧ Ok E C (nf mk e) n0 ∧ Ok E C (nf mk (e + 1)) n1) : Der E C base (.sph id n0 n1 a pk v) :=
  h1.two h2 (wt := .spendAttach) (ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, hv, h.1⟩, ok_bind.mpr ⟨_, h.2.1, ok_bind.mpr ⟨_, h.2.2, ok_pure.mpr rfl⟩⟩⟩)
theorem der_born {id e0 pk v mk ch i s n a a'} (h1 : Der E C base (.secret id pk v mk)) (he : e0 ≤ cf.emax) (h2 : Ok E C (Pth.name cf ⟨ch, i, s, 0, []⟩ .tg id) n)
    (h3 : Hs E C .st [a, num e0, n] a') : Der E C base (.liveHd id e0 a') := h1.one (wt := .liveOpen (.born a ⟨ch, i, s, 0, []⟩) e0) (ok_bind.mpr ⟨(e0, a'),
      ok_bind.mpr ⟨(), ok_need.mpr ⟨he, rfl⟩, ok_bind.mpr ⟨_, h2, ok_bind.mpr ⟨_, ok_h.mpr h3, ok_pure.mpr rfl⟩⟩⟩, ok_pure.mpr rfl⟩)
def Lifts (f : W → O) : Prop := ∀ wt a r, step cf (.lift wt) (some (f a)) r = do pure (f (← (histFile cf).lift (← kid r) wt a))
theorem der_lift {f : W → O} (hf : Lifts f) {a a' wt} (h1 : Der E C base (f a)) (h2 : Ok E C ((histFile cf).lift none wt a) a') : Der E C base (f a') :=
  h1.one (wt := .lift wt) (by rw [hf wt a]; exact ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨_, h2, ok_pure.mpr rfl⟩⟩)
theorem sub72 (n : BitVec 72) (a : Nat) : ((n + -BitVec.ofNat 72 a).toNat + a) % 2 ^ 72 = n.toNat := by
  have := congrArg BitVec.toNat (show n + -BitVec.ofNat 72 a + .ofNat 72 a = n by rw [BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero])
  rwa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at this
theorem two_net {n : BitVec 72} {a b u f t M : Nat} (h : (n.toNat + M) % 2 ^ 72 = t % 2 ^ 72) (e : t = a + b + (u + f)) :
    ((n + -BitVec.ofNat 72 a + -BitVec.ofNat 72 b).toNat + M) % 2 ^ 72 = (u + f) % 2 ^ 72 := by
  have h1 := sub72 n a; have h2 := sub72 (n + -BitVec.ofNat 72 a) b
  generalize (n + -BitVec.ofNat 72 a + -BitVec.ofNat 72 b).toNat = p at *; generalize (n + -BitVec.ofNat 72 a).toNat = q at *; omega
theorem two_der {c n A p d1 d2 f a b m u t} (h1 : Der E C base (.loose (.act c (-.ofNat 72 a) 0) [.word d1])) (h2 : Der E C base (.loose (.act c (-.ofNat 72 b) 0) [.word d2]))
    (hf : FeeP E C f m u) (e : t = a + b + (u + m)) (hn : (n.toNat + MAX) % 2 ^ 72 = t % 2 ^ 72) (hp : p.length ≤ 2)
    (d : Der E C base (.loose (.act c n A) p)) : Der E C base (.loose (.bun c 0 0) (p ++ [d1, d2, f].map .word)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hf⟩ := hf
  have := der_fee (der_acts (der_acts d h1 (by simp; omega)) h2 (by simp; omega)) (hf _ (two_net hn e))
  rwa [List.append_assoc, List.append_assoc] at this
def TwoP (E : Env) (C : Ev → Prop) (l : List W) (t : Nat) : Prop := l.length = 3 ∧ 0 ∉ l ∧ ∀ base a n A p, (n.toNat + MAX) % 2 ^ 72 = t % 2 ^ 72 → p.length ≤ 2 →
    Der E C base (.loose (.act a n A) p) → Der E C base (.loose (.bun a 0 0) (p ++ l.map .word))
theorem sum3 {a b m u s v t : K} (e1 : s = a + b) (e2 : v = u + m) (e3 : t = s + v) (l1 : a.toNat ≤ MAX) (l2 : b.toNat ≤ MAX) (l3 : m.toNat ≤ MAX) (l4 : u.toNat ≤ 2 * MAX) :
    t.toNat = a.toNat + b.toNat + (u.toNat + m.toNat) := by
  unfold MAX at *
  have e1 := add_nat e1 (by omega); have e2 := add_nat e2 (by omega); have e3 := add_nat e3 (by omega); omega
theorem twoOut_ok (w : Wd X y E C) : Sp (twoOut X) fun t => TwoP E C (t.1.map (·.w y)) (nt y t.2) :=
  (output_ok w).bind fun a ha => (lec_ok w.toOk).bind fun _ (l1 : _ ≤ MAX) => (output_ok w).bind fun b hb => (lec_ok w.toOk).bind fun _ (l2 : _ ≤ MAX) =>
    (feeG_ok w).bind fun f hf => (plus_ok w.toOk).bind fun s e1 => (plus_ok w.toOk).bind fun u e2 => (plus_ok w.toOk).bind fun t e3 =>
    Sp.pure (show TwoP E C [a.1.w y, b.1.w y, f.1.w y] (nt y t) from ⟨rfl, by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha.1.symm, hb.1.symm, hf.1.symm⟩, fun base c _ _ _ =>
      two_der (ha.2 base c (der_ouh l1)) (hb.2 base c (der_ouh l2)) hf (sum3 e1 e2 e3 l1 l2 hf.2.1 hf.2.2.1)⟩)
theorem chain_cons {s x t l r} (h1 : Hs E C .sq [s, x] t) (h2 : Ok E C (chain t l) r) : Ok E C (chain s (x :: l)) r := ok_foldlM_cons.mpr ⟨t, ok_h.mpr h1, h2⟩
theorem chainJoinG_ok (w : Wd X y E C) : ∀ {n s t}, Sp (chainJoinG X s t n) fun p => p.length = n + 1 ∧ ∀ j ≤ n, ∃ l, l.length = j ∧
    Ok E C (chain (s.w y) l) (Dv.w y (p.map Prod.fst)[j]!) ∧ Ok E C (chain (t.w y) l) (Dv.w y (p.map Prod.snd)[j]!)
  | 0, _, _ => Sp.pure ⟨rfl, fun j h => by cases Nat.le_zero.mp h; exact ⟨[], rfl, ok_pure.mpr rfl, ok_pure.mpr rfl⟩⟩
  | n + 1, s, t => (hh_ok w.toOk).bind <| by
    rintro ⟨u, q⟩ ⟨⟨_, (rfl : u = _), x, _, rfl, rfl⟩, k1⟩
    have k1 : Hs E C .sq [s.w y, x.w y] (q.w y) := k1.w w
    refine (h1_ok w).bind fun v (k2 : Hs E C .sq [t.w y, x.w y] (v.w y)) => (chainJoinG_ok w).bind fun p hp => Sp.pure ⟨congrArg (· + 1) hp.1, fun j h => ?_⟩
    simp only [List.map_cons]
    cases j with
    | zero => rw [List.getElem!_cons_zero, List.getElem!_cons_zero]; exact ⟨[], rfl, ok_pure.mpr rfl, ok_pure.mpr rfl⟩
    | succ j =>
      obtain ⟨l, e, a, b⟩ := hp.2 j (Nat.le_of_succ_le_succ h)
      rw [List.getElem!_cons_succ, List.getElem!_cons_succ]
      exact ⟨_ :: l, congrArg (· + 1) e, chain_cons k1 a, chain_cons k2 b⟩
theorem bindG_ok (w : Wd X y E C) {mk} : ∀ {n s e}, nt y e + n < 2 ^ 63 → Sp (bindG X mk s e n) fun p => p.length = n + 1 ∧ ∀ j ≤ n, nt y (p.map Prod.snd)[j]! = nt y e + j ∧
    ∃ l, All2 (fun a b => Ok E C (nf (mk.w y) a) b) (List.range' (nt y e) j) l ∧ Ok E C (chain (s.w y) l) (Dv.w y (p.map Prod.fst)[j]!)
  | 0, _, _, _ => Sp.pure ⟨rfl, fun j h => by cases Nat.le_zero.mp h; exact ⟨rfl, [], .nil, ok_pure.mpr rfl⟩⟩
  | n + 1, s, e, he => (nf_ok w).bind fun x k1 => (h1_ok w).bind fun t (k2 : Hs E C .sq [s.w y, x.w y] (t.w y)) => (plus_ok w.toOk).bind fun f hf => by
    rw [ev_k w.toOk] at hf
    have hf : nt y f = nt y e + 1 := succ_nat hf (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) he)
    refine (bindG_ok w (by omega)).bind fun p hp => Sp.pure ⟨congrArg (· + 1) hp.1, fun j h => ?_⟩
    simp only [List.map_cons]
    cases j with
    | zero => rw [List.getElem!_cons_zero, List.getElem!_cons_zero]; exact ⟨rfl, [], .nil, ok_pure.mpr rfl⟩
    | succ j =>
      obtain ⟨e1, l, a, b⟩ := hp.2 j (Nat.le_of_succ_le_succ h)
      rw [List.getElem!_cons_succ, List.getElem!_cons_succ, List.range'_succ, ← hf]
      exact ⟨by omega, _ :: l, .cons k1 a, chain_cons k2 b⟩
theorem st_ok (w : Wd X y E C) {e n} : Sp (hh X .st [none, some (int e), some n]) fun q => ∃ a, Hs E C .st [a, num (nt y e), n.w y] (q.2.w y) := (hh_ok w.toOk).mono <| by
  rintro ⟨u, q⟩ ⟨⟨a, _, (rfl : u = _), _, rfl, _, rfl, rfl⟩, k⟩
  exact ⟨_, c3 w (a := a) (c := n) k (val_intA _)⟩
theorem oldIn_ok (w : Wd X y E C) {s} : Sp (oldIn X s) fun r => r.1.w y ≠ 0 ∧ nt y r.2 ≤ MAX ∧ ∀ base a, Der E C base (.liveHd (s.c.w y) (nt y s.i) a) →
    Der E C base (.loose (.act a (.ofNat 72 (nt y r.2)) 0) [.word (r.1.w y)]) :=
  (note_ok w).bind fun n hn => (eqd_ok w.toOk).bind fun _ e => (nfs_ok w).bind fun f hf => (spendG_ok w).bind fun d hd => Sp.pure ⟨hd.1, hn.2.1, fun b a h => by
    rw [← weq e] at h
    exact hd.2 b _ _ _ _ hn.1 (der_bind h (hn.2.2.2 b) hn.2.1 hf)⟩
end PrimeDesign.CircuitLink.FundsRows
