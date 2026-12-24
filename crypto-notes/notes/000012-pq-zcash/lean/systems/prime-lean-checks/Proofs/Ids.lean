import Proofs.Lists
import LedgerSpec.Consensus
/-! Ids bind the effecting data. -/
namespace PrimeDesign
variable {E : Env} {C : Ev → Prop}
theorem val_lt : ∀ s : Str, val s < 256 ^ s.length
  | [] => by simp [val]
  | b :: s => by
    have h1 := val_lt s; have h2 := b.toNat_lt
    have : val (b :: s) = b.toNat + 256 * val s := rfl
    rw [this, List.length_cons, Nat.pow_succ]; omega
theorem val_inj : ∀ {s t : Str}, s.length = t.length → val s = val t → s = t
  | [], [], _, _ => rfl
  | a :: s, b :: t, h1, h2 => by
    have h2 : a.toNat + 256 * val s = b.toNat + 256 * val t := h2
    have ha := a.toNat_lt; have hb := b.toNat_lt
    rw [val_inj (s := s) (t := t) (by simpa using h1) (by omega), UInt8.toNat_inj.mp (by omega : a.toNat = b.toNat)]
theorem val_take (s : Str) : val (s.take 32) < 2 ^ 256 :=
  Nat.lt_of_lt_of_le (val_lt _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)) (by decide))
theorem pack_inj {s t : Str} (h1 : pack s = pack t) : s = t := by
  simp only [pack, List.cons.injEq] at h1
  obtain ⟨h1, h2⟩ := h1
  have h3 : (s.length + 31) / 32 = (t.length + 31) / 32 := by simpa using congrArg List.length h2
  have h4 : s.length % 2 ^ 256 = t.length % 2 ^ 256 := by simpa [num, BitVec.toNat_ofNat] using congrArg BitVec.toNat h1
  have h5 : s.length = t.length := by omega
  rw [← h3, List.map_inj_left] at h2
  refine List.ext_getElem? fun j => ?_
  rcases Nat.lt_or_ge j s.length with hj | hj
  · have h6 := val_inj (by simp [h5]) (num_inj (val_take _) (val_take _) (h2 (j / 32) (List.mem_range.mpr (by omega))))
    have h7 := congrArg (·[j % 32]?) h6
    have h8 : j % 32 < 32 := Nat.mod_lt _ (by decide)
    simpa [List.getElem?_take, h8, List.getElem?_drop, Nat.div_add_mod] using h7
  · rw [List.getElem?_eq_none hj, List.getElem?_eq_none (h5 ▸ hj)]
theorem num_max {a b : Nat} (ha : a ≤ MAX) (hb : b ≤ MAX) (h1 : num a = num b) : a = b :=
  num_inj (Nat.lt_of_le_of_lt ha (by decide)) (Nat.lt_of_le_of_lt hb (by decide)) h1
theorem int_inj {a b : Int} (ha : a.natAbs ≤ MAX) (hb : b.natAbs ≤ MAX) (h1 : (BitVec.ofInt 256 a : W) = .ofInt 256 b) : a = b := by
  have := congrArg BitVec.toInt h1
  unfold MAX at ha hb
  rwa [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at this
theorem outs_inj : ∀ {l m : List (W × Nat)}, (∀ o ∈ l, o.2 ≤ MAX) → (∀ o ∈ m, o.2 ≤ MAX) →
    (l.flatMap fun o => [o.1, num o.2]) = (m.flatMap fun o => [o.1, num o.2]) → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: m, h1, h2, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, List.forall_mem_cons] at h h1 h2
    rw [outs_inj h1.2 h2.2 h.2.2, Prod.ext h.1 (num_max h1.1 h2.1 h.2.1)]
theorem txid_wf {x : Eff} {w : W} (h1 : Ok E C x.txid w) : x.vb.natAbs ≤ MAX ∧ (x.rks = [] → x.vb = 0) ∧ (∀ i ∈ x.ins, i.amt ≤ MAX ∧ i.alg < 256) ∧
    (∀ o ∈ x.outs, o.2 ≤ MAX) ∧ (x.on = false → x.rks = [] ∧ x.fcw = 0 ∧ x.memo = []) := by
  simp only [Eff.txid, ok_bind, ok_need] at h1; obtain ⟨_, ⟨a, b, c, d, e, _⟩, _⟩ := h1; exact ⟨a, b, c, d, e⟩
theorem txid_exp {x : Eff} {w : W} (h1 : Ok E C x.txid w) : x.exp < 2 ^ 32 := by
  simp only [Eff.txid, ok_bind, ok_need] at h1; obtain ⟨_, h1, _⟩ := h1; exact h1.2.2.2.2.2
theorem txid_inj (G : Good E C) {x y : Eff} {w : W} (h1 : Ok E C x.txid w) (h2 : Ok E C y.txid w) :
    { x with ins := [] } = { y with ins := [] } ∧ x.ins.map (·.id) = y.ins.map (·.id) := by
  obtain ⟨a1, a2, _, a4, a5⟩ := txid_wf h1
  obtain ⟨b1, b2, _, b4, b5⟩ := txid_wf h2
  have a6 := txid_exp h1; have b6 := txid_exp h2
  simp only [Eff.txid, Eff.bundle, ok_bind, ok_need, ok_h, ok_ite] at h1 h2
  obtain ⟨_, _, i, hi, o, ho, r, hr, b, hb, h1⟩ := h1
  obtain ⟨_, _, i', hi', o', ho', r', hr', b', hb', h2⟩ := h2
  have e := (G.hs h1 h2).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, e0⟩ := e
  have e0 := num_inj (by omega) (by omega) e0
  refine ⟨?_, (G.hs hi hi').2⟩
  have e1 := outs_inj a4 b4 (G.hs ho ho').2
  have e2 := pack_inj (G.hs hr hr').2
  rcases hb with ⟨p, a, ha, m, hm, hb⟩ | ⟨p, hb⟩ <;> rcases hb' with ⟨q, a', ha', m', hm', hb'⟩ | ⟨q, hb'⟩ <;> have e := (G.hs hb hb').2
  · simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, e3, e4, rfl⟩ := e
    rw [Eff.mk.injEq]
    exact ⟨rfl, e1, e2, e0, p.trans q.symm, int_inj a1 b1 e3, (G.hs ha ha').2, e4, pack_inj (G.hs hm hm').2⟩
  · cases e
  · cases e
  · have p : x.on = false := by simpa using p
    have q : y.on = false := by simpa using q
    obtain ⟨p1, p2, p3⟩ := a5 p; obtain ⟨q1, q2, q3⟩ := b5 q
    rw [Eff.mk.injEq]
    exact ⟨rfl, e1, e2, e0, p.trans q.symm, (a2 p1).trans (b2 q1).symm, p1.trans q1.symm, p2.trans q2.symm, p3.trans q3.symm⟩
theorem m_txid {x : Eff} {w : W} (h1 : Ok E C x.m w) : ∃ id, Ok E C x.txid id := by
  simp only [Eff.m, ok_bind] at h1; obtain ⟨id, h1, _⟩ := h1; exact ⟨id, h1⟩
theorem m_tag {x : Eff} {w : W} (h1 : Ok E C x.m w) : ∃ l, Hs E C .sigh l w := by
  simp only [Eff.m, ok_bind, ok_h] at h1; obtain ⟨_, _, _, _, h1⟩ := h1; exact ⟨_, h1⟩
theorem m_inj (G : Good E C) {x y : Eff} {w : W} (h1 : Ok E C x.m w) (h2 : Ok E C y.m w) : x = y := by
  simp only [Eff.m, ok_bind, ok_h, ok_mapM] at h1 h2
  obtain ⟨i, hi, l, hl, h1⟩ := h1
  obtain ⟨i', hi', l', hl', h2⟩ := h2
  have e := (G.hs h1 h2).2
  simp only [List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨e1, e2⟩ := txid_inj G hi hi'
  have e3 : x.ins = y.ins := All2.eq (((hl.comp hl').and (All2.map_eq.mpr e2)).impm fun a ha b hb ⟨⟨_, ⟨k, hk, h3⟩, k', hk', h4⟩, h5⟩ => by
    have e := (G.hs h3 h4).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨e4, e5, rfl⟩ := e
    have p := (txid_wf hi).2.2.1 a ha; have q := (txid_wf hi').2.2.1 b hb
    cases a; cases b
    rw [TIn.mk.injEq]
    exact ⟨h5, num_max p.1 q.1 e4, num_inj (Nat.lt_trans p.2 (by decide)) (Nat.lt_trans q.2 (by decide)) e5, pack_inj (G.hs hk hk').2⟩)
  cases x; cases y
  simp only [Eff.mk.injEq, true_and] at e1 e3 ⊢
  exact ⟨e3, e1⟩
/-- What Tx.ok gives. -/
theorem tx_facts {t : Tx} {id : W} (h1 : Ok E C t.ok id) : Ok E C t.body.eff.txid id ∧ t.body.pairs.length = t.body.eff.rks.length ∧ t.body.fee ≤ MAX ∧
    t.body.eff.rks.Pairwise (· < ·) ∧ (t.body.eff.on = false → t.body.fee = 0) ∧ (t.body.eff.outs ≠ [] ∨ t.body.eff.rks ≠ [] → t.body.eff.ins = [] → 0 < t.body.eff.vb + t.body.fee) ∧
    ∃ m, Ok E C t.body.eff.m m ∧ ∀ i ∈ t.body.eff.ins, ∃ M, Hs E C .tsig [m, i.id] M ∧ C (.sig i.alg i.key M) := by
  simp only [Tx.ok, ok_bind, ok_need, ok_mapM, ok_h, ok_sig] at h1
  obtain ⟨_, ⟨a1, a2, a3, _, a5, a6, _, a8⟩, m, hm, l, hl, h1⟩ := h1
  refine ⟨h1, a1, a2, a3, fun ho => by simp [ho] at a5; exact a5.2, a8, m, hm, fun i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  obtain ⟨_, _, ⟨M, h2, _, h3, _⟩, _⟩ := hl.left (t.body.eff.ins[j], t.sigs[j]) (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)
  exact ⟨M, h2, h3⟩
theorem tx_clear {t : Tx} {id : W} (h1 : Ok E C t.ok id) : (((t.body.eff.outs.map (·.2)).sum : Nat) : Int) ≤
    ((t.body.eff.ins.map (·.amt)).sum : Nat) + if t.body.eff.on then t.body.eff.vb + t.body.fee else 0 := by
  obtain ⟨f0, _, _, _, f1, _⟩ := tx_facts h1
  simp only [Tx.ok, ok_bind, ok_need] at h1
  obtain ⟨_, ⟨_, _, _, _, _, _, h2, _⟩, _⟩ := h1
  cases ho : t.body.eff.on
  · have := (txid_wf f0).2.1 ((txid_wf f0).2.2.2.2 ho).1
    have := f1 ho; simp only [Bool.false_eq_true, ite_false]; omega
  · simp only [ite_true]; omega
end PrimeDesign
