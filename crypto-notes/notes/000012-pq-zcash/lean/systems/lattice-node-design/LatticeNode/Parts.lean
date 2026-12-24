import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import LatticeNode.Defs
/-! Mask lemma, OK chain, parts, radix lemma. -/
namespace LatticeNode
open Finset
variable {F : Type} [Field F] {E : Env F}

theorem maskOf_range (n : Nat) : maskOf (range n) + 1 = 2^n := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih => unfold maskOf at *; rw [sum_range_succ]; omega

theorem maskOf_inj {s t : Finset Nat} (h : maskOf s = maskOf t) : s = t :=
  Finset.geomSum_injective (n := 2) le_rfl h

theorem maskOf_lt {s : Finset Nat} {n : Nat} (h : s ⊆ range n) : maskOf s < 2^n := by
  have := maskOf_range n
  have h2 : maskOf s ≤ maskOf (range n) := sum_le_sum_of_subset h
  omega

def msum (M : Multiset Nat) : Nat := (M.map (fun i => 2^i)).sum

theorem nodup_eq {M : Multiset Nat} {n : Nat} (hn : M.Nodup) (h : msum M + 1 = 2^n) :
    M = (range n).val := by
  have : maskOf ⟨M, hn⟩ = maskOf (range n) := by
    have h1 := maskOf_range n
    have h2 : maskOf ⟨M, hn⟩ = msum M := rfl
    omega
  exact congrArg Finset.val (maskOf_inj this)

theorem dup_merge {M : Multiset Nat} (hn : ¬ M.Nodup) :
    ∃ M' : Multiset Nat, M'.card + 1 = M.card ∧ msum M' = msum M := by
  rw [Multiset.nodup_iff_ne_cons_cons] at hn
  push Not at hn
  obtain ⟨a, t, rfl⟩ := hn
  refine ⟨(a+1) ::ₘ t, by simp, ?_⟩
  simp only [msum, Multiset.map_cons, Multiset.sum_cons]; omega

theorem card_ge (n : Nat) : ∀ (c : Nat) (M : Multiset Nat), M.card = c → msum M + 1 = 2^n → n ≤ c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro M hc h
    by_cases hn : M.Nodup
    · have := nodup_eq hn h; subst this; simp at hc; omega
    · obtain ⟨M', h1, h2⟩ := dup_merge hn
      have := ih M'.card (by omega) M' rfl (by omega); omega

/-- n powers of two that add to 2^n - 1 are 1, 2, .., 2^(n-1), once each. -/
theorem mask_nat {M : Multiset Nat} {n : Nat} (hc : M.card = n) (h : msum M + 1 = 2^n) :
    M = (range n).val := by
  by_cases hn : M.Nodup
  · exact nodup_eq hn h
  · obtain ⟨M', h1, h2⟩ := dup_merge hn
    have := card_ge n _ M' rfl (by omega); omega

theorem msum_le (M : Multiset Nat) (b : Nat) (h : ∀ i ∈ M, i ≤ b) : msum M ≤ M.card * 2^b := by
  induction M using Multiset.induction_on with
  | empty => simp [msum]
  | cons a t ih =>
    have h1 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have h2 : 2^a ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (h a (Multiset.mem_cons_self _ _))
    simp only [msum, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
    rw [Nat.add_mul]; omega

/-- The same in the field: positions may include padding (at most 245), n at most 244. -/
theorem mask_field (E : Env F) {M : Multiset Nat} {n : Nat} (hn : n ≤ 244) (hc : M.card = n)
    (hb : ∀ i ∈ M, i ≤ 245) (h : (msum M : F) = 2^n - 1) : M = (range n).val := by
  apply mask_nat hc
  have h1 := msum_le M 245 hb
  have h2 : M.card * 2^245 ≤ 244 * 2^245 := Nat.mul_le_mul_right _ (by omega)
  have h3 : 2^n ≤ 2^244 := Nat.pow_le_pow_right (by norm_num) hn
  apply E.cast
  · omega
  · omega
  · push_cast; rw [h]; ring

/-! ### OK chain -/
def Env.SigStep (E : Env F) (ak msg t : F) (i : Nat) : Prop :=
  ∃ alg kr uw kd : F, i < 16 ∧ E.Hs .pol [alg, t, kr, uw] ak ∧ kd ≠ 0 ∧ E.KPath kr i kd ∧
    E.Sig alg kd ak msg

/-- OK(msg, finished policies l, current policy, need, last); t and need are unranged words -/
inductive Env.OKd (E : Env F) (msg : F) : List F → F → F → Nat → Prop
  | start {l ak t i} : E.SigStep ak msg t i → (∀ a ∈ l, a = 0) → Env.OKd E msg l ak (t - 1) (i+1)
  | more {l ak need last t i} : Env.OKd E msg l ak need last → E.SigStep ak msg t i → last ≤ i →
      Env.OKd E msg l ak (need - 1) (i+1)
  | next {l l' ak ak' last t i} : Env.OKd E msg l ak 0 last → E.SigStep ak' msg t i →
      (∀ a ∈ l', a = 0 ∨ a = ak ∨ a ∈ l) → Env.OKd E msg l' ak' (t - 1) (i+1)

def Env.Partial (E : Env F) (ak msg need : F) (last : Nat) : Prop :=
  ∃ (alg t kr uw : F) (I : Finset Nat), I.Nonempty ∧ E.Hs .pol [alg, t, kr, uw] ak ∧
    need = t - I.card ∧
    ∀ i ∈ I, i < last ∧ i < 16 ∧ ∃ kd, kd ≠ 0 ∧ E.KPath kr i kd ∧ E.Sig alg kd ak msg

theorem card_le16 {I : Finset Nat} (h : ∀ i ∈ I, i < 16) : I.card ≤ 16 := by
  have : I ⊆ range 16 := fun i hi => mem_range.2 (h i hi)
  simpa using card_le_card this

theorem partial_done {ak msg last} (h : E.Partial ak msg 0 last) : E.Approved ak msg := by
  obtain ⟨alg, t, kr, uw, I, h4, h5, h6, h7⟩ := h
  obtain rfl : t = I.card := by linear_combination -h6
  exact ⟨alg, kr, uw, I, h4, h5, fun i hi => (h7 i hi).2⟩

theorem partial_start {ak msg t i} (h : E.SigStep ak msg t i) : E.Partial ak msg (t - 1) (i+1) := by
  obtain ⟨alg, kr, uw, kd, h1, h2, h3⟩ := h
  refine ⟨alg, t, kr, uw, {i}, by simp, h2, by simp, ?_⟩
  intro j hj; rw [mem_singleton] at hj; subst hj
  exact ⟨by omega, h1, kd, h3⟩

theorem OKd_inv {msg l ak need last} (h : E.OKd msg l ak need last) :
    (∀ a ∈ l, a = 0 ∨ E.Approved a msg) ∧ E.Partial ak msg need last := by
  induction h with
  | start hs hl => exact ⟨fun a ha => Or.inl (hl a ha), partial_start hs⟩
  | @more l ak need last t i _ hs hle ih =>
    refine ⟨ih.1, ?_⟩
    obtain ⟨alg, t0, kr, uw, I, _, h5, h6, h7⟩ := ih.2
    obtain ⟨alg', kr', uw', kd, g1, g2, g3⟩ := hs
    have e := (h5.inj g2).2
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, _⟩ := e
    have hni : i ∉ I := fun hi => by have := (h7 i hi).1; omega
    refine ⟨alg, t0, kr, uw, insert i I, insert_nonempty _ _, h5, ?_, ?_⟩
    · rw [card_insert_of_notMem hni, h6]; push_cast; ring
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · exact ⟨by omega, g1, kd, g3⟩
      · exact ⟨by have := (h7 j hj).1; omega, (h7 j hj).2⟩
  | next _ hs hl ih =>
    refine ⟨fun a ha => ?_, partial_start hs⟩
    rcases hl a ha with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (partial_done ih.2)
    · exact ih.1 a h

theorem OKd_approved {msg l ak last au} (h : E.OKd msg l ak 0 last) (h0 : au ≠ 0)
    (hm : au = ak ∨ au ∈ l) : E.Approved au msg := by
  rcases hm with rfl | hm
  · exact partial_done (OKd_inv h).2
  · exact ((OKd_inv h).1 au hm).resolve_left h0

/-! ### Parts -/
theorem Opens_unique {a : F} {o o' : Opn F} (h : E.Opens a o) (h' : E.Opens a o') : o = o' := by
  obtain ⟨h1, h2⟩ := Env.Hs.inj h h'
  obtain ⟨k, a1, a2, a3, a4⟩ := o; obtain ⟨k', b1, b2, b3, b4⟩ := o'
  simp only [List.cons.injEq] at h2
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := h2
  cases k <;> cases k' <;> simp_all [Kind.tag]

theorem DCh_agree {d0 d0' : F} {L L' : Nat → F} : ∀ {k D}, E.DCh d0 L k D → E.DCh d0' L' k D →
    ∀ i, i < 3 * k → L i = L' i := by
  intro k
  induction k with
  | zero => intro D _ _ i hi; omega
  | succ k ih =>
    intro D h h' i hi
    cases h with
    | succ a b =>
      cases h' with
      | succ a' b' =>
        have := (b.inj b').2
        simp only [List.cons.injEq] at this
        obtain ⟨rfl, e0, e1, e2, _⟩ := this
        by_cases c : i < 3 * k
        · exact ih a a' i c
        · have : i = 3*k ∨ i = 3*k+1 ∨ i = 3*k+2 := by omega
          rcases this with rfl | rfl | rfl <;> assumption

def bitF (b : Bool) : F := if b then 1 else 0

/-- An open part after k links. L, b, o collect the witness words of the whole pass. -/
inductive Env.PO (E : Env F) (L : Nat → F) (b : Nat → Bool) (o : Nat → Opn F) (ok : F → Prop) :
    Nat → F → F → F → F → F → Prop
  | zero : Env.PO E L b o ok 0 0 1 0 0 0
  | link {k d d' pw cov cnt val} : Env.PO E L b o ok k d pw cov cnt val →
      E.Hs .D [d, L (3*k), L (3*k+1), L (3*k+2)] d' →
      (∀ r, r < 3 → b (3*k+r) = true → E.Opens (L (3*k+r)) (o (3*k+r)) ∧ ok (o (3*k+r)).au) →
      Env.PO E L b o ok (k+1) d' (8 * pw)
        (cov + pw * (bitF (b (3*k)) + 2 * bitF (b (3*k+1)) + 4 * bitF (b (3*k+2))))
        (cnt + bitF (b (3*k)) + bitF (b (3*k+1)) + bitF (b (3*k+2)))
        (val + bitF (b (3*k)) * (o (3*k)).val + bitF (b (3*k+1)) * (o (3*k+1)).val
          + bitF (b (3*k+2)) * (o (3*k+2)).val)

theorem PO_inv {L b o ok k d pw cov cnt val} (h : E.PO L b o ok k d pw cov cnt val) :
    E.DCh 0 L k d ∧ pw = 2^(3*k) ∧ cov = ∑ i ∈ range (3*k), bitF (b i) * 2^i ∧
    cnt = ∑ i ∈ range (3*k), bitF (b i) * 1 ∧ val = ∑ i ∈ range (3*k), bitF (b i) * (o i).val ∧
    ∀ i, i < 3*k → b i = true → E.Opens (L i) (o i) ∧ ok (o i).au := by
  induction h with
  | zero => exact ⟨.zero, by simp, by simp, by simp, by simp, fun i hi => by omega⟩
  | @link k d d' pw cov cnt val _ hd ho ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have e : 3 * (k+1) = 3*k+1+1+1 := by ring
    refine ⟨.succ h1 hd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2, e]; ring
    · rw [e, sum_range_succ, sum_range_succ, sum_range_succ, ← h3, h2]; ring
    · rw [e, sum_range_succ, sum_range_succ, sum_range_succ, ← h4]; ring
    · rw [e, sum_range_succ, sum_range_succ, sum_range_succ, ← h5]
    · intro i hi hb
      by_cases c : i < 3*k
      · exact h6 i c hb
      · obtain ⟨r, rfl⟩ : ∃ r, i = 3*k + r := ⟨i - 3*k, by omega⟩
        exact ho r (by omega) hb

theorem sum_bit (b : Nat → Bool) (n : Nat) (f : Nat → F) :
    ∑ i ∈ range n, bitF (b i) * f i = ∑ i ∈ (range n).filter (fun i => b i = true), f i := by
  rw [sum_filter]; apply sum_congr rfl; intro i _; unfold bitF; split <;> simp

/-- Closed parts (m, n1 word, D, cov, cnt, val). -/
inductive Env.PC (E : Env F) (m nw D : F) : F → F → F → Prop
  | fin {msg l ak last mask com flo L b o k pw cnt val} {dl : Nat} : E.OKd msg l ak 0 last →
      E.Hs .msg [m, mask, com, flo] msg →
      E.PO L b o (fun au => au ≠ 0 ∧ (au = ak ∨ au ∈ l)) k D pw mask cnt val →
      k < 2^200 → dl < 3 → ((3 * k : Nat) : F) = nw + dl → Env.PC E m nw D mask cnt val
  | merge {c1 n1 v1 c2 n2 v2} {c : Nat} : Env.PC E m nw D c1 n1 v1 → Env.PC E m nw D c2 n2 v2 →
      c < 256 → n1 + n2 = c → Env.PC E m nw D (c1 + c2) (n1 + n2) (v1 + v2)

open Classical in
noncomputable def Env.theOpn (E : Env F) (a : F) : Opn F :=
  if h : ∃ o, E.Opens a o then h.choose else ⟨.ou, 0, 0, 0, 0⟩
theorem theOpn_eq {a : F} {o : Opn F} (h : E.Opens a o) : E.theOpn a = o := by
  have hx : ∃ o, E.Opens a o := ⟨o, h⟩
  unfold Env.theOpn; simp only [hx, dite_true]; exact Opens_unique hx.choose_spec h

def Env.Cover (E : Env F) (m : F) (L : Nat → F) (M : Multiset Nat) : Prop :=
  (∀ i ∈ M, i ≤ 245) ∧ ∃ Ps : Multiset (Prt F), (Ps.map (fun q => q.s.val)).sum = M ∧
    ∀ q ∈ Ps, E.PrtOK m L (fun i => E.theOpn (L i)) q

theorem Cover_add {m L M M'} (h : E.Cover m L M) (h' : E.Cover m L M') : E.Cover m L (M + M') := by
  obtain ⟨a, P, rfl, c⟩ := h; obtain ⟨a', P', rfl, c'⟩ := h'
  refine ⟨fun i hi => (Multiset.mem_add.1 hi).elim (a i) (a' i), P + P', by simp,
    fun q hq => (Multiset.mem_add.1 hq).elim (c q) (c' q)⟩

/-- pointwise form: every position opens and lies in a mask its policy approved -/
theorem BundleRel_at {m vb : F} {L n1} (h : E.BundleRel m L n1 vb) :
    ∃ o : Nat → Opn F, (∑ i ∈ range n1, (o i).val) = vb ∧ ∀ i, i < n1 → E.Opens (L i) (o i) ∧
      ∃ (s : Finset Nat) (com flo msg : F), s ⊆ range n1 ∧ i ∈ s ∧
        E.Hs .msg [m, (maskOf s : F), com, flo] msg ∧ E.Approved (o i).au msg := by
  obtain ⟨o, Ps, h1, h2, h3⟩ := h
  have mem : ∀ j, j ∈ range n1 ↔ ∃ q ∈ Ps, j ∈ q.s := by
    intro j
    rw [← Finset.mem_val, ← h2]
    exact Multiset.mem_bind (s := Ps) (f := fun q => q.s.val)
  refine ⟨o, h1, fun i hi => ?_⟩
  obtain ⟨q, hq, hi'⟩ := (mem i).1 (mem_range.2 hi)
  exact ⟨((h3 q hq).2 i hi').1, q.s, q.com, q.flo, q.msg, fun j hj => (mem j).2 ⟨q, hq, hj⟩, hi',
    (h3 q hq).1, ((h3 q hq).2 i hi').2⟩

theorem fin_inv {m nw D : F} {L0 : Nat → F} {n1 : Nat} (hn : n1 ≤ 244) (hw : (n1 : F) = nw)
    (hD : E.DCh 0 L0 ((n1+2)/3) D) {msg l ak last mask com flo L b o k pw cnt val} {dl : Nat}
    (hok : E.OKd msg l ak 0 last) (hm : E.Hs .msg [m, mask, com, flo] msg)
    (hp : E.PO L b o (fun au => au ≠ 0 ∧ (au = ak ∨ au ∈ l)) k D pw mask cnt val)
    (hk : k < 2^200) (hdl : dl < 3) (he : ((3 * k : Nat) : F) = nw + dl) :
    ∃ s : Finset Nat, s.card < 256 ∧ cnt = (s.card : F) ∧ mask = (maskOf s : F) ∧
      val = ∑ i ∈ s, (E.theOpn (L0 i)).val ∧ E.Cover m L0 s.val := by
  obtain ⟨h1, _, h3, h4, h5, h6⟩ := PO_inv hp
  have hk3 : 3 * k = n1 + dl := E.cast _ _ (by omega) (by omega) (by rw [he, ← hw]; push_cast; ring)
  have hK : (n1+2)/3 = k := by omega
  rw [hK] at hD
  have ag := DCh_agree h1 hD
  rw [sum_bit] at h3 h4 h5
  set s := (range (3*k)).filter (fun i => b i = true) with hs
  have mem : ∀ i ∈ s, i < 3*k ∧ b i = true := fun i hi => by simpa [hs] using hi
  have op : ∀ i ∈ s, E.theOpn (L0 i) = o i := fun i hi => by
    rw [← ag i (mem i hi).1]; exact theOpn_eq (h6 i (mem i hi).1 (mem i hi).2).1
  have hmask : mask = (maskOf s : F) := by rw [h3]; unfold maskOf; push_cast; rfl
  refine ⟨s, ?_, by rw [h4]; simp, hmask, ?_, ?_⟩
  · have : s.card ≤ 3*k := by simpa using card_le_card (filter_subset (fun i => b i = true) (range (3*k)))
    omega
  · rw [h5]; exact sum_congr rfl (fun i hi => by rw [op i hi])
  · refine ⟨fun i hi => by have := (mem i hi).1; omega, {⟨s, com, flo, msg⟩}, by simp, ?_⟩
    intro q hq
    obtain rfl := Multiset.mem_singleton.1 hq
    refine ⟨hmask ▸ hm, fun i hi => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h6 i (mem i hi).1 (mem i hi).2
    show E.Opens (L0 i) (E.theOpn (L0 i)) ∧ E.Approved (E.theOpn (L0 i)).au msg
    rw [op i hi]
    exact ⟨ag i (mem i hi).1 ▸ g1, OKd_approved hok g2 g3⟩

theorem PC_inv {m nw D : F} {L0 : Nat → F} {n1 : Nat} (hn : n1 ≤ 244) (hw : (n1 : F) = nw)
    (hD : E.DCh 0 L0 ((n1+2)/3) D) {cov cnt val} (h : E.PC m nw D cov cnt val) :
    ∃ M : Multiset Nat, M.card < 256 ∧ cnt = (M.card : F) ∧ cov = (msum M : F) ∧
      val = (M.map (fun i => (E.theOpn (L0 i)).val)).sum ∧ E.Cover m L0 M := by
  induction h with
  | fin hok hm hp hk hdl he =>
    obtain ⟨s, h⟩ := fin_inv hn hw hD hok hm hp hk hdl he
    exact ⟨s.val, h⟩
  | @merge c1 n1 v1 c2 n2 v2 c _ _ hc he ih1 ih2 =>
    obtain ⟨M, a1, a2, a3, a4, a5⟩ := ih1
    obtain ⟨M', b1, b2, b3, b4, b5⟩ := ih2
    have : M.card + M'.card = c := E.cast _ _ (by omega) (by omega) (by rw [← he, a2, b2]; push_cast; ring)
    refine ⟨M + M', by simp; omega, by simp [a2, b2], by simp [a3, b3, msum], by simp [a4, b4],
      Cover_add a5 b5⟩

theorem PC_chain {m D : F} {n : Nat} (hn : n ≤ 244) {cov cnt val} (h : E.PC m (n : F) D cov cnt val) :
    ∃ L, E.DCh 0 L ((n+2)/3) D := by
  induction h with
  | @fin _ _ _ _ _ _ _ L _ _ k _ _ _ dl _ _ hp hk hdl he =>
    have : 3 * k = n + dl := E.cast _ _ (by omega) (by omega) (by rw [he]; push_cast; ring)
    exact ⟨L, (show k = (n+2)/3 by omega) ▸ (PO_inv hp).1⟩
  | merge _ _ _ _ ih _ => exact ih

theorem cover_close {m : F} {L0 : Nat → F} {n1 : Nat} {M : Multiset Nat} (hn : n1 ≤ 244)
    (hc : M.card = n1) (hs : (msum M : F) = 2^n1 - 1) (hcov : E.Cover m L0 M) :
    E.BundleRel m L0 n1 ((M.map (fun i => (E.theOpn (L0 i)).val)).sum) := by
  have hM := mask_field E hn hc hcov.1 hs
  subst hM
  obtain ⟨_, Ps, h1, h2⟩ := hcov
  exact ⟨fun i => E.theOpn (L0 i), Ps, rfl, h1, h2⟩

/-- PClose: n is read in 8 bits, cnt = n, cov = 2^n - 1. -/
theorem close_fact {m D val r : F} {n : Nat} (hn : n ≤ 244)
    (h : E.PC m (n : F) D (2^n - 1) (n : F) val) (hr : E.Hs .bd [m, D, val, (n : F)] r) :
    E.BundleFact r := by
  refine ⟨m, D, val, n, hr, hn, PC_chain hn h, fun L hD => ?_⟩
  obtain ⟨M, a1, a2, a3, a4, a5⟩ := PC_inv hn rfl hD h
  rw [a4]
  exact cover_close hn (E.cast _ _ (by omega) (by omega) a2.symm) a3.symm a5

/-- Join: one part opens the prefix of n positions. -/
theorem join_fact {m D r msg com flo ak : F} {l last} {L : Nat → F} {o : Nat → Opn F} {n : Nat}
    (hn : n ≤ 244) (hok : E.OKd msg l ak 0 last)
    (hm : E.Hs .msg [m, ∑ i ∈ range n, 2^i, com, flo] msg) (hD : E.DCh 0 L ((n+2)/3) D)
    (ho : ∀ i, i < n → E.Opens (L i) (o i) ∧ (o i).au ≠ 0 ∧ ((o i).au = ak ∨ (o i).au ∈ l))
    (hr : E.Hs .bd [m, D, ∑ i ∈ range n, (o i).val, (n : F)] r) : E.BundleFact r := by
  refine ⟨m, D, _, n, hr, hn, ⟨L, hD⟩, fun L0 hD0 => ?_⟩
  refine ⟨o, {⟨range n, com, flo, msg⟩}, rfl, by simp, fun q hq => ?_⟩
  obtain rfl := Multiset.mem_singleton.1 hq
  have : ((maskOf (range n) : Nat) : F) = ∑ i ∈ range n, 2^i := by unfold maskOf; push_cast; rfl
  refine ⟨this ▸ hm, fun i hi => ?_⟩
  have hi := mem_range.1 hi
  exact ⟨DCh_agree hD hD0 i (by omega) ▸ (ho i hi).1, OKd_approved hok (ho i hi).2.1 (ho i hi).2.2⟩

/-! ### Integers in the field; radix packing -/
theorem int_zero (E : Env F) {z : Int} (hz : |z| < 2^253) (h : (z : F) = 0) : z = 0 := by
  have h1 : ((z.natAbs : Nat) : F) = ((0 : Nat) : F) := by
    rcases Int.natAbs_eq z with e | e
    · rw [e] at h; simpa using h
    · rw [e] at h; simpa using h
  have h2 : z.natAbs < 2^253 := by zify; simpa using hz
  have := E.cast _ _ h2 (by norm_num) h1
  omega

theorem radix_nowrap (E : Env F) {a b c d : Int} (ha : |a| < 2^54) (hb : |b| < 2^54)
    (hc : |c| < 2^54) (hd : |d| < 2^54)
    (h : (a : F) + 2^54 * b + 2^108 * c + 2^162 * d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [abs_lt] at ha hb hc hd
  have hz : a + 2^54 * b + 2^108 * c + 2^162 * d = 0 := by
    apply int_zero E
    · rw [abs_lt]; constructor <;> omega
    · push_cast; linear_combination h
  omega

end LatticeNode
#print axioms LatticeNode.mask_field
#print axioms LatticeNode.close_fact
#print axioms LatticeNode.join_fact
#print axioms LatticeNode.radix_nowrap
