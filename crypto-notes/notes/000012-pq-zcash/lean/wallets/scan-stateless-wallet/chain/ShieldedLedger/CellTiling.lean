import ShieldedLedger.CellModel
/-! Cells joined by links run one automaton; the tiling lemma; balance. -/
set_option linter.deprecated false
namespace ShieldedLedgerModel
open Tm

theorem Sc.enc_inj {s t : Sc} (hs : s.ok) (ht : t.ok) (h : s.enc = t.enc) : s = t := by
  obtain ⟨a, b, c, d⟩ := s; obtain ⟨a', b', c', d'⟩ := t
  simp only [Sc.enc, Tm.p.injEq, Tm.n.injEq, Sc.ok] at *
  have : a = a' ∧ b = b' ∧ c = c' := by omega
  simp [this.1, this.2.1, this.2.2, h.2]

theorem msg_inj {sh sh' s t} (hs : Sc.ok s) (ht : Sc.ok t) (h : msgT sh s = msgT sh' t) : sh = sh' ∧ s = t := by
  simp only [msgT, Tm.H.injEq, true_and] at h
  exact ⟨(Tm.p.inj h).1, Sc.enc_inj hs ht (Tm.p.inj h).2⟩

theorem lk_inj {x y s t} (hs : St.ok s) (ht : St.ok t) (h : lkT x s = lkT y t) : s = t := by
  simp only [lkT, Tm.H.injEq, true_and] at h
  obtain ⟨_, h⟩ := Tm.p.inj h
  obtain ⟨h1, h⟩ := Tm.p.inj h
  obtain ⟨h2, h⟩ := Tm.p.inj h
  obtain ⟨h3, h4⟩ := Tm.p.inj h
  have h1 := Tm.n.inj h1
  have h3 := Tm.n.inj h3
  have h2 := Sc.enc_inj hs.2.2.1 ht.2.2.1 h2
  obtain ⟨_, a1, _, a2, a3⟩ := hs
  obtain ⟨_, b1, _, b2, b3⟩ := ht
  have : s.opn = t.opn ∧ s.need = t.need ∧ s.last = t.last := by omega
  cases s; cases t; simp_all

theorem keyAt_lt {d i t x} (h : keyAt d i t = some x) : i < 2^d := by
  fun_induction keyAt d i t <;> simp_all <;> omega

variable {E : Env} {P : Pub}

/-- the rules, unpacked -/
structure ActFacts (E : Env) (P : Pub) (i : Nat) (st : St) (x : Act) : Prop where
  t1 : 1 ≤ x.o.t
  t15 : x.o.t ≤ 15
  loc : Local E P x
  closed : st.opn = 0 → x.sc.ok ∧ x.sc.lo = i ∧ x.sw = true
  hi : i ≤ (curSc st x).hi
  dl : P.h + 64 ≤ (curSc st x).D
  dlHi : (curSc st x).D ≤ P.h + 1216
  fee : i = 0 → P.phi ≤ (curSc st x).cap ∧ (curSc st x).cap ≤ x.v'
  sw1 : x.sw = true → st.need = 0
  sw0 : x.sw = false → x.o.pol x.alg = st.pol
  row : x.act = true → 0 < need1 st x ∧ E.Vf x.alg x.ak (msgT P.sh (curSc st x)) = true ∧
    keyAt 4 x.idx x.o.kr = some (H .pl x.ak) ∧ last1 st x ≤ x.idx
  fin : i = (curSc st x).hi → need2 st x = 0
  b1 : x.v' ≤ st.u + x.o.val
  b2 : st.u + x.o.val - x.v' < 2^63

theorem ActOK.af {i st x} (h : ActOK {} E P i st x) : ActFacts E P i st x := by
  obtain ⟨⟨s1, s2, s3, _, _, s6⟩, s7, ⟨o1, _⟩, ⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d, e1, e2⟩ := h
  refine ⟨s1 rfl, s2, ⟨s3.1, s7 rfl, o1, s6 rfl, s3.2⟩, fun h => ⟨(a1 h).1, (a1 h).2.1 rfl, (a1 h).2.2 rfl⟩, a2, a3.1 rfl, a3.2 rfl,
    fun h => ⟨(a4 h).1 rfl, (a4 h).2 rfl⟩, fun h => b1 h rfl, fun h => b2 h rfl, fun h => ?_, fun h => d h rfl, e1, e2⟩
  obtain ⟨p, q, r, s⟩ := c2 h
  exact ⟨p, q rfl ▸ c1.2.2 h rfl ▸ c1.2.1, r rfl, Nat.le_of_lt_succ (s rfl)⟩

theorem cur_ok {i st x} (hs : St.ok st) (h : ActFacts E P i st x) : (curSc st x).ok := by
  unfold curSc; split
  · exact (h.closed ‹_›).1
  · exact hs.2.2.1

theorem next_ok {i st x} (hs : St.ok st) (h : ActFacts E P i st x) : (next E i st x).ok := by
  have hc := cur_ok hs h
  have h1 : need1 st x < 256 := by have := h.t15; have := hs.2.2.2.1; unfold need1; split <;> omega
  have h2 : need2 st x < 256 := by unfold need2; split <;> omega
  have h3 : last2 st x < 256 := by
    unfold last2; split
    · have := keyAt_lt (h.row ‹_›).2.2.1; omega
    · have := hs.2.2.2.2; unfold last1; split <;> omega
  unfold next; split
  · exact ⟨h.b2, by simp, by simp [Sc.ok], h2, by simp⟩
  · exact ⟨h.b2, by simp, hc, h2, h3⟩

theorem next_u {i st x} : (next E i st x).u = st.u + x.o.val - x.v' := by unfold next; split <;> rfl

/-- the uncut automaton -/
def Run (E : Env) (P : Pub) : Nat → St → List Act → Prop
  | _, st, [] => st.u = 2^62 ∧ st.opn = 0
  | i, st, x :: l => st.ok ∧ ActFacts E P i st x ∧ Run E P (i+1) (next E i st x) l

theorem init_ok {pub : Int} (h : -2^51 < pub) : (initSt pub).ok := by
  refine ⟨?_, by simp [initSt], by simp [initSt, Sc.ok], by simp [initSt], by simp [initSt]⟩
  simp only [initSt]; omega

/-- links: separately witnessed cells form one run -/
theorem cells_run {m : Nat} : ∀ (l : List Cell) (c : Cell) (i : Nat), i + (l.length + 1) = m → c.stIn.ok →
    CellsOK {} E P m i (c :: l) → Run E P (2*i) c.stIn (actsOf (c :: l))
  | [], c, i, hm, hok, h => by
    obtain ⟨⟨_, _, _, h0, h1, he, _⟩, _⟩ := h
    have he := he (by simpa using hm)
    exact ⟨hok, h0.af, next_ok hok h0.af, h1.af, he.1 rfl, he.2.1 rfl⟩
  | c' :: l, c, i, hm, hok, h => by
    obtain ⟨⟨_, _, _, h0, h1, _, he⟩, hl, hr⟩ := h
    have he := he (by simp at hm; omega)
    have hl := hl rfl c' (by simp)
    have hin := hr.1.2.2.1 (by omega)
    have ok1 := next_ok hok h0.af
    have ok2 := next_ok ok1 h1.af
    have hst : c.out E i = c'.stIn := lk_inj ok2 (hin.2 rfl) (he.symm.trans (hl.trans hin.1))
    have ih := cells_run l c' (i+1) (by simp at hm ⊢; omega) (hin.2 rfl) hr
    rw [← hst] at ih
    exact ⟨hok, h0.af, ok1, h1.af, ih⟩

theorem run_bal : ∀ (l : List Act) (i : Nat) (st : St), Run E P i st l →
    st.u + (l.map (·.o.val)).sum = 2^62 + (l.map (·.v')).sum
  | [], _, _, h => by simpa using h.1
  | x :: l, i, st, h => by
    have ih := run_bal l _ _ h.2.2
    have := h.2.1.b1
    rw [next_u] at ih
    simp only [List.map_cons, List.sum_cons]; omega

theorem run_loc : ∀ (l : List Act) (i : Nat) (st : St), Run E P i st l → ∀ x ∈ l, Local E P x
  | [], _, _, _ => by simp
  | x :: l, i, st, h => by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.2.1.loc
    · exact run_loc l _ _ h.2.2 y hy

/-- index form -/
theorem run_seq : ∀ (l : List Act) (i : Nat) (st : St), Run E P i st l →
    ∃ S : Nat → St, S 0 = st ∧ (S l.length).opn = 0 ∧
      ∀ k, k < l.length → (S k).ok ∧ ActFacts E P (i+k) (S k) l[k]! ∧ S (k+1) = next E (i+k) (S k) l[k]!
  | [], _, st, h => ⟨fun _ => st, rfl, h.2, by simp⟩
  | x :: l, i, st, h => by
    obtain ⟨S, h0, hn, hk⟩ := run_seq l _ _ h.2.2
    refine ⟨fun k => match k with | 0 => st | k+1 => S k, rfl, hn, fun k hlt => ?_⟩
    cases k with
    | zero => exact ⟨h.1, by simpa using h.2.1, by simpa using h0⟩
    | succ k =>
      have := hk k (by simpa using hlt)
      have e : i + (k+1) = i + 1 + k := by omega
      simpa [e] using this

/-- rows seen so far in the current run -/
def Past (E : Env) (g t : Nat) (kr m : Tm) (need last : Nat) : Prop :=
  ∃ ks : List (Nat × Tm), ks.length + need = t ∧ ks.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ k ∈ ks, k.1 < last ∧ keyAt 4 k.1 kr = some (H .pl k.2) ∧ E.Vf g k.2 m = true

theorem Past.quorum {g t kr m last} (h : Past E g t kr m 0 last) : Quorum E g t kr m := by
  obtain ⟨ks, a, b, c⟩ := h
  exact ⟨ks, a, b, fun k hk => (c k hk).2⟩

theorem past_row {i st x} (h : ActFacts E P i st x)
    (hp : Past E x.alg x.o.t x.o.kr (msgT P.sh (curSc st x)) (need1 st x) (last1 st x)) :
    Past E x.alg x.o.t x.o.kr (msgT P.sh (curSc st x)) (need2 st x) (last2 st x) := by
  unfold need2 last2
  cases hx : x.act
  · simpa using hp
  · obtain ⟨r1, r2, r3, r4⟩ := h.row hx
    obtain ⟨ks, a, b, c⟩ := hp
    refine ⟨ks ++ [(x.idx, x.ak)], by simp; omega, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨b, by simp, fun p hp q hq => ?_⟩
      have := (c p hp).1
      simp at hq; subst hq; simp; omega
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · have := c k hk
        exact ⟨by simp; omega, this.2⟩
      · simp at hk; subst hk; exact ⟨by simp, r3, r2⟩

theorem pol_inj {al al' : Nat} {o o' : Opening} (h : o.pol al = o'.pol al') : al = al' ∧ o.t = o'.t ∧ o.kr = o'.kr := by
  simpa [Opening.pol, polT] using h

theorem pol1_eq {i st x} (h : ActFacts E P i st x) : pol1 E st x = x.o.pol x.alg := by
  unfold pol1; cases hx : x.sw
  · simpa using (h.sw0 hx).symm
  · simp

theorem tiling {l : List Act} {st : St} (hne : l ≠ []) (h0 : st.opn = 0) (h : Run E P 0 st l) :
    ∃ sc, Tiling E P l sc := by
  obtain ⟨S, hS0, hn, hk⟩ := run_seq l 0 st h
  simp only [Nat.zero_add] at hk
  let sc : Nat → Sc := fun k => curSc (S k) l[k]!
  have scd : ∀ k, curSc (S k) l[k]! = sc k := fun _ => rfl
  have hhi : ∀ k, k < l.length → k ≤ (sc k).hi := fun k hlt => (hk k hlt).2.1.hi
  have cl : ∀ k, k < l.length → k = (sc k).hi → (S (k+1)).opn = 0 := by
    intro k hlt e; rw [(hk k hlt).2.2]; unfold next; rw [if_pos e]
  have op : ∀ k, k < l.length → k ≠ (sc k).hi → k + 1 < l.length ∧ sc (k+1) = sc k ∧
      (S (k+1)).pol = l[k]!.o.pol l[k]!.alg ∧ (S (k+1)).need = need2 (S k) l[k]! ∧ (S (k+1)).last = last2 (S k) l[k]! := by
    intro k hlt e
    have hs := (hk k hlt).2.2
    unfold next at hs; rw [if_neg e] at hs
    have ho : (S (k+1)).opn = 1 := by rw [hs]
    refine ⟨?_, ?_, ?_, by rw [hs], by rw [hs]⟩
    · rcases Nat.lt_or_ge (k+1) l.length with h | h
      · exact h
      · have : l.length = k + 1 := by omega
        rw [this] at hn; omega
    · show curSc (S (k+1)) _ = _
      unfold curSc; rw [if_neg (by omega), hs]
    · rw [hs]; exact pol1_eq (hk k hlt).2.1
  have lo : ∀ k, k < l.length → (S k).opn = 0 → (sc k).lo = k := by
    intro k hlt e
    show (curSc _ _).lo = k
    unfold curSc; rw [if_pos e]; exact ((hk k hlt).2.1.closed e).2.1
  have fwd : ∀ d k, k < l.length → k + d ≤ (sc k).hi → k + d < l.length ∧ sc (k+d) = sc k := by
    intro d; induction d with
    | zero => intro k hlt _; exact ⟨hlt, rfl⟩
    | succ d ih =>
      intro k hlt hd
      obtain ⟨a, b⟩ := ih k hlt (by omega)
      obtain ⟨c, e, _⟩ := op (k+d) a (by rw [b]; omega)
      exact ⟨c, e.trans b⟩
  have bwd : ∀ k, k < l.length → (sc k).lo ≤ k ∧ ∀ j, (sc k).lo ≤ j → j ≤ k → sc j = sc k := by
    intro k; induction k with
    | zero =>
      intro hlt
      refine ⟨Nat.le_of_eq (lo 0 hlt (hS0 ▸ h0)), fun j _ hj => ?_⟩
      have : j = 0 := by omega
      rw [this]
    | succ k ih =>
      intro hlt
      by_cases e : k = (sc k).hi
      · have := lo (k+1) hlt (cl k (by omega) e)
        refine ⟨by omega, fun j h1 h2 => ?_⟩
        have : j = k + 1 := by omega
        rw [this]
      · obtain ⟨_, b, _⟩ := op k (by omega) e
        obtain ⟨i1, i2⟩ := ih (by omega)
        refine ⟨by rw [b]; omega, fun j h1 h2 => ?_⟩
        by_cases hj : j = k + 1
        · rw [hj]
        · rw [b] at h1 ⊢; exact i2 j h1 (by omega)
  have fresh : ∀ k, l[k]!.sw = true → Past E l[k]!.alg l[k]!.o.t l[k]!.o.kr (msgT P.sh (sc k)) (need1 (S k) l[k]!) (last1 (S k) l[k]!) := by
    intro k hs; exact ⟨[], by unfold need1; rw [hs]; exact Nat.zero_add _, by simp, by simp⟩
  have past : ∀ k, k < l.length →
      Past E l[k]!.alg l[k]!.o.t l[k]!.o.kr (msgT P.sh (sc k)) (need2 (S k) l[k]!) (last2 (S k) l[k]!) := by
    intro k; induction k with
    | zero => intro hlt; exact past_row (hk 0 hlt).2.1 (fresh 0 ((hk 0 hlt).2.1.closed (hS0 ▸ h0)).2.2)
    | succ k ih =>
      intro hlt
      refine past_row (hk _ hlt).2.1 ?_
      cases hs : l[k+1]!.sw
      · have e : k ≠ (sc k).hi := by
          intro e
          have := ((hk _ hlt).2.1.closed (cl k (by omega) e)).2.2
          rw [hs] at this; cases this
        obtain ⟨_, b, c, d, f⟩ := op k (by omega) e
        obtain ⟨p0, p1, p2⟩ := pol_inj (((hk _ hlt).2.1.sw0 hs).trans c)
        have n1 : need1 (S (k+1)) l[k+1]! = need2 (S k) l[k]! := by unfold need1; rw [hs]; exact d
        have n2 : last1 (S (k+1)) l[k+1]! = last2 (S k) l[k]! := by unfold last1; rw [hs]; exact f
        rw [scd, b, p0, p1, p2, n1, n2]; exact ih (by omega)
      · exact fresh _ hs
  have quo : ∀ d k, k + d + 1 = l.length → Quorum E l[k]!.alg l[k]!.o.t l[k]!.o.kr (msgT P.sh (sc k)) := by
    intro d; induction d with
    | zero =>
      intro k hd
      have hlt : k < l.length := by omega
      have e : k = (sc k).hi := by
        by_cases e : k = (sc k).hi
        · exact e
        · have := (op k hlt e).1; omega
      have := past k hlt
      rw [(hk k hlt).2.1.fin e] at this; exact this.quorum
    | succ d ih =>
      intro k hd
      have hlt : k < l.length := by omega
      have pk := past k hlt
      by_cases e : k = (sc k).hi
      · rw [(hk k hlt).2.1.fin e] at pk; exact pk.quorum
      · obtain ⟨a, b, c, d', _⟩ := op k hlt e
        cases hs : l[k+1]!.sw
        · obtain ⟨p0, p1, p2⟩ := pol_inj (((hk _ a).2.1.sw0 hs).trans c)
          have := ih (k+1) (by omega)
          rwa [b, p0, p1, p2] at this
        · rw [← d', (hk _ a).2.1.sw1 hs] at pk; exact pk.quorum
  have hpos : 0 < l.length := List.length_pos_iff.2 hne
  refine ⟨sc, fun k hlt => cur_ok (hk k hlt).1 (hk k hlt).2.1, fun k hlt => ⟨(bwd k hlt).1, hhi k hlt, ?_⟩,
    fun k j hlt h1 h2 => ?_, fun k hlt => (hk k hlt).2.1.dl, fun k hlt => (hk k hlt).2.1.dlHi, (hk 0 hpos).2.1.fee rfl,
    fun k hlt => ⟨(hk k hlt).2.1.t1, quo (l.length - k - 1) k (by omega)⟩⟩
  · have := hhi k hlt
    have := (fwd ((sc k).hi - k) k hlt (by omega)).1; omega
  · rcases Nat.le_total j k with h | h
    · exact (bwd k hlt).2 j h1 h
    · have := (fwd (j - k) k hlt (by omega)).2
      rwa [show k + (j - k) = j by omega] at this

theorem cells_facts {E : Env} {P : Pub} {l : List Cell} (hne : l ≠ []) (h : CellsOK {} E P l.length 0 l) :
    TxFacts E P (actsOf l) := by
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hi := (h.1.2.1 rfl).2
  obtain ⟨_, _, _, _, p1, p2⟩ := h.1.1
  have hr := cells_run l c 0 (by simp) (hi ▸ init_ok p1) h
  have hn : actsOf (c :: l) ≠ [] := by simp [actsOf]
  refine ⟨hn, run_loc _ _ _ hr, ?_, tiling hn (by rw [hi]; rfl) hr⟩
  have := run_bal _ _ _ hr
  rw [hi] at this
  simp only [initSt] at this
  omega
end ShieldedLedgerModel
