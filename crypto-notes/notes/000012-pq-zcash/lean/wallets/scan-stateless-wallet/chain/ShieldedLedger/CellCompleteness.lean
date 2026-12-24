import ShieldedLedger.CellTiling
/-! Completeness of the cell relation: an honest plan has witnesses. Rules = {} throughout. -/
namespace ShieldedLedgerModel.Live
open Tm (z n H)

def Run (E : Env) (P : Pub) : Nat → St → List Act → St → Prop
  | _, st, [], f => f = st
  | a, st, x :: l, f => ActOK {} E P a st x ∧ Run E P (a+1) (next E a st x) l f

theorem Run.append {E P} : ∀ {l l' : List Act} {a st f g}, Run E P a st l f → Run E P (a + l.length) f l' g →
    Run E P a st (l ++ l') g
  | [], _, _, _, _, _, h, h' => by cases h; simpa using h'
  | x :: l, _, a, _, _, _, h, h' => by
    refine ⟨h.1, Run.append h.2 ?_⟩
    have : a + 1 + l.length = a + (x :: l).length := by simp; omega
    rw [this]; exact h'

theorem keyAt_lt' : ∀ (d idx : Nat) (x y : Tm), keyAt d idx x = some y → idx < 2^d := by
  intro d idx x y h
  fun_induction keyAt d idx x <;> simp_all <;> omega

theorem next_ok' {E P a st x} (hs : st.ok) (h : ActOK {} E P a st x) : (next E a st x).ok := by
  obtain ⟨s1, -, -, a1, -, a3, -, b⟩ := h
  have hsc : (curSc st x).ok := by
    unfold curSc; split
    · exact (a1.1 ‹_›).1
    · exact hs.2.2.1
  have hn : need2 st x < 256 := by
    have := s1.2.1; have := hs.2.2.2.1
    unfold need2 need1; split <;> split <;> omega
  have hl : last2 st x < 256 := by
    have := hs.2.2.2.2
    unfold last2 last1; split
    · have := keyAt_lt' _ _ _ _ ((a3.2 ‹_›).2.2.1 rfl); omega
    · split <;> omega
  unfold next; split
  · exact ⟨b.2, by simp, by simp, hn, by simp⟩
  · exact ⟨b.2, by simp, hsc, hn, hl⟩

abbrev Dl (h D : Nat) : Prop := h + 64 ≤ D ∧ D ≤ h + 1216
abbrev PubOK (P : Pub) (m : Nat) : Prop :=
  m ≤ 2048 ∧ P.h + 64 < 2^32 ∧ P.phi < 2^51 ∧ -2^51 < P.pub ∧ P.pub < 2^51

theorem cells_aux {E P m} (salt : Nat → Tm) (hP : PubOK P m) {f : St} (hu : f.u = 2^62) (ho : f.opn = 0) :
    ∀ (k i : Nat) (st : St) (l : List Act), l.length = 2 * k → i + k = m → st.ok → (i = 0 → st = initSt P.pub) →
    Run E P (2*i) st l f →
    ∃ cs : List Cell, cs.length = k ∧ actsOf cs = l ∧ CellsOK {} E P m i cs ∧
      ∀ c ∈ cs.head?, c.lkIn = if i = 0 then z else lkT (salt i) st
  | 0, _, _, l, hl, _, _, _, _ => ⟨[], rfl, by cases l <;> simp_all [actsOf], trivial, by simp⟩
  | k+1, i, st, [], hl, _, _, _, _ => by simp at hl
  | k+1, i, st, [_], hl, _, _, _, _ => by simp at hl; omega
  | k+1, i, st, x :: y :: l, hl, hm, hs, h0, ⟨hx, hy, hr⟩ => by
    have hok := next_ok' (next_ok' hs hx) hy
    obtain ⟨cs, c1, c2, c3, c4⟩ := cells_aux salt hP hu ho k (i+1) _ l (by simp at hl; omega) (by omega) hok
      (by omega) hr
    let o := next E (2*i+1) (next E (2*i) st x) y
    refine ⟨{ a0 := x, a1 := y, lkIn := if i = 0 then z else lkT (salt i) st,
              lkOut := if i + 1 = m then z else lkT (salt (i+1)) o, stIn := st, saltIn := salt i,
              saltOut := salt (i+1) } :: cs, by simp [c1], by simpa [actsOf] using c2, ⟨?_, ?_, c3⟩, by simp⟩
    · refine ⟨⟨by omega, hP⟩, fun h => ⟨by simp [h], h0 h⟩, fun h => ⟨by simp [h], fun _ => hs⟩, hx, hy, ?_, ?_⟩
      · intro h
        have : l = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
        subst this
        have e : f = o := hr
        exact ⟨fun _ => show o.u = _ from e ▸ hu, fun _ => show o.opn = _ from e ▸ ho, by simp [h]⟩
      · intro h; simp [h, Cell.out, Cell.mid, o]
    · intro _ c' hc
      have hk : k ≠ 0 := by
        intro h; subst h
        have : cs = [] := List.eq_nil_of_length_eq_zero c1
        simp [this] at hc
      rw [c4 c' hc]
      have : i + 1 ≠ m := by omega
      simp [this, o]

theorem initSt_ok {pub : Int} (h : -2^51 < pub) : (initSt pub).ok := by
  refine ⟨?_, by simp [initSt], by simp [initSt], by simp [initSt], by simp [initSt]⟩
  simp only [initSt]; omega

/-- a closed run over 2m actions splits into m linked cells, with any salts -/
theorem cells_of_run {E P m l f} (salt : Nat → Tm) (hP : PubOK P m) (hl : l.length = 2 * m)
    (hr : Run E P 0 (initSt P.pub) l f) (hu : f.u = 2^62) (ho : f.opn = 0) :
    ∃ cs : List Cell, cs.length = m ∧ actsOf cs = l ∧ CellsOK {} E P m 0 cs := by
  obtain ⟨cs, a, b, c, -⟩ := cells_aux salt hP hu ho m 0 _ l hl (by omega) (initSt_ok hP.2.2.2.1) (fun _ => rfl) hr
  exact ⟨cs, a, b, c⟩

/-- the balance rule along a list -/
def Bal : Nat → List Act → Prop
  | _, [] => True
  | u, x :: l => (x.v' ≤ u + x.o.val ∧ u + x.o.val - x.v' < 2^63) ∧ Bal (u + x.o.val - x.v') l
def uEnd : Nat → List Act → Nat
  | u, [] => u
  | u, x :: l => uEnd (u + x.o.val - x.v') l
theorem bal_append : ∀ (l l' : List Act) (u), Bal u (l ++ l') ↔ Bal u l ∧ Bal (uEnd u l) l'
  | [], _, _ => by simp [Bal, uEnd]
  | x :: l, l', u => by simp [Bal, uEnd, bal_append l l', and_assoc]
theorem uEnd_append : ∀ (l l' : List Act) (u), uEnd u (l ++ l') = uEnd (uEnd u l) l'
  | [], _, _ => rfl
  | x :: l, l', u => by simp [uEnd, uEnd_append l l']
def sIn (l : List Act) : Nat := (l.map (·.o.val)).sum
def sOut (l : List Act) : Nat := (l.map (·.v')).sum
theorem sums_le : ∀ (l : List Act), (∀ x ∈ l, x.o.val < 2^51 ∧ x.v' < 2^51) →
    sIn l ≤ l.length * 2251799813685247 ∧ sOut l ≤ l.length * 2251799813685247
  | [], _ => by simp [sIn, sOut]
  | x :: l, h => by
    have := sums_le l fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp only [sIn, sOut, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
/-- the balance rule's range never bites: in a balanced tx of at most 4096 actions every partial u is in [0, 2^63). -/
theorem bal_of_sums : ∀ (l : List Act) (k u : Nat), (∀ x ∈ l, x.o.val < 2^51 ∧ x.v' < 2^51) → k + l.length ≤ 4096 →
    u ≤ 2^62 + (k+1) * 2251799813685247 → 2^62 ≤ u + (k+1) * 2251799813685247 →
    u + sIn l = 2^62 + sOut l → Bal u l ∧ uEnd u l = 2^62
  | [], _, _, _, _, _, _, h => ⟨trivial, by simpa [sIn, sOut, uEnd] using h⟩
  | x :: l, k, u, hv, hk, h1, h2, h => by
    have hs := sums_le l fun y hy => hv y (by simp [hy])
    have hx := hv x (by simp)
    have h' : u + (x.o.val + sIn l) = 2^62 + (x.v' + sOut l) := by simpa [sIn, sOut] using h
    simp only [List.length_cons] at hk
    have hb : x.v' ≤ u + x.o.val ∧ u + x.o.val - x.v' < 2^63 := by
      by_cases k ≤ 2046 <;> omega
    have := bal_of_sums l (k+1) (u + x.o.val - x.v') (fun y hy => hv y (by simp [hy])) (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨⟨hb, this.1⟩, this.2⟩

/-- what the owner's viewing data gives for one action: the opening rules, membership at some position, and rho = nf_a -/
def Base (E : Env) (root : Tm) (x : Act) : Prop :=
  openingOK {} E x ∧ (x.o.val = 0 ∨ ∃ pos, noteAt E.depth pos root = some (x.o.lam x.alg)) ∧ outputOK {} x
def _root_.ShieldedLedgerModel.Act.core (x : Act) := (x.nf, x.cm, x.o, x.v', x.alg)
def Pos (sc : Sc) (a : Nat) (st : St) : Prop :=
  sc.lo ≤ a ∧ (a = sc.hi + 1 → st.opn = 0) ∧
  (a ≤ sc.hi → (st.opn = 0 ∧ sc.lo = a) ∨ (st.opn ≠ 0 ∧ st.sc = sc ∧ sc.lo < a))
def Fee (P : Pub) (sc : Sc) (a : Nat) (l : List Act) : Prop :=
  a = 0 → ∀ x ∈ l.head?, P.phi ≤ sc.cap ∧ sc.cap ≤ x.v'

theorem fill_run {E P sc g t kr fg fa fm} (hf : fg ∈ E.algs ∧ E.Vf fg fa fm = true) (hsc : sc.ok) (hD : Dl P.h sc.D) :
    ∀ (l : List Act) (a : Nat) (st : St) (first : Bool) (ks : List (Nat × Tm)),
    (∀ x ∈ l, Base E P.root x ∧ x.alg = g ∧ x.o.t = t ∧ x.o.kr = kr) → Bal st.u l → Fee P sc a l →
    Pos sc a st → a + l.length ≤ sc.hi + 1 → (a = sc.lo → first = true) →
    (first = true → st.need = 0 ∧ ks.length = t) →
    (first = false → st.need = ks.length ∧ (a ≤ sc.hi → st.pol = polT g t kr ∧ ∀ k ∈ ks, st.last ≤ k.1)) →
    ks.length ≤ l.length → ks.Pairwise (fun x y => x.1 < y.1) →
    (∀ k ∈ ks, keyAt 4 k.1 kr = some (H .pl k.2) ∧ E.Vf g k.2 (msgT P.sh sc) = true) →
    ∃ l' f, l'.map Act.core = l.map Act.core ∧ Run E P a st l' f ∧ f.u = uEnd st.u l ∧ f.need = 0 ∧
      Pos sc (a + l.length) f
  | [], a, st, first, ks, _, _, _, hp, _, _, h1, h2, hk, _, _ => by
    refine ⟨[], st, rfl, rfl, rfl, ?_, hp⟩
    cases first
    · have := (h2 rfl).1; simp only [List.length_nil] at hk; omega
    · exact (h1 rfl).1
  | x :: l, a, st, first, ks, hb, hB, hfee, hp, hlen, h0, h1, h2, hk, hpw, hv => by
    obtain ⟨⟨s1, s2, ho⟩, hg, ht, hkr⟩ := hb x (by simp)
    simp only [List.length_cons] at hlen hk
    have ha : a ≤ sc.hi := by omega
    obtain ⟨pos, hpos⟩ : ∃ pos, x.o.val = 0 ∨ noteAt E.depth pos P.root = some (x.o.lam x.alg) := by
      rcases s2 with h | ⟨q, h⟩
      · exact ⟨0, .inl h⟩
      · exact ⟨q, .inr h⟩
    -- the row
    obtain ⟨act, ak, msg, idx, rg, hrow⟩ : ∃ (act : Bool) (ak msg : Tm) (idx rg : Nat),
        (rg ∈ E.algs ∧ E.Vf rg ak msg = true ∧ (act = true → true = true → rg = x.alg)) ∧
        (act = true → ks = (idx, ak) :: ks.tail ∧ msg = msgT P.sh sc) ∧ (act = false → ks = []) := by
      cases ks with
      | nil => exact ⟨false, fa, fm, 0, fg, ⟨hf.1, hf.2, by simp⟩, by simp, by simp⟩
      | cons k ks => exact ⟨true, k.2, _, k.1, g, ⟨hg ▸ s1.2.2.1.2, (hv k (by simp)).2, fun _ _ => hg.symm⟩, by simp, by simp⟩
    let y : Act := { x with pos := pos, sc := sc, sw := first, act := act, ak := ak, msg := msg, idx := idx, ralg := rg }
    have hc : curSc st y = sc := by
      unfold curSc; rcases hp.2.2 ha with h | h
      · simp [h.1, y]
      · simp [h.1, h.2.1]
    have hn1 : need1 st y = ks.length := by
      unfold need1; cases first
      · simp [y, (h2 rfl).1]
      · simp [y, (h1 rfl).2, ht]
    have hl1 : ∀ k ∈ ks, last1 st y ≤ k.1 := by
      unfold last1; cases first
      · simpa [y] using ((h2 rfl).2 ha).2
      · simp [y]
    have hp1 : pol1 E st y = polT g t kr := by
      unfold pol1; cases first
      · simpa [y] using ((h2 rfl).2 ha).1
      · simp [y, Opening.pol, hg, ht, hkr]
    have hn2 : need2 st y = ks.tail.length := by
      unfold need2; rw [hn1]; cases act
      · simp [y, hrow.2.2 rfl]
      · simp [y]
    have hl2 : ∀ k ∈ ks.tail, last2 st y ≤ k.1 := by
      unfold last2; cases act
      · simp [hrow.2.2 rfl]
      · intro k hk'
        rw [(hrow.2.1 rfl).1] at hpw
        have := (List.pairwise_cons.1 hpw).1 k hk'
        simp only [y] at this ⊢; simp; omega
    have hOK : ActOK {} E P a st y := by
      refine ⟨s1, fun _ => hpos, ho, ⟨?_, hc ▸ ha, ⟨fun _ => hc ▸ hD.1, fun _ => hc ▸ hD.2⟩, ?_⟩, ⟨fun h _ => (h1 h).1, ?_⟩, ⟨hrow.1, ?_⟩, ?_, hB.1⟩
      · intro h
        have : sc.lo = a := by
          rcases hp.2.2 ha with h' | h'
          · exact h'.2
          · exact absurd h h'.1
        exact ⟨hsc, fun _ => this, fun _ => h0 this.symm⟩
      · intro h
        have := hfee h x (by simp)
        rw [hc]; exact ⟨fun _ => this.1, fun _ => this.2⟩
      · intro h _
        rw [((h2 h).2 ha).1]; simp [y, Opening.pol, hg, ht, hkr]
      · intro h
        obtain ⟨e, em⟩ := hrow.2.1 h
        have hm : (idx, ak) ∈ ks := by rw [e]; simp
        refine ⟨?_, fun _ => hc ▸ em, fun _ => ?_, fun _ => Nat.lt_succ_of_le (hl1 _ hm)⟩
        · rw [hn1]; exact List.length_pos_of_mem hm
        · show keyAt 4 idx x.o.kr = _
          rw [hkr]; exact (hv _ hm).1
      · intro h _
        rw [hc] at h; rw [hn2]; simp; omega
    have hu : (next E a st y).u = st.u + x.o.val - x.v' := by unfold next; split <;> rfl
    have hlo := hp.1
    obtain ⟨l', f, e1, e2, e3, e4, e5⟩ := fill_run hf hsc hD l (a+1) (next E a st y) false ks.tail
      (fun w hw => hb w (by simp [hw])) (hu ▸ hB.2) (fun h => by omega)
      (by
        refine ⟨by omega, fun h => ?_, fun h => .inr ?_⟩
        · unfold next; rw [hc, ite_eq_left (by omega)]
        · unfold next; rw [hc, ite_eq_right (by omega)]; exact ⟨by simp, rfl, by omega⟩)
      (by omega) (by omega) (by simp)
      (fun _ => ⟨by unfold next; split <;> exact hn2, fun h => by
        unfold next; rw [hc, ite_eq_right (by omega)]; exact ⟨hp1, hl2⟩⟩)
      (by simp; omega) (hpw.sublist (List.tail_sublist ks)) (fun k hk' => hv k (List.mem_of_mem_tail hk'))
    refine ⟨y :: l', f, by simp [e1, Act.core, y], ⟨hOK, e2⟩, by rw [e3, hu]; rfl, e4, ?_⟩
    have : a + (x :: l).length = a + 1 + l.length := by simp; omega
    rw [this]; exact e5

/-- a policy run: one (alg, t, kr), at least t actions, a quorum on the range's message -/
def RunQ (E : Env) (sh : Tm) (sc : Sc) (r : List Act) : Prop :=
  ∃ g t kr, (∀ x ∈ r, x.alg = g ∧ x.o.t = t ∧ x.o.kr = kr) ∧ t ≤ r.length ∧ Quorum E g t kr (msgT sh sc)

theorem len_core {l l' : List Act} (h : l'.map Act.core = l.map Act.core) : l'.length = l.length := by
  simpa using congrArg List.length h

theorem fill_range {E P sc fg fa fm} (hf : fg ∈ E.algs ∧ E.Vf fg fa fm = true) (hsc : sc.ok) (hD : Dl P.h sc.D) :
    ∀ (rs : List (List Act)) (a : Nat) (st : St), (∀ r ∈ rs, RunQ E P.sh sc r) →
    (∀ x ∈ rs.flatten, Base E P.root x) → Bal st.u rs.flatten → Fee P sc a rs.flatten →
    Pos sc a st → a + rs.flatten.length ≤ sc.hi + 1 → st.need = 0 →
    ∃ l' f, l'.map Act.core = rs.flatten.map Act.core ∧ Run E P a st l' f ∧ f.u = uEnd st.u rs.flatten ∧
      f.need = 0 ∧ Pos sc (a + rs.flatten.length) f
  | [], _, st, _, _, _, _, hp, _, hn => ⟨[], st, rfl, rfl, rfl, hn, hp⟩
  | r :: rs, a, st, hq, hb, hB, hfee, hp, hlen, hn => by
    obtain ⟨g0, t, kr, h1, h2, ks, k1, k2, k3⟩ := hq r (by simp)
    simp only [List.flatten_cons, List.length_append] at *
    rw [bal_append] at hB
    obtain ⟨l1, f, e1, e2, e3, e4, e5⟩ := fill_run hf hsc hD r a st true ks
      (fun x hx => ⟨hb x (by simp [hx]), h1 x hx⟩) hB.1
      (fun h x hx => hfee h x (by cases r <;> simp_all)) hp (by omega) (fun _ => rfl) (fun _ => ⟨hn, k1⟩)
      (by simp) (by omega) k2 k3
    obtain ⟨l2, g, d1, d2, d3, d4, d5⟩ := fill_range hf hsc hD rs (a + r.length) f
      (fun r' h => hq r' (by simp [h])) (fun x hx => hb x (List.mem_append_right _ hx)) (e3 ▸ hB.2)
      (fun h x hx => by
        have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; exact hfee (by omega) x hx) e5 (by omega) e4
    refine ⟨l1 ++ l2, g, by rw [List.map_append, List.map_append, e1, d1], e2.append (by rw [len_core e1]; exact d2),
      by rw [d3, e3, uEnd_append], d4, by rw [← Nat.add_assoc]; exact d5⟩

abbrev Plan := List (Sc × List (List Act))
def Plan.acts : Plan → List Act
  | [] => []
  | r :: T => r.2.flatten ++ Plan.acts T
/-- the signed part of a plan: consecutive non-empty ranges of policy runs. No anchor, root or price in it. -/
def Signed (E : Env) (sh : Tm) : Nat → Plan → Prop
  | _, [] => True
  | a, r :: T => r.1.ok ∧ r.1.lo = a ∧ a ≤ r.1.hi ∧ r.1.hi + 1 = a + r.2.flatten.length ∧
      (∀ q ∈ r.2, RunQ E sh r.1 q) ∧ (a = 0 → ∀ x ∈ r.2.flatten.head?, r.1.cap ≤ x.v') ∧ Signed E sh (r.1.hi + 1) T

theorem fill_plan {E P fg fa fm} (hf : fg ∈ E.algs ∧ E.Vf fg fa fm = true) :
    ∀ (T : Plan) (a : Nat) (st : St), Signed E P.sh a T → (∀ r ∈ T, Dl P.h r.1.D ∧ (r.1.lo = 0 → P.phi ≤ r.1.cap)) →
    (∀ x ∈ T.acts, Base E P.root x) → Bal st.u T.acts → st.opn = 0 → st.need = 0 →
    ∃ l' f, l'.map Act.core = T.acts.map Act.core ∧ Run E P a st l' f ∧ f.u = uEnd st.u T.acts ∧ f.opn = 0
  | [], _, st, _, _, _, _, ho, _ => ⟨[], st, rfl, rfl, rfl, ho⟩
  | r :: T, a, st, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hd, hb, hB, ho, hn => by
    simp only [Plan.acts] at *
    rw [bal_append] at hB
    have hr := hd r (by simp)
    obtain ⟨l1, f, e1, e2, e3, e4, e5⟩ := fill_range hf h1 hr.1 r.2 a st h5
      (fun x hx => hb x (List.mem_append_left _ hx)) hB.1 (fun h x hx => ⟨hr.2 (by omega), h6 h x hx⟩)
      ⟨by omega, fun _ => ho, fun _ => .inl ⟨ho, h2⟩⟩ (by omega) hn
    obtain ⟨l2, g, d1, d2, d3, d4⟩ := fill_plan hf T (r.1.hi + 1) f h7 (fun r' h => hd r' (by simp [h]))
      (fun x hx => hb x (List.mem_append_right _ hx)) (e3 ▸ hB.2) (e5.2.1 h4.symm) e4
    exact ⟨l1 ++ l2, g, by rw [List.map_append, List.map_append, e1, d1],
      e2.append (by rw [len_core e1, ← h4]; exact d2), by rw [d3, e3, uEnd_append], d4⟩

/-- **Completeness of the cell relation.** Any signed plan with openings, paths and balance has cell witnesses. -/
theorem complete {E P m fg fa fm} {T : Plan} (hf : fg ∈ E.algs ∧ E.Vf fg fa fm = true) (hP : PubOK P m) (hm : T.acts.length = 2 * m)
    (hs : Signed E P.sh 0 T) (hd : ∀ r ∈ T, Dl P.h r.1.D ∧ (r.1.lo = 0 → P.phi ≤ r.1.cap))
    (hb : ∀ x ∈ T.acts, Base E P.root x) (hbal : (sIn T.acts : Int) - sOut T.acts = P.pub) :
    ∃ cs : List Cell, cs.length = m ∧ (actsOf cs).map Act.core = T.acts.map Act.core ∧ CellsOK {} E P m 0 cs := by
  have hu : ((initSt P.pub).u : Int) = 2^62 - P.pub := by simp only [initSt]; omega
  have := bal_of_sums T.acts 0 (initSt P.pub).u
    (fun x hx => by
      obtain ⟨s1, -, o⟩ := hb x hx
      have := s1.2.2.2.1; have := s1.2.2.2.2.1
      exact ⟨by unfold Opening.val; split <;> omega, o.2⟩) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨l, f, e1, e2, e3, e4⟩ := fill_plan hf T 0 (initSt P.pub) hs hd hb this.1 rfl rfl
  obtain ⟨cs, c1, c2, c3⟩ := cells_of_run (fun _ => z) hP (by rw [len_core e1, hm]) e2 (by omega) e4
  exact ⟨cs, c1, c2 ▸ e1, c3⟩

/-- one account, any t-of-n, one range over the whole tx (spends and dummies of one policy) -/
theorem complete_single {E P m fg fa fm g t kr D cap} {l : List Act} (hf : fg ∈ E.algs ∧ E.Vf fg fa fm = true) (hP : PubOK P m)
    (hm : l.length = 2 * m) (h0 : 0 < m) (ht : t ≤ 2 * m) (hp : ∀ x ∈ l, x.alg = g ∧ x.o.t = t ∧ x.o.kr = kr)
    (hq : Quorum E g t kr (msgT P.sh ⟨0, 2*m-1, D, cap⟩)) (hD : Dl P.h D) (hD' : D < 2^32)
    (hc : P.phi ≤ cap) (hc' : ∀ x ∈ l.head?, cap ≤ x.v') (hb : ∀ x ∈ l, Base E P.root x)
    (hbal : (sIn l : Int) - sOut l = P.pub) :
    ∃ cs : List Cell, cs.length = m ∧ (actsOf cs).map Act.core = l.map Act.core ∧ CellsOK {} E P m 0 cs := by
  have hcap : cap < 2^51 := by
    cases l with
    | nil => simp at hm; omega
    | cons x l => have := hc' x (by simp); have := (hb x (by simp)).2.2.2; omega
  have e : Plan.acts [(⟨0, 2*m-1, D, cap⟩, [l])] = l := by simp [Plan.acts]
  have := hP.1
  have := complete (T := [(⟨0, 2*m-1, D, cap⟩, [l])]) hf hP (by rw [e]; exact hm)
    ⟨⟨by simp, by simp; omega, hD', hcap⟩, rfl, by simp, by simp; omega,
      by intro q hq'; simp at hq'; subst hq'; exact ⟨g, t, kr, hp, by omega, hq⟩, by simpa using hc', trivial⟩
    (by intro r hr; simp at hr; subst hr; exact ⟨hD, fun _ => hc⟩) (by rw [e]; exact hb) (by rw [e]; exact hbal)
  rwa [e] at this

theorem core_nf {l l' : List Act} (h : l'.map Act.core = l.map Act.core) :
    l'.map (·.nf) = l.map (·.nf) ∧ l'.map (·.cm) = l.map (·.cm) := by
  have h1 := congrArg (List.map (·.1)) h
  have h2 := congrArg (List.map (·.2.1)) h
  simp only [List.map_map] at h1 h2
  exact ⟨h1, h2⟩

theorem actsOf_len : ∀ l : List Cell, (actsOf l).length = 2 * l.length
  | [] => rfl
  | c :: l => by have := actsOf_len l; simp [actsOf] at this ⊢; omega

/-- **Spendable, at every admissible anchor (so also re-anchoring).** tx0 carries only the effecting data.
One set of signatures gives a valid version of the same txid in any ledger state and at any anchor h in the window
with h + 64 <= D <= h + 1216, phi(h) <= cap, inputs under root(h) and unfiled nf. -/
theorem spendable {E fg fa fm} {T : Plan} {tx0 : Tx} (hf : fg ∈ E.algs ∧ E.Vf fg fa fm = true)
    (hne : tx0.cells ≠ []) (hm : tx0.cells.length ≤ 2048)
    (hn : tx0.nfs = T.acts.map (·.nf)) (hc : tx0.cms = T.acts.map (·.cm))
    (hs : Signed E (tx0.sh E) 0 T) (hbal : (sIn T.acts : Int) - sOut T.acts = tx0.pub)
    (hpub : -2^51 < tx0.pub ∧ tx0.pub < 2^51) (hnd : tx0.nfs.Nodup)
    (s : Led) (h : Nat) (h8 : h % 8 = 0) (hw : s.ctx.length ≤ h + 64 ∧ h + 11 ≤ s.ctx.length)
    (hd : ∀ r ∈ T, Dl h r.1.D ∧ (r.1.lo = 0 → tx0.phi E (s.c h).2 ≤ r.1.cap))
    (hb : ∀ x ∈ T.acts, Base E (s.c h).1 x) (hnew : ∀ x ∈ tx0.nfs, x ∉ s.filed) :
    ∃ tx : Tx, tx.txid E = tx0.txid E ∧ tx.sh E = tx0.sh E ∧ tx.h = h ∧ tx.nfs = tx0.nfs ∧ tx.cms = tx0.cms ∧
      StepOK {} E s (.tx tx) := by
  have hlen : T.acts.length = 2 * tx0.cells.length := by
    have := congrArg List.length hn
    simp only [Tx.nfs, Tx.acts, List.length_map, actsOf_len] at this; omega
  have hpos : 0 < tx0.cells.length := List.length_pos_iff.2 hne
  let P : Pub := ⟨h, tx0.phi E (s.c h).2, tx0.pub, (s.c h).1, tx0.sh E⟩
  have hP : PubOK P tx0.cells.length := by
    cases T with
    | nil => simp [Plan.acts] at hlen; omega
    | cons r T =>
      have := hd r (by simp); have a := hs.1; have b := this.2 hs.2.1
      exact ⟨hm, by show h + 64 < _; omega, by show tx0.phi E _ < _; omega, hpub⟩
  obtain ⟨cs, c1, c2, c3⟩ := complete (P := P) hf hP hlen hs hd hb hbal
  obtain ⟨e1, e2⟩ := core_nf c2
  have n1 : ({ tx0 with cells := cs, h := h } : Tx).nfs = tx0.nfs := by rw [hn]; exact e1
  have n2 : ({ tx0 with cells := cs, h := h } : Tx).cms = tx0.cms := by rw [hc]; exact e2
  have ef : ({ tx0 with cells := cs, h := h } : Tx).eff E = tx0.eff E := by unfold Tx.eff; rw [n1, n2]
  have es : ({ tx0 with cells := cs, h := h } : Tx).sh E = tx0.sh E := by unfold Tx.sh; rw [ef]
  refine ⟨{ tx0 with cells := cs, h := h }, by unfold Tx.txid; rw [ef], es, rfl, n1, n2,
    ⟨by intro e; simp only at e; subst e; simp at c1; omega, h8, fun _ => hw.1, hw.2, ?_⟩, fun _ => ?_⟩
  · have : ({ tx0 with cells := cs, h := h } : Tx).P E (s.c h) = P := by
      unfold Tx.P; rw [es]; simp only [Tx.phi, c1, P]; rfl
    show CellsOK {} E (({ tx0 with cells := cs, h := h } : Tx).P E (s.c h)) cs.length 0 cs
    rw [this, c1]; exact c3
  · show _ ∧ _
    rw [n1]
    refine ⟨hnd, fun x hx => ⟨?_, hnew x hx⟩⟩
    rw [hn] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [(hb y hy).1.2.2.1.1]; simp [Opening.nf, nfT]

/-! ## sanity: the hypotheses of `complete_single` hold for a 3-of-4 account over two cells -/
section
def exKr : Tm := honestKr [.a 1, .a 2, .a 3, .a 4] Tm.a
def exE : Env := { algs := [7], branch := .a 0, depth := 1, Vf := fun _ ak _ => ak != .a 2, subsidy := fun _ => 0, bmin := 1, chi := 0 }
def exO : Opening := { t := 3, kr := exKr, nk := .a 9, mode := 1, amt := 100, w2 := 5 }
def exA (o : Opening) (v : Nat) : Act := { nf := o.nf 7, cm := cmT v (o.nf 7) z z, o := o, v' := v, alg := 7 }
def exD (k : Nat) : Opening := { t := 3, kr := exKr, nk := .a 9, rho := .a k }
def exP : Pub := ⟨8, 4, 10, noteTree 1 ([emptyT, exO.lam 7].getD · emptyT) 0, .a 50⟩
example : ∃ cs : List Cell, cs.length = 2 ∧ CellsOK {} exE exP 2 0 cs := by
  obtain ⟨cs, h, -, h'⟩ := complete_single (E := exE) (P := exP) (m := 2) (fg := 7) (g := 7) (fa := .a 1) (fm := z) (t := 3) (kr := exKr)
    (D := 72) (cap := 5) (l := [exA (exD 1) 30, exA exO 60, exA (exD 2) 0, exA (exD 3) 0])
    (by decide) (by decide) rfl (by decide) (by decide) (by decide +kernel)
    ⟨[(0, .a 1), (2, .a 3), (3, .a 4)], rfl, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, .inl rfl, by decide +kernel⟩
      · exact ⟨by decide +kernel, .inr ⟨1, by decide +kernel⟩, by decide +kernel⟩
      · exact ⟨by decide +kernel, .inl rfl, by decide +kernel⟩
      · exact ⟨by decide +kernel, .inl rfl, by decide +kernel⟩)
    (by decide +kernel)
  exact ⟨cs, h, h'⟩
/-- Bal is decidable, for cap_tight below, which shows the cap m <= 2048 is tight for the balance rule: with one more cell a balanced list leaves the range -/
instance decBal : (u : Nat) → (l : List Act) → Decidable (Bal u l)
  | _, [] => isTrue trivial
  | u, x :: l => by unfold Bal; have := decBal (u + x.o.val - x.v') l; infer_instance
def big : List Act := List.replicate 2049 { o := { v := 2^51 - 1 } } ++ List.replicate 2049 { v' := 2^51 - 1 }
theorem cap_tight : big.length = 2 * 2049 ∧ sIn big = sOut big ∧ ¬ Bal (2^62) big := by decide +kernel
end

end ShieldedLedgerModel.Live
