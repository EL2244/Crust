import ShieldedLedger.CellTiling
import ShieldedLedger.CellCompleteness
/-! The plan lemma in run form (converse of `complete`) and the rules that it does not need. -/
set_option linter.deprecated false
namespace ShieldedLedgerModel.PlanLemmaRuns
open Tm Live
variable {E : Env} {P : Pub}

/-- rule sets in which 1 <= t, "sw = 1 when closed" and the mode rule may be off -/
def rulesWeak (a b c : Bool) : Rules := { tGe1 := a, sw1 := b, modeV := c }

/-- what the run form uses of an action: no 1 <= t, no sw = 1, no a <= hi, no mode rule -/
structure ActFactsWeak (E : Env) (P : Pub) (i : Nat) (st : St) (x : Act) : Prop where
  t15 : x.o.t ≤ 15
  closed : st.opn = 0 → x.sc.ok ∧ x.sc.lo = i
  dl : Dl P.h (curSc st x).D
  fee : i = 0 → P.phi ≤ (curSc st x).cap ∧ (curSc st x).cap ≤ x.v'
  sw1 : x.sw = true → st.need = 0
  sw0 : x.sw = false → x.o.pol x.alg = st.pol
  row : x.act = true → 0 < need1 st x ∧ E.Vf x.alg x.ak (msgT P.sh (curSc st x)) = true ∧
    keyAt 4 x.idx x.o.kr = some (H .pl x.ak) ∧ last1 st x ≤ x.idx
  fin : i = (curSc st x).hi → need2 st x = 0
  b2 : st.u + x.o.val - x.v' < 2^63

theorem ag {f g k i st x} (h : ActOK (rulesWeak f g k) E P i st x) : ActFactsWeak E P i st x := by
  obtain ⟨⟨_, s2, _⟩, _, _, ⟨a1, _, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d, _, e2⟩ := h
  refine ⟨s2, fun h => ⟨(a1 h).1, (a1 h).2.1 rfl⟩, ⟨a3.1 rfl, a3.2 rfl⟩,
    fun h => ⟨(a4 h).1 rfl, (a4 h).2 rfl⟩, fun h => b1 h rfl, fun h => b2 h rfl, fun h => ?_, fun h => d h rfl, e2⟩
  obtain ⟨p, q, r, s⟩ := c2 h
  exact ⟨p, q rfl ▸ c1.2.2 h rfl ▸ c1.2.1, r rfl, Nat.le_of_lt_succ (s rfl)⟩

theorem next_ok' {i st x} (hs : St.ok st) (h : ActFactsWeak E P i st x) : (next E i st x).ok := by
  have hc : (curSc st x).ok := by
    unfold curSc; split
    · exact (h.closed ‹_›).1
    · exact hs.2.2.1
  have h1 : need1 st x < 256 := by have := h.t15; have := hs.2.2.2.1; unfold need1; split <;> omega
  have h2 : need2 st x < 256 := by unfold need2; split <;> omega
  have h3 : last2 st x < 256 := by
    unfold last2; split
    · have := keyAt_lt (h.row ‹_›).2.2.1; omega
    · have := hs.2.2.2.2; unfold last1; split <;> omega
  unfold next; split
  · exact ⟨h.b2, by simp, by simp [Sc.ok], h2, by simp⟩
  · exact ⟨h.b2, by simp, hc, h2, h3⟩

def RunG (E : Env) (P : Pub) : Nat → St → List Act → Prop
  | _, st, [] => st.opn = 0
  | i, st, x :: l => ActFactsWeak E P i st x ∧ RunG E P (i+1) (next E i st x) l

theorem cells_runG {f g k} {m : Nat} : ∀ (l : List Cell) (c : Cell) (i : Nat), i + (l.length + 1) = m → c.stIn.ok →
    CellsOK (rulesWeak f g k) E P m i (c :: l) → RunG E P (2*i) c.stIn (actsOf (c :: l))
  | [], c, i, hm, _, h => by
    obtain ⟨⟨_, _, _, h0, h1, he, _⟩, _⟩ := h
    exact ⟨ag h0, ag h1, (he (by simpa using hm)).2.1 rfl⟩
  | c' :: l, c, i, hm, hok, h => by
    obtain ⟨⟨_, _, _, h0, h1, _, he⟩, hl, hr⟩ := h
    have he := he (by simp at hm; omega)
    have hl := hl rfl c' (by simp)
    have hin := hr.1.2.2.1 (by omega)
    have ok2 := next_ok' (next_ok' hok (ag h0)) (ag h1)
    have hst : c.out E i = c'.stIn := lk_inj ok2 (hin.2 rfl) (he.symm.trans (hl.trans hin.1))
    have ih := cells_runG l c' (i+1) (by simp at hm ⊢; omega) (hin.2 rfl) hr
    rw [← hst] at ih
    exact ⟨ag h0, ag h1, ih⟩

/-- rows still to come in the current run: rows of the actions r themselves -/
def Fut (E : Env) (g : Nat) (kr m : Tm) (need last : Nat) (r : List Act) : Prop :=
  ∃ ks : List (Nat × Tm), ks.length = need ∧ ks.Pairwise (fun x y => x.1 < y.1) ∧
    ks.Sublist (r.map fun x => (x.idx, x.ak)) ∧
    ∀ k ∈ ks, last ≤ k.1 ∧ keyAt 4 k.1 kr = some (H .pl k.2) ∧ E.Vf g k.2 m = true
/-- a run: one policy, and its quorum is made of the run's own rows -/
def Own (E : Env) (sh : Tm) (sc : Sc) (r : List Act) : Prop :=
  r ≠ [] ∧ ∃ g t kr, (∀ x ∈ r, x.alg = g ∧ x.o.t = t ∧ x.o.kr = kr) ∧ Fut E g kr (msgT sh sc) t 0 r
theorem Own.runQ {sh sc r} (h : Own E sh sc r) : RunQ E sh sc r := by
  obtain ⟨_, g, t, kr, a, ks, b, c, d, e⟩ := h
  exact ⟨g, t, kr, a, by simpa [b] using d.length_le, ks, b, c, fun k hk => (e k hk).2⟩
def Good (E : Env) (P : Pub) (T : Plan) : Prop :=
  ∀ r ∈ T, (Dl P.h r.1.D ∧ (r.1.lo = 0 → P.phi ≤ r.1.cap)) ∧ ∀ q ∈ r.2, Own E P.sh r.1 q
/-- the rest of an open range -/
def Rest (E : Env) (P : Pub) (i : Nat) (sc : Sc) (pol : Tm) (need last : Nat) (l : List Act) : Prop :=
  ∃ (r0 : List Act) (rs : List (List Act)) (T : Plan), l = r0 ++ (rs.flatten ++ T.acts) ∧
    sc.hi + 1 = i + (r0.length + rs.flatten.length) ∧ (∀ y ∈ r0, y.o.pol y.alg = pol) ∧
    (∀ g (o : Opening), o.pol g = pol → Fut E g o.kr (msgT P.sh sc) need last r0) ∧
    (∀ q ∈ rs, Own E P.sh sc q) ∧ Signed E P.sh (sc.hi + 1) T ∧ Good E P T

theorem fut_row {i st x r} (h : ActFactsWeak E P i st x)
    (hp : Fut E x.alg x.o.kr (msgT P.sh (curSc st x)) (need2 st x) (last2 st x) r) :
    Fut E x.alg x.o.kr (msgT P.sh (curSc st x)) (need1 st x) (last1 st x) (x :: r) := by
  unfold need2 last2 at hp
  obtain ⟨ks, a, b, c, d⟩ := hp
  cases hx : x.act
  · simp only [hx, Bool.false_eq_true, ite_false] at a d
    exact ⟨ks, a, b, c.cons _, d⟩
  · simp only [hx, ite_true] at a d
    obtain ⟨r1, r2, r3, r4⟩ := h.row hx
    refine ⟨(x.idx, x.ak) :: ks, by simp; omega, List.pairwise_cons.2 ⟨fun k hk => (d k hk).1, b⟩, c.cons₂ _, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨r4, r3, r2⟩
    · have := d k hk; exact ⟨by omega, this.2⟩

theorem run_plan : ∀ (l : List Act) (i : Nat) (st : St), RunG E P i st l →
    (st.opn = 0 → st.pol = z → ∃ T : Plan, T.acts = l ∧ Signed E P.sh i T ∧ Good E P T) ∧
    (st.opn ≠ 0 → Rest E P i st.sc st.pol st.need st.last l)
  | [], _, _, h => ⟨fun _ _ => ⟨[], rfl, trivial, by simp [Good]⟩, fun h' => absurd h h'⟩
  | x :: l, i, st, ⟨h, hr⟩ => by
    obtain ⟨ih1, ih2⟩ := run_plan l _ _ hr
    have p1 : pol1 E st x = x.o.pol x.alg := by
      unfold pol1; cases hx : x.sw
      · simpa using (h.sw0 hx).symm
      · simp
    have mid : Rest E P (i+1) (curSc st x) (x.o.pol x.alg) (need2 st x) (last2 st x) l := by
      unfold next at ih1 ih2
      by_cases e : i = (curSc st x).hi
      · rw [if_pos e] at ih1
        obtain ⟨T, a, b, c⟩ := ih1 rfl rfl
        exact ⟨[], [], T, by simp [a], by simp [← e], by simp,
          fun _ _ _ => ⟨[], (h.fin e).symm, by simp, by simp, by simp⟩, by simp, e ▸ b, c⟩
      · rw [if_neg e, p1] at ih2
        exact ih2 (by simp)
    obtain ⟨r0, rs, T, e1, e2, e3, e4, e5, e6, e7⟩ := mid
    have f := fut_row h (e4 x.alg x.o rfl)
    have own : x.sw = true → ∀ q ∈ (x :: r0) :: rs, Own E P.sh (curSc st x) q := fun hs q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨by simp, x.alg, x.o.t, x.o.kr, fun y hy => ?_, by simpa [need1, last1, hs] using f⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨rfl, rfl, rfl⟩
        · exact pol_inj (e3 y hy)
      · exact e5 q hq
    refine ⟨fun h0 hz => ?_, fun h0 => ?_⟩
    · have hs : x.sw = true := by
        cases hx : x.sw
        · have := h.sw0 hx; simp [hz, Opening.pol, polT] at this
        · rfl
      have c : curSc st x = x.sc := if_pos h0
      have cl := h.closed h0
      rw [← c] at cl
      refine ⟨(curSc st x, (x :: r0) :: rs) :: T, by simp [Plan.acts, e1],
        ⟨cl.1, cl.2, by simp only; omega, by simp only [List.flatten_cons, List.length_append, List.length_cons]; omega,
          fun q hq => (own hs q hq).runQ, fun i0 y hy => ?_, e6⟩, fun r hr => ?_⟩
      · simp at hy; subst hy; exact (h.fee i0).2
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨⟨h.dl, fun l0 => (h.fee (cl.2.symm.trans l0)).1⟩, own hs⟩
        · exact e7 r hr
    · have c : curSc st x = st.sc := if_neg h0
      rw [c] at e2 e5 e6 f own
      cases hs : x.sw
      · refine ⟨x :: r0, rs, T, by simp [e1], by simp only [List.length_cons]; omega, fun y hy => ?_,
          fun g o ho => ?_, e5, e6, e7⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact h.sw0 hs
          · exact (e3 y hy).trans (h.sw0 hs)
        · rw [(pol_inj (ho.trans (h.sw0 hs).symm)).2.2, (pol_inj (ho.trans (h.sw0 hs).symm)).1]; simpa [need1, last1, hs] using f
      · exact ⟨[], (x :: r0) :: rs, T, by simp [e1],
          by simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]; omega, by simp,
          fun _ _ _ => ⟨[], (h.sw1 hs).symm, by simp, by simp, by simp⟩, own hs, e6, e7⟩

/-- the plan lemma, run form; holds with tGe1, sw1, modeV off, and the proof never reads a <= hi -/
theorem plan_weak {f g k} {l : List Cell} (hne : l ≠ []) (h : CellsOK (rulesWeak f g k) E P l.length 0 l) :
    ∃ T : Plan, T.acts = actsOf l ∧ Signed E P.sh 0 T ∧ Good E P T := by
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hi := (h.1.2.1 rfl).2
  have hr := cells_runG l c 0 (by simp) (hi ▸ init_ok h.1.1.2.2.2.2.1) h
  exact (run_plan _ _ _ hr).1 (by rw [hi]; rfl) (by rw [hi]; rfl)
theorem plan {l : List Cell} (hne : l ≠ []) (h : CellsOK {} E P l.length 0 l) :
    ∃ T : Plan, T.acts = actsOf l ∧ Signed E P.sh 0 T ∧ Good E P T := plan_weak (f := true) (g := true) (k := true) hne h

theorem cells_base {m} : ∀ (l : List Cell) (i), CellsOK {} E P m i l → ∀ x ∈ actsOf l, Base E P.root x
  | [], _, _ => by simp [actsOf]
  | c :: l, i, ⟨⟨_, _, _, h0, h1, _⟩, _, hr⟩ => by
    intro x hx
    change x ∈ c.a0 :: c.a1 :: actsOf l at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h0.1, (h0.2.1 rfl).imp id fun h => ⟨_, h⟩, h0.2.2.1⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h1.1, (h1.2.1 rfl).imp id fun h => ⟨_, h⟩, h1.2.2.1⟩
    · exact cells_base l _ hr x hx

/-- exact characterisation of the cell relation with linking: m linked cells exist for the data L iff L is a signed, balanced plan -/
theorem cells_iff {m : Nat} (h0 : 0 < m) (L : List (Tm × Tm × Opening × Nat × Nat)) :
    (∃ cs : List Cell, cs.length = m ∧ (actsOf cs).map Act.core = L ∧ CellsOK {} E P m 0 cs) ↔
    (PubOK P m ∧ (∃ fg fa fm, fg ∈ E.algs ∧ E.Vf fg fa fm = true) ∧ ∃ T : Plan, T.acts.map Act.core = L ∧ T.acts.length = 2 * m ∧
      Signed E P.sh 0 T ∧ (∀ r ∈ T, Dl P.h r.1.D ∧ (r.1.lo = 0 → P.phi ≤ r.1.cap)) ∧
      (∀ x ∈ T.acts, Base E P.root x) ∧ (sIn T.acts : Int) - sOut T.acts = P.pub) := by
  constructor
  · rintro ⟨cs, rfl, rfl, h⟩
    have hne : cs ≠ [] := List.length_pos_iff.1 h0
    obtain ⟨T, a, b, c⟩ := plan hne h
    have F := cells_facts hne h
    have hb := cells_base _ _ h
    obtain ⟨c0, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨h.1.1.2, ⟨_, _, _, h.1.2.2.2.1.2.2.2.2.2.1.1.1, h.1.2.2.2.1.2.2.2.2.2.1.1.2.1⟩, T, by rw [a], by rw [a, actsOf_len], b,
      fun r hr => (c r hr).1, a ▸ hb, a ▸ F.bal⟩
  · rintro ⟨hP, ⟨fg, fa, fm, hf⟩, T, rfl, a, b, c, d, e⟩
    exact complete hf hP a b c d e

/-! ## instances -/
def eE : Env := { algs := [1], branch := z, depth := 1, subsidy := fun _ => 0,
                  Vf := fun _ k m => (k, m) = (.a 0, z) ∨ (k, m) = (.a 1, msgT (.a 7) ⟨0, 1, 72, 16⟩) }
def eO (t k : Nat) : Opening := { t := t, kr := honestKr [.a 1] Tm.a, rho := .a k }
def eA (t k v : Nat) : Act := { nf := (eO t k).nf 1, cm := cmT v ((eO t k).nf 1) z z, o := eO t k, v' := v, ak := .a 0, alg := 1, ralg := 1 }
def eP (sh : Tm) : Pub := ⟨8, 16, -100, z, sh⟩
def eC1 : Cell := { a0 := { eA 1 5 100 with sc := ⟨0, 1, 72, 16⟩, sw := true },
                    a1 := { eA 1 6 0 with act := true, ak := .a 1, msg := msgT (.a 7) ⟨0, 1, 72, 16⟩ }, stIn := initSt (-100) }
def eC0 : Cell := { a0 := { eA 0 5 100 with sc := ⟨0, 1, 72, 16⟩, sw := true }, a1 := eA 0 6 0, stIn := initSt (-100) }
theorem sane : CellsOK {} eE (eP (.a 7)) 1 0 [eC1] ∧ ¬ CellsOK {} eE (eP (.a 8)) 1 0 [eC1] := by decide +kernel
/-- negative: with t = 0 allowed one witness serves any sighash (whoever holds it re-proves under other envelopes) -/
theorem malleable : CellsOK (rulesWeak false true true) eE (eP (.a 7)) 1 0 [eC0] ∧
    CellsOK (rulesWeak false true true) eE (eP (.a 8)) 1 0 [eC0] ∧ ¬ CellsOK {} eE (eP (.a 7)) 1 0 [eC0] := by decide +kernel
end ShieldedLedgerModel.PlanLemmaRuns
