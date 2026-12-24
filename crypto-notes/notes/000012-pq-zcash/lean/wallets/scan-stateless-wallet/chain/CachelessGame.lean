import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace MemorylessCompose
open Classical
/-- the wallet model as a structure: Core o Sel, keyless p and reads, cache, log. Ch = chain and answers; wait/refuse are values of Pl. -/
structure Wal where
  (K Ch Rq P Ca F Lg Pl Ram Co O Rd : Type)
  p0 : P
  ca0 : Ca
  lg0 : Lg
  ram0 : Ram
  rho : P → Ch → Rd
  updP : P → Ch → P
  scan : K → Ch → F
  use : K → Ch → P → Ca → F
  updC : K → Ch → P → Ca → Ca
  Sel : K → Ch → F → Rq → Lg → Pl
  Core : K → Ch → F → Pl → Ram → Co → O × Ram
  updL : K → Ch → F → Rq → Lg → Ram → Co → Nat → Lg
  drop : Nat → Lg → Lg
/-- the cache invariants, outside the event Col -/
structure Cache (W : Wal) where
  Inv : W.K → W.P → W.Ca → Prop
  Col : W.K → W.Ch → W.P → W.Ca → Prop
  i0 : ∀ k, Inv k W.p0 W.ca0
  i1 : ∀ k c p a, Inv k p a → ¬ Col k c p a → Inv k (W.updP p c) (W.updC k c p a)
  i2 : ∀ k c p a, Inv k p a → ¬ Col k c p a → W.use k c p a = W.scan k c
variable {W : Wal}
def upd {X : Type} (f : Nat → X) (i : Nat) (x : X) : Nat → X := fun j => if j = i then x else f j
def cl (w t : Nat) : Nat := if w ≤ t then w else 0
theorem cl_le (w t : Nat) : cl w t ≤ t := by unfold cl; split <;> omega
theorem upd_lt {X : Type} (f : Nat → X) {i t : Nat} (x : X) (h : i ≤ t) : upd f (t+1) x i = f i := by
  unfold upd; rw [if_neg (by omega)]
theorem upd_eq {X : Type} (f : Nat → X) (t : Nat) (x : X) : upd f t x t = x := by simp [upd]
abbrev View (W : Wal) := List (Option (W.Rd × W.O))
abbrev Pls (W : Wal) := List (W.Ch × (Bool → W.Pl))
/-- hidden randomness: a key per side, coins per step -/
abbrev Rnd (W : Wal) := (Bool → W.K) × (Nat → W.Co)
structure Disk (W : Wal) where
  p : W.P
  ca : Bool → W.Ca
  lg : Bool → W.Lg
def d0 (W : Wal) : Disk W := ⟨W.p0, fun _ => W.ca0, fun _ => W.lg0⟩
inductive Op (W : Wal)
  | call (h : Nat) (c : W.Ch) (rq : Bool → W.Rq) | restore (h : Nat) | clone (h g : Nat)
  | rollback (h w : Nat) | crash (h : Nat) | replay (h w : Nat) | drop (h m : Nat)
structure SP (W : Wal) where
  disk : Nat → Disk W
  ram : Nat → Bool → W.Ram
  hd : Nat → Disk W
  hr : Nat → Bool → W.Ram
  out : View W
  pls : Pls W
  bad : Prop
def stepP (C : Cache W) (x : Rnd W) (b : Bool) (s : SP W) : Op W → SP W
  | .call h c rq =>
    let t := s.out.length
    let d := s.disk h
    let f := fun i => W.use (x.1 i) c d.p (d.ca i)
    let pl := fun i => W.Sel (x.1 i) c (f i) (rq i) (d.lg i)
    let o := fun i => W.Core (x.1 i) c (f i) (pl i) (s.ram h i) (x.2 t)
    let d' : Disk W := ⟨W.updP d.p c, fun i => W.updC (x.1 i) c d.p (d.ca i),
      fun i => W.updL (x.1 i) c (f i) (rq i) (d.lg i) (s.ram h i) (x.2 t) t⟩
    ⟨upd s.disk h d', upd s.ram h (fun i => (o i).2), upd s.hd (t+1) d', upd s.hr (t+1) (fun i => (o i).2),
      some (W.rho d.p c, (o b).1) :: s.out, (c, pl) :: s.pls, s.bad ∨ ∃ i, C.Col (x.1 i) c d.p (d.ca i)⟩
  | .restore h => { s with disk := upd s.disk h (d0 W), ram := upd s.ram h (fun _ => W.ram0), out := none :: s.out }
  | .clone h g => { s with disk := upd s.disk h (s.disk g), out := none :: s.out }
  | .rollback h w => { s with disk := upd s.disk h (s.hd (cl w s.out.length)), out := none :: s.out }
  | .crash h => { s with ram := upd s.ram h (fun _ => W.ram0), out := none :: s.out }
  | .replay h w => { s with ram := upd s.ram h (s.hr (cl w s.out.length)), out := none :: s.out }
  | .drop h m => { s with disk := upd s.disk h ⟨(s.disk h).p, (s.disk h).ca, fun i => W.drop m ((s.disk h).lg i)⟩, out := none :: s.out }
def runP (C : Cache W) (E : View W → Op W) (x : Rnd W) (b : Bool) : Nat → SP W
  | 0 => ⟨fun _ => d0 W, fun _ _ => W.ram0, fun _ => d0 W, fun _ _ => W.ram0, [], [], False⟩
  | n+1 => stepP C x b (runP C E x b n) (E (runP C E x b n).out)
/-! A game with no cache and no hosts: the adversary names p, a log index w, a mask, a RAM index r -/
structure Call0 (W : Wal) where
  p : W.P
  w : Nat
  ms : List Nat
  r : Nat
  c : W.Ch
  rq : Bool → W.Rq
structure S0 (W : Wal) where
  L : Nat → Bool → W.Lg
  hr : Nat → Bool → W.Ram
  out : View W
  pls : Pls W
def plan0 (x : Rnd W) (s : S0 W) (a : Call0 W) : Bool → W.Pl :=
  fun i => W.Sel (x.1 i) a.c (W.scan (x.1 i) a.c) (a.rq i) (a.ms.foldr W.drop (s.L a.w i))
def step0 (x : Rnd W) (b : Bool) (s : S0 W) : Option (Call0 W) → S0 W
  | none => { s with out := none :: s.out }
  | some a =>
    let t := s.out.length
    let o := fun i => W.Core (x.1 i) a.c (W.scan (x.1 i) a.c) (plan0 x s a i) (s.hr a.r i) (x.2 t)
    ⟨upd s.L (t+1) (fun i => W.updL (x.1 i) a.c (W.scan (x.1 i) a.c) (a.rq i) (a.ms.foldr W.drop (s.L a.w i)) (s.hr a.r i) (x.2 t) t),
      upd s.hr (t+1) (fun i => (o i).2), some (W.rho a.p a.c, (o b).1) :: s.out, (a.c, plan0 x s a) :: s.pls⟩
def run0 (E : View W → Option (Call0 W)) (x : Rnd W) (b : Bool) : Nat → S0 W
  | 0 => ⟨fun _ _ => W.lg0, fun _ _ => W.ram0, [], []⟩
  | n+1 => step0 x b (run0 E x b n) (E (run0 E x b n).out)
/-- the wrapper's state: keyless, a function of the adversary and the view only -/
structure WS (W : Wal) where
  d : Nat → W.P × Nat × List Nat
  r : Nat → Nat
  hp : Nat → W.P
def wstep (t : Nat) (u : WS W) : Op W → WS W
  | .call h c _ => ⟨upd u.d h (W.updP (u.d h).1 c, t+1, []), upd u.r h (t+1), upd u.hp (t+1) (W.updP (u.d h).1 c)⟩
  | .restore h => ⟨upd u.d h (W.p0, 0, []), upd u.r h 0, u.hp⟩
  | .clone h g => ⟨upd u.d h (u.d g), u.r, u.hp⟩
  | .rollback h w => ⟨upd u.d h (u.hp (cl w t), cl w t, []), u.r, u.hp⟩
  | .crash h => ⟨u.d, upd u.r h 0, u.hp⟩
  | .replay h w => ⟨u.d, upd u.r h (cl w t), u.hp⟩
  | .drop h m => ⟨upd u.d h ((u.d h).1, (u.d h).2.1, m :: (u.d h).2.2), u.r, u.hp⟩
def wst (E : View W → Op W) : View W → WS W
  | [] => ⟨fun _ => (W.p0, 0, []), fun _ => 0, fun _ => W.p0⟩
  | _ :: l => wstep l.length (wst E l) (E l)
def wop (u : WS W) : Op W → Option (Call0 W)
  | .call h c rq => some ⟨(u.d h).1, (u.d h).2.1, (u.d h).2.2, u.r h, c, rq⟩
  | _ => none
def wrap (E : View W → Op W) (l : View W) : Option (Call0 W) := wop (wst E l) (E l)
structure Rel (C : Cache W) (x : Rnd W) (s : SP W) (v : S0 W) (u : WS W) : Prop where
  out : s.out = v.out
  pls : s.pls = v.pls
  hr : s.hr = v.hr
  z : v.L 0 = (fun _ => W.lg0) ∧ v.hr 0 = fun _ => W.ram0
  hd : ∀ w, (s.hd w).p = u.hp w ∧ (s.hd w).lg = v.L w ∧ ∀ i, C.Inv (x.1 i) (s.hd w).p ((s.hd w).ca i)
  d : ∀ h, (s.disk h).p = (u.d h).1 ∧ (u.d h).2.1 ≤ s.out.length ∧
    ((s.disk h).lg = fun i => (u.d h).2.2.foldr W.drop (v.L (u.d h).2.1 i)) ∧ ∀ i, C.Inv (x.1 i) (s.disk h).p ((s.disk h).ca i)
  r : ∀ h, u.r h ≤ s.out.length ∧ s.ram h = v.hr (u.r h)
theorem step_rel (C : Cache W) (x : Rnd W) (b : Bool) (s : SP W) (v : S0 W) (u : WS W) (R : Rel C x s v u) (o : Op W)
    (nb : ¬ (stepP C x b s o).bad) : Rel C x (stepP C x b s o) (step0 x b v (wop u o)) (wstep s.out.length u o) := by
  obtain ⟨ho, hp, hr, z, hd, d, r⟩ := R
  have dk : ∀ h, (s.disk h).p = (u.d h).1 ∧ (u.d h).2.1 ≤ s.out.length + 1 ∧
    ((s.disk h).lg = fun i => (u.d h).2.2.foldr W.drop (v.L (u.d h).2.1 i)) ∧ ∀ i, C.Inv (x.1 i) (s.disk h).p ((s.disk h).ca i) :=
    fun h => ⟨(d h).1, Nat.le_succ_of_le (d h).2.1, (d h).2.2⟩
  have rk : ∀ h, u.r h ≤ s.out.length + 1 ∧ s.ram h = v.hr (u.r h) := fun h => ⟨Nat.le_succ_of_le (r h).1, (r h).2⟩
  have oc : none :: s.out = none :: v.out := by rw [ho]
  cases o with
  | call h c rq =>
    have nc : ∀ i, ¬ C.Col (x.1 i) c (s.disk h).p ((s.disk h).ca i) := fun i hi => nb (Or.inr ⟨i, hi⟩)
    have e : ∀ i, W.use (x.1 i) c (s.disk h).p ((s.disk h).ca i) = W.scan (x.1 i) c := fun i => C.i2 _ _ _ _ ((d h).2.2.2 i) (nc i)
    have iv := fun i => C.i1 _ _ _ _ ((d h).2.2.2 i) (nc i)
    have e1 := (d h).1
    have e2 := (d h).2.2.1
    have e3 := (r h).2
    refine ⟨?_, ?_, ?_, ?_, fun w => ?_, fun g => ?_, fun g => ?_⟩
    · simp only [stepP, step0, wop, plan0, e, e2, e3, ← ho, ← e1]
    · simp only [stepP, step0, wop, e, e2, e3, ← hp]; rfl
    · simp only [stepP, step0, wop, plan0, e, e2, e3, ← ho, hr]
    · simp only [step0, wop, upd_lt _ _ (Nat.zero_le _)]; exact z
    · by_cases q : w = s.out.length + 1
      · subst q
        simp only [stepP, step0, wop, wstep, ← ho, upd_eq, e, e2, e3, ← e1]
        exact ⟨trivial, trivial, iv⟩
      · simp only [stepP, step0, wop, wstep, ← ho, upd, q, if_false]; exact hd w
    · by_cases q : g = h
      · subst q
        simp only [stepP, step0, wop, wstep, ← ho, upd_eq, e, e2, e3, ← e1, List.foldr_nil, List.length_cons]
        exact ⟨trivial, le_refl _, trivial, iv⟩
      · have a : (u.d g).2.1 ≠ s.out.length + 1 := by have := (d g).2.1; omega
        simp only [stepP, step0, wop, wstep, ← ho, upd, q, a, if_false]; exact dk g
    · by_cases q : g = h
      · subst q
        simp only [stepP, step0, wop, wstep, plan0, ← ho, upd_eq, e, e2, e3, ← e1, List.length_cons]
        exact ⟨le_refl _, trivial⟩
      · have a : u.r g ≠ s.out.length + 1 := by have := (r g).1; omega
        simp only [stepP, step0, wop, wstep, ← ho, upd, q, a, if_false]; exact rk g
  | restore h =>
    refine ⟨oc, hp, hr, z, hd, fun g => ?_, fun g => ?_⟩
    · by_cases q : g = h
      · simp only [stepP, step0, wop, wstep, upd, q, if_true, z.1]; exact ⟨rfl, Nat.zero_le _, rfl, fun i => C.i0 _⟩
      · simp only [stepP, step0, wop, wstep, upd, q, if_false]; exact dk g
    · by_cases q : g = h
      · simp only [stepP, step0, wop, wstep, upd, q, if_true, z.2]; exact ⟨Nat.zero_le _, trivial⟩
      · simp only [stepP, step0, wop, wstep, upd, q, if_false]; exact rk g
  | clone h g' =>
    refine ⟨oc, hp, hr, z, hd, fun g => ?_, rk⟩
    by_cases q : g = h
    · simp only [stepP, step0, wop, wstep, upd, q, if_true]; exact dk g'
    · simp only [stepP, step0, wop, wstep, upd, q, if_false]; exact dk g
  | rollback h w =>
    refine ⟨oc, hp, hr, z, hd, fun g => ?_, rk⟩
    by_cases q : g = h
    · simp only [stepP, step0, wop, wstep, upd, q, if_true]
      exact ⟨(hd _).1, Nat.le_succ_of_le (cl_le _ _), (hd _).2.1, (hd _).2.2⟩
    · simp only [stepP, step0, wop, wstep, upd, q, if_false]; exact dk g
  | crash h =>
    refine ⟨oc, hp, hr, z, hd, dk, fun g => ?_⟩
    by_cases q : g = h
    · simp only [stepP, step0, wop, wstep, upd, q, if_true, z.2]; exact ⟨Nat.zero_le _, trivial⟩
    · simp only [stepP, step0, wop, wstep, upd, q, if_false]; exact rk g
  | replay h w =>
    refine ⟨oc, hp, hr, z, hd, dk, fun g => ?_⟩
    by_cases q : g = h
    · simp only [stepP, step0, wop, wstep, upd, q, if_true, hr]; exact ⟨Nat.le_succ_of_le (cl_le _ _), trivial⟩
    · simp only [stepP, step0, wop, wstep, upd, q, if_false]; exact rk g
  | drop h m =>
    refine ⟨oc, hp, hr, z, hd, fun g => ?_, rk⟩
    by_cases q : g = h
    · simp only [stepP, step0, wop, wstep, upd, q, if_true, List.foldr_cons]
      exact ⟨(d h).1, (dk h).2.1, by rw [(d h).2.2.1], (d h).2.2.2⟩
    · simp only [stepP, step0, wop, wstep, upd, q, if_false]; exact dk g
theorem step_shape (C : Cache W) (x : Rnd W) (b : Bool) (s : SP W) (o : Op W) :
    (∃ y, (stepP C x b s o).out = y :: s.out) ∧ (s.bad → (stepP C x b s o).bad) := by
  cases o <;> first | exact ⟨⟨_, rfl⟩, id⟩ | exact ⟨⟨_, rfl⟩, Or.inl⟩
/-- identical until Col: views and both plan sequences agree -/
theorem refine_disk (C : Cache W) (E : View W → Op W) (x : Rnd W) (b : Bool) (n : Nat) (nb : ¬ (runP C E x b n).bad) :
    (runP C E x b n).out = (run0 (wrap E) x b n).out ∧ (runP C E x b n).pls = (run0 (wrap E) x b n).pls := by
  have : Rel C x (runP C E x b n) (run0 (wrap E) x b n) (wst E (runP C E x b n).out) := by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, fun _ => C.i0 _⟩, fun _ => ⟨rfl, le_refl _, rfl, fun _ => C.i0 _⟩, fun _ => ⟨le_refl _, rfl⟩⟩
    | succ k ih =>
      obtain ⟨⟨y, hy⟩, hb⟩ := step_shape C x b (runP C E x b k) (E (runP C E x b k).out)
      have R := ih (fun h => nb (hb h))
      simp only [runP, run0]
      rw [hy, ← R.out]
      exact step_rel C x b _ _ _ R _ nb
  exact ⟨this.out, this.pls⟩

/-! The diskless game: the adversary supplies p, a RAM index, the chain and both plans -/
structure Call00 (W : Wal) where
  p : W.P
  r : Nat
  c : W.Ch
  pl : Bool → W.Pl
structure S00 (W : Wal) where
  hr : Nat → Bool → W.Ram
  out : View W
  pls : Pls W
def step00 (x : Rnd W) (b : Bool) (s : S00 W) : Option (Call00 W) → S00 W
  | none => { s with out := none :: s.out }
  | some a =>
    let o := fun i => W.Core (x.1 i) a.c (W.scan (x.1 i) a.c) (a.pl i) (s.hr a.r i) (x.2 s.out.length)
    ⟨upd s.hr (s.out.length+1) (fun i => (o i).2), some (W.rho a.p a.c, (o b).1) :: s.out, (a.c, a.pl) :: s.pls⟩
def run00 (E : View W → Option (Call00 W)) (x : Rnd W) (b : Bool) : Nat → S00 W
  | 0 => ⟨fun _ _ => W.ram0, [], []⟩
  | n+1 => step00 x b (run00 E x b n) (E (run00 E x b n).out)
def wrapPair (E : View W → Option (Call0 W)) (σ : View W → Bool → W.Pl) (l : View W) : Option (Call00 W) :=
  (E l).map fun a => ⟨a.p, a.r, a.c, σ l⟩
/-- the keyless predictor σ misses one of Sel's plans (either side) before step n -/
def Miss (E : View W → Option (Call0 W)) (σ : View W → Bool → W.Pl) (x : Rnd W) (b : Bool) (n : Nat) : Prop :=
  ∃ k < n, ∃ a, E (run0 E x b k).out = some a ∧ plan0 x (run0 E x b k) a ≠ σ (run0 E x b k).out
theorem plan_sim (E : View W → Option (Call0 W)) (σ : View W → Bool → W.Pl) (x : Rnd W) (b : Bool) (n : Nat)
    (nm : ¬ Miss E σ x b n) : (run0 E x b n).out = (run00 (wrapPair E σ) x b n).out ∧
      (run0 E x b n).pls = (run00 (wrapPair E σ) x b n).pls ∧ (run0 E x b n).hr = (run00 (wrapPair E σ) x b n).hr := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun ⟨j, hj, r⟩ => nm ⟨j, by omega, r⟩)
    simp only [run0, run00]
    rw [← h1]
    cases e : E (run0 E x b k).out with
    | none => simp only [wrapPair, e, Option.map, step0, step00, ← h1, ← h2, ← h3]; simp
    | some a =>
      have : plan0 x (run0 E x b k) a = σ (run0 E x b k).out := by
        by_contra q; exact nm ⟨k, by omega, a, e, q⟩
      simp only [wrapPair, e, Option.map, step0, step00, ← h1, ← h2, ← h3, this]; simp
noncomputable def cnt {I : Type} (Ω : Finset I) (p : I → Prop) : Nat := (Ω.filter p).card
theorem cnt_le {I : Type} (Ω : Finset I) (p q r : I → Prop) (h : ∀ i, ¬ r i → p i → q i) :
    cnt Ω p ≤ cnt Ω q + cnt Ω r := by
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_union] at *
  by_cases e : r i
  · exact Or.inr ⟨hi.1, e⟩
  · exact Or.inl ⟨hi.1, h i e hi.2⟩
/-- the identical-until-Col lemma with the error term, for any event φ of (randomness, view, plans) -/
theorem refine_disk_adv {I : Type} (Ω : Finset I) (X : I → Rnd W) (C : Cache W) (E : View W → Op W) (b : Bool) (n : Nat)
    (φ : I → View W → Pls W → Prop) :
    cnt Ω (fun i => φ i (runP C E (X i) b n).out (runP C E (X i) b n).pls) ≤
    cnt Ω (fun i => φ i (run0 (wrap E) (X i) b n).out (run0 (wrap E) (X i) b n).pls) + cnt Ω (fun i => (runP C E (X i) b n).bad) :=
  cnt_le _ _ _ _ fun i nb h => by obtain ⟨a, c⟩ := refine_disk C E (X i) b n nb; rw [← a, ← c]; exact h
def side (i : Bool) (l : Pls W) : List (W.Ch × W.Pl) := l.map fun a => (a.1, a.2 i)
def Win {Λ : Type} (L0 : List (W.Ch × W.Pl) → Λ) (τ : View W → Prop) (o : View W) (l : Pls W) : Prop :=
  L0 (side true l) = L0 (side false l) ∧ τ o
/-- privacy of the diskless game against all adversaries and tests: n steps, advantage ε/|Ω| -/
def PlanPriv {I Λ : Type} (Ω : Finset I) (X : I → Rnd W) (L0 : List (W.Ch × W.Pl) → Λ) (n ε : Nat) : Prop :=
  ∀ B τ b, cnt Ω (fun i => Win L0 τ (run00 B (X i) b n).out (run00 B (X i) b n).pls) ≤
    cnt Ω (fun i => Win L0 τ (run00 B (X i) (!b) n).out (run00 B (X i) (!b) n).pls) + ε
def Err (C : Cache W) (E : View W → Op W) (σ : View W → Bool → W.Pl) (x : Rnd W) (b : Bool) (n : Nat) : Prop :=
  (runP C E x b n).bad ∨ Miss (wrap E) σ x b n
theorem full_eq_diskless (C : Cache W) (E : View W → Op W) (σ : View W → Bool → W.Pl) (x : Rnd W) (b : Bool) (n : Nat)
    (h : ¬ Err C E σ x b n) : (runP C E x b n).out = (run00 (wrapPair (wrap E) σ) x b n).out ∧
      (runP C E x b n).pls = (run00 (wrapPair (wrap E) σ) x b n).pls :=
  have a := refine_disk C E x b n fun q => h (Or.inl q)
  have c := plan_sim (wrap E) σ x b n fun q => h (Or.inr q)
  ⟨a.1.trans c.1, a.2.trans c.2.1⟩
/-- the diskless game hides the side from the adversary B and the test τ, up to ε -/
def Hides {I Λ : Type} (Ω : Finset I) (X : I → Rnd W) (L0 : List (W.Ch × W.Pl) → Λ) (n ε : Nat) (B : View W → Option (Call00 W))
    (τ : View W → Prop) (b : Bool) : Prop :=
  cnt Ω (fun i => Win L0 τ (run00 B (X i) b n).out (run00 B (X i) b n).pls) ≤
    cnt Ω (fun i => Win L0 τ (run00 B (X i) (!b) n).out (run00 B (X i) (!b) n).pls) + ε
/-- Privacy in the full game up to L0 o Sel, from privacy in the diskless game against ONE adversary, E wrapped and run with the keyless
    predictor σ. The loss is Col and the misses of σ in both worlds. -/
theorem compose {I Λ : Type} (Ω : Finset I) (X : I → Rnd W) (L0 : List (W.Ch × W.Pl) → Λ) (n ε : Nat)
    (C : Cache W) (E : View W → Op W) (σ : View W → Bool → W.Pl) (τ : View W → Prop) (b : Bool)
    (m2 : Hides Ω X L0 n ε (wrapPair (wrap E) σ) τ b) :
    cnt Ω (fun i => Win L0 τ (runP C E (X i) b n).out (runP C E (X i) b n).pls) ≤
    cnt Ω (fun i => Win L0 τ (runP C E (X i) (!b) n).out (runP C E (X i) (!b) n).pls) + ε
      + cnt Ω (fun i => Err C E σ (X i) b n) + cnt Ω (fun i => Err C E σ (X i) (!b) n) := by
  have h1 := cnt_le Ω (fun i => Win L0 τ (runP C E (X i) b n).out (runP C E (X i) b n).pls)
    (fun i => Win L0 τ (run00 (wrapPair (wrap E) σ) (X i) b n).out (run00 (wrapPair (wrap E) σ) (X i) b n).pls)
    (fun i => Err C E σ (X i) b n) fun i e h => by obtain ⟨a, c⟩ := full_eq_diskless C E σ _ _ _ e; rw [← a, ← c]; exact h
  have h3 := cnt_le Ω (fun i => Win L0 τ (run00 (wrapPair (wrap E) σ) (X i) (!b) n).out (run00 (wrapPair (wrap E) σ) (X i) (!b) n).pls)
    (fun i => Win L0 τ (runP C E (X i) (!b) n).out (runP C E (X i) (!b) n).pls)
    (fun i => Err C E σ (X i) (!b) n) fun i e h => by obtain ⟨a, c⟩ := full_eq_diskless C E σ _ _ _ e; rw [a, c]; exact h
  unfold Hides at m2
  omega
/-- hypothesis Sym: Sel and the log write factor through a keyless, coin-free symbolic log -/
structure Sym (W : Wal) where
  A : Type
  a0 : A
  R : W.K → W.Lg → A → Prop
  sel : W.Ch → W.Rq → A → W.Pl
  up : W.Ch → W.Rq → A → Nat → A
  dr : Nat → A → A
  r0 : ∀ k, R k W.lg0 a0
  rs : ∀ k c q l a, R k l a → W.Sel k c (W.scan k c) q l = sel c q a
  ru : ∀ k c q l a m co t, R k l a → R k (W.updL k c (W.scan k c) q l m co t) (up c q a t)
  rd : ∀ k m l a, R k l a → R k (W.drop m l) (dr m a)
def symT (S : Sym W) (E : View W → Option (Call0 W)) : View W → Nat → Bool → S.A
  | [] => fun _ _ => S.a0
  | _ :: l => match E l with
    | none => symT S E l
    | some a => upd (symT S E l) (l.length+1) fun i => S.up a.c (a.rq i) (a.ms.foldr S.dr (symT S E l a.w i)) l.length
def symσ (S : Sym W) (E : View W → Option (Call0 W)) (d : W.Pl) (l : View W) : Bool → W.Pl :=
  match E l with
  | none => fun _ => d
  | some a => fun i => S.sel a.c (a.rq i) (a.ms.foldr S.dr (symT S E l a.w i))
theorem sym_fold (S : Sym W) (k l a) (ms : List Nat) (h : S.R k l a) : S.R k (ms.foldr W.drop l) (ms.foldr S.dr a) := by
  induction ms with
  | nil => exact h
  | cons m t ih => exact S.rd _ _ _ _ ih
theorem sym_inv (S : Sym W) (E) (x : Rnd W) (b n) : ∀ w i, S.R (x.1 i) ((run0 E x b n).L w i) (symT S E (run0 E x b n).out w i) := by
  induction n with
  | zero => exact fun _ _ => S.r0 _
  | succ k ih =>
    intro w i
    simp only [run0]
    cases e : E (run0 E x b k).out with
    | none => simp only [step0, symT, e]; exact ih w i
    | some a =>
      simp only [step0, symT, e, upd]
      split
      · exact S.ru _ _ _ _ _ _ _ _ (sym_fold S _ _ _ _ (ih _ _))
      · exact ih w i
theorem sym_no_miss (S : Sym W) (E d) (x : Rnd W) (b n) : ¬ Miss E (symσ S E d) x b n := by
  rintro ⟨k, _, a, e, h⟩
  apply h; funext i
  simp only [symσ, e, plan0]
  exact S.rs _ _ _ _ _ (sym_fold S _ _ _ _ (sym_inv S E x b k _ _))
theorem compose_sym {I Λ : Type} (Ω : Finset I) (X : I → Rnd W) (L0 : List (W.Ch × W.Pl) → Λ) (n ε : Nat)
    (C : Cache W) (S : Sym W) (d : W.Pl) (E : View W → Op W) (τ : View W → Prop) (b : Bool)
    (m2 : Hides Ω X L0 n ε (wrapPair (wrap E) (symσ S (wrap E) d)) τ b) :
    cnt Ω (fun i => Win L0 τ (runP C E (X i) b n).out (runP C E (X i) b n).pls) ≤
    cnt Ω (fun i => Win L0 τ (runP C E (X i) (!b) n).out (runP C E (X i) (!b) n).pls) + ε
      + cnt Ω (fun i => (runP C E (X i) b n).bad) + cnt Ω (fun i => (runP C E (X i) (!b) n).bad) := by
  have := compose Ω X L0 n ε C E (symσ S (wrap E) d) τ b m2
  simpa only [Err, sym_no_miss, or_false] using this
/-! Counterexample: the wallet model with PlanPriv, even with no disk at all, does NOT give privacy in the full game without a predictor: Sel puts the key in the plan -/
abbrev mk (K Rq Lg Pl O : Type) (l0 : Lg) (Sel : K → Nat → Rq → Lg → Pl) (Core : K → Pl → Nat → O) (up : Nat → Rq → Lg → Lg) : Wal :=
  { K := K, Ch := Nat, Rq := Rq, P := Nat, Ca := Unit, F := Unit, Lg := Lg, Pl := Pl, Ram := Unit, Co := Nat, O := O, Rd := Nat × Nat,
    p0 := 0, ca0 := (), lg0 := l0, ram0 := (), rho := fun p c => (p, c), updP := fun _ c => c, scan := fun _ _ => (),
    use := fun _ _ _ _ => (), updC := fun _ _ _ _ => (), Sel := fun k c _ q l => Sel k c q l,
    Core := fun k _ _ pl _ co => (Core k pl co, ()), updL := fun _ c _ q l _ _ _ => up c q l, drop := fun _ l => l }
abbrev kdm : Wal := mk Nat Nat Unit Nat Bool () (fun k _ q _ => k + q) (fun k pl _ => decide (pl = k)) (fun _ _ _ => ())
def kC : Cache kdm := ⟨fun _ _ _ => True, fun _ _ _ _ => False, fun _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => rfl⟩
def kX (k : Nat) : Rnd kdm := (fun _ => k, fun _ => 0)
theorem kdm_aux (B : View kdm → Option (Call00 kdm)) (n : Nat) :
    ∃ (G : Finset Nat) (z : View kdm), G.card ≤ 2*n ∧ ∀ k, k ∉ G → ∀ b, (run00 B (kX k) b n).out = z := by
  induction n with
  | zero => exact ⟨∅, [], by simp, fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨G, z, hc, h⟩ := ih
    cases e : B z with
    | none => exact ⟨G, none :: z, by omega, fun k hk b => by simp only [run00, h k hk b, e, step00]⟩
    | some a =>
      refine ⟨insert (a.pl true) (insert (a.pl false) G), some ((a.p, a.c), false) :: z, ?_, fun k hk b => ?_⟩
      · have := Finset.card_insert_le (a.pl true) (insert (a.pl false) G)
        have := Finset.card_insert_le (a.pl false) G
        omega
      · simp only [Finset.mem_insert, not_or] at hk
        have : ¬ a.pl b = k := by cases b; exact fun q => hk.2.1 q.symm; exact fun q => hk.1 q.symm
        simp only [run00, h k hk.2.2 b, e, step00]
        simp [kX, this]
theorem kdm_planPriv (N n : Nat) : PlanPriv (Finset.range N) kX (fun _ => ()) n (2*n) := by
  intro B τ b
  obtain ⟨G, z, hc, h⟩ := kdm_aux B n
  refine le_trans (cnt_le _ _ (fun i => Win (fun _ => ()) τ (run00 B (kX i) (!b) n).out (run00 B (kX i) (!b) n).pls) (fun k => k ∈ G) fun k hk w => ⟨rfl, by rw [h k hk (!b), ← h k hk b]; exact w.2⟩) ?_
  have : cnt (Finset.range N) (fun k => k ∈ G) ≤ G.card := Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter] at hk; exact hk.2
  omega
def kE : View kdm → Op kdm := fun _ => .call 0 0 (fun i => if i then 0 else 1)
theorem kdm_leaks (k : Nat) (b : Bool) :
    Win (fun _ => ()) (fun o => o = [some ((0, 0), true)]) (runP kC kE (kX k) b 1).out (runP kC kE (kX k) b 1).pls ↔ b = true := by
  cases b <;> simp [Win, runP, stepP, kE, kX, d0]
/-- side true plays pl twice, side false an L0-equal pair; any test τ differs by at most ε under PlanPriv -/
def twice (c : W.Ch) (pl q1 q2 : W.Pl) (l : View W) : Option (Call00 W) :=
  some ⟨W.p0, 0, c, fun i => if i then pl else if l.length = 0 then q1 else q2⟩
def two (x : Rnd W) (b : Bool) (c : W.Ch) (p q : W.Pl) : View W :=
  [some (W.rho W.p0 c, (W.Core (x.1 b) c (W.scan (x.1 b) c) q W.ram0 (x.2 1)).1),
   some (W.rho W.p0 c, (W.Core (x.1 b) c (W.scan (x.1 b) c) p W.ram0 (x.2 0)).1)]
theorem twice_breaks_priv {I Λ : Type} (Ω : Finset I) (X : I → Rnd W) (L0 : List (W.Ch × W.Pl) → Λ) (ε : Nat) (c : W.Ch) (pl q1 q2 : W.Pl)
    (τ : View W → Prop) (hL : L0 [(c, pl), (c, pl)] = L0 [(c, q2), (c, q1)])
    (gap : cnt Ω (fun i => τ (two (X i) false c q1 q2)) + ε < cnt Ω (fun i => τ (two (X i) true c pl pl))) : ¬ PlanPriv Ω X L0 2 ε := by
  intro m
  have := m (twice c pl q1 q2) τ true
  simp [Win, run00, step00, twice, side, upd, hL] at this
  simp only [two] at gap
  omega
/-- a wallet that keeps a counter in its log: the counter enters Core as a tag; L0 = number of calls -/
abbrev ctr : Wal := mk Nat Unit Nat Nat Nat 0 (fun _ _ _ l => l) (fun k pl _ => k + pl) (fun _ _ l => l + 1)
theorem ctr_fails {I : Type} (Ω : Finset I) (X : I → Rnd ctr) (ε : Nat) (h : ε < Ω.card) : ¬ PlanPriv Ω X List.length 2 ε := by
  refine twice_breaks_priv Ω X List.length ε (0 : Nat) (0 : Nat) (0 : Nat) (1 : Nat) (fun o => o[0]? = o[1]?) rfl ?_
  simpa [cnt, two] using h

inductive Reach (W : Wal) (tip : W.Ch → Nat) (k : W.K) (H : Nat) : W.Lg → Prop
  | zero : Reach W tip k H W.lg0
  | up (c f q l m co t) : tip c ≤ H → Reach W tip k H l → Reach W tip k H (W.updL k c f q l m co t)
  | drop (m l) : Reach W tip k H l → Reach W tip k H (W.drop m l)
def DiskLife (W : Wal) (tip : W.Ch → Nat) (life : Nat) : Prop :=
  ∀ k H l, Reach W tip k H l → ∀ c f q, H + life ≤ tip c → W.Sel k c f q l = W.Sel k c f q W.lg0
/-- the write half of the disk-life condition -/
def DiskLifeW (W : Wal) (tip : W.Ch → Nat) (life : Nat) : Prop :=
  ∀ k H l, Reach W tip k H l → ∀ c f q m co t, H + life ≤ tip c → W.updL k c f q l m co t = W.updL k c f q W.lg0 m co t
/-- under the wallet model the reads of one host fed a fixed chain sequence do not depend on keys, coins or side -/
theorem reads_keyless (C : Cache W) (cs : Nat → W.Ch) (q : Nat → Bool → W.Rq) (x y : Rnd W) (b b' : Bool) (n : Nat) :
    let E : View W → Op W := fun l => .call 0 (cs l.length) (q l.length)
    (runP C E x b n).out.map (Option.map Prod.fst) = (runP C E y b' n).out.map (Option.map Prod.fst) ∧
      ((runP C E x b n).disk 0).p = ((runP C E y b' n).disk 0).p := by
  intro E
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hl : (runP C E x b m).out.length = (runP C E y b' m).out.length := by simpa using congrArg List.length ih.1
    have e : ∀ l, E l = .call 0 (cs l.length) (q l.length) := fun _ => rfl
    simp only [runP, e, stepP, upd_eq, List.map_cons, Option.map, ih.2, hl]
    exact ⟨by congr 1; exact ih.1, trivial⟩
/-- write-on-hit: block t+1 is a hit for key k iff t+1 = k; the read of step t starts at the last hit -/
def lastHit (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if t+1 = k then t+1 else lastHit k t
def hitReads (k : Nat) : Nat → List (Option Nat)
  | 0 => []
  | t+1 => some (lastHit k t) :: hitReads k t
theorem hit_reads_keyed (C : Cache W) (cs : Nat → W.Ch) (q : Nat → Bool → W.Rq) (X : Nat → Rnd W) (dec : W.Rd → Nat) (b : Bool) :
    ¬ ∀ k n, ((runP C (fun l => .call 0 (cs l.length) (q l.length)) (X k) b n).out.map (Option.map Prod.fst)).map (Option.map dec) = hitReads k n := by
  intro h
  have a := h 1 2
  rw [(reads_keyless C cs q (X 1) (X 2) b b 2).1, h 2 2] at a
  revert a; decide
/-! Counterexamples on the disk-life condition. Log (x, expiry = height of last write + 2); life 2. -/
def selCap (c : Nat) (l : Nat × Nat) : Nat := if c < l.2 then l.1 else 0
abbrev carry : Wal := mk Unit Nat (Nat × Nat) Nat Unit (0, 0) (fun _ c _ l => selCap c l) (fun _ _ _ => ()) (fun c q l => (selCap c l + q, c + 2))
theorem carry_diskLife : DiskLife carry id 2 ∧ DiskLifeW carry id 2 := by
  have : ∀ k H l, Reach carry id k H l → l.2 ≤ H + 2 := fun k H l h => by induction h <;> simp_all
  constructor
  · intro k H l h c f q ht; have := this _ _ _ h; simp only [id] at ht; simp [selCap]; omega
  · intro k H l h c f q m co t ht; have := this _ _ _ h; simp only [id] at ht; simp [selCap]; omega
def carryLog (x : Nat) : Nat → carry.Lg
  | 0 => carry.updL () (0 : Nat) () x carry.lg0 () (0 : Nat) 0
  | t+1 => carry.updL () (t+1 : Nat) () (0 : Nat) (carryLog x t) () (0 : Nat) (t+1)
/-- a host called once a block: x written at height 0 steers the plan at every height, the disk-life condition and its write half holding -/
theorem carry_forever (x t : Nat) : carry.Sel () (t+1 : Nat) () (0 : Nat) (carryLog x t) = x := by
  have : carryLog x t = (x, t + 2) := by
    induction t with
    | zero => simp [carryLog, selCap]
    | succ m ih => simp [carryLog, ih, selCap]
  simp [this, selCap]
/-! Toy wallet: notes 0, 1; log of (note, end of its lock); request (length of the lock, payee bit); plan (note or wait, payee bit);
bytes (nf = k + note, payee bit masked by the step's coin) -/
def live (c : Nat) (l : List (Nat × Nat)) := l.filter fun e => decide (c < e.2)
def pick (l : List (Nat × Nat)) : Option Nat := if 0 ∉ l.map Prod.fst then some 0 else if 1 ∉ l.map Prod.fst then some 1 else none
abbrev toy : Wal := mk Nat (Nat × Bool) (List (Nat × Nat)) (Option Nat × Bool) (Option Nat × Bool) []
  (fun _ c q l => (pick (live c l), q.2)) (fun k pl co => (pl.1.map (k + ·), xor pl.2 (decide (co = 1))))
  (fun c q l => ((pick (live c l)).toList.map fun n => (n, c + q.1)) ++ live c l)
/-- the leakage: which note each call spends -/
def toyL (l : List (toy.Ch × toy.Pl)) : List (Option Nat) := l.map fun a => a.2.1
/-- one key on both sides, and one coin bit for each of n steps -/
def toyX (k n : Nat) (s : Fin n → Bool) : Rnd toy := (fun _ => k, fun t => if h : t < n then (s ⟨t, h⟩).toNat else 0)
theorem len00 (B) (x : Rnd W) (b n) : (run00 B x b n).out.length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [run00]; cases B (run00 B x b m).out <;> simp [step00, ih]
theorem local00 (B) (x y : Rnd W) (b n) (h1 : x.1 = y.1) (h2 : ∀ t < n, x.2 t = y.2 t) : run00 B x b n = run00 B y b n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have e := ih fun t ht => h2 t (by omega)
    simp only [run00, ← e]
    cases B (run00 B x b m).out with
    | none => rfl
    | some a => simp only [step00, len00, h1, h2 m (by omega)]
/-- whether the two payees differ at step t -/
def toyDiff (B : View toy → Option (Call00 toy)) (x : Rnd toy) (b : Bool) (t : Nat) : Bool :=
  match B (run00 B x b t).out with
  | none => false
  | some a => xor (a.pl true).2 (a.pl false).2
theorem toy_aux (B) (k : Nat) (x y : Rnd toy) (hx : x.1 = fun _ => k) (hy : y.1 = fun _ => k) (b n)
    (hc : ∀ t < n, decide (y.2 t = (1 : Nat)) = xor (decide (x.2 t = (1 : Nat))) (toyDiff B x b t))
    (h : toyL (side true (run00 B x b n).pls) = toyL (side false (run00 B x b n).pls)) : run00 B x b n = run00 B y (!b) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have ih := ih fun t ht => hc t (by omega)
    have c := hc m (by omega)
    simp only [run00] at h ⊢
    unfold toyDiff at c
    cases e : B (run00 B x b m).out with
    | none => rw [e] at h; rw [← ih h, e]; rfl
    | some a =>
      rw [e] at h c
      simp only [step00, side, toyL, List.map_cons, List.cons.injEq] at h
      rw [← ih h.2, e]
      have o : (toy.Core (x.1 b) a.c () (a.pl b) () (x.2 m)).1 = (toy.Core (y.1 (!b)) a.c () (a.pl (!b)) () (y.2 m)).1 := by
        simp only [hx, hy, c]
        cases b <;> simp [h.1] <;> cases (a.pl true).2 <;> cases (a.pl false).2 <;> simp
      unfold step00
      dsimp only
      rw [len00]
      exact congrArg (fun z => (⟨_, some (_, z) :: _, _⟩ : S00 toy)) o
theorem toy_planPriv (k n : Nat) : PlanPriv Finset.univ (toyX k n) toyL n 0 := by
  intro B τ b
  refine Finset.card_le_card_of_injOn (fun s t => xor (s t) (toyDiff B (toyX k n s) b t)) (fun s hs => ?_) fun s _ s' _ e => ?_
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢
    rw [← toy_aux B k (toyX k n s) _ rfl rfl b n (fun t ht => ?_) hs.1]
    · exact hs
    · simp only [toyX, ht, dif_pos]
      generalize toyDiff B _ b t = d
      cases s ⟨t, ht⟩ <;> cases d <;> rfl
  · have all : ∀ m, ∀ t < m, (toyX k n s).2 t = (toyX k n s').2 t := fun m => by
      induction m with
      | zero => nofun
      | succ m ih =>
        intro t ht
        rcases Nat.lt_or_ge t m with h | h
        · exact ih t h
        obtain rfl : t = m := by omega
        by_cases q : t < n
        · have d : toyDiff B (toyX k n s) b t = toyDiff B (toyX k n s') b t := by
            unfold toyDiff; rw [local00 B (toyX k n s) (toyX k n s') b t rfl ih]
          have e := congrFun e ⟨t, q⟩
          simp only [d] at e
          have : s ⟨t, q⟩ = s' ⟨t, q⟩ := by simpa using e
          simp only [toyX, q, dif_pos, this]
        · simp only [toyX, q, dif_neg, not_false_eq_true]
    funext t
    have := all n t t.2
    simp only [toyX, t.2, dif_pos] at this
    revert this; cases s t <;> cases s' t <;> simp
def toySym : Sym toy := ⟨List (Nat × Nat), [], fun _ l a => l = a, fun c q l => toy.Sel (0 : Nat) c () q l,
  fun c q l t => toy.updL (0 : Nat) c () q l () (0 : Nat) t, fun _ l => l, fun _ => rfl,
  fun _ _ _ _ _ h => by subst h; rfl, fun _ _ _ _ _ _ _ _ h => by subst h; rfl, fun _ _ _ _ h => h⟩
/-- per-entry disk-life condition: the log is a list of entries stamped with the tip of the call that wrote them -/
structure Ent (W : Wal) (tip : W.Ch → Nat) where
  E : Type
  toL : W.Lg → List E
  ofL : List E → W.Lg
  born : E → Nat
  to_of : ∀ x, toL (ofL x) = x
  nil : ofL [] = W.lg0
  wr : ∀ k c f q l m co t, ∀ e ∈ toL (W.updL k c f q l m co t), e ∈ toL l ∨ born e = tip c
  sub : ∀ m l, ∀ e ∈ toL (W.drop m l), e ∈ toL l
def LifeFilterSel {tip} (N : Ent W tip) (life : Nat) : Prop :=
  ∀ k H l, Reach W tip k H l → ∀ c f q, W.Sel k c f q l = W.Sel k c f q (N.ofL ((N.toL l).filter fun e => decide (tip c < N.born e + life)))
/-- the per-entry disk-life condition alone does not suffice: each new entry copies x from the newest live one (entries (x, born), append-only) -/
def selDisk (c : Nat) (l : List (Nat × Nat)) : Nat := (((l.filter fun e => decide (c < e.2 + 2)).head?).map Prod.fst).getD 0
abbrev relay : Wal := mk Unit Nat (List (Nat × Nat)) Nat Unit [] (fun _ c _ l => selDisk c l) (fun _ _ _ => ()) (fun c q l => (selDisk c l + q, c) :: l)
def relayE : Ent relay id := ⟨Nat × Nat, id, id, Prod.snd, fun _ => rfl, rfl,
  fun _ _ _ _ _ _ _ _ e h => by rcases List.mem_cons.mp h with a | a; exact Or.inr (by rw [a]; rfl); exact Or.inl a, fun _ _ _ h => h⟩
theorem relay_lifeFilter : LifeFilterSel relayE 2 := fun k H l _ c f q => by
  show selDisk c l = selDisk c (l.filter fun e => decide (c < e.2 + 2))
  simp [selDisk]
def relayLog (x : Nat) : Nat → List (Nat × Nat)
  | 0 => relay.updL () (0 : Nat) () x [] () (0 : Nat) 0
  | t+1 => relay.updL () (t+1 : Nat) () (0 : Nat) (relayLog x t) () (0 : Nat) (t+1)
theorem relay_forever (x t : Nat) : relay.Sel () (t+1 : Nat) () (0 : Nat) (relayLog x t) = x ∧ Reach relay id () t (relayLog x t) := by
  constructor
  · show selDisk (t+1) (relayLog x t) = x
    induction t with
    | zero => simp [relayLog, selDisk]
    | succ m ih => show selDisk _ ((selDisk (m+1) (relayLog x m) + 0, m+1) :: relayLog x m) = x; rw [ih]; simp [selDisk]
  · have : ∀ s ≤ t, Reach relay id () t (relayLog x s) := fun s hs => by
      induction s with
      | zero => exact .up (W := relay) _ _ _ _ _ _ _ hs .zero
      | succ m ih => exact .up (W := relay) _ _ _ _ _ _ _ hs (ih (by omega))
    exact this t (le_refl _)
/-- second counterexample: Sel shows the key in a field m that L0 declares. Both sides show the same m,
so the pair is admissible, yet the view now holds the key. Plan (m, g, pay); bytes (m, [g = key] and pay); L0 = (m, g). -/
abbrev mark : Wal := mk (Option Nat) (Nat × Bool) Unit (Nat × Nat × Bool) (Nat × Bool) () (fun k _ q _ => (k.getD 0, q))
  (fun k pl _ => (pl.1, decide (some pl.2.1 = k) && pl.2.2)) (fun _ _ _ => ())
def mX (k : Option Nat) : Rnd mark := (fun _ => k, fun _ => 0)
def mL (l : List (mark.Ch × mark.Pl)) : List (Nat × Nat) := l.map fun a => (a.2.1, a.2.2.1)
theorem mark_key_free (B b n) : ∃ G : Finset Nat, G.card ≤ n ∧ ∀ k, k ∉ G → run00 B (mX (some k)) b n = run00 B (mX none) b n := by
  induction n with
  | zero => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨G, hc, h⟩ := ih
    cases e : B (run00 B (mX none) b m).out with
    | none => exact ⟨G, by omega, fun k hk => by simp only [run00, h k hk, e, step00]⟩
    | some a =>
      refine ⟨insert (a.pl b).2.1 G, by have := Finset.card_insert_le (a.pl b).2.1 G; omega, fun k hk => ?_⟩
      simp only [Finset.mem_insert, not_or] at hk
      have : ¬ (a.pl b).2.1 = k := fun q => hk.1 q.symm
      simp only [run00, h k hk.2, e, step00]
      simp [mX, this]
theorem mark_side_free (B b n) (h : mL (side true (run00 B (mX none) b n).pls) = mL (side false (run00 B (mX none) b n).pls)) :
    run00 B (mX none) b n = run00 B (mX none) (!b) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [run00] at h ⊢
    cases e : B (run00 B (mX none) b m).out with
    | none => rw [e] at h; rw [← ih h, e]; rfl
    | some a =>
      rw [e] at h
      simp only [step00, side, mL, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      rw [← ih h.2, e]
      cases b <;> simp [step00, mX, h.1.1]
theorem mark_planPriv (N n : Nat) : PlanPriv (Finset.range N) (fun k => mX (some k)) mL n (2*n) := by
  intro B τ b
  obtain ⟨G, hc, h⟩ := mark_key_free B b n
  obtain ⟨G', hc', h'⟩ := mark_key_free B (!b) n
  refine le_trans (cnt_le _ _ (fun i => Win mL τ (run00 B (mX (some i)) (!b) n).out (run00 B (mX (some i)) (!b) n).pls)
    (fun k => k ∈ G ∪ G') fun k hk w => ?_) ?_
  · simp only [Finset.mem_union, not_or] at hk
    simp only [h k hk.1] at w
    simp only [h' k hk.2, ← mark_side_free B b n w.1]; exact w
  · have : cnt (Finset.range N) (fun k => k ∈ G ∪ G') ≤ (G ∪ G').card := Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter] at hk; exact hk.2
    have := Finset.card_union_le G G'
    beta_reduce
    omega
def mC : Cache mark := ⟨fun _ _ _ => True, fun _ _ _ _ => False, fun _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => rfl⟩
def mE : View mark → Op mark
  | some (_, m, _) :: _ => .call 0 (0 : Nat) (fun i => (m, i))
  | _ => .call 0 (0 : Nat) (fun _ => (0, false))
theorem mark_leaks (k : Nat) (b : Bool) : Win mL (fun o => ∃ r m t, o = some (r, m, true) :: t)
    (runP mC mE (mX (some k)) b 2).out (runP mC mE (mX (some k)) b 2).pls ↔ b = true := by
  cases b <;> simp [Win, runP, stepP, mE, mX, d0, mL, side]
/-- the toy wallet has a cache with no collision -/
def toyCache : Cache toy := ⟨fun _ _ _ => True, fun _ _ _ _ => False, fun _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => rfl⟩
/-- a cache that is used: a hash names the chain of the record; Col = same hash, stale value -/
def hashCache (W : Wal) (nm : W.Ch → W.P) (val : W.Ca → W.F)
    (hu : ∀ k c p a, W.use k c p a = if nm c = p then val a else W.scan k c) (hp : ∀ p c, W.updP p c = nm c)
    (hc : ∀ k c p a, val (W.updC k c p a) = W.use k c p a) (h0 : ∀ c, nm c ≠ W.p0) : Cache W where
  Inv k p a := p = W.p0 ∨ ∃ c', nm c' = p ∧ val a = W.scan k c'
  Col k c p a := ∃ c', nm c' = nm c ∧ nm c = p ∧ val a = W.scan k c' ∧ W.scan k c' ≠ W.scan k c
  i0 _ := Or.inl rfl
  i1 k c p a hi hn := Or.inr ⟨c, (hp p c).symm, by
    rw [hc, hu]; split
    · rename_i e; rcases hi with h | ⟨c', h1, h2⟩
      · exact absurd (e.trans h) (h0 c)
      · by_contra q; exact hn ⟨c', h1.trans e.symm, e, h2, by rw [← h2]; exact q⟩
    · rfl⟩
  i2 k c p a hi hn := by
    rw [hu]; split
    · rename_i e; rcases hi with h | ⟨c', h1, h2⟩
      · exact absurd (e.trans h) (h0 c)
      · by_contra q; exact hn ⟨c', h1.trans e.symm, e, h2, by rw [← h2]; exact q⟩
    · rfl

/-- compose_sym applied: over uniform coin bits the toy wallet is private in the full game, against every E and τ -/
theorem toy_private (k n : Nat) (E τ b) :
    cnt Finset.univ (fun s => Win toyL τ (runP toyCache E (toyX k n s) b n).out (runP toyCache E (toyX k n s) b n).pls) ≤
    cnt Finset.univ (fun s => Win toyL τ (runP toyCache E (toyX k n s) (!b) n).out (runP toyCache E (toyX k n s) (!b) n).pls) := by
  have nb : ∀ x b n, ¬ (runP toyCache E x b n).bad := fun x b n => by
    induction n with
    | zero => exact id
    | succ k ih => simp only [runP]; cases E (runP toyCache E x b k).out <;> simpa [stepP, toyCache] using ih
  simpa [cnt, nb] using compose_sym Finset.univ (toyX k n) toyL n 0 toyCache toySym (none, false) E τ b (toy_planPriv k n _ τ b)
/-- the mask is needed: a test that knows the coin bit reads the side from one admissible call -/
theorem toy_needs_mask (k : Nat) (s : Fin 1 → Bool) (b : Bool) :
    let r := runP toyCache (fun _ => .call 0 (0 : Nat) fun i => ((40 : Nat), i)) (toyX k 1 s) b 1
    Win toyL (fun o => o = [some (((0 : Nat), (0 : Nat)), (some k, !s 0))]) r.out r.pls ↔ b = true := by
  cases b <;> cases e : s 0 <;> simp [Win, runP, stepP, toyX, toyL, side, d0, pick, live, e]
/-- the condition on leakage is needed: requests steer the log, and the log steers which note the second call spends -/
theorem toy_needs_leak (k : Nat) (s : Fin 2 → Bool) (b : Bool) :
    let r := runP toyCache (fun _ => .call 0 (0 : Nat) fun i => ((if i then 40 else 0 : Nat), false)) (toyX k 2 s) b 2
    (r.out.head?.bind id).map (fun o => o.2.1) = some (some (k + b.toNat)) := by
  cases b <;> simp [runP, stepP, toyX, d0, pick, live, upd]
/-- a wallet that shows f k beside its plan masked by k; f is any injective map (think of a one-way one) -/
abbrev masked (f : Nat → Nat) : Wal := mk Nat Nat Unit Nat (Nat × Nat) () (fun _ _ q _ => q) (fun k pl _ => (f k, k + pl)) (fun _ _ _ => ())
/-- PlanPriv ranges over all tests, so it fails for every such f at every ε below the number of keys -/
theorem masked_fails (f : Nat → Nat) (inj : ∀ a b, f a = f b → a = b) (N ε : Nat) (h : ε < N) :
    ¬ PlanPriv (W := masked f) (Finset.range N) (fun k => (fun _ => k, fun _ => (0 : Nat))) (fun _ => ()) 1 ε := fun m => by
  have := m (fun _ => some ⟨(0 : Nat), 0, (0 : Nat), fun i => if i then (0 : Nat) else (1 : Nat)⟩)
    (fun o => ∃ k, o = [some (((0 : Nat), (0 : Nat)), (f k, k))]) true
  have a : cnt (Finset.range N) (fun k => Win (W := masked f) (fun _ => ()) (fun o => ∃ k, o = [some (((0 : Nat), (0 : Nat)), (f k, k))])
      (run00 (fun _ => some ⟨(0 : Nat), 0, (0 : Nat), fun i => if i then (0 : Nat) else (1 : Nat)⟩) (fun _ => k, fun _ => (0 : Nat)) true 1).out
      (run00 (fun _ => some ⟨(0 : Nat), 0, (0 : Nat), fun i => if i then (0 : Nat) else (1 : Nat)⟩) (fun _ => k, fun _ => (0 : Nat)) true 1).pls) = N := by
    unfold cnt; rw [Finset.filter_true_of_mem fun k _ => ⟨rfl, k, rfl⟩]; simp
  have b : cnt (Finset.range N) (fun k => Win (W := masked f) (fun _ => ()) (fun o => ∃ k, o = [some (((0 : Nat), (0 : Nat)), (f k, k))])
      (run00 (fun _ => some ⟨(0 : Nat), 0, (0 : Nat), fun i => if i then (0 : Nat) else (1 : Nat)⟩) (fun _ => k, fun _ => (0 : Nat)) (!true) 1).out
      (run00 (fun _ => some ⟨(0 : Nat), 0, (0 : Nat), fun i => if i then (0 : Nat) else (1 : Nat)⟩) (fun _ => k, fun _ => (0 : Nat)) (!true) 1).pls) = 0 := by
    unfold cnt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro k _ ⟨_, k', e⟩
    simp [run00, step00] at e
    have := inj _ _ e.1; omega
  rw [a, b] at this; omega
/-- clone and rollback install earlier disks: the counter in the log goes on, on host 1, and repeats, on host 0 -/
def cC : Cache ctr := ⟨fun _ _ _ => True, fun _ _ _ _ => False, fun _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => rfl⟩
def cE (l : View ctr) : Op ctr := match l.length with
  | 2 => .clone 1 0
  | 3 => .call 1 (0 : Nat) fun _ => ()
  | 4 => .rollback 0 1
  | _ => .call 0 (0 : Nat) fun _ => ()
theorem clone_rollback : ((runP cC cE (fun _ => (0 : Nat), fun _ => (0 : Nat)) true 6).out.filterMap fun o => o.map fun x => (x.2 : Nat)) = [1, 2, 1, 0] := by
  decide
/-- under Sym, the plan on an empty log is the same for all keys, so it cannot use what the scan finds -/
theorem sym_keyless (S : Sym W) (k k' c q) : W.Sel k c (W.scan k c) q W.lg0 = W.Sel k' c (W.scan k' c) q W.lg0 :=
  (S.rs _ _ _ _ _ (S.r0 k)).trans (S.rs _ _ _ _ _ (S.r0 k')).symm
/-- A wallet that spends its own change. On the empty chain 0 it pays as asked, and shows its change (one of two values) under a
    one-bit pad k. On the chain c + 1 that holds the sealed change c, the plan holds the value, and the output hides it. -/
abbrev change : Wal := mk Bool Bool Unit Bool Bool () (fun k c q _ => if c = 0 then q else xor (c == 2) k)
  (fun k pl co => if co = 0 then xor pl k else false) (fun _ _ _ => ())
def hC : Cache change := ⟨fun _ _ _ => True, fun _ _ _ _ => False, fun _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => rfl⟩
def hX (k : Bool) : Rnd change := (fun _ => k, fun t => t)
/-- the first call pays differently on the two sides, and the second runs on the chain that holds its output -/
def hE : View change → Op change
  | some (_, o) :: _ => .call 0 (if o then 2 else 1 : Nat) fun _ => false
  | _ => .call 0 (0 : Nat) id
/-- the views of (k, b) and (!k, !b) are equal, so the side is hidden, and every predictor misses in one of the two -/
theorem change_miss (σ : View change → Bool → Bool) (k b : Bool) :
    (runP hC hE (hX k) b 2).out = (runP hC hE (hX (!k)) (!b) 2).out ∧
      (Err hC hE σ (hX k) b 2 ∨ Err hC hE σ (hX (!k)) (!b) 2) := by
  refine ⟨by cases k <;> cases b <;> rfl, ?_⟩
  by_contra n
  simp only [Err, Miss, not_or, not_exists, not_and, not_not] at n
  have e : (run0 (wrap hE) (hX k) b 1).out = (run0 (wrap hE) (hX (!k)) (!b) 1).out := by cases k <;> cases b <;> rfl
  cases k <;> cases b <;>
    exact absurd (congrFun (((n.1.2 1 (by omega) _ rfl).trans (congrArg σ e)).trans (n.2.2 1 (by omega) _ rfl).symm) true) (by decide)
/-- so the two error terms of compose add up to at least the number of points, and its bound says nothing about this wallet -/
theorem change_loss (σ : View change → Bool → Bool) (b : Bool) :
    (Finset.univ : Finset Bool).card ≤ cnt Finset.univ (fun k => Err hC hE σ (hX k) b 2) + cnt Finset.univ (fun k => Err hC hE σ (hX k) (!b) 2) := by
  have a := cnt_le Finset.univ (fun _ => True) (fun k => Err hC hE σ (hX k) b 2) (fun k => Err hC hE σ (hX (!k)) (!b) 2)
    fun k n _ => (change_miss σ k b).2.resolve_right n
  have c : cnt Finset.univ (fun k => Err hC hE σ (hX (!k)) (!b) 2) ≤ cnt Finset.univ (fun k => Err hC hE σ (hX k) (!b) 2) :=
    Finset.card_le_card_of_injOn not (fun k h => by simpa using h) fun _ _ _ _ h => Bool.not_inj h
  have d : cnt (Finset.univ : Finset Bool) (fun _ => True) = (Finset.univ : Finset Bool).card := by simp [cnt]
  omega
end MemorylessCompose
