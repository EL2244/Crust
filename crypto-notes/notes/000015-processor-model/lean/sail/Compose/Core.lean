import Lean
import Isa.Reach
/-! # Contracts on a processor, and how runs of our model carry over to it -/
namespace Compose
open Isa Isa.Core

/-! ## Statements (trusted) -/

/-- The bytes that may be stored (true) and loaded (false). -/
abbrev May := Bool → W → Prop
/-- A processor with code in place.  E s may Q: from s, with these bytes of memory, it gets to a state with Q. -/
abbrev Cpu := State → May → (State → Prop) → Prop
/-- The bytes that F lets an access touch. -/
def bytes (F : Event → Prop) : May := fun st a => F ⟨0, a, 1, st, []⟩
/-- Addresses of symbols, and no code of our model. -/
def bare (sym : Sym → W) : Env := ⟨fun _ => none, sym⟩

/-- Valid of Isa/Contract.lean, without the observer. -/
def ValidOn (E : Cpu) (sym : Sym → W) (p : Program) (c : Contract) (f : List W → List W) (P : List W → Prop) : Prop :=
  ∀ β x s, Layout (bare sym) p c β → c.Pre (bare sym) p β x s → P x → E s (bytes (Event.Safe β (c.all p))) (c.Post (bare sym) p β x (f x) s)

/-! ## Proofs -/

def Keeps (may : May) (es : List Event) : Prop := ∀ e ∈ es, ∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)
def Gets (env : Env) (s : State) (Q : State → List Event → Prop) : Prop := ∀ u, ∃ n s' es, run env n u s = some (s', es) ∧ Q s' es
/-- What holds of runs in env holds on E. -/
def Carries1 (env : Env) (E : Cpu) : Prop := ∀ s may Q, Gets env s (fun s' es => Q s' ∧ Keeps may es) → E s may Q

def Inj (p : Program) (sym : Sym → W) : Prop := ∀ i < p.code.length, ∀ j < p.code.length, sym (.code i) = sym (.code j) → i = j
open Classical in
/-- The code of p and nothing else -/
noncomputable def envOf (p : Program) (sym : Sym → W) : Env :=
  ⟨fun a => if h : ∃ i, i < p.code.length ∧ sym (.code i) = a then some (p.code[h.choose]'h.choose_spec.1, sym (.code (h.choose + 1))) else none, sym⟩
theorem envOf_loaded (h : Inj p sym) : Loaded (envOf p sym) p := fun i x hx => by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have e : ∃ j, j < p.code.length ∧ sym (.code j) = sym (.code i) := ⟨i, hi, rfl⟩
  simp only [envOf, dif_pos e, h _ e.choose_spec.1 _ hi e.choose_spec.2]

def Does (p : Program) (sym : Sym → W) (i : Nat) (u : Loc → W) (s : State) (r : State × Event) : Prop :=
  ∃ x μ, p.code[i]? = some x ∧ s.rip = sym (.code i) ∧ sem x = some μ ∧ μ.step sym (sym (.code (i + 1))) u s = some r
theorem step_does (h : step (envOf p sym) u s = some r) : ∃ i, Does p sym i u s r := by
  unfold step at h; split at h; · cases h
  rename_i x nx c
  split at h; · cases h
  simp only [envOf] at c; split at c
  · rename_i e; cases c; exact ⟨_, _, _, List.getElem?_eq_getElem _, e.choose_spec.2.symm, ‹_›, h⟩
  · cases c
theorem Does.step (L : Loaded env p) (h : Does p env.sym i u s r) : step env u s = some r := by
  obtain ⟨x, μ, a, b, c, d⟩ := h
  simp only [Isa.Core.step, b, L i x a, c]; exact d
theorem Does.rip (h : Does p sym i u s r) : r.2.rip = sym (.code i) := by
  obtain ⟨x, μ, a, b, c, h⟩ := h
  rw [← b]; unfold Micro.step at h; dsimp only at h; split at h <;> simp at h <;> obtain ⟨_, rfl⟩ := h <;> rfl

def Inside (p : Program) (sym : Sym → W) (G : Nat → Prop) (es : List Event) : Prop := ∀ e ∈ es, ∃ i x, p.code[i]? = some x ∧ G i ∧ e.rip = sym (.code i)
/-- What the refinement gives: runs of the instructions with G. -/
def Takes (p : Program) (sym : Sym → W) (G : Nat → Prop) (E : Cpu) : Prop :=
  ∀ s may Q, Gets (envOf p sym) s (fun s' es => (Q s' ∧ Keeps may es) ∧ Inside p sym G es) → E s may Q

theorem run_succ (h : run env (n + 1) u s = some (s', es)) : ∃ s1 e es', step env (u 0) s = some (s1, e) ∧ run env n (fun t => u (t + 1)) s1 = some (s', es') ∧ es = e :: es' := by
  simp only [run] at h; split at h; · cases h
  split at h <;> cases h; exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩

/-- q is p with traps in some places, and its other instructions have G. -/
def Sub (q p : Program) (G : Nat → Prop) : Prop := ∀ i x, q.code[i]? = some x → sem x = none ∨ p.code[i]? = some x ∧ G i
theorem sub_run (L : Inj p sym) (S : Sub q p G) (h : run (envOf q sym) n u s = some (s', es)) : run (envOf p sym) n u s = some (s', es) ∧ Inside p sym G es := by
  induction n generalizing u s es with
  | zero => cases h; exact ⟨rfl, nofun⟩
  | succ n ih =>
    obtain ⟨s1, e, es', a, b, rfl⟩ := run_succ h
    obtain ⟨i, x, μ, c, d, f, g⟩ := step_does a
    obtain ⟨k, l⟩ := (S i x c).resolve_left (by simp [f])
    have D : Does p sym i (u 0) s (s1, e) := ⟨x, μ, k, d, f, g⟩
    exact ⟨by simp only [run, D.step (env := envOf p sym) (envOf_loaded L), (ih b).1], List.forall_mem_cons.2 ⟨⟨i, x, k, l, D.rip⟩, (ih b).2⟩⟩
theorem Takes.sub {E : Cpu} (L : Inj p sym) (S : Sub q p G) (h : Takes p sym G E) : Carries1 (envOf q sym) E := fun s may Q a =>
  h s may Q fun u => let ⟨n, s', es, r, k⟩ := a u; ⟨n, s', es, (sub_run L S r).1, k, (sub_run L S r).2⟩

/-! Runs keep to the code that can be reached.  Move the other code away, to one place and to another: a run that went there could not end where the other does. -/

def named (K : Nat → Bool) (nx : Bool) : E → Bool
  | .sym (.code j) => K j
  | .next => nx
  | .op _ a b c => named K nx a && named K nx b && named K nx c
  | .sel x _ => named K nx x
  | _ => true
def within (K : Nat → Bool) (nx : Bool) (μ : Micro) : Bool :=
  μ.acc.all (fun x => named K nx x.addr && x.store.all (named K nx)) && μ.sets.all (named K nx ·.2) && μ.leaks.all (named K nx) && μ.require.all (named K nx) &&
  match μ.next with | .fall => nx | .jump t => named K nx t | .branch c t => nx && named K nx c && named K nx t
def closed (K : Nat → Bool) (p : Program) : Bool := p.code.zipIdx.all fun x => !K x.2 || (sem x.1).all (within K (K (x.2 + 1)))
def Agree (K : Nat → Bool) (sym sym' : Sym → W) : Prop := (∀ j, K j → sym (.code j) = sym' (.code j)) ∧ ∀ j, sym (.data j) = sym' (.data j)

theorem eval_named (A : Agree K sym sym') (N : nx = true → a = a') (e : E) (h : named K nx e = true) : e.eval sym a reg ld = e.eval sym' a' reg ld := by
  induction e with
  | next => exact N h
  | sym s => cases s <;> first | exact A.1 _ h | exact A.2 _
  | op o a b c ia ib ic => simp only [named, Bool.and_eq_true] at h; simp only [E.eval, ia h.1.1, ib h.1.2, ic h.2]
  | sel x _ ix => simp only [E.eval, ix h]
  | src => rfl
theorem step_within (A : Agree K sym sym') (N : nx = true → a = a') (h : within K nx μ = true) : μ.step sym a u s = μ.step sym' a' u s := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  simp only [within, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h0⟩ := h
  have m (l : List E) (h : ∀ x ∈ l, named K nx x = true) ld : l.map (E.eval sym a s.reg ld) = l.map (E.eval sym' a' s.reg ld) := List.map_congr_left fun x hx => eval_named A N x (h x hx)
  have m' ld : sets.map (fun p => (p.1, E.eval sym a s.reg ld p.2)) = sets.map fun p => (p.1, E.eval sym' a' s.reg ld p.2) := List.map_congr_left fun x hx => by rw [eval_named A N _ (h2 x hx)]
  have ev (e) (h : named K nx e = true) ld := eval_named (reg := s.reg) (ld := ld) A N e h
  unfold Micro.step
  cases acc with
  | none =>
    simp only [m _ h3, m _ h4, m']
    cases next <;> simp only [Bool.and_eq_true] at h0 ⊢
    · rw [N h0]
    · rw [ev _ h0]
    · rw [ev _ h0.1.2, ev _ h0.2, N h0.1.1]
  | some x =>
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true] at h1
    simp only [m _ h3, m _ h4, m', m _ h1.2, ev _ h1.1]
    cases next <;> simp only [Bool.and_eq_true] at h0 ⊢
    · rw [N h0]
    · rw [ev _ h0]
    · rw [ev _ h0.1.2, ev _ h0.2, N h0.1.1]
theorem Does.move (C : closed K p = true) (A : Agree K sym sym') (k : K i = true) (h : Does p sym i u s r) : Does p sym' i u s r := by
  obtain ⟨x, μ, a, b, c, d⟩ := h
  have := List.all_eq_true.1 C (x, i) (List.mem_zipIdx_iff_getElem?.2 a)
  simp only [k, c, Bool.not_true, Bool.false_or, Option.all_some] at this
  exact ⟨x, μ, a, b.trans (A.1 i k), c, step_within A (A.1 _) this ▸ d⟩

theorem keeps_to (C : closed K p = true) (L : Inj p sym) (A0 : Agree K sym0 sym) (A1 : Agree K sym0 sym1) (L1 : Inj p sym1)
    (X : ∀ i < p.code.length, ∀ j < p.code.length, sym0 (.code i) = sym1 (.code j) → K i = true)
    (h : run (envOf p sym0) n u s = some (s', es)) (h1 : run (envOf p sym1) n1 u s = some (t, es1)) (away : ∀ i < p.code.length, t.rip ≠ sym0 (.code i)) :
    run (envOf p sym) n u s = some (s', es) ∧ Inside p sym (K · = true) es := by
  induction n generalizing u s es n1 es1 with
  | zero => cases h; exact ⟨rfl, nofun⟩
  | succ n ih =>
    obtain ⟨s1, e, es', a, b, rfl⟩ := run_succ h
    obtain ⟨i, D⟩ := step_does a
    have ⟨x, _, c, d, _⟩ := D
    have hi := (List.getElem?_eq_some_iff.1 c).1
    cases n1 with
    | zero => cases h1; exact absurd d (away i hi)
    | succ n1 =>
      obtain ⟨t1, e1, _, a1, b1, rfl⟩ := run_succ h1
      obtain ⟨j, _, _, c', d', _⟩ := step_does a1
      have k := X i hi j (List.getElem?_eq_some_iff.1 c').1 (d.symm.trans d')
      rw [(D.move C A1 k).step (env := envOf p sym1) (envOf_loaded L1)] at a1; cases a1
      have D' := D.move C A0 k
      exact ⟨by simp only [run, D'.step (env := envOf p sym) (envOf_loaded L), (ih b b1).1], List.forall_mem_cons.2 ⟨⟨i, x, c, k, D'.rip⟩, (ih b b1).2⟩⟩
theorem stuck (h : ∀ i < p.code.length, s.rip ≠ sym (.code i)) : step (envOf p sym) u s = none := by
  cases e : step (envOf p sym) u s with
  | none => rfl
  | some r => obtain ⟨i, _, _, a, b, _⟩ := step_does e; exact absurd b (h i (List.getElem?_eq_some_iff.1 a).1)
/-- A run that cannot go on has all others as its beginnings. -/
theorem run_split (h : run env a u s = some (s1, e1)) (h' : run env b u s = some (t, es)) (z : ∀ u, step env u t = none) :
    (∀ e ∈ e1, e ∈ es) ∧ ∃ k e2, run env k (fun i => u (i + a)) s1 = some (t, e2) := by
  induction a generalizing b u s e1 es with
  | zero => cases h; exact ⟨nofun, _, _, h'⟩
  | succ a ih =>
    obtain ⟨x, e, _, p, q, rfl⟩ := run_succ h
    cases b with
    | zero => cases h'; rw [z] at p; cases p
    | succ b =>
      obtain ⟨_, _, _, p', q', rfl⟩ := run_succ h'
      rw [p] at p'; cases p'
      exact ⟨List.forall_mem_cons.2 ⟨.head _, fun e m => .tail _ ((ih q q').1 e m)⟩, (ih q q').2⟩
theorem run_join (h : run env a u s = some (s1, e1)) (h' : run env k (fun i => u (i + a)) s1 = some (t, e2)) : run env (k + a) u s = some (t, e1 ++ e2) := by
  induction a generalizing u s e1 with
  | zero => cases h; exact h'
  | succ a ih => obtain ⟨x, e, _, p, q, rfl⟩ := run_succ h; rw [← Nat.add_assoc]; simp only [run, p, ih q h']; rfl

theorem run_unique (h : run env a u s = some (x, e1)) (h' : run env b u s = some (t, es)) (z : ∀ u, step env u x = none) (z' : ∀ u, step env u t = none) : x = t := by
  obtain ⟨_ | k, _, r⟩ := (run_split h h' z').2
  · cases r; rfl
  · obtain ⟨_, _, _, p, _⟩ := run_succ r; rw [z] at p; cases p

def Stays (p : Program) (sym : Sym → W) (G : Nat → Prop) (s : State) : Prop := ∀ u n s' es, run (envOf p sym) n u s = some (s', es) → Inside p sym G es
theorem stays (h : Gets (envOf p sym) s fun t es => (∀ i < p.code.length, t.rip ≠ sym (.code i)) ∧ Inside p sym G es) : Stays p sym G s := fun u _ _ _ r e m =>
  let ⟨_, _, _, r', a, b⟩ := h u; b e ((run_split r r' fun _ => stuck a).1 e m)
theorem Takes.stays {E : Cpu} (L : Inj p sym) (l : q.code.length ≤ p.code.length) (S : Sub q p G) (h : Takes p sym (fun i => G i ∧ H i) E) (k : Stays q sym H s)
    (a : Gets (envOf q sym) s fun s' es => Q s' ∧ Keeps may es) : E s may Q :=
  h s may Q fun u => let ⟨n, s', es, r, z⟩ := a u; ⟨n, s', es, (sub_run L S r).1, z, fun e m =>
    let ⟨i, x, a, b, c⟩ := (sub_run L S r).2 e m; let ⟨j, _, a', b', c'⟩ := k u n s' es r e m
    ⟨i, x, a, ⟨b, L j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 a').1 l) i (List.getElem?_eq_some_iff.1 a).1 (c'.symm.trans c) ▸ b'⟩, c⟩⟩

def moved (k far : Nat) (sym : Sym → W) : Sym → W
  | .code i => if k.testBit i then sym (.code i) else BitVec.ofNat 64 (far + i)
  | s => sym s
section
variable {k : Nat} (L : Inj p sym) (low : ∀ i < p.code.length, (sym (.code i)).toNat < 2 ^ 61) (len : p.code.length < 2 ^ 32)
include L low len
theorem moved_inj (hf : far = 2 ^ 62 ∨ far = 2 ^ 63) : Inj p (moved k far sym) := fun i hi j hj e => by
  have := low i hi; have := low j hj
  simp only [moved] at e
  split at e <;> split at e
  · exact L i hi j hj e
  all_goals have := congrArg BitVec.toNat e; rcases hf with rfl | rfl <;> simp only [BitVec.toNat_ofNat] at this <;> omega
omit L in
theorem moved_away {a : W} (w : a.toNat < 2 ^ 61) (out : ∀ i < p.code.length, a ≠ sym (.code i)) (hf : far = 2 ^ 62 ∨ far = 2 ^ 63) : ∀ i < p.code.length, a ≠ moved k far sym (.code i) := fun i hi e => by
  simp only [moved] at e
  split at e
  · exact out i hi e
  · have := congrArg BitVec.toNat e; rcases hf with rfl | rfl <;> simp only [BitVec.toNat_ofNat] at this <;> omega
theorem moved_agree : Agree k.testBit (moved k far sym) sym := ⟨fun _ g => if_pos g, fun _ => rfl⟩
theorem keeps_moved (C : closed k.testBit p = true) (h : run (envOf p (moved k (2 ^ 62) sym)) n u s = some (s', es)) (h1 : run (envOf p (moved k (2 ^ 63) sym)) n1 u s = some (t, es1))
    (w : t.rip.toNat < 2 ^ 61) (out : ∀ i < p.code.length, t.rip ≠ sym (.code i)) : run (envOf p sym) n u s = some (s', es) ∧ Inside p sym (k.testBit · = true) es :=
  keeps_to (sym0 := moved k (2 ^ 62) sym) (sym1 := moved k (2 ^ 63) sym) C L (moved_agree L low len) ⟨fun j g => (if_pos g).trans (if_pos g).symm, fun _ => rfl⟩ (moved_inj L low len (.inr rfl)) (fun i hi j hj e => by
    have := low j hj
    simp only [moved] at e
    split at e; · assumption
    split at e <;> have := congrArg BitVec.toNat e <;> simp only [BitVec.toNat_ofNat] at this <;> omega) h h1 (moved_away low len w out (.inl rfl))
end

/-! Code that names only places of K, but as the target of a jump, can be moved. -/

def portable (K : Nat → Bool) (len i : Nat) (μ : Micro) : Bool :=
  i + 1 < len && within K true { μ with next := .fall } && within (fun _ => true) false { μ with next := .jump (.src (.c 0)) } &&
  match μ.next with | .fall => true | .jump (.sym (.code j)) => j < len | .branch c (.sym (.code j)) => named K false c && j < len | _ => false
theorem named_both (a : named K true e = true) (b : named (fun _ => true) false e = true) : named K false e = true := by
  induction e with
  | next => cases b
  | op o a b c ia ib ic => simp only [named, Bool.and_eq_true] at *; exact ⟨⟨ia a.1.1 b.1.1, ib a.1.2 b.1.2⟩, ic a.2 b.2⟩
  | sel x _ ix => exact ix a b
  | sym s => cases s <;> exact a
  | src => rfl
theorem step_portable (A : Agree K sym sym') (h : portable K len i μ = true) (r : μ.step sym (sym (.code (i + 1))) u s = some (s', e)) (a : W) :
    ∃ j < len, s'.rip = sym (.code j) ∧ ∃ e', μ.step sym' (sym' (.code (i + 1))) u { s with rip := a } = some ({ s' with rip := sym' (.code j) }, e') := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  simp only [portable, within, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, -⟩, h0⟩ := h
  have ev (e) (h : named K false e = true) ld := eval_named (reg := s.reg) (ld := ld) (a := sym (.code (i + 1))) (a' := sym' (.code (i + 1))) (nx := false) A nofun e h
  have m (l : List E) (h : ∀ x ∈ l, named K true x = true) (k : ∀ x ∈ l, named (fun _ => true) false x = true) ld : l.map (E.eval sym _ s.reg ld) = l.map (E.eval sym' _ s.reg ld) :=
    List.map_congr_left fun x hx => ev x (named_both (h x hx) (k x hx)) ld
  have m' ld : sets.map (fun p => (p.1, E.eval sym _ s.reg ld p.2)) = sets.map fun p => (p.1, E.eval sym' _ s.reg ld p.2) := List.map_congr_left fun x hx => by rw [ev _ (named_both (h2 x hx) (k2 x hx))]
  unfold Micro.step at *
  obtain ⟨c, r⟩ := Option.ite_none_right_eq_some.1 r
  cases r
  cases acc
  case' none => simp only [m _ h3 k3, m _ h4 k4, m'] at c ⊢
  case' some x =>
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true] at h1 k1
    simp only [m _ h3 k3, m _ h4 k4, m', m _ h1.2 k1.2, ev _ (named_both h1.1 k1.1)] at c ⊢
  all_goals
    split at h0
    · exact ⟨_, hi, rfl, _, if_pos c⟩
    · exact ⟨_, of_decide_eq_true h0, rfl, _, if_pos c⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      simp only [ev _ h0.1, if_pos c]
      generalize E.eval sym' _ s.reg _ ‹E› = v
      by_cases z : v = 0
      · exact ⟨_, hi, if_pos z, _, by rw [if_pos z]⟩
      · exact ⟨_, h0.2, if_neg z, _, by rw [if_neg z]; rfl⟩
    · cases h0
def movable (K : Nat → Bool) (len : Nat) (q : Program) : Bool := q.code.zipIdx.all fun x => (sem x.1).all (portable K len x.2)
theorem move_run (L : Inj p sym) (L' : Inj p sym') (A : Agree K sym sym') (M : movable K p.code.length q = true) (S : Sub q p G) (hi : i < p.code.length) (e : s.rip = sym (.code i))
    (h : run (envOf q sym) n u s = some (s1, es)) : ∃ j < p.code.length, s1.rip = sym (.code j) ∧ ∃ es', run (envOf p sym') n u { s with rip := sym' (.code i) } = some ({ s1 with rip := sym' (.code j) }, es') := by
  induction n generalizing u s i es with
  | zero => cases h; exact ⟨i, hi, e, _, rfl⟩
  | succ n ih =>
    obtain ⟨s2, ev, _, a, b, rfl⟩ := run_succ h
    obtain ⟨i', x, μ, c, d, f, g⟩ := step_does a
    cases L _ hi _ (List.getElem?_eq_some_iff.1 ((S i' x c).resolve_left (by simp [f])).1).1 (e.symm.trans d)
    have := List.all_eq_true.1 M (x, i) (List.mem_zipIdx_iff_getElem?.2 c)
    simp only [f, Option.all_some] at this
    obtain ⟨j, hj, r, e', z⟩ := step_portable A this g (sym' (.code i))
    obtain ⟨k, hk, r', _, z'⟩ := ih hj r b
    have D : Does p sym' i (u 0) { s with rip := sym' (.code i) } _ := ⟨x, μ, ((S i x c).resolve_left (by simp [f])).1, rfl, f, z⟩
    exact ⟨k, hk, r', _, by simp only [run, D.step (env := envOf p sym') (envOf_loaded L'), z']; rfl⟩

/-! Code that does not read the register l leaves the same in it, whatever it held, once it has written it. -/

def Src.blind (l : Loc) : Src → Bool | .loc x => x != l | _ => true
def blindE (l : Loc) : E → Bool
  | .src s => Src.blind l s
  | .op _ a b c => blindE l a && blindE l b && blindE l c
  | .sel x alts => blindE l x && alts.all (Src.blind l)
  | _ => true
def blind (l : Loc) (μ : Micro) : Bool :=
  μ.acc.all (fun x => blindE l x.addr && x.store.all (blindE l)) && μ.sets.all (blindE l ·.2) && μ.leaks.all (blindE l) && μ.require.all (blindE l) &&
  match μ.next with | .fall => true | .jump t => blindE l t | .branch c t => blindE l c && blindE l t
def sets (l : Loc) (μ : Micro) : Bool := μ.sets.any (·.1 == l)
def But (l : Loc) (r r' : Loc → W) : Prop := ∀ x, x ≠ l → r x = r' x
theorem src_blind (h : But l r r') {s : Src} (b : Src.blind l s = true) : s.eval r ld = s.eval r' ld := by
  cases s <;> first | exact h _ (by simpa [Src.blind] using b) | rfl
theorem eval_blind (h : But l r r') (e : E) (b : blindE l e = true) : e.eval sym nx r ld = e.eval sym nx r' ld := by
  induction e with
  | src s => exact src_blind h b
  | op o a b c ia ib ic => simp only [blindE, Bool.and_eq_true] at b; simp only [E.eval, ia b.1.1, ib b.1.2, ic b.2]
  | sel x alts ix =>
    simp only [blindE, Bool.and_eq_true, List.all_eq_true] at b
    simp only [E.eval, ix b.1, List.getD_eq_getElem?_getD]
    cases q : alts[(x.eval sym nx r' ld).toNat]? with
    | none => rfl
    | some s => exact src_blind h (b.2 s (List.mem_of_getElem? q))
  | _ => rfl
theorem setAll_but (h : But l r r') (z : List (Loc × W)) : But l (setAll r z) (setAll r' z) ∧ (r l = r' l ∨ l ∈ z.map (·.1) → setAll r z l = setAll r' z l) := by
  induction z generalizing r r' with
  | nil => exact ⟨h, fun q => q.resolve_right nofun⟩
  | cons a z ih =>
    have := ih (r := fun x => if x = a.1 then a.2 else r x) (r' := fun x => if x = a.1 then a.2 else r' x) fun x hx => by simp only [h x hx]
    refine ⟨this.1, fun q => this.2 ?_⟩
    by_cases c : l = a.1
    · exact .inl (by simp [c])
    · exact q.imp (fun q => by simp [c, q]) fun q => by simpa [c] using q
theorem step_blind (h : But l s.reg r') (b : blind l μ = true) (a : μ.step sym nx u s = some (t, e)) :
    ∃ r, μ.step sym nx u { s with reg := r' } = some ({ t with reg := r }, e) ∧ But l t.reg r ∧ (s.reg l = r' l ∨ sets l μ = true → t.reg l = r l) := by
  obtain ⟨acc, st, undef, leaks, req, next⟩ := μ
  simp only [blind, Bool.and_eq_true, List.all_eq_true] at b
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h0⟩ := b
  have ev (e) (b : blindE l e = true) ld := (eval_blind (sym := sym) (nx := nx) (ld := ld) h e b).symm
  have m (z : List E) (h : ∀ x ∈ z, blindE l x = true) ld : z.map (E.eval sym nx r' ld) = z.map (E.eval sym nx s.reg ld) := List.map_congr_left fun x hx => ev x (h x hx) ld
  have m' ld : st.map (fun p => (p.1, E.eval sym nx r' ld p.2)) = st.map fun p => (p.1, E.eval sym nx s.reg ld p.2) := List.map_congr_left fun x hx => by rw [ev _ (h2 x hx)]
  unfold Micro.step at *
  obtain ⟨c, a⟩ := Option.ite_none_right_eq_some.1 a
  cases a
  cases acc
  case' none => simp only [m _ h3, m _ h4, m'] at c ⊢
  case' some x =>
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true] at h1
    simp only [m _ h3, m _ h4, m', m _ h1.2, ev _ h1.1] at c ⊢
  all_goals
    refine ⟨_, (if_pos c).trans ?_, (setAll_but h _).1, fun q => (setAll_but h _).2 (q.imp id fun q => ?_)⟩
    · cases next <;> simp only [Bool.and_eq_true] at h0 ⊢
      · rw [ev _ h0]
      · rw [ev _ h0.1, ev _ h0.2]
    · obtain ⟨x, hx, q⟩ := List.any_eq_true.1 q
      simp only [List.map_append, List.map_map, List.mem_append, List.mem_map]; exact .inl ⟨x, hx, eq_of_beq q⟩
def unread (l : Loc) (K K' : Nat → Bool) (p : Program) : Bool := p.code.zipIdx.all fun x => !K x.2 || (sem x.1).all fun μ => blind l μ && (K' x.2 || sets l μ)
theorem run_blind (L : Inj p sym) (U : unread l K K' p = true) (h : But l s.reg r') (a : run (envOf p sym) n u s = some (t, es)) (I : Inside p sym (K · = true) es) :
    ∃ r, run (envOf p sym) n u { s with reg := r' } = some ({ t with reg := r }, es) ∧ (s.reg l = r' l ∨ ¬ Inside p sym (K' · = true) es → t.reg l = r l) := by
  induction n generalizing u s r' es with
  | zero => cases a; exact ⟨r', rfl, fun q => q.resolve_right fun q => q nofun⟩
  | succ n ih =>
    obtain ⟨s1, e, es', x, y, rfl⟩ := run_succ a
    obtain ⟨i, D⟩ := step_does x
    have ⟨z, μ, c, d, f, g⟩ := D
    obtain ⟨j, _, c', k, e'⟩ := I e (.head _)
    cases L _ (List.getElem?_eq_some_iff.1 c).1 _ (List.getElem?_eq_some_iff.1 c').1 (D.rip.symm.trans e')
    have := List.all_eq_true.1 U (z, i) (List.mem_zipIdx_iff_getElem?.2 c)
    simp only [k, f, Bool.not_true, Bool.false_or, Option.all_some, Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨r1, w, b, q⟩ := step_blind h this.1 g
    obtain ⟨r, w', q'⟩ := ih b y fun e m => I e (.tail _ m)
    have D' : Does p sym i (u 0) { s with reg := r' } _ := ⟨z, μ, c, d, f, w⟩
    refine ⟨r, by simp only [run, D'.step (env := envOf p sym) (envOf_loaded L), w'], fun v => q' ?_⟩
    rcases v with v | v
    · exact .inl (q (.inl v))
    · rcases this.2 with k' | k'
      · exact .inr fun i' => v (List.forall_mem_cons.2 ⟨⟨i, z, c, k', e'⟩, i'⟩)
      · exact .inl (q (.inr k'))

def subOk (K : Nat → Bool) (q p : Program) : Bool := q.code.length ≤ p.code.length && (q.code.zip p.code).zipIdx.all fun x => (sem x.1.1).isNone || x.1.1 == x.1.2 && K x.2
theorem sub_of (h : subOk K q p = true) : Sub q p (K · = true) := fun i x hx => by
  simp only [subOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  have l : i < p.code.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hx).1 h.1
  exact (h.2 ((x, p.code[i]), i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨hx, List.getElem?_eq_getElem l⟩))).imp id fun a => ⟨by rw [show x = p.code[i] from a.1]; exact List.getElem?_eq_getElem l, a.2⟩
theorem sub_le (h : subOk K q p = true) : q.code.length ≤ p.code.length := by simp only [subOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
theorem Inj.sub (L : Inj p sym) (h : subOk K q p = true) : Inj q sym := fun i a j b => L i (Nat.lt_of_lt_of_le a (sub_le h)) j (Nat.lt_of_lt_of_le b (sub_le h))
theorem Takes.mono {E : Cpu} (h : Takes p sym G E) (g : ∀ i x, p.code[i]? = some x → G' i → G i) : Takes p sym G' E := fun s may Q a =>
  h s may Q fun u => let ⟨n, s', es, r, k, l⟩ := a u; ⟨n, s', es, r, k, fun e he => let ⟨i, x, a, b, c⟩ := l e he; ⟨i, x, a, g i x a b, c⟩⟩

/-- Searches -/
def bits (l : List Bool) : Nat := l.foldr (fun b n => 2 * n + b.toNat) 0
def kept (q p : Program) : Nat := bits ((q.code.zip p.code).map fun x => x.1 == x.2)
def reached (p : Program) (entry : Nat) : Nat := Id.run do
  let code := p.code.toArray
  let mut seen := Array.replicate (code.size + 1) false
  let mut todo := [entry]
  for _ in [0:4 * code.size] do
    let i :: r := todo | break
    todo := r
    if seen.getD i true then continue
    seen := seen.set! i true
    let some x := code[i]? | continue
    todo := (x.ops.filterMap fun | .label (.code j) | .mem { sym := some (.code j), .. } => some j | _ => none) ++ (if (sem x).all (within (fun _ => true) false) then [] else [i + 1]) ++ r
  return bits seen.toList
open Lean Meta Elab Term in
elab "number% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Nat); synthesizeSyntheticMVarsNoPostponing
  return mkRawNatLit (← unsafe evalExpr Nat (mkConst ``Nat) (← instantiateMVars e))

/-! Contracts -/

theorem safe_keeps {es : List Event} (h : ∀ e ∈ es, Event.Safe β rs e) : Keeps (bytes (Event.Safe β rs)) es := fun e he j hj => by
  obtain z | ⟨r, m, o, a, b, c, d⟩ := h e he
  · omega
  · exact .inr ⟨r, m, o + j, by omega, by dsimp only; omega, by simp only [c, addr, BitVec.ofNat_add, BitVec.add_assoc], d⟩
theorem is_bare {v : Val} : v.Is (bare env.sym) β x y w ↔ v.Is env β x y w := by cases v <;> rfl
theorem place_bare {e : Place × Val} : Place.Is (bare env.sym) β rs x y s e ↔ Place.Is env β rs x y s e := by
  obtain ⟨_ | _, v⟩ := e <;> simp only [Place.Is, is_bare]
theorem layout_bare (h : Layout (bare env.sym) p c β) : Layout env p c β := ⟨h.1, h.2, h.3, h.4⟩
theorem pre_bare {c : Contract} (h : c.Pre (bare env.sym) p β x s) : c.Pre env p β x s := ⟨h.1, h.2, fun e m => place_bare.1 (h.3 e m)⟩
theorem post_bare {c : Contract} (h : c.Post env p β x y s s') : c.Post (bare env.sym) p β x y s s' := ⟨is_bare.2 h.1, fun e m => place_bare.2 (h.2 e m), h.3, h.4⟩

theorem Carries1.valid {E : Cpu} (h : Carries1 env E) (v : Valid env p c f P) : ValidOn E env.sym p c f P := fun β x s L a b => let ⟨_, v⟩ := v
  h _ _ _ fun u => let ⟨n, s', r, k, l⟩ := v β x s u (layout_bare L) (pre_bare a) b; ⟨n, s', _, r, post_bare k, safe_keeps l⟩
theorem ValidOn.data {E : Cpu} {p : Program} (h : ValidOn E sym { p with code := l } c f P) : ValidOn E sym p c f P := fun β x s L a b =>
  (fun (h : E s _ _) => by
    have : Contract.Post (bare sym) { p with code := l } c β x (f x) s = c.Post (bare sym) p β x (f x) s := funext fun _ => propext ⟨fun k => ⟨k.1, k.2, k.3, k.4⟩, fun k => ⟨k.1, k.2, k.3, k.4⟩⟩
    exact this ▸ h) (h β x s ⟨L.1, L.2, L.3, L.4⟩ ⟨a.1, a.2, a.3⟩ b)

end Compose
