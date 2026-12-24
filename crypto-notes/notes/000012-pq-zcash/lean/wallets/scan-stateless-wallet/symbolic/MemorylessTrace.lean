/-! The memory lemma in deterministic trace form, with a caching wallet as instance.
Disk = cache C (private, keyed) and advice A (public, keyless). -/
namespace MemorylessTrace
set_option autoImplicit false

/-- A session with RAM: single reads, single writes, messages out, replies in. -/
inductive Prog (C M R : Type) : Type
  | done
  | read (k : C → Prog C M R)
  | write (f : C → C) (k : Prog C M R)
  | send (m : M) (k : Prog C M R)
  | recv (k : R → Prog C M R)

/-- A diskless session. -/
inductive SProg (M R : Type) : Type
  | done
  | send (m : M) (k : SProg M R)
  | recv (k : R → SProg M R)

variable {C A M R K Q Co : Type}

/-- Every write keeps Inv on ANY Inv-disk; every read may meet ANY Inv-disk; messages are equal. -/
inductive Ref (Inv : C → Prop) : Prog C M R → SProg M R → Prop
  | done : Ref Inv .done .done
  | read {k s} : (∀ c, Inv c → Ref Inv (k c) s) → Ref Inv (.read k) s
  | write {f k s} : (∀ c, Inv c → Inv (f c)) → Ref Inv k s → Ref Inv (.write f k) s
  | send {m k s} : Ref Inv k s → Ref Inv (.send m k) (.send m s)
  | recv {k s} : (∀ r, Ref Inv (k r) (s r)) → Ref Inv (.recv k) (.recv s)

/-- host = (account, machine) -/
abbrev Host := Nat × Nat

def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

/-- Operations of G+. install h n m puts the n-th cache and the m-th advice ever written under h's account (empty if
out of range; the two need not match) on h: Restore, Clone, Rollback, torn disks. Crash = ticks then kill.
start with wipe = true is Restore followed by start. ci names the coins (E may repeat it). fork = RAM snapshot. -/
inductive Op (Q R : Type)
  | start (sid : Nat) (h : Host) (q : Q) (ci : Nat) (wipe : Bool)
  | tick (sid : Nat)
  | step (sid : Nat) (r : R)
  | kill (sid : Nat)
  | fork (sid sid' j : Nat)
  | install (h : Host) (n m : Nat)

/-- Operations of G[S]: no host, no disk. -/
inductive SOp (Q R A : Type)
  | start (sid acct : Nat) (q : Q) (a : A) (ci : Nat)
  | step (sid : Nat) (r : R)
  | kill (sid : Nat)
  | fork (sid sid' : Nat)
  | nop

/-- The keyless part of the world. -/
structure Pub (A Q : Type) where
  adv : Host → A
  ahist : Nat → List A
  host : Nat → Host
  req : Nat → Option Q

/-- empty advice and the public update map -/
structure Adv (A Q M : Type) where
  a0 : A
  up : A → Option Q → M → A

def Pub.init (U : Adv A Q M) : Pub A Q := ⟨fun _ => U.a0, fun _ => [], fun _ => (0, 0), fun _ => none⟩

def pstep (U : Adv A Q M) (p : Pub A Q) : Op Q R → Option M → Pub A Q
  | .start s h q _ w, _ => { p with host := upd p.host s h, req := upd p.req s (some q),
                                    adv := upd p.adv h (if w then U.a0 else p.adv h) }
  | .step s _, some m =>
      { p with adv := upd p.adv (p.host s) (U.up (p.adv (p.host s)) (p.req s) m),
               ahist := upd p.ahist (p.host s).1 (U.up (p.adv (p.host s)) (p.req s) m :: p.ahist (p.host s).1) }
  | .step _ _, none => p
  | .fork s s' j, _ => { p with host := upd p.host s' ((p.host s).1, j), req := upd p.req s' (p.req s) }
  | .install h _ m, _ => { p with adv := upd p.adv h ((p.ahist h.1).getD m U.a0) }
  | .tick _, _ => p
  | .kill _, _ => p

structure Res (C M R : Type) where
  o : Option M
  p : Prog C M R
  c : C
  l : List C

/-- one disk access, if that is the next action -/
def tick : Prog C M R → C → List C → Res C M R
  | .read k, c, l => ⟨none, k c, c, l⟩
  | .write f k, c, l => ⟨none, k, f c, f c :: l⟩
  | .done, c, l => ⟨none, .done, c, l⟩
  | .send m k, c, l => ⟨none, .send m k, c, l⟩
  | .recv k, c, l => ⟨none, .recv k, c, l⟩

/-- run through the next message or reply -/
def go : Prog C M R → R → C → List C → Res C M R
  | .read k, r, c, l => go (k c) r c l
  | .write f k, r, c, l => go k r (f c) (f c :: l)
  | .done, _, c, l => ⟨none, .done, c, l⟩
  | .send m k, _, c, l => ⟨some m, k, c, l⟩
  | .recv k, r, c, l => ⟨none, k r, c, l⟩

def sgo : SProg M R → R → Option M × SProg M R
  | .done, _ => (none, .done)
  | .send m k, _ => (some m, k)
  | .recv k, r => (none, k r)

structure W (C A M R Q : Type) where
  cur : Host → C
  hist : Nat → List C
  ses : Nat → Prog C M R
  pub : Pub A Q
  out : List (Option M)

structure SW (M R : Type) where
  ses : Nat → SProg M R
  out : List (Option M)

def W.put (U : Adv A Q M) (w : W C A M R Q) (op : Op Q R) (s : Nat) (x : Res C M R) : W C A M R Q :=
  ⟨upd w.cur (w.pub.host s) x.c, upd w.hist (w.pub.host s).1 x.l, upd w.ses s x.p, pstep U w.pub op x.o, x.o :: w.out⟩

def wstep (U : Adv A Q M) (c0 : C) (P : K → Q → A → Co → Prog C M R) (key : Nat → K) (coin : Nat → Co)
    (w : W C A M R Q) : Op Q R → W C A M R Q
  | .start s h q ci wp =>
      ⟨upd w.cur h (if wp then c0 else w.cur h), w.hist,
       upd w.ses s (P (key h.1) q (if wp then U.a0 else w.pub.adv h) (coin ci)),
       pstep U w.pub (.start s h q ci wp : Op Q R) none, none :: w.out⟩
  | .tick s => w.put U (.tick s) s (tick (w.ses s) (w.cur (w.pub.host s)) (w.hist (w.pub.host s).1))
  | .step s r => w.put U (.step s r) s (go (w.ses s) r (w.cur (w.pub.host s)) (w.hist (w.pub.host s).1))
  | .kill s => ⟨w.cur, w.hist, upd w.ses s .done, w.pub, none :: w.out⟩
  | .fork s s' j => ⟨w.cur, w.hist, upd w.ses s' (w.ses s), pstep U w.pub (.fork s s' j : Op Q R) none, none :: w.out⟩
  | .install h n m => ⟨upd w.cur h ((w.hist h.1).getD n c0), w.hist, w.ses,
       pstep U w.pub (.install h n m : Op Q R) none, none :: w.out⟩

def sstep (S : K → Q → A → Co → SProg M R) (key : Nat → K) (coin : Nat → Co) (v : SW M R) : SOp Q R A → SW M R
  | .start s a q ad ci => ⟨upd v.ses s (S (key a) q ad (coin ci)), none :: v.out⟩
  | .step s r => ⟨upd v.ses s (sgo (v.ses s) r).2, (sgo (v.ses s) r).1 :: v.out⟩
  | .kill s => ⟨upd v.ses s .done, none :: v.out⟩
  | .fork s s' => ⟨upd v.ses s' (v.ses s), none :: v.out⟩
  | .nop => ⟨v.ses, none :: v.out⟩

/-- G+[P]: the environment is adaptive (it sees every output so far, one per operation). -/
def run (U : Adv A Q M) (c0 : C) (P : K → Q → A → Co → Prog C M R) (key : Nat → K) (coin : Nat → Co)
    (E : List (Option M) → Op Q R) : Nat → W C A M R Q
  | 0 => ⟨fun _ => c0, fun _ => [], fun _ => .done, Pub.init U, []⟩
  | n+1 => wstep U c0 P key coin (run U c0 P key coin E n) (E (run U c0 P key coin E n).out)

/-- G[S] -/
def srun (S : K → Q → A → Co → SProg M R) (key : Nat → K) (coin : Nat → Co)
    (E : List (Option M) → SOp Q R A) : Nat → SW M R
  | 0 => ⟨fun _ => .done, []⟩
  | n+1 => sstep S key coin (srun S key coin E n) (E (srun S key coin E n).out)

/-- The advice table that E' keeps, from E and the outputs alone. -/
def pubOf (U : Adv A Q M) (E : List (Option M) → Op Q R) : List (Option M) → Pub A Q
  | [] => Pub.init U
  | o :: os => pstep U (pubOf U E os) (E os) o

def tr (U : Adv A Q M) (p : Pub A Q) : Op Q R → SOp Q R A
  | .start s h q ci w => .start s h.1 q (if w then U.a0 else p.adv h) ci
  | .tick _ => .nop
  | .step s r => .step s r
  | .kill s => .kill s
  | .fork s s' _ => .fork s s'
  | .install _ _ _ => .nop

/-- E': a function of E and the public update map only (no key, coins, cache type, P or S). -/
def sim (U : Adv A Q M) (E : List (Option M) → Op Q R) : List (Option M) → SOp Q R A :=
  fun os => tr U (pubOf U E os) (E os)

theorem tick_ok {Inv : C → Prop} {p : Prog C M R} {s} (h : Ref Inv p s) {c l} (hc : Inv c) (hl : ∀ x ∈ l, Inv x) :
    (tick p c l).o = none ∧ Ref Inv (tick p c l).p s ∧ Inv (tick p c l).c ∧ ∀ x ∈ (tick p c l).l, Inv x := by
  cases h with
  | done => exact ⟨rfl, .done, hc, hl⟩
  | read h => exact ⟨rfl, h c hc, hc, hl⟩
  | write hf h =>
    refine ⟨rfl, h, hf c hc, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact hf c hc
    · exact hl x e
  | send h => exact ⟨rfl, .send h, hc, hl⟩
  | recv h => exact ⟨rfl, .recv h, hc, hl⟩

theorem go_ok {Inv : C → Prop} {p : Prog C M R} {s} (h : Ref Inv p s) (r : R) : ∀ {c l}, Inv c → (∀ x ∈ l, Inv x) →
    (go p r c l).o = (sgo s r).1 ∧ Ref Inv (go p r c l).p (sgo s r).2 ∧ Inv (go p r c l).c ∧
      ∀ x ∈ (go p r c l).l, Inv x := by
  induction h with
  | done => intro c l hc hl; exact ⟨rfl, .done, hc, hl⟩
  | read _ ih => intro c l hc hl; exact ih c hc hc hl
  | write hf _ ih =>
    intro c l hc hl
    refine ih (hf c hc) (fun x hx => ?_)
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact hf c hc
    · exact hl x e
  | send h _ => intro c l hc hl; exact ⟨rfl, h, hc, hl⟩
  | recv h _ => intro c l hc hl; exact ⟨rfl, h r, hc, hl⟩

theorem getD_ok {Inv : C → Prop} {c0 : C} (h0 : Inv c0) : ∀ (l : List C) (n : Nat), (∀ x ∈ l, Inv x) → Inv (l.getD n c0)
  | [], _, _ => h0
  | a :: _, 0, h => h a (List.mem_cons_self ..)
  | _ :: t, n+1, h => getD_ok h0 t n (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem upd_all {α β : Type} [DecidableEq α] {T : α → β → Prop} {f : α → β} {a : α} {b : β}
    (hf : ∀ x, T x (f x)) (hb : T a b) : ∀ x, T x (upd f a b x) := by
  intro x; unfold upd; split
  · next e => rw [e]; exact hb
  · exact hf x

structure Rel (I : Nat → C → Prop) (U : Adv A Q M) (E : List (Option M) → Op Q R)
    (w : W C A M R Q) (v : SW M R) : Prop where
  cur : ∀ h, I h.1 (w.cur h)
  hist : ∀ a, ∀ x ∈ w.hist a, I a x
  ses : ∀ s, Ref (I (w.pub.host s).1) (w.ses s) (v.ses s)
  pub : w.pub = pubOf U E w.out
  out : w.out = v.out

theorem pstep_host (U : Adv A Q M) (p : Pub A Q) (s : Nat) (r : R) (o : Option M) :
    (pstep U p (.step s r) o).host = p.host := by cases o <;> rfl

theorem step_rel {Inv : K → C → Prop} {U : Adv A Q M} {c0 : C} {P : K → Q → A → Co → Prog C M R}
    {S : K → Q → A → Co → SProg M R} {key : Nat → K} {coin : Nat → Co} {E : List (Option M) → Op Q R}
    (i0 : ∀ a, Inv (key a) c0)
    {w : W C A M R Q} {v : SW M R} (h : Rel (fun a => Inv (key a)) U E w v)
    (hRef : ∀ s g q ci wp, E w.out = .start s g q ci wp → ∀ ad, Ref (Inv (key g.1)) (P (key g.1) q ad (coin ci)) (S (key g.1) q ad (coin ci))) :
    Rel (fun a => Inv (key a)) U E (wstep U c0 P key coin w (E w.out)) (sstep S key coin v (sim U E v.out)) := by
  obtain ⟨hc, hh, hs, hp, ho⟩ := h
  rw [← ho]; unfold sim; rw [← hp]
  cases e : E w.out with
  | start s h q ci wp =>
    refine ⟨?_, hh, ?_, ?_, ?_⟩
    · refine upd_all (T := fun (h : Host) c => Inv (key h.1) c) hc ?_
      cases wp
      · exact hc h
      · exact i0 _
    · intro x
      by_cases ex : x = s
      · simp only [wstep, sstep, tr, pstep, upd, ex, ite_true]; exact hRef _ _ _ _ _ e _
      · simp only [wstep, sstep, tr, pstep, upd, ex, ite_false]; exact hs x
    · simp only [wstep, pubOf, e, ← hp]
    · simp only [wstep, sstep, tr, ho]
  | tick s =>
    obtain ⟨a, b, c, d⟩ := tick_ok (hs s) (hc (w.pub.host s)) (hh _)
    refine ⟨upd_all (T := fun (h : Host) c => Inv (key h.1) c) hc c,
      upd_all (T := fun a (l : List C) => ∀ x ∈ l, Inv (key a) x) hh d, ?_, ?_, ?_⟩
    · exact upd_all (T := fun x p => Ref (Inv (key (w.pub.host x).1)) p (v.ses x)) hs b
    · simp only [wstep, W.put, pubOf, e, ← hp]
    · simp only [wstep, W.put, sstep, tr, ho, a]
  | step s r =>
    obtain ⟨a, b, c, d⟩ := go_ok (hs s) r (hc (w.pub.host s)) (hh _)
    refine ⟨upd_all (T := fun (h : Host) c => Inv (key h.1) c) hc c,
      upd_all (T := fun a (l : List C) => ∀ x ∈ l, Inv (key a) x) hh d, ?_, ?_, ?_⟩
    · intro x
      by_cases ex : x = s
      · simp only [wstep, W.put, sstep, tr, pstep_host, upd, ex, ite_true]; exact b
      · simp only [wstep, W.put, sstep, tr, pstep_host, upd, ex, ite_false]; exact hs x
    · simp only [wstep, W.put, pubOf, e, ← hp]
    · simp only [wstep, W.put, sstep, tr, ho, a]
  | kill s =>
    refine ⟨hc, hh, ?_, ?_, ?_⟩
    · intro x
      by_cases ex : x = s
      · simp only [wstep, sstep, tr, upd, ex, ite_true]; exact .done
      · simp only [wstep, sstep, tr, upd, ex, ite_false]; exact hs x
    · simp only [wstep, pubOf, e, ← hp, pstep]
    · simp only [wstep, sstep, tr, ho]
  | fork s s' j =>
    refine ⟨hc, hh, ?_, ?_, ?_⟩
    · intro x
      by_cases ex : x = s'
      · simp only [wstep, sstep, tr, pstep, upd, ex, ite_true]; exact hs s
      · simp only [wstep, sstep, tr, pstep, upd, ex, ite_false]; exact hs x
    · simp only [wstep, pubOf, e, ← hp]
    · simp only [wstep, sstep, tr, ho]
  | install h n m =>
    refine ⟨upd_all (T := fun (h : Host) c => Inv (key h.1) c) hc (getD_ok (i0 _) _ _ (hh _)), hh, hs, ?_, ?_⟩
    · simp only [wstep, pubOf, e, ← hp]
    · simp only [wstep, sstep, tr, ho]

/-- every request that E makes in the first n operations of this run is in Ok -/
def Fed (Ok : Q → Prop) (U : Adv A Q M) (c0 : C) (P : K → Q → A → Co → Prog C M R) (key : Nat → K) (coin : Nat → Co)
    (E : List (Option M) → Op Q R) (n : Nat) : Prop :=
  ∀ k, k < n → ∀ s g q ci wp, E (run U c0 P key coin E k).out = .start s g q ci wp → Ok q
/-- Memory lemma, refinement. Inv is a predicate of key and cache alone. The hypotheses are asked only for the keys, coins and
requests in play. -/
theorem refine_trace_on (Ok : Q → Prop) (U : Adv A Q M) (E : List (Option M) → Op Q R) (Inv : K → C → Prop) (c0 : C)
    (P : K → Q → A → Co → Prog C M R) (S : K → Q → A → Co → SProg M R) (key : Nat → K) (coin : Nat → Co)
    (i0 : ∀ a, Inv (key a) c0)
    (hRef : ∀ a q ad ci, Ok q → Ref (Inv (key a)) (P (key a) q ad (coin ci)) (S (key a) q ad (coin ci))) (n : Nat)
    (fed : Fed Ok U c0 P key coin E n) : (run U c0 P key coin E n).out = (srun S key coin (sim U E) n).out := by
  have : Rel (fun a => Inv (key a)) U E (run U c0 P key coin E n) (srun S key coin (sim U E) n) := by
    induction n with
    | zero => exact ⟨fun _ => i0 _, fun _ _ h => absurd h List.not_mem_nil, fun _ => .done, rfl, rfl⟩
    | succ k ih =>
      exact step_rel (P := P) (S := S) (coin := coin) i0 (ih fun j h => fed j (Nat.lt_succ_of_lt h))
        fun _ _ _ _ _ e _ => hRef _ _ _ _ (fed k (Nat.lt_succ_self k) _ _ _ _ _ e)
  exact this.out
theorem refine_trace (U : Adv A Q M) (E : List (Option M) → Op Q R) (Inv : K → C → Prop) (c0 : C)
    (P : K → Q → A → Co → Prog C M R) (S : K → Q → A → Co → SProg M R) (key : Nat → K) (coin : Nat → Co)
    (i0 : ∀ a, Inv (key a) c0)
    (hRef : ∀ a q ad ci, Ref (Inv (key a)) (P (key a) q ad (coin ci)) (S (key a) q ad (coin ci))) (n : Nat) :
    (run U c0 P key coin E n).out = (srun S key coin (sim U E) n).out :=
  refine_trace_on (fun _ => True) U E Inv c0 P S key coin i0 (fun _ _ _ _ _ => hRef ..) n fun _ _ _ _ _ _ _ _ => trivial

/-! Second part of the memory lemma: the amnesiac -/
def amn : Prog C M R → C → SProg M R
  | .done, _ => .done
  | .read k, c => amn (k c) c
  | .write f k, c => amn k (f c)
  | .send m k, c => .send m (amn k c)
  | .recv k, c => .recv (fun r => amn (k r) c)

/-- P0: empty cache and empty advice at each call -/
def P0 (U : Adv A Q M) (c0 : C) (P : K → Q → A → Co → Prog C M R) : K → Q → A → Co → SProg M R :=
  fun k q _ z => amn (P k q U.a0 z) c0

def lift : SOp Q R A → Op Q R
  | .start s a q _ ci => .start s (a, s + 1) q ci true
  | .step s r => .step s r
  | .kill s => .kill s
  | .fork _ _ => .install (0, 0) 0 0
  | .nop => .install (0, 0) 0 0

theorem go_amn (p : Prog C M R) (r : R) : ∀ c l,
    (go p r c l).o = (sgo (amn p c) r).1 ∧ amn (go p r c l).p (go p r c l).c = (sgo (amn p c) r).2 := by
  induction p with
  | done => intro c l; exact ⟨rfl, rfl⟩
  | read k ih => intro c l; exact ih c c l
  | write f k ih => intro c l; exact ih _ _
  | send m k _ => intro c l; exact ⟨rfl, rfl⟩
  | recv k _ => intro c l; exact ⟨rfl, rfl⟩

def RelB (w : W C A M R Q) (v : SW M R) : Prop :=
  (∀ s, (w.ses s = .done ∨ (w.pub.host s).2 = s + 1) ∧ v.ses s = amn (w.ses s) (w.cur (w.pub.host s))) ∧ w.out = v.out

theorem amn_other {w : W C A M R Q} {x : Nat} (h : w.ses x = .done ∨ (w.pub.host x).2 = x + 1) (g : Host) (c : C)
    (hg : g.2 ≠ x + 1) : amn (w.ses x) (upd w.cur g c (w.pub.host x)) = amn (w.ses x) (w.cur (w.pub.host x)) := by
  rcases h with h | h
  · rw [h]; rfl
  · have : w.pub.host x ≠ g := fun e => hg (e ▸ h)
    simp only [upd, this, ite_false]

/-- Memory lemma, converse. For ANY P (no invariant): every trace of the amnesiac P0 in the diskless game (no RAM fork) is a trace of P in the game with disk operations. -/
theorem amnesiac_trace (U : Adv A Q M) (c0 : C) (P : K → Q → A → Co → Prog C M R) (key : Nat → K) (coin : Nat → Co)
    (E : List (Option M) → SOp Q R A) (nf : ∀ os s s', E os ≠ .fork s s') (n : Nat) :
    (run U c0 P key coin (fun os => lift (E os)) n).out = (srun (P0 U c0 P) key coin E n).out := by
  have : RelB (run U c0 P key coin (fun os => lift (E os)) n) (srun (P0 U c0 P) key coin E n) := by
    induction n with
    | zero => exact ⟨fun _ => ⟨.inl rfl, rfl⟩, rfl⟩
    | succ k ih =>
      simp only [run, srun]
      generalize run U c0 P key coin (fun os => lift (E os)) k = w at ih
      generalize srun (P0 U c0 P) key coin E k = v at ih
      obtain ⟨hs, ho⟩ := ih
      rw [← ho]
      cases e : E w.out with
      | start s a q ad ci =>
        refine ⟨fun x => ?_, by simp only [lift, wstep, sstep, ho]⟩
        by_cases ex : x = s
        · simp [lift, wstep, sstep, pstep, upd, ex, P0]
        · have := amn_other (hs x).1 (a, s + 1) c0 (by simp; omega)
          simp only [upd] at this
          simp only [lift, wstep, sstep, pstep, upd, ex, ite_false, ite_true, this]
          exact hs x
      | step s r =>
        have g := go_amn (w.ses s) r (w.cur (w.pub.host s)) (w.hist (w.pub.host s).1)
        refine ⟨fun x => ?_, by simp only [lift, wstep, W.put, sstep, ho, g.1, (hs s).2]⟩
        by_cases ex : x = s
        · simp only [lift, wstep, W.put, sstep, pstep_host, upd, ex, ite_true, g.2, (hs s).2, and_true]
          rcases (hs s).1 with h | h
          · left; rw [h]; rfl
          · exact .inr h
        · simp only [lift, wstep, W.put, sstep, pstep_host]
          have e1 : ∀ {β : Type} (f : Nat → β) (b : β), upd f s b x = f x := fun f b => by simp only [upd, ex, ite_false]
          rw [e1, e1]
          refine ⟨(hs x).1, ?_⟩
          rcases (hs s).1 with h | h
          · rw [h, (hs x).2]; simp only [go, upd]; split
            · next e2 => rw [e2]
            · rfl
          · rw [amn_other (hs x).1 _ _ (by rw [h]; omega)]; exact (hs x).2
      | kill s =>
        refine ⟨fun x => ?_, by simp only [lift, wstep, sstep, ho]⟩
        by_cases ex : x = s
        · simp [lift, wstep, sstep, upd, ex, amn]
        · simp only [lift, wstep, sstep, upd, ex, ite_false]; exact hs x
      | fork s s' => exact absurd e (nf _ _ _)
      | nop =>
        refine ⟨fun x => ?_, by simp only [lift, wstep, sstep, ho]⟩
        simp only [lift, wstep, sstep, pstep]
        rw [amn_other (hs x).1 _ _ (by simp)]; exact hs x
  exact this.2

/-! The cache: records (checksum ok, block hash, f(keys, chain to that block)), used only if the block is in C. -/
section Cache
variable {B BH St Rq : Type} [DecidableEq BH]

structure Rec (BH St : Type) where
  ok : Bool
  bh : BH
  st : St

def emb : SProg M R → Prog C M R
  | .done => .done
  | .send m k => .send m (emb k)
  | .recv k => .recv (fun r => emb (k r))

theorem emb_ref (Inv : C → Prop) (s : SProg M R) : Ref Inv (emb s) s := by
  induction s with
  | done => exact .done
  | send m k ih => exact .send ih
  | recv k ih => exact .recv ih

/-- look for the longest prefix of ch, of length at most n, that has a good record; scan the rest -/
def resume (chk : Bool) (H : List B → BH) (f : St → B → St) (s0 : St) (c : List (Rec BH St)) (ch : List B) : Nat → St
  | 0 => ch.foldl f s0
  | n+1 => match c.find? (fun r => (r.ok || !chk) && decide (r.bh = H (ch.take (n+1)))) with
    | some r => (ch.drop (n+1)).foldl f r.st
    | none => resume chk H f s0 c ch n

/-- G is a set of chains, closed under prefixes, on which the block hash does not collide -/
structure Clean (G : List B → Prop) (H : List B → BH) : Prop where
  take : ∀ x n, G x → G (x.take n)
  inj : ∀ x y, G x → G y → H x = H y → x = y
def CInv (G : List B → Prop) (H : List B → BH) (f : St → B → St) (s0 : St) (c : List (Rec BH St)) : Prop :=
  ∀ r ∈ c, r.ok = true → ∃ ch, G ch ∧ r.bh = H ch ∧ r.st = ch.foldl f s0

theorem resume_ok {G} {H : List B → BH} (hH : Clean G H) {f : St → B → St} {s0 : St} {c}
    (hc : CInv G H f s0 c) {ch : List B} (hq : G ch) (n : Nat) : resume true H f s0 c ch n = ch.foldl f s0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold resume; split
    · next r e =>
      have a := List.find?_some e
      simp at a
      obtain ⟨ch', h0, h1, h2⟩ := hc r (List.mem_of_find?_eq_some e) a.1
      have : ch' = ch.take (n+1) := hH.inj _ _ h0 (hH.take _ _ hq) (h1.symm.trans a.2)
      rw [h2, this, ← List.foldl_append, List.take_append_drop]
    · exact ih

/-- read, resume, write a torn record (right block hash, junk state, bad checksum), write the record, evict, act -/
def cacheP (chk : Bool) (H : List B → BH) (f : K → St → B → St) (s0 junk : St) (keep : Nat)
    (g : K → St → List B × Rq → A → Co → SProg M R) :
    K → List B × Rq → A → Co → Prog (List (Rec BH St)) M R := fun k q a z =>
  .read fun c =>
    .write (fun d => ⟨false, H q.1, junk⟩ :: d) <|
    .write (fun d => ⟨true, H q.1, resume chk H (f k) s0 c q.1 q.1.length⟩ :: d) <|
    .write (fun d => d.take keep) <|
    emb (g k (resume chk H (f k) s0 c q.1 q.1.length) q a z)

def cacheS (f : K → St → B → St) (s0 : St) (g : K → St → List B × Rq → A → Co → SProg M R) :
    K → List B × Rq → A → Co → SProg M R := fun k q a z => g k (q.1.foldl (f k) s0) q a z

theorem cache_ref {G} {H : List B → BH} (hH : Clean G H) (f : K → St → B → St) (s0 junk : St) (keep : Nat)
    (g : K → St → List B × Rq → A → Co → SProg M R) (k q a z) (hq : G q.1) :
    Ref (CInv G H (f k) s0) (cacheP true H f s0 junk keep g k q a z) (cacheS f s0 g k q a z) := by
  refine .read fun c hc => ?_
  rw [resume_ok hH hc hq]
  refine .write (fun d hd r hr ok => ?_) (.write (fun d hd r hr ok => ?_) (.write (fun d hd r hr ok => ?_) (emb_ref _ _)))
  · rcases List.mem_cons.mp hr with e | e
    · rw [e] at ok; cases ok
    · exact hd r e ok
  · rcases List.mem_cons.mp hr with e | e
    · rw [e]; exact ⟨_, hq, rfl, rfl⟩
    · exact hd r e ok
  · exact hd r (List.mem_of_mem_take hr) ok

/-- The caching wallet under all disk oracles, on any requested chains (reorgs, stale views) from a prefix-closed set G on which block hashes do not collide, equals scan-from-genesis. -/
theorem cache_memoryless {G} {H : List B → BH} (hH : Clean G H) (f : K → St → B → St) (s0 junk : St) (keep : Nat)
    (g : K → St → List B × Rq → A → Co → SProg M R) (U : Adv A (List B × Rq) M) (E) (key : Nat → K)
    (coin : Nat → Co) (n : Nat) (fed : Fed (G ·.1) U [] (cacheP true H f s0 junk keep g) key coin E n) :
    (run U [] (cacheP true H f s0 junk keep g) key coin E n).out = (srun (cacheS f s0 g) key coin (sim U E) n).out :=
  refine_trace_on _ U E (fun k => CInv G H (f k) s0) [] _ _ key coin (fun _ _ h => absurd h List.not_mem_nil)
    (fun _ _ _ _ => cache_ref hH _ _ _ _ _ _ _ _ _) n fed
end Cache

/-! Sanity and negative examples -/
section Ex
def script {Q : Type} (l : List (Op Q Unit)) : List (Option Nat) → Op Q Unit := fun os => l.getD os.length (.kill 0)
def U0 {Q : Type} : Adv Unit Q Nat := ⟨(), fun _ _ _ => ()⟩
def sent {C Q : Type} (c0 : C) (P : Unit → Q → Unit → Nat → Prog C Nat Unit) (l : List (Op Q Unit)) : List Nat :=
  ((run U0 c0 P (fun _ => ()) id (script l) l.length).out.filterMap id).reverse
def Refines {C Q : Type} (c0 : C) (P : Unit → Q → Unit → Nat → Prog C Nat Unit) : Prop :=
  ∃ (Inv : C → Prop) (S : Unit → Q → Unit → Nat → SProg Nat Unit), Inv c0 ∧ ∀ q z, Ref Inv (P () q () z) (S () q () z)

/-- a refining P sends the same under two environments with the same simulation -/
theorem same_of_sim {C Q : Type} {c0 : C} {P : Unit → Q → Unit → Nat → Prog C Nat Unit} (h : Refines c0 P)
    (l l' : List (Op Q Unit)) (hl : l.length = l'.length) (e : sim U0 (script l) = sim U0 (script l')) :
    sent c0 P l = sent c0 P l' := by
  obtain ⟨Inv, S, h0, h⟩ := h
  unfold sent
  rw [refine_trace U0 _ (fun _ => Inv) c0 P S _ id (fun _ => h0) (fun _ q _ ci => h q ci),
    refine_trace U0 _ (fun _ => Inv) c0 P S _ id (fun _ => h0) (fun _ q _ ci => h q ci), e, hl]

/-- two sessions on one host, t = an operation in the first, w = Restore before the second -/
def two {Q : Type} (q q' : Q) (t : Op Q Unit) (w : Bool) : List (Op Q Unit) :=
  [.start 0 (0,0) q 0 false, t, t, .start 1 (0,0) q' 1 w, .step 1 ()]

theorem two_sim {Q : Type} (q q' : Q) (t : Op Q Unit) :
    sim U0 (script (two q q' t false)) = sim U0 (script (two q q' t true)) := by
  funext os
  have hp : ∀ (p p' : Pub Unit Q) (o : Op Q Unit), tr U0 p o = tr U0 p' o := fun p p' o => by cases o <;> rfl
  unfold sim
  rw [hp _ (pubOf U0 (script (two q q' t true)) os)]
  unfold script
  generalize os.length = n
  match n with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem no_ref {C Q : Type} {c0 : C} {P : Unit → Q → Unit → Nat → Prog C Nat Unit} (q q' : Q) (t : Op Q Unit)
    (h : sent c0 P (two q q' t false) ≠ sent c0 P (two q q' t true)) : ¬ Refines c0 P :=
  fun r => h (same_of_sim r _ _ rfl (two_sim q q' t))

/-- a wallet that keeps a counter: its invariant "n exceeds every n used" names history -/
def ctr : Unit → Unit → Unit → Nat → Prog Nat Nat Unit := fun _ _ _ _ =>
  .read fun n => .write (fun _ => n + 1) (.send n .done)
example : sent 0 ctr (two () () (.step 0 ()) false) = [0, 1] := by decide
theorem ctr_restore_repeats : sent 0 ctr (two () () (.step 0 ()) true) = [0, 0] := by decide
theorem ctr_rollback_repeats : sent 0 ctr [.start 0 (0,0) () 0 false, .step 0 (), .start 1 (0,0) () 1 false, .step 1 (),
    .install (0,0) 1 0, .start 2 (0,0) () 2 false, .step 2 ()] = [0, 1, 1] := by decide
theorem ctr_clone_repeats : sent 0 ctr [.start 0 (0,0) () 0 false, .step 0 (), .install (0,1) 0 0,
    .start 1 (0,0) () 1 false, .start 2 (0,1) () 2 false, .step 1 (), .step 2 ()] = [0, 1, 1] := by decide
theorem ctr_no_ref : ¬ Refines 0 ctr := no_ref () () (.step 0 ()) (by decide)

/-- stored coins -/
def sto : Unit → Unit → Unit → Nat → Prog (Option Nat) Nat Unit := fun _ _ _ z =>
  .read fun c => match c with
    | none => .write (fun _ => some z) (.send z .done)
    | some z' => .send z' .done
theorem sto_no_ref : ¬ Refines none sto := no_ref () () (.step 0 ()) (by decide)

def bal {BH : Type} [DecidableEq BH] (chk : Bool) (H : List Nat → BH) :
    Unit → List Nat × Unit → Unit → Nat → Prog (List (Rec BH Nat)) Nat Unit :=
  cacheP chk H (fun _ s b => s + b) 0 99 4 (fun _ s _ _ _ => .send s .done)
/-- the hypotheses are satisfiable; a reorg from [1] to [2,5] is read correctly -/
theorem bal_ref : Refines [] (bal true id) :=
  ⟨CInv (fun _ => True) id (fun s b => s + b) 0, _, fun _ h => absurd h List.not_mem_nil,
    fun q z => cache_ref ⟨fun _ _ => id, fun _ _ _ _ => id⟩ (fun _ s b => s + b) 0 99 4 _ () q () z trivial⟩
example : sent [] (bal true id) (two ([1], ()) ([2, 5], ()) (.step 0 ()) false) = [1, 7] := by decide
/-- the cache is really used -/
example : resume true id (fun s b => s + b) 0 [⟨true, [1], 40⟩] [1, 5] 2 = 45 := by decide
/-- records keyed by height, not by "block in C": a reorg gives a wrong balance -/
theorem height_wrong : sent [] (bal true List.length) (two ([1], ()) ([2, 5], ()) (.step 0 ()) false) = [1, 6] := by decide
theorem height_no_ref : ¬ Refines [] (bal true List.length) := no_ref ([1], ()) ([2, 5], ()) (.step 0 ()) (by decide)
/-- no checksum: a crash after the torn write is believed -/
theorem torn_wrong : sent [] (bal false id) (two ([1], ()) ([1], ()) (.tick 0) false) = [99] := by decide
theorem torn_no_ref : ¬ Refines [] (bal false id) := no_ref ([1], ()) ([1], ()) (.tick 0) (by decide)
example : sent [] (bal true id) (two ([1], ()) ([1], ()) (.tick 0) false) = [1] := by decide
/-- Advice in use: skip inputs marked pending. Its loss only reselects the same input, also in G[S] under E'. -/
def U1 : Adv (List Nat) Unit Nat := ⟨[], fun a _ m => m :: a⟩
def pick : Unit → Unit → List Nat → Nat → SProg Nat Unit := fun _ _ a _ => .send (if 7 ∈ a then 8 else 7) .done
example : (run U1 () (fun k q a z => emb (pick k q a z)) (fun _ => ()) id
    (script (two () () (.step 0 ()) false)) 5).out.filterMap id = [8, 7] := by decide
example : (srun pick (fun _ => ()) id (sim U1 (script (two () () (.step 0 ()) false))) 5).out.filterMap id = [8, 7] := by decide
example : (srun pick (fun _ => ()) id (sim U1 (script (two () () (.step 0 ()) true))) 5).out.filterMap id = [7, 7] := by decide
end Ex

end MemorylessTrace
