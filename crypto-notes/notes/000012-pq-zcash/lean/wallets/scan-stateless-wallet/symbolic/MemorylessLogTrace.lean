import MemorylessTrace
/-! The memory lemma with cache, advice and log; G0 is the diskless game, G+ the game with disk operations. One operation = one action, so access counts are visible.
Disk = cache (keyed, with a public label) + log of earlier calls (entries may be keyed or unreleased, named by the time of
the adversary's operation that wrote them). G0 keeps the global log; the adversary names a subset and a label. -/
namespace MemorylessLogTrace
open MemorylessTrace (Host upd upd_all)
set_option autoImplicit false

abbrev Log (En : Type) := Nat → Option En
inductive Prog (C En M R : Type) : Type
  | done
  | read (k : C → Prog C En M R)
  | write (f : C → C) (k : Prog C En M R)
  | rlog (k : Log En → Prog C En M R)
  | wlog (e : En) (k : Prog C En M R)
  | send (m : M) (k : Prog C En M R)
  | recv (k : R → Prog C En M R)
/-- diskless call: asks the adversary for a label or a subset of the log; tau is a silent step -/
inductive SProg (L En M R : Type) : Type
  | done
  | ask (k : L → SProg L En M R)
  | tau (k : SProg L En M R)
  | rlog (k : Log En → SProg L En M R)
  | wlog (e : En) (k : SProg L En M R)
  | send (m : M) (k : SProg L En M R)
  | recv (k : R → SProg L En M R)

/-- THE CONDITION: an automaton over request, labels met, replies and messages that gives, for each step of a session, its
effect on the label. It is keyless only if it reads messages through their leakage: see Blind, NRel. -/
structure Shape (T L Q M R : Type) where
  l0 : L
  dead : T
  init : Q → T
  eff : T → L → L
  nxt : T → L → R → Option M → T
  dead_eff : ∀ l, eff dead l = l
  dead_nxt : ∀ l r, nxt dead l r none = dead

variable {C En M R L T K Q Co : Type}
inductive Ref (N : Shape T L Q M R) (Inv : C → Prop) (lab : C → L) : T → Prog C En M R → SProg L En M R → Prop
  | done {t} : (∀ l, N.eff t l = l) → (∀ l r, N.nxt t l r none = t) → Ref N Inv lab t .done .done
  | read {t k s} : (∀ l, N.eff t l = l) → (∀ c r, Inv c → Ref N Inv lab (N.nxt t (lab c) r none) (k c) (s (lab c))) →
      Ref N Inv lab t (.read k) (.ask s)
  | write {t f k s} : (∀ c, Inv c → Inv (f c) ∧ lab (f c) = N.eff t (lab c)) →
      (∀ l r, Ref N Inv lab (N.nxt t l r none) k s) → Ref N Inv lab t (.write f k) (.tau s)
  | rlog {t k s} : (∀ l, N.eff t l = l) → (∀ g l r, Ref N Inv lab (N.nxt t l r none) (k g) (s g)) →
      Ref N Inv lab t (.rlog k) (.rlog s)
  | wlog {t e k s} : (∀ l, N.eff t l = l) → (∀ l r, Ref N Inv lab (N.nxt t l r none) k s) →
      Ref N Inv lab t (.wlog e k) (.wlog e s)
  | send {t m k s} : (∀ l, N.eff t l = l) → (∀ l r, Ref N Inv lab (N.nxt t l r (some m)) k s) →
      Ref N Inv lab t (.send m k) (.send m s)
  | recv {t k s} : (∀ l, N.eff t l = l) → (∀ l r, Ref N Inv lab (N.nxt t l r none) (k r) (s r)) →
      Ref N Inv lab t (.recv k) (.recv s)

/-- install: cache of machine j as of n operations ago, log of machine j' as of m operations ago (empty if out of range),
less the entries not kept. Covers Restore, Clone, Rollback, loss of any subset; Crash = kill after any step. -/
inductive Op (Q R : Type)
  | start (sid : Nat) (h : Host) (q : Q) (ci : Nat)
  | step (sid : Nat) (r : R)
  | kill (sid : Nat)
  | fork (sid sid' j : Nat)
  | install (h : Host) (n j m j' : Nat) (keep : Nat → Bool)
inductive SOp (Q R L : Type)
  | start (sid acct : Nat) (q : Q) (ci : Nat)
  | step (sid : Nat) (r : R) (l : L) (sub : Nat → Bool)
  | kill (sid : Nat)
  | fork (sid sid' : Nat)
  | nop
def cut (sub : Nat → Bool) (g : Log En) : Log En := fun t => if sub t then g t else none

/-- (message, rest, cache, entry written) -/
def act : Prog C En M R → R → C → Log En → Option M × Prog C En M R × C × Option En
  | .done, _, c, _ => (none, .done, c, none)
  | .read k, _, c, _ => (none, k c, c, none)
  | .write f k, _, c, _ => (none, k, f c, none)
  | .rlog k, _, c, g => (none, k g, c, none)
  | .wlog e k, _, c, _ => (none, k, c, some e)
  | .send m k, _, c, _ => (some m, k, c, none)
  | .recv k, r, c, _ => (none, k r, c, none)
def sact : SProg L En M R → R → L → Log En → Option M × SProg L En M R × Option En
  | .done, _, _, _ => (none, .done, none)
  | .ask k, _, l, _ => (none, k l, none)
  | .tau k, _, _, _ => (none, k, none)
  | .rlog k, _, _, g => (none, k g, none)
  | .wlog e k, _, _, _ => (none, k, some e)
  | .send m k, _, _, _ => (some m, k, none)
  | .recv k, r, _, _ => (none, k r, none)
theorem act_ok {N : Shape T L Q M R} {Inv : C → Prop} {lab t} {p : Prog C En M R} {s} (h : Ref N Inv lab t p s)
    (r c g) (hc : Inv c) :
    (act p r c g).1 = (sact s r (lab c) g).1 ∧ (act p r c g).2.2.2 = (sact s r (lab c) g).2.2 ∧ Inv (act p r c g).2.2.1 ∧
    lab (act p r c g).2.2.1 = N.eff t (lab c) ∧
    Ref N Inv lab (N.nxt t (lab c) r (act p r c g).1) (act p r c g).2.1 (sact s r (lab c) g).2.1 := by
  cases h with
  | done a b => exact ⟨rfl, rfl, hc, (a _).symm, by simp only [act, sact, b]; exact .done a b⟩
  | read a b => exact ⟨rfl, rfl, hc, (a _).symm, b c r hc⟩
  | write a b => exact ⟨rfl, rfl, (a c hc).1, (a c hc).2, b _ r⟩
  | rlog a b => exact ⟨rfl, rfl, hc, (a _).symm, b g _ r⟩
  | wlog a b | send a b | recv a b => exact ⟨rfl, rfl, hc, (a _).symm, b _ r⟩

/-- disks now (index 0) and at every earlier time -/
def push {X : Type} (x : X) (f : Nat → X) : Nat → X | 0 => x | n+1 => f n
structure W (C En M R : Type) where
  ca : Nat → Host → C
  lg : Nat → Host → Log En
  host : Nat → Host
  ses : Nat → Prog C En M R
  out : List (Option M)
structure SW (L En M R : Type) where
  gl : Nat → Log En
  acct : Nat → Nat
  ses : Nat → SProg L En M R
  out : List (Option M)
def wstep (P : K → Q → Co → Prog C En M R) (key : Nat → K) (coin : Nat → Co) (w : W C En M R) : Op Q R → W C En M R
  | .start s h q ci => ⟨push (w.ca 0) w.ca, push (w.lg 0) w.lg, upd w.host s h, upd w.ses s (P (key h.1) q (coin ci)), none :: w.out⟩
  | .step s r =>
    let x := act (w.ses s) r (w.ca 0 (w.host s)) (w.lg 0 (w.host s))
    ⟨push (upd (w.ca 0) (w.host s) x.2.2.1) w.ca,
     push (upd (w.lg 0) (w.host s) (upd (w.lg 0 (w.host s)) w.out.length x.2.2.2)) w.lg, w.host, upd w.ses s x.2.1, x.1 :: w.out⟩
  | .kill s => ⟨push (w.ca 0) w.ca, push (w.lg 0) w.lg, w.host, upd w.ses s .done, none :: w.out⟩
  | .fork s s' j => ⟨push (w.ca 0) w.ca, push (w.lg 0) w.lg, upd w.host s' ((w.host s).1, j), upd w.ses s' (w.ses s), none :: w.out⟩
  | .install h n j m j' kp => ⟨push (upd (w.ca 0) h (w.ca n (h.1, j))) w.ca,
      push (upd (w.lg 0) h (cut kp (w.lg m (h.1, j')))) w.lg, w.host, w.ses, none :: w.out⟩
def sstep (S : K → Q → Co → SProg L En M R) (key : Nat → K) (coin : Nat → Co) (v : SW L En M R) : SOp Q R L → SW L En M R
  | .start s a q ci => ⟨v.gl, upd v.acct s a, upd v.ses s (S (key a) q (coin ci)), none :: v.out⟩
  | .step s r l sub =>
    let x := sact (v.ses s) r l (cut sub (v.gl (v.acct s)))
    ⟨upd v.gl (v.acct s) (upd (v.gl (v.acct s)) v.out.length x.2.2), v.acct, upd v.ses s x.2.1, x.1 :: v.out⟩
  | .kill s => ⟨v.gl, v.acct, upd v.ses s .done, none :: v.out⟩
  | .fork s s' => ⟨v.gl, upd v.acct s' (v.acct s), upd v.ses s' (v.ses s), none :: v.out⟩
  | .nop => ⟨v.gl, v.acct, v.ses, none :: v.out⟩
def run (c0 : C) (P : K → Q → Co → Prog C En M R) (key : Nat → K) (coin : Nat → Co)
    (E : List (Option M) → Op Q R) : Nat → W C En M R
  | 0 => ⟨fun _ _ => c0, fun _ _ _ => none, fun _ => (0, 0), fun _ => .done, []⟩
  | n+1 => wstep P key coin (run c0 P key coin E n) (E (run c0 P key coin E n).out)
def srun (S : K → Q → Co → SProg L En M R) (key : Nat → K) (coin : Nat → Co)
    (E : List (Option M) → SOp Q R L) : Nat → SW L En M R
  | 0 => ⟨fun _ _ => none, fun _ => 0, fun _ => .done, []⟩
  | n+1 => sstep S key coin (srun S key coin E n) (E (srun S key coin E n).out)

/-- the table E' keeps: labels, names of log entries, hosts, shape states -/
structure Pub (L T : Type) where
  la : Nat → Host → L
  sb : Nat → Host → Nat → Bool
  host : Nat → Host
  st : Nat → T
def pstep (N : Shape T L Q M R) (p : Pub L T) (now : Nat) (o : Option M) : Op Q R → Pub L T
  | .start s h q _ => ⟨push (p.la 0) p.la, push (p.sb 0) p.sb, upd p.host s h, upd p.st s (N.init q)⟩
  | .step s r => ⟨push (upd (p.la 0) (p.host s) (N.eff (p.st s) (p.la 0 (p.host s)))) p.la,
      push (upd (p.sb 0) (p.host s) (upd (p.sb 0 (p.host s)) now true)) p.sb, p.host,
      upd p.st s (N.nxt (p.st s) (p.la 0 (p.host s)) r o)⟩
  | .kill s => ⟨push (p.la 0) p.la, push (p.sb 0) p.sb, p.host, upd p.st s N.dead⟩
  | .fork s s' j => ⟨push (p.la 0) p.la, push (p.sb 0) p.sb, upd p.host s' ((p.host s).1, j), upd p.st s' (p.st s)⟩
  | .install h n j m j' kp => ⟨push (upd (p.la 0) h (p.la n (h.1, j))) p.la,
      push (upd (p.sb 0) h (fun t => kp t && p.sb m (h.1, j') t)) p.sb, p.host, p.st⟩
def pubOf (N : Shape T L Q M R) (E : List (Option M) → Op Q R) : List (Option M) → Pub L T
  | [] => ⟨fun _ _ => N.l0, fun _ _ _ => false, fun _ => (0, 0), fun _ => N.dead⟩
  | o :: os => pstep N (pubOf N E os) os.length o (E os)
def tr (p : Pub L T) : Op Q R → SOp Q R L
  | .start s h q ci => .start s h.1 q ci
  | .step s r => .step s r (p.la 0 (p.host s)) (p.sb 0 (p.host s))
  | .kill s => .kill s
  | .fork s s' _ => .fork s s'
  | .install .. => .nop
/-- E': a function of E and the shape only -/
def sim (N : Shape T L Q M R) (E : List (Option M) → Op Q R) : List (Option M) → SOp Q R L :=
  fun os => tr (pubOf N E os) (E os)

structure Rel (N : Shape T L Q M R) (I : Nat → C → Prop) (lab : C → L) (p : Pub L T) (w : W C En M R) (v : SW L En M R) : Prop where
  ca : ∀ n h, I h.1 (w.ca n h) ∧ lab (w.ca n h) = p.la n h
  lg : ∀ n h t, w.lg n h t = cut (p.sb n h) (v.gl h.1) t ∧ (p.sb n h t = true → t < w.out.length)
  host : w.host = p.host
  acct : ∀ s, v.acct s = (w.host s).1
  ses : ∀ s, Ref N (I (w.host s).1) lab (p.st s) (w.ses s) (v.ses s)
  out : w.out = v.out

theorem step_rel {N : Shape T L Q M R} {Inv : K → C → Prop} {lab : C → L} {P : K → Q → Co → Prog C En M R}
    {S : K → Q → Co → SProg L En M R} {key : Nat → K} {coin : Nat → Co}
    {p w v} (h : Rel N (fun a => Inv (key a)) lab p w v) (op : Op Q R)
    (hRef : ∀ s g q ci, op = .start s g q ci →
      Ref N (Inv (key g.1)) lab (N.init q) (P (key g.1) q (coin ci)) (S (key g.1) q (coin ci))) :
    ∃ o, (wstep P key coin w op).out = o :: w.out ∧
      Rel N (fun a => Inv (key a)) lab (pstep N p w.out.length o op) (wstep P key coin w op) (sstep S key coin v (tr p op)) := by
  obtain ⟨hc, hl, hh, ha, hs, ho⟩ := h
  have c1 : ∀ n h, Inv (key h.1) (push (w.ca 0) w.ca n h) ∧ lab (push (w.ca 0) w.ca n h) = push (p.la 0) p.la n h :=
    fun n h => by cases n <;> exact hc _ _
  have l1 : ∀ n h t, push (w.lg 0) w.lg n h t = cut (push (p.sb 0) p.sb n h) (v.gl h.1) t ∧
      (push (p.sb 0) p.sb n h t = true → t < w.out.length + 1) :=
    fun n h t => by cases n <;> exact ⟨(hl _ _ _).1, fun x => Nat.lt_succ_of_lt ((hl _ _ _).2 x)⟩
  cases op with
  | start s h q ci =>
    refine ⟨none, rfl, c1, l1, by simp only [wstep, pstep, hh], fun x => ?_, fun x => ?_, by simp only [wstep, sstep, tr, ho]⟩ <;>
      by_cases ex : x = s <;> simp only [wstep, sstep, tr, pstep, upd, ex, ite_true, ite_false]
    · exact ha x
    · exact hRef _ _ _ _ rfl
    · exact hs x
  | kill s =>
    refine ⟨none, rfl, c1, l1, hh, ha, fun x => ?_, by simp only [wstep, sstep, tr, ho]⟩
    by_cases ex : x = s <;> simp only [wstep, sstep, tr, pstep, upd, ex, ite_true, ite_false]
    · exact .done N.dead_eff N.dead_nxt
    · exact hs x
  | fork s s' j =>
    refine ⟨none, rfl, c1, l1, by simp only [wstep, pstep, hh], fun x => ?_, fun x => ?_, by simp only [wstep, sstep, tr, ho]⟩ <;>
      by_cases ex : x = s' <;> simp only [wstep, sstep, tr, pstep, upd, ex, ite_true, ite_false]
    · exact ha s
    · exact ha x
    · exact hs s
    · exact hs x
  | install h n j m j' kp =>
    refine ⟨none, rfl, fun i g => ?_, fun i g t => ?_, hh, ha, hs, by simp only [wstep, sstep, tr, ho]⟩
    · cases i with
      | succ i => exact hc _ _
      | zero =>
        by_cases e : g = h <;> simp only [wstep, pstep, push, upd, e, ite_true, ite_false]
        · exact hc n (h.1, j)
        · exact hc _ _
    · cases i with
      | succ i => exact l1 (i+1) g t
      | zero =>
        by_cases e : g = h <;> simp only [wstep, sstep, tr, pstep, push, upd, e, ite_true, ite_false]
        · have := hl m (h.1, j') t
          simp only [cut] at this ⊢
          refine ⟨by rw [this.1]; by_cases z : kp t = true <;> simp [z], fun x => Nat.lt_succ_of_lt (this.2 (by simp at x; exact x.2))⟩
        · exact l1 0 g t
  | step s r =>
    have eg : cut (p.sb 0 (p.host s)) (v.gl (v.acct s)) = w.lg 0 (w.host s) := by
      funext t; rw [ha, ← hh, (hl 0 _ t).1]
    have el : p.la 0 (p.host s) = lab (w.ca 0 (w.host s)) := by rw [← hh, (hc 0 _).2]
    obtain ⟨a, b, c, d, e⟩ := act_ok (hs s) r (w.ca 0 (w.host s)) (w.lg 0 (w.host s)) (hc 0 _).1
    have old : ∀ n g t x, w.lg n g t = cut (p.sb n g) (upd v.gl (v.acct s) (upd (v.gl (v.acct s)) v.out.length x) g.1) t ∧
        (p.sb n g t = true → t < w.out.length + 1) := fun n g t x => by
      have := hl n g t
      refine ⟨?_, fun y => Nat.lt_succ_of_lt (this.2 y)⟩
      rw [this.1]; simp only [cut, upd]
      split
      · next y =>
        have := this.2 y
        split
        · next z => rw [z]; have : t ≠ v.out.length := by rw [← ho]; omega
                    simp only [upd, this, ite_false]
        · rfl
      · rfl
    refine ⟨_, rfl, fun i g => ?_, fun i g t => ?_, hh, ha, fun x => ?_, by simp only [wstep, sstep, tr, eg, el, a, ho]⟩
    · cases i with
      | succ i => exact hc _ _
      | zero =>
        by_cases q : g = w.host s <;> simp only [wstep, pstep, push, upd, ← hh, q, ite_true, ite_false]
        · exact ⟨c, by rw [d, (hc 0 _).2]⟩
        · exact hc _ _
    · cases i with
      | succ i => exact old i g t _
      | zero =>
        by_cases q : g = w.host s
        · by_cases u : t = w.out.length
          · simp only [wstep, sstep, tr, pstep, push, eg, el]
            simp [upd, cut, ← hh, q, u, ha, ← ho, b]
          · have := old 0 g t (sact (v.ses s) r (p.la 0 (p.host s)) (cut (p.sb 0 (p.host s)) (v.gl (v.acct s)))).2.2
            simp only [wstep, sstep, tr, pstep, push, cut] at this ⊢
            simpa [upd, ← hh, q, u] using this
        · have := old 0 g t (sact (v.ses s) r (p.la 0 (p.host s)) (cut (p.sb 0 (p.host s)) (v.gl (v.acct s)))).2.2
          have q' : g ≠ p.host s := hh ▸ q
          simp only [wstep, sstep, tr, pstep, push]
          rw [show upd (w.lg 0) (w.host s) _ g = w.lg 0 g from by simp only [upd, q, ite_false],
            show upd (p.sb 0) (p.host s) _ g = p.sb 0 g from by simp only [upd, q', ite_false]]
          exact this
    · by_cases ex : x = s <;> simp only [wstep, sstep, tr, pstep, upd, ex, ite_true, ite_false, eg, el]
      · exact e
      · exact hs x

/-- every request that E makes in the first n operations of this run is in Ok -/
def Fed (Ok : Q → Prop) (c0 : C) (P : K → Q → Co → Prog C En M R) (key : Nat → K) (coin : Nat → Co)
    (E : List (Option M) → Op Q R) (n : Nat) : Prop :=
  ∀ k, k < n → ∀ s g q ci, E (run c0 P key coin E k).out = .start s g q ci → Ok q
/-- The memory lemma with labels and a log, for the requests of the run. -/
theorem refine_shape_on (Ok : Q → Prop) (N : Shape T L Q M R) (E : List (Option M) → Op Q R) (Inv : K → C → Prop) (lab : C → L) (c0 : C)
    (P : K → Q → Co → Prog C En M R) (S : K → Q → Co → SProg L En M R) (key : Nat → K) (coin : Nat → Co)
    (i0 : (∀ a, Inv (key a) c0) ∧ lab c0 = N.l0)
    (hRef : ∀ a q ci, Ok q → Ref N (Inv (key a)) lab (N.init q) (P (key a) q (coin ci)) (S (key a) q (coin ci))) (n : Nat)
    (fed : Fed Ok c0 P key coin E n) :
    (run c0 P key coin E n).out = (srun S key coin (sim N E) n).out := by
  have : Rel N (fun a => Inv (key a)) lab (pubOf N E (run c0 P key coin E n).out) (run c0 P key coin E n)
      (srun S key coin (sim N E) n) := by
    induction n with
    | zero => exact ⟨fun _ _ => ⟨i0.1 _, i0.2⟩, fun _ _ _ => ⟨rfl, nofun⟩, rfl, fun _ => rfl,
        fun _ => .done N.dead_eff N.dead_nxt, rfl⟩
    | succ k ih =>
      have ih := ih fun j h => fed j (Nat.lt_succ_of_lt h)
      obtain ⟨o, a, b⟩ := step_rel (P := P) (S := S) (key := key) (coin := coin) ih (E (run c0 P key coin E k).out)
        fun _ _ _ _ e => hRef _ _ _ (fed k (Nat.lt_succ_self k) _ _ _ _ e)
      simp only [run, srun, a, pubOf, sim, ← ih.out]; exact b
  exact this.out
theorem refine_shape (N : Shape T L Q M R) (E : List (Option M) → Op Q R) (Inv : K → C → Prop) (lab : C → L) (c0 : C)
    (P : K → Q → Co → Prog C En M R) (S : K → Q → Co → SProg L En M R) (key : Nat → K) (coin : Nat → Co)
    (i0 : (∀ a, Inv (key a) c0) ∧ lab c0 = N.l0)
    (hRef : ∀ a q ci, Ref N (Inv (key a)) lab (N.init q) (P (key a) q (coin ci)) (S (key a) q (coin ci))) (n : Nat) :
    (run c0 P key coin E n).out = (srun S key coin (sim N E) n).out :=
  refine_shape_on (fun _ => True) N E Inv lab c0 P S key coin i0 (fun _ _ _ _ => hRef ..) n fun _ _ _ _ _ _ _ => trivial
/-! Bridge to left-or-right. RO relates traces (e.g. static equivalence of the frames), RQ, RR, RL what the adversary makes
by one recipe in both worlds, RM single messages. The challenge bit may sit in the key. -/
structure Rels (T L Q M R : Type) where
  RO : List (Option M) → List (Option M) → Prop
  RM : Option M → Option M → Prop
  RQ : Q → Q → Prop
  RR : R → R → Prop
  RL : L → L → Prop
  RT : T → T → Prop
  len : ∀ a b, RO a b → a.length = b.length
  tail : ∀ o o' a b, RO (o :: a) (o' :: b) → RM o o' ∧ RO a b
/-- the shape cannot tell related data apart -/
structure NRel (N : Shape T L Q M R) (X : Rels T L Q M R) : Prop where
  l0 : X.RL N.l0 N.l0
  dead : X.RT N.dead N.dead
  init : ∀ q q', X.RQ q q' → X.RT (N.init q) (N.init q')
  eff : ∀ t t' l l', X.RT t t' → X.RL l l' → X.RL (N.eff t l) (N.eff t' l')
  nxt : ∀ t t' l l' r r' o o', X.RT t t' → X.RL l l' → X.RR r r' → X.RM o o' → X.RT (N.nxt t l r o) (N.nxt t' l' r' o')
inductive OpR (X : Rels T L Q M R) : Op Q R → Op Q R → Prop
  | start s h ci {q q'} : X.RQ q q' → OpR X (.start s h q ci) (.start s h q' ci)
  | step s {r r'} : X.RR r r' → OpR X (.step s r) (.step s r')
  | kill s : OpR X (.kill s) (.kill s)
  | fork s s' j : OpR X (.fork s s' j) (.fork s s' j)
  | install h n j m j' kp : OpR X (.install h n j m j' kp) (.install h n j m j' kp)
inductive SOpR (X : Rels T L Q M R) : SOp Q R L → SOp Q R L → Prop
  | start s a ci {q q'} : X.RQ q q' → SOpR X (.start s a q ci) (.start s a q' ci)
  | step s sub {r r' l l'} : X.RR r r' → X.RL l l' → SOpR X (.step s r l sub) (.step s r' l' sub)
  | kill s : SOpR X (.kill s) (.kill s)
  | fork s s' : SOpR X (.fork s s') (.fork s s')
  | nop : SOpR X .nop .nop
theorem upd_rel {I Y : Type} [DecidableEq I] {p : Y → Y → Prop} {f g : I → Y} {i x y} (a : ∀ j, p (f j) (g j)) (b : p x y) (j) :
    p (upd f i x j) (upd g i y j) := by simp only [upd]; split; exact b; exact a j
theorem pub_rel {N : Shape T L Q M R} {X} (hN : NRel N X) {E} (hE : ∀ a b, X.RO a b → OpR X (E a) (E b)) :
    ∀ a b, X.RO a b → (∀ n h, X.RL ((pubOf N E a).la n h) ((pubOf N E b).la n h)) ∧ (pubOf N E a).sb = (pubOf N E b).sb ∧
      (pubOf N E a).host = (pubOf N E b).host ∧ ∀ s, X.RT ((pubOf N E a).st s) ((pubOf N E b).st s)
  | [], [], _ => ⟨fun _ _ => hN.l0, rfl, rfl, fun _ => hN.dead⟩
  | [], _ :: _, h => nomatch X.len _ _ h
  | _ :: _, [], h => nomatch X.len _ _ h
  | o :: a, o' :: b, h => by
    obtain ⟨ho, ht⟩ := X.tail _ _ _ _ h
    obtain ⟨h1, h2, h3, h4⟩ := pub_rel hN hE a b ht
    have e := hE a b ht
    simp only [pubOf, X.len a b ht]
    generalize E a = x at e; generalize E b = y at e
    generalize pubOf N E a = p at *; generalize pubOf N E b = p' at *
    cases e <;> simp only [pstep, h2, h3, true_and]
    · next q => exact ⟨fun n h => by cases n <;> exact h1 _ _, upd_rel h4 (hN.init _ _ q)⟩
    · next q =>
      refine ⟨fun n h => ?_, upd_rel h4 (hN.nxt _ _ _ _ _ _ _ _ (h4 _) (h1 _ _) q ho)⟩
      cases n; exact upd_rel (h1 0) (hN.eff _ _ _ _ (h4 _) (h1 _ _)) h; exact h1 _ _
    · exact ⟨fun n h => by cases n <;> exact h1 _ _, upd_rel h4 hN.dead⟩
    · exact ⟨fun n h => by cases n <;> exact h1 _ _, upd_rel h4 (h4 _)⟩
    · refine ⟨fun n h => ?_, h4⟩
      cases n; exact upd_rel (h1 0) (h1 _ _) h; exact h1 _ _
/-- E' is no stronger than E -/
theorem sim_rel {N : Shape T L Q M R} {X} (hN : NRel N X) {E} (hE : ∀ a b, X.RO a b → OpR X (E a) (E b)) (a b) (h : X.RO a b) :
    SOpR X (sim N E a) (sim N E b) := by
  obtain ⟨h1, h2, h3, _⟩ := pub_rel hN hE a b h
  have e := hE a b h
  simp only [sim]
  generalize E a = x at e; generalize E b = y at e
  cases e <;> simp only [tr, h2, h3] <;> constructor <;> first | assumption | exact h1 _ _
/-- if G0 traces are related for every E' that respects the relations, so are G+ traces for every such E -/
theorem lr_rel (Ok : Q → Prop) (N : Shape T L Q M R) (X : Rels T L Q M R) (hN : NRel N X) (Inv : K → C → Prop) (lab : C → L) (c0 : C)
    (P : K → Q → Co → Prog C En M R) (S : K → Q → Co → SProg L En M R)
    (a : ∀ k, Inv k c0) (b : lab c0 = N.l0) (h : ∀ k q z, Ok q → Ref N (Inv k) lab (N.init q) (P k q z) (S k q z))
    {key key' coin coin'} (hS : ∀ E', (∀ a b, X.RO a b → SOpR X (E' a) (E' b)) → ∀ n,
      X.RO (srun S key coin E' n).out (srun S key' coin' E' n).out)
    (E) (hE : ∀ a b, X.RO a b → OpR X (E a) (E b)) (n)
    (f : Fed Ok c0 P key coin E n) (f' : Fed Ok c0 P key' coin' E n) :
    X.RO (run c0 P key coin E n).out (run c0 P key' coin' E n).out := by
  rw [refine_shape_on Ok N E Inv lab c0 P S key coin ⟨fun _ => a _, b⟩ (fun _ _ _ => h _ _ _) n f,
    refine_shape_on Ok N E Inv lab c0 P S key' coin' ⟨fun _ => a _, b⟩ (fun _ _ _ => h _ _ _) n f']
  exact hS _ (sim_rel hN hE) n
section Lk
variable {Pb : Type} (lk : M → Pb)
def view (a : List (Option M)) : List (Option Pb) := a.map (Option.map lk)
/-- keyless: messages are read through their leakage only -/
def Blind (N : Shape T L Q M R) : Prop := ∀ t l r o o', Option.map lk o = Option.map lk o' → N.nxt t l r o = N.nxt t l r o'
def lkR : Rels T L Q M R := ⟨fun a b => view lk a = view lk b, fun o o' => o.map lk = o'.map lk, Eq, Eq, Eq, Eq,
  fun a b h => by simpa [view] using congrArg List.length h, fun _ _ _ _ h => List.cons.inj h⟩
/-- same leakage step by step, whatever the two logs hold ("advice steers no read") -/
inductive Same : SProg L En M R → SProg L En M R → Prop
  | done : Same .done .done
  | ask {k k'} : (∀ l, Same (k l) (k' l)) → Same (.ask k) (.ask k')
  | tau {k k'} : Same k k' → Same (.tau k) (.tau k')
  | rlog {k k'} : (∀ g g', Same (k g) (k' g')) → Same (.rlog k) (.rlog k')
  | wlog {e e' k k'} : Same k k' → Same (.wlog e k) (.wlog e' k')
  | send {m m' k k'} : lk m = lk m' → Same k k' → Same (.send m k) (.send m' k')
  | recv {k k'} : (∀ r, Same (k r) (k' r)) → Same (.recv k) (.recv k')
theorem g0_same {S : K → Q → Co → SProg L En M R} (h : ∀ k k' q z z', Same lk (S k q z) (S k' q z')) (key key' coin coin' E')
    (hE : ∀ a b, view lk a = view lk b → SOpR (lkR (T := T) lk) (E' a) (E' b)) (n) :
    view lk (srun S key coin E' n).out = view lk (srun S key' coin' E' n).out := by
  have : view lk (srun S key coin E' n).out = view lk (srun S key' coin' E' n).out ∧
      ∀ s, Same lk ((srun S key coin E' n).ses s) ((srun S key' coin' E' n).ses s) := by
    induction n with
    | zero => exact ⟨rfl, fun _ => .done⟩
    | succ n ih =>
      obtain ⟨a, b⟩ := ih
      have e := hE _ _ a
      simp only [srun]
      generalize E' _ = x at e; generalize E' _ = y at e
      generalize srun S key coin E' n = v at *; generalize srun S key' coin' E' n = v' at *
      have z : view lk (none :: v.out) = view lk (none :: v'.out) := congrArg (none :: ·) a
      cases e
      · next q => cases q; exact ⟨z, upd_rel b (h ..)⟩
      · next s sub r r' l l' q1 q2 =>
        cases q1; cases q2
        have : ∀ g g', (sact (v.ses s) r l g).1.map lk = (sact (v'.ses s) r l g').1.map lk ∧
            Same lk (sact (v.ses s) r l g).2.1 (sact (v'.ses s) r l g').2.1 := by
          intro g g'
          have c := b s
          generalize v.ses s = p at c; generalize v'.ses s = p' at c
          cases c with
          | done => exact ⟨rfl, .done⟩
          | send x y => exact ⟨congrArg some x, y⟩
          | tau x | wlog x => exact ⟨rfl, x⟩
          | ask x | recv x | rlog x => exact ⟨rfl, x ..⟩
        exact ⟨List.cons_eq_cons.2 ⟨(this _ _).1, a⟩, upd_rel b (this _ _).2⟩
      · exact ⟨z, upd_rel b .done⟩
      · exact ⟨z, upd_rel b (b _)⟩
      · exact ⟨z, b⟩
  exact this.1
/-- the leakage of G0 is the same under two sets of keys and coins, for every E' that acts on leakage -/
def FreeG0 (S : K → Q → Co → SProg L En M R) (key key' : Nat → K) (coin coin' : Nat → Co) : Prop :=
  ∀ E' : List (Option M) → SOp Q R L, (∀ a b, view lk a = view lk b → E' a = E' b) → ∀ n,
    view lk (srun S key coin E' n).out = view lk (srun S key' coin' E' n).out
/-- same leakage step by step, for logs whose entries stand at the same times and agree under le -/
inductive Alike {Pe : Type} (le : En → Pe) : SProg L En M R → SProg L En M R → Prop
  | done : Alike le .done .done
  | ask {k k'} : (∀ l, Alike le (k l) (k' l)) → Alike le (.ask k) (.ask k')
  | tau {k k'} : Alike le k k' → Alike le (.tau k) (.tau k')
  | rlog {k k'} : (∀ g g', (∀ t, (g t).map le = (g' t).map le) → Alike le (k g) (k' g')) → Alike le (.rlog k) (.rlog k')
  | wlog {e e' k k'} : le e = le e' → Alike le k k' → Alike le (.wlog e k) (.wlog e' k')
  | send {m m' k k'} : lk m = lk m' → Alike le k k' → Alike le (.send m k) (.send m' k')
  | recv {k k'} : (∀ r, Alike le (k r) (k' r)) → Alike le (.recv k) (.recv k')
theorem g0_alike {Pe : Type} (le : En → Pe) {S : K → Q → Co → SProg L En M R}
    (h : ∀ k k' q z z', Alike lk le (S k q z) (S k' q z')) (key key' coin coin') : FreeG0 lk S key key' coin coin' := by
  intro E' hE n
  have : view lk (srun S key coin E' n).out = view lk (srun S key' coin' E' n).out ∧
      (∀ s, Alike lk le ((srun S key coin E' n).ses s) ((srun S key' coin' E' n).ses s)) ∧
      (srun S key coin E' n).acct = (srun S key' coin' E' n).acct ∧
      ∀ a t, ((srun S key coin E' n).gl a t).map le = ((srun S key' coin' E' n).gl a t).map le := by
    induction n with
    | zero => exact ⟨rfl, fun _ => .done, rfl, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨a, b, c, d⟩ := ih
      simp only [srun, ← hE _ _ a]
      generalize E' _ = x
      generalize srun S key coin E' n = v at *; generalize srun S key' coin' E' n = v' at *
      have z : view lk (none :: v.out) = view lk (none :: v'.out) := congrArg (none :: ·) a
      cases x with
      | start => exact ⟨z, upd_rel b (h ..), by simp only [sstep, c], d⟩
      | step s r l sub =>
        have : ∀ g g', (∀ t, (g t).map le = (g' t).map le) → (sact (v.ses s) r l g).1.map lk = (sact (v'.ses s) r l g').1.map lk ∧
            Alike lk le (sact (v.ses s) r l g).2.1 (sact (v'.ses s) r l g').2.1 ∧
            (sact (v.ses s) r l g).2.2.map le = (sact (v'.ses s) r l g').2.2.map le := by
          intro g g' e
          have c := b s
          generalize v.ses s = p at c; generalize v'.ses s = p' at c
          cases c with
          | done => exact ⟨rfl, .done, rfl⟩
          | send x y => exact ⟨congrArg some x, y, rfl⟩
          | tau x => exact ⟨rfl, x, rfl⟩
          | wlog x y => exact ⟨rfl, y, congrArg some x⟩
          | ask x | recv x => exact ⟨rfl, x .., rfl⟩
          | rlog x => exact ⟨rfl, x _ _ e, rfl⟩
        have := this (cut sub (v.gl (v.acct s))) (cut sub (v'.gl (v'.acct s))) fun t => by
          simp only [cut, c]; split
          · exact d _ _
          · rfl
        have ln : v.out.length = v'.out.length := by simpa [view] using congrArg List.length a
        refine ⟨List.cons_eq_cons.2 ⟨this.1, a⟩, upd_rel b this.2.1, c, fun i => ?_⟩
        simp only [sstep, ← ln, ← c] at this ⊢
        exact upd_rel (p := fun g g' : Log En => ∀ t, (g t).map le = (g' t).map le) d
          (upd_rel (p := fun x y : Option En => x.map le = y.map le) (d _) this.2.2) i
      | kill => exact ⟨z, upd_rel b .done, c, d⟩
      | fork => exact ⟨z, upd_rel b (b _), by simp only [sstep, c], d⟩
      | nop => exact ⟨z, b, c, d⟩
  exact this.1
/-- if the leakage of G0 is free of keys and coins, so is that of G+, for every E that acts on leakage -/
theorem lr_view (Ok : Q → Prop) (N : Shape T L Q M R) (hN : Blind lk N) (Inv : K → C → Prop) (lab : C → L) (c0 : C)
    (P : K → Q → Co → Prog C En M R) (S : K → Q → Co → SProg L En M R)
    (a : ∀ k, Inv k c0) (b : lab c0 = N.l0) (h : ∀ k q z, Ok q → Ref N (Inv k) lab (N.init q) (P k q z) (S k q z))
    (key key' coin coin') (hS : FreeG0 lk S key key' coin coin') (E : List (Option Pb) → Op Q R) (n)
    (f : Fed Ok c0 P key coin (E ∘ view lk) n) (f' : Fed Ok c0 P key' coin' (E ∘ view lk) n) :
    view lk (run c0 P key coin (E ∘ view lk) n).out = view lk (run c0 P key' coin' (E ∘ view lk) n).out :=
  lr_rel Ok N (lkR lk) ⟨rfl, rfl, fun _ _ e => congrArg _ e, fun _ _ _ _ e f => congr (congrArg _ e) f,
      fun _ _ _ _ _ _ _ _ e f g o => by cases e; cases f; cases g; exact hN _ _ _ _ _ o⟩
    Inv lab c0 P S a b h (fun E' hE => hS E' fun x y e => by
      have := hE x y e
      generalize E' x = u at this; generalize E' y = v at this
      cases this with
      | start _ _ _ q => cases q; rfl
      | step _ _ q q' => cases q; cases q'; rfl
      | _ => rfl) _
    (fun x y e => by
      have e : view lk x = view lk y := e
      simp only [Function.comp, e]; cases E _ <;> constructor <;> rfl) n f f'
/-- the case of Same: the leakage of G+ is free of keys, coins and logs -/
theorem lr_lk (Ok : Q → Prop) (N : Shape T L Q M R) (hN : Blind lk N) (Inv : K → C → Prop) (lab : C → L) (c0 : C)
    (P : K → Q → Co → Prog C En M R) (S : K → Q → Co → SProg L En M R)
    (a : ∀ k, Inv k c0) (b : lab c0 = N.l0) (h : ∀ k q z, Ok q → Ref N (Inv k) lab (N.init q) (P k q z) (S k q z))
    (hS : ∀ k k' q z z', Same lk (S k q z) (S k' q z')) (key key' coin coin') (E : List (Option Pb) → Op Q R) (n)
    (f : Fed Ok c0 P key coin (E ∘ view lk) n) (f' : Fed Ok c0 P key' coin' (E ∘ view lk) n) :
    view lk (run c0 P key coin (E ∘ view lk) n).out = view lk (run c0 P key' coin' (E ∘ view lk) n).out :=
  lr_view lk Ok N hN Inv lab c0 P S a b h _ _ _ _
    (fun E' hE => g0_same (T := T) lk hS _ _ _ _ E' fun x y e => by rw [hE x y e]; cases E' y <;> constructor <;> rfl) E n f f'
end Lk

/-! First instance: one record, written at the range end (torn, then good); range read from the cache height; a keyed log entry
written BEFORE the release. -/
section Cache
variable {B BH St Rq : Type} [DecidableEq BH]
abbrev Ca (BH St : Type) := Option (MemorylessTrace.Rec BH St)
def lab : Ca BH St → Option BH | some r => if r.ok then some r.bh else none | none => none
def ht (H : List B → BH) (l : Option BH) (ch : List B) : Nat → Nat
  | 0 => 0
  | n+1 => if l = some (H (ch.take (n+1))) then n+1 else ht H l ch n
def res (H : List B → BH) (f : St → B → St) (s0 : St) (c : Ca BH St) (ch : List B) : St :=
  match ht H (lab c) ch ch.length, c with
  | n+1, some r => (ch.drop (n+1)).foldl f r.st
  | _, _ => ch.foldl f s0
def CInv (H : List B → BH) (f : St → B → St) (s0 : St) (c : Ca BH St) : Prop :=
  ∀ r, c = some r → r.ok = true → ∃ ch, r.bh = H ch ∧ r.st = ch.foldl f s0
theorem ht_ok {H : List B → BH} {l ch} : ∀ {m n}, ht H l ch m = n+1 → l = some (H (ch.take (n+1)))
  | 0, _, e => nomatch e
  | m+1, _, e => by
    unfold ht at e; split at e
    · next x => cases e; exact x
    · exact ht_ok e
theorem res_ok {H : List B → BH} (hH : ∀ x y, H x = H y → x = y) {f : St → B → St} {s0 c} (hc : CInv H f s0 c) (ch) :
    res H f s0 c ch = ch.foldl f s0 := by
  unfold res; split
  · next n r e =>
    have a := ht_ok e
    simp [lab] at a
    obtain ⟨ch', h1, h2⟩ := hc r rfl a.1
    rw [h2, hH _ _ (h1.symm.trans a.2), ← List.foldl_append, List.take_append_drop]
  · rfl
variable (H : List B → BH) (f : K → St → B → St) (s0 junk : St) (rng : Nat → Nat → M)
  (en : K → St → List B × Rq → Log En → Co → En) (g : K → St → List B × Rq → Log En → Co → M)
def scanP (wr : St → Bool) : K → List B × Rq → Co → Prog (Ca BH St) En M R := fun k q z =>
  .read fun c => .send (rng (ht H (lab c) q.1 q.1.length) q.1.length) <|
    let st := res H (f k) s0 c q.1
    .write (fun d => if wr st then some ⟨false, H q.1, junk⟩ else d) <|
    .write (fun d => if wr st then some ⟨true, H q.1, st⟩ else d) <|
    .rlog fun lg => .wlog (en k st q lg z) <| .send (g k st q lg z) .done
def scanS : K → List B × Rq → Co → SProg (Option BH) En M R := fun k q z =>
  .ask fun l => .send (rng (ht H l q.1 q.1.length) q.1.length) <| .tau <| .tau <|
    .rlog fun lg => .wlog (en k (q.1.foldl (f k) s0) q lg z) <| .send (g k (q.1.foldl (f k) s0) q lg z) .done
def scanN : Shape (Nat × Option BH) (Option BH) (List B × Rq) M R where
  l0 := none
  dead := (0, none)
  init q := (4, some (H q.1))
  eff t l := match t.1 with | 2 => none | 1 => t.2 | _ => l
  nxt t _ _ _ := (t.1 - 1, t.2)
  dead_eff _ := rfl
  dead_nxt _ _ := rfl
theorem scan_ref (hH : ∀ x y, H x = H y → x = y) (k q z) :
    Ref (R := R) (scanN (Rq := Rq) H) (CInv H (f k) s0) lab ((scanN (M := M) (R := R) H).init q)
      (scanP H f s0 junk rng en g (fun _ => true) k q z) (scanS H f s0 rng en g k q z) := by
  refine .read (fun _ => rfl) fun c _ hc => .send (fun _ => rfl) fun _ _ => ?_
  simp only [res_ok hH hc]
  refine .write (fun d _ => ⟨fun r e ok => ?_, rfl⟩) fun _ _ => .write (fun d _ => ⟨fun r e _ => ?_, rfl⟩) fun _ _ =>
    .rlog (fun _ => rfl) fun _ _ _ => .wlog (fun _ => rfl) fun _ _ => .send (fun _ => rfl) fun _ _ =>
    .done (fun _ => rfl) (fun _ _ => rfl)
  · cases e; cases ok
  · cases e; exact ⟨_, rfl, rfl⟩
theorem scan_memoryless (hH : ∀ x y, H x = H y → x = y) (E : List (Option M) → Op (List B × Rq) R) (key coin n) :
    (run none (scanP H f s0 junk rng en g fun _ => true) key coin E n).out =
      (srun (scanS H f s0 rng en g) key coin (sim (scanN H) E) n).out :=
  refine_shape _ E (fun k => CInv H (f k) s0) lab none _ _ key coin ⟨fun _ _ e => (nomatch e), rfl⟩
    (fun _ _ _ => scan_ref H f s0 junk rng en g hH ..) n
end Cache

/-! Second instance: one record, for the block fin below the range end; it names the setting sg (birthday, read level) on which f
depends; gd is any keyless overwrite rule (e.g. never from a lower height); the range is sent before the log is read. -/
section RecordInstances
variable {B BH St Rq Sg : Type} [DecidableEq BH] [DecidableEq Sg]
abbrev Lb (Sg BH : Type) := Option (Sg × Nat × BH)
abbrev CaRec (Sg BH St : Type) := Option (MemorylessTrace.Rec (Sg × Nat × BH) St)
abbrev QRead (B Sg Rq : Type) := List B × Sg × Rq
/-- read height; chk = false deletes the test of the setting -/
def use (chk : Bool) (H : List B → BH) (q : QRead B Sg Rq) : Lb Sg BH → Nat
  | some (sg, n, bh) => if (chk = true → sg = q.2.1) ∧ bh = H (q.1.take n) then n else 0
  | none => 0
def base (s0 : St) (u : Nat) (c : CaRec Sg BH St) : St := match u, c with | _+1, some r => r.st | _, _ => s0
open MemorylessTrace (Clean)
def InvRec (G : List B → Prop) (H : List B → BH) (f : Sg → St → B → St) (s0 : St) (c : CaRec Sg BH St) : Prop :=
  ∀ r, c = some r → r.ok = true → ∃ ch, G ch ∧ r.bh.2.2 = H ch ∧ r.st = ch.foldl (f r.bh.1) s0
theorem base_ok {G} {H : List B → BH} (hH : Clean G H) {f : Sg → St → B → St} {s0 c} (hc : InvRec G H f s0 c)
    {q : QRead B Sg Rq} (hq : G q.1) : base s0 (use true H q (lab c)) c = (q.1.take (use true H q (lab c))).foldl (f q.2.1) s0 := by
  rcases c with _ | ⟨ok, ⟨sg, n, bh⟩, st⟩
  · rfl
  cases ok
  · rfl
  simp only [lab, use, ite_true]
  split
  · next x =>
    obtain ⟨ch, h0, h1, h2⟩ := hc _ rfl rfl
    cases n
    · rfl
    · simp only [base] at *; rw [h2, hH.inj _ _ h0 (hH.take _ _ hq) (h1.symm.trans x.2), x.1 trivial]
  · rfl
variable (chk : Bool) (fin : Nat) (H : List B → BH) (gd : QRead B Sg Rq → Lb Sg BH → Bool) (f : K → Sg → St → B → St) (s0 junk : St)
  (rng : Sg → Nat → Nat → M) (en : K → St → QRead B Sg Rq → Log En → Co → En) (g : K → St → QRead B Sg Rq → Log En → Co → M)
def new (q : QRead B Sg Rq) : Sg × Nat × BH := (q.2.1, q.1.length - fin, H (q.1.take (q.1.length - fin)))
def recP : K → QRead B Sg Rq → Co → Prog (CaRec Sg BH St) En M R := fun k q z =>
  .read fun c =>
    let u := use chk H q (lab c)
    let n := q.1.length - fin
    let st := (q.1.drop u).foldl (f k q.2.1) (base s0 u c)
    .send (rng q.2.1 u q.1.length) <|
    .write (fun d => if u ≤ n ∧ gd q (lab d) then some ⟨false, new fin H q, junk⟩ else d) <|
    .write (fun d => if u ≤ n ∧ gd q (lab d) then
      some ⟨true, new fin H q, ((q.1.take n).drop u).foldl (f k q.2.1) (base s0 u c)⟩ else d) <|
    .rlog fun lg => .wlog (en k st q lg z) <| .send (g k st q lg z) .done
def recS : K → QRead B Sg Rq → Co → SProg (Lb Sg BH) En M R := fun k q z =>
  .ask fun l => .send (rng q.2.1 (use true H q l) q.1.length) <| .tau <| .tau <|
    .rlog fun lg => .wlog (en k (q.1.foldl (f k q.2.1) s0) q lg z) <| .send (g k (q.1.foldl (f k q.2.1) s0) q lg z) .done
def recN : Shape (Option (Nat × Nat × QRead B Sg Rq)) (Lb Sg BH) (QRead B Sg Rq) M R where
  l0 := none
  dead := none
  init q := some (4, 0, q)
  eff t l := match t with
    | some (2, u, q) => if u ≤ q.1.length - fin ∧ gd q l then none else l
    | some (1, u, q) => if u ≤ q.1.length - fin ∧ gd q l then some (new fin H q) else l
    | _ => l
  nxt t l _ _ := match t with
    | some (4, _, q) => some (3, use true H q l, q)
    | some (i+1, u, q) => some (i, u, q)
    | _ => none
  dead_eff _ := rfl
  dead_nxt _ _ := rfl
theorem refRec {G} (hH : Clean G H) (k q z) (hq : G q.1) :
    Ref (R := R) (recN fin H gd) (InvRec G H (f k) s0) lab ((recN (M := M) (R := R) fin H gd).init q)
      (recP true fin H gd f s0 junk rng en g k q z) (recS H f s0 rng en g k q z) := by
  refine .read (fun _ => rfl) fun c _ hc => .send (fun _ => rfl) fun _ _ => ?_
  simp only [base_ok hH hc hq, ← List.foldl_append, List.take_append_drop]
  refine .write (fun d hd => ?_) fun _ _ => .write (fun d hd => ?_) fun _ _ =>
    .rlog (fun _ => rfl) fun _ _ _ => .wlog (fun _ => rfl) fun _ _ => .send (fun _ => rfl) fun _ _ =>
    .done (fun _ => rfl) (fun _ _ => rfl)
  · simp only [recN]; split
    · exact ⟨fun r e ok => (by cases e; cases ok), rfl⟩
    · exact ⟨hd, rfl⟩
  · simp only [recN]; split
    · next x =>
      refine ⟨fun r e _ => ?_, rfl⟩
      cases e; refine ⟨_, hH.take _ _ hq, rfl, ?_⟩
      have : q.1.take (use true H q (lab c)) = (q.1.take (q.1.length - fin)).take (use true H q (lab c)) := by
        rw [List.take_take, Nat.min_eq_left x.1]
      simp only [new]; rw [this, List.take_append_drop]
    · exact ⟨hd, rfl⟩
theorem refine_rec {G} (hH : Clean G H) (E : List (Option M) → Op (QRead B Sg Rq) R) (key coin n)
    (fed : Fed (G ·.1) none (recP true fin H gd f s0 junk rng en g) key coin E n) :
    (run none (recP true fin H gd f s0 junk rng en g) key coin E n).out =
      (srun (recS H f s0 rng en g) key coin (sim (recN fin H gd) E) n).out :=
  refine_shape_on _ _ E (fun k => InvRec G H (f k) s0) lab none _ _ key coin ⟨fun _ _ e => (nomatch e), rfl⟩
    (fun _ _ _ => refRec fin H gd f s0 junk rng en g hH _ _ _) n fed
/-! Third instance: a record that is rewound. It names the setting and holds, for blocks among the last w scanned, the height, the hash and
the scan state at that block, which stands for undo data. The range starts at its newest block in the chain of the request. -/
abbrev Mark (BH : Type) := Nat × BH
abbrev UndoLb (Sg BH : Type) := Option (Sg × List (Mark BH))
structure Undo (Sg BH St : Type) where
  ok : Bool
  sg : Sg
  es : List (Mark BH × St)
def labU : Option (Undo Sg BH St) → UndoLb Sg BH | some r => if r.ok then some (r.sg, r.es.map (·.1)) else none | none => none
def inCh (q : QRead B Sg Rq) (e : Mark BH) : Bool := decide (e.1 ≤ q.1.length ∧ e.2 = H (q.1.take e.1))
/-- the retained blocks that lie in the chain of the request -/
def liveL (q : QRead B Sg Rq) : UndoLb Sg BH → List (Mark BH)
  | some (sg, l) => if sg = q.2.1 then l.filter (inCh H q) else []
  | none => []
def liveE (q : QRead B Sg Rq) : Option (Undo Sg BH St) → List (Mark BH × St)
  | some r => if r.ok then if r.sg = q.2.1 then r.es.filter (inCh H q ·.1) else [] else []
  | none => []
def top : List (Mark BH) → Nat | [] => 0 | e :: l => if top l < e.1 then e.1 else top l
def topSt : List (Mark BH × St) → St | [] => s0 | e :: l => if top (l.map (·.1)) < e.1.1 then e.2 else topSt l
def fresh (w u n : Nat) : List Nat := (List.range (n + 1)).filter fun j => u < j ∧ n < j + w
def newL (w : Nat) (q : QRead B Sg Rq) (l : UndoLb Sg BH) : List (Mark BH) :=
  (liveL H q l).filter (q.1.length < ·.1 + w) ++ (fresh w (top (liveL H q l)) q.1.length).map fun j => (j, H (q.1.take j))
variable (w : Nat) (gu : QRead B Sg Rq → UndoLb Sg BH → Bool)
def undoP : K → QRead B Sg Rq → Co → Prog (Option (Undo Sg BH St)) En M R := fun k q z =>
  .read fun c =>
    let u := top (liveL H q (labU c))
    let b := topSt s0 (liveE H q c)
    let st := (q.1.drop u).foldl (f k q.2.1) b
    let es := (liveE H q c).filter (q.1.length < ·.1.1 + w) ++
      (fresh w u q.1.length).map fun j => ((j, H (q.1.take j)), ((q.1.take j).drop u).foldl (f k q.2.1) b)
    .send (rng q.2.1 u q.1.length) <|
    .write (fun d => if gu q (labU d) then some ⟨false, q.2.1, es.map fun e => (e.1, junk)⟩ else d) <|
    .write (fun d => if gu q (labU d) then some ⟨true, q.2.1, es⟩ else d) <|
    .rlog fun lg => .wlog (en k st q lg z) <| .send (g k st q lg z) .done
def undoS : K → QRead B Sg Rq → Co → SProg (UndoLb Sg BH) En M R := fun k q z =>
  .ask fun l => .send (rng q.2.1 (top (liveL H q l)) q.1.length) <| .tau <| .tau <|
    .rlog fun lg => .wlog (en k (q.1.foldl (f k q.2.1) s0) q lg z) <| .send (g k (q.1.foldl (f k q.2.1) s0) q lg z) .done
def undoN : Shape (Option (Nat × UndoLb Sg BH × QRead B Sg Rq)) (UndoLb Sg BH) (QRead B Sg Rq) M R where
  l0 := none
  dead := none
  init q := some (4, none, q)
  eff t l := match t with
    | some (2, _, q) => if gu q l then none else l
    | some (1, r, q) => if gu q l then some (q.2.1, newL H w q r) else l
    | _ => l
  nxt t l _ _ := match t with
    | some (4, _, q) => some (3, l, q)
    | some (i+1, r, q) => some (i, r, q)
    | _ => none
  dead_eff _ := rfl
  dead_nxt _ _ := rfl
/-- each retained block has the scan state of a chain of G with that hash -/
def InvU (G : List B → Prop) (f : Sg → St → B → St) (c : Option (Undo Sg BH St)) : Prop :=
  ∀ r, c = some r → r.ok = true → ∀ e ∈ r.es, ∃ ch, G ch ∧ e.1.2 = H ch ∧ e.2 = ch.foldl (f r.sg) s0
theorem live_lab (q : QRead B Sg Rq) (c : Option (Undo Sg BH St)) : (liveE H q c).map (·.1) = liveL H q (labU c) := by
  rcases c with _ | ⟨ok, sg, es⟩
  · rfl
  cases ok
  · rfl
  simp only [liveE, labU, liveL, ite_true]
  split
  · simp [List.filter_map, Function.comp_def]
  · rfl
theorem live_ok {G} (hH : Clean G H) {f : Sg → St → B → St} {c} (hc : InvU H s0 G f c) {q : QRead B Sg Rq} (hq : G q.1) :
    ∀ e ∈ liveE H q c, e.1.2 = H (q.1.take e.1.1) ∧ e.2 = (q.1.take e.1.1).foldl (f q.2.1) s0 := by
  rcases c with _ | ⟨ok, sg, es⟩
  · exact fun _ m => nomatch m
  cases ok
  · exact fun _ m => nomatch m
  simp only [liveE, ite_true]
  split
  · next x =>
    intro e m
    obtain ⟨m, i⟩ := List.mem_filter.1 m
    have i := (of_decide_eq_true i).2
    obtain ⟨ch, h0, h1, h2⟩ := hc _ rfl rfl e m
    exact ⟨i, by rw [h2, hH.inj _ _ h0 (hH.take _ _ hq) (h1.symm.trans i), ← x]⟩
  · exact fun _ m => nomatch m
omit [DecidableEq BH] in
theorem topSt_ok (F : Nat → St) (z : F 0 = s0) : ∀ l : List (Mark BH × St), (∀ e ∈ l, e.2 = F e.1.1) → topSt s0 l = F (top (l.map (·.1)))
  | [], _ => z.symm
  | e :: l, h => by
    simp only [topSt, top, List.map_cons]
    split
    · exact h e (.head _)
    · exact topSt_ok F z l fun x m => h x (.tail _ m)
theorem refUndo {G} (hH : Clean G H) (k q z) (hq : G q.1) :
    Ref (R := R) (undoN H w gu) (InvU H s0 G (f k)) labU ((undoN (M := M) (R := R) H w gu).init q)
      (undoP H f s0 junk rng en g w gu k q z) (undoS H f s0 rng en g k q z) := by
  refine .read (fun _ => rfl) fun c _ hc => .send (fun _ => rfl) fun _ _ => ?_
  have lv := live_ok H s0 hH hc hq
  have b : topSt s0 (liveE H q c) = (q.1.take (top (liveL H q (labU c)))).foldl (f k q.2.1) s0 := by
    rw [← live_lab]; exact topSt_ok s0 (fun n => (q.1.take n).foldl (f k q.2.1) s0) rfl _ fun e m => (lv e m).2
  simp only [b, ← List.foldl_append, List.take_append_drop]
  refine .write (fun d hd => ?_) fun _ _ => .write (fun d hd => ?_) fun _ _ =>
    .rlog (fun _ => rfl) fun _ _ _ => .wlog (fun _ => rfl) fun _ _ => .send (fun _ => rfl) fun _ _ =>
    .done (fun _ => rfl) (fun _ _ => rfl)
  · simp only [undoN]; split
    · exact ⟨fun r e ok => (by cases e; cases ok), rfl⟩
    · exact ⟨hd, rfl⟩
  · simp only [undoN]; split
    · refine ⟨fun r e _ x m => ?_, ?_⟩
      · cases e
        rcases List.mem_append.1 m with m | m
        · exact ⟨_, hH.take _ _ hq, lv x (List.mem_filter.1 m).1⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
          have hj := (of_decide_eq_true (List.mem_filter.1 hj).2).1
          refine ⟨_, hH.take _ j hq, rfl, ?_⟩
          have : q.1.take (top (liveL H q (labU c))) = (q.1.take j).take (top (liveL H q (labU c))) := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)]
          simp only; rw [this, List.take_append_drop]
      · refine congrArg (fun l => some (q.2.1, l)) ?_
        simp only [newL, ← live_lab, List.map_append, List.map_map, List.filter_map, Function.comp_def]
    · exact ⟨hd, rfl⟩
theorem refine_undo {G} (hH : Clean G H) (E : List (Option M) → Op (QRead B Sg Rq) R) (key coin n)
    (fed : Fed (G ·.1) none (undoP H f s0 junk rng en g w gu) key coin E n) :
    (run none (undoP H f s0 junk rng en g w gu) key coin E n).out =
      (srun (undoS H f s0 rng en g) key coin (sim (undoN H w gu) E) n).out :=
  refine_shape_on _ _ E (fun k => InvU H s0 G (f k)) labU none _ _ key coin ⟨fun _ _ e => (nomatch e), rfl⟩
    (fun _ _ _ => refUndo H f s0 junk rng en g w gu hH _ _ _) n fed
theorem reads_freeUndo {G} (hH : Clean G H) {Pb : Type} (lk : M → Pb)
    (hg : ∀ k k' s s' q l l' z z', lk (g k s q l z) = lk (g k' s' q l' z')) (key key' coin coin')
    (E : List (Option Pb) → Op (QRead B Sg Rq) R) (n)
    (a : Fed (G ·.1) none (undoP H f s0 junk rng en g w gu) key coin (E ∘ view lk) n)
    (b : Fed (G ·.1) none (undoP H f s0 junk rng en g w gu) key' coin' (E ∘ view lk) n) :
    view lk (run none (undoP H f s0 junk rng en g w gu) key coin (E ∘ view lk) n).out =
      view lk (run none (undoP H f s0 junk rng en g w gu) key' coin' (E ∘ view lk) n).out :=
  lr_lk lk (G ·.1) (undoN H w gu) (fun _ _ _ _ _ _ => rfl) _ labU _ _ (undoS H f s0 rng en g)
    (fun _ _ e => (nomatch e)) rfl (refUndo H f s0 junk rng en g w gu hH)
    (fun _ _ _ _ _ => .ask fun _ => .send rfl <| .tau <| .tau <| .rlog fun _ _ => .wlog <| .send (hg ..) .done) _ _ _ _ _ _ a b
/-- the labels after a first scan and any number of scans of longer chains, each of which writes its record -/
inductive Synced (sg : Sg) : List B → List (Mark BH) → Prop
  | first (C : List B) (rq : Rq) : Synced sg C (newL H w (C, sg, rq) none)
  | grow {C : List B} {l : List (Mark BH)} (D : List B) (rq : Rq) : Synced sg C l → Synced sg (C ++ D) (newL H w (C ++ D, sg, rq) (some (sg, l)))
omit [DecidableEq BH] in
theorem top_le {n} : ∀ {l : List (Mark BH)}, (∀ e ∈ l, e.1 ≤ n) → top l ≤ n
  | [], _ => Nat.zero_le _
  | e :: l, h => by
    have := top_le (l := l) fun x m => h x (.tail _ m)
    have := h e (.head _)
    simp only [top]; split <;> omega
omit [DecidableEq BH] in
theorem le_top {e : Mark BH} : ∀ {l}, e ∈ l → e.1 ≤ top l
  | x :: l, m => by
    simp only [top]
    rcases List.mem_cons.1 m with rfl | m
    · split <;> omega
    · have := le_top m; split <;> omega
theorem synced_full {sg : Sg} {C l} (h : Synced (Rq := Rq) H w sg C l) :
    (∀ e ∈ l, e.1 ≤ C.length) ∧ ∀ n, 0 < n → n ≤ C.length → C.length < n + w → (n, H (C.take n)) ∈ l := by
  induction h with
  | first C rq =>
    simp only [newL, liveL, top, fresh, List.filter_nil, List.nil_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by rintro _ ⟨j, a, rfl⟩; exact Nat.le_of_lt_succ a.1, fun n a b c => ⟨n, ⟨by omega, a, c⟩, rfl⟩⟩
  | @grow C l D rq _ ih =>
    have t : top (l.filter (inCh H (C ++ D, sg, rq))) ≤ C.length := top_le fun e m => ih.1 e (List.mem_filter.1 m).1
    have ln : (C ++ D).length = C.length + D.length := List.length_append
    simp only [newL, liveL, ite_true, fresh, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨?_, fun n a b c => ?_⟩
    · rintro e (⟨⟨m, _⟩, _⟩ | ⟨j, a, rfl⟩)
      · have := ih.1 e m; omega
      · exact Nat.le_of_lt_succ a.1
    · by_cases x : n ≤ C.length
      · refine .inl ⟨⟨?_, decide_eq_true ⟨b, rfl⟩⟩, c⟩
        rw [List.take_append_of_le_length x]; exact ih.2 n a x (by omega)
      · exact .inr ⟨n, ⟨by omega, by omega, c⟩, rfl⟩
/-- after any such scans, the range for a reorganization of fewer than w blocks starts no lower than the fork -/
theorem rewinds {sg : Sg} {C C' l} (h : Synced (Rq := Rq) H w sg C l) (rq : Rq) {m} (e : C'.take m = C.take m)
    (a : m ≤ C.length) (b : m ≤ C'.length) (c : C.length < m + w) : m ≤ top (liveL H (C', sg, rq) (some (sg, l))) := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    refine le_top (e := (m + 1, H (C.take (m + 1)))) ?_
    simp only [liveL, ite_true]
    exact List.mem_filter.2 ⟨(synced_full H w h).2 _ (by omega) a c, decide_eq_true ⟨b, by rw [e]⟩⟩
end RecordInstances

section Ex
def script {Q : Type} (l : List (Op Q Unit)) : List (Option Nat) → Op Q Unit := fun os => l.getD os.length (.kill 9)
def steps {Q : Type} (s n : Nat) : List (Op Q Unit) := List.replicate n (.step s ())
def hits (k s b : Nat) : Nat := if b = k then s + 1 else s
def cnt (lg : Log Unit) : Nat := ((List.range 40).filterMap lg).length
/-- messages: 100 + start of the range; then the number of log entries seen (pending approvals) -/
def pX (wr : Nat → Bool) : Nat → List Nat × Unit → Nat → Prog (Ca (List Nat) Nat) Unit Nat Unit :=
  scanP id hits 0 99 (fun a _ => 100 + a) (fun _ _ _ _ _ => ()) (fun _ _ _ lg _ => cnt lg) wr
def sX : Nat → List Nat × Unit → Nat → SProg (Option (List Nat)) Unit Nat Unit :=
  scanS id hits 0 (fun a _ => 100 + a) (fun _ _ _ _ _ => ()) (fun _ _ _ lg _ => cnt lg)
def sc (n : Nat) (mid : List (Op (List Nat × Unit) Unit)) (ch : List Nat) : List (Op (List Nat × Unit) Unit) :=
  .start 0 (0,0) ([7], ()) 0 :: steps 0 n ++ mid ++ .start 1 (0,0) (ch, ()) 1 :: steps 1 7
def sent (wr : Nat → Bool) (k : Nat) (l : List (Op (List Nat × Unit) Unit)) : List Nat :=
  ((run none (pX wr) (fun _ => k) id (script l) l.length).out.filterMap id).reverse
/-- full run; reorg; crash after the torn write; crash between log write and release; entry lost; restore -/
theorem sane : sent (fun _ => true) 7 (sc 7 [] [7, 1]) = [100, 0, 101, 1] ∧ sent (fun _ => true) 7 (sc 7 [] [3, 1]) = [100, 0, 100, 1] ∧
    sent (fun _ => true) 7 (sc 3 [] [7, 1]) = [100, 100, 0] ∧ sent (fun _ => true) 7 (sc 6 [.kill 0] [7, 1]) = [100, 101, 1] ∧
    sent (fun _ => true) 7 (sc 7 [.install (0,0) 0 0 0 0 fun _ => false] [7, 1]) = [100, 0, 101, 0] ∧
    sent (fun _ => true) 7 (sc 7 [.install (0,0) 50 0 50 0 fun _ => true] [7, 1]) = [100, 0, 100, 0] := by decide +kernel
theorem sX_free (k k' E n) : (srun sX (fun _ => k) id E n).out = (srun sX (fun _ => k') id E n).out := by
  have : srun sX (fun _ => k) id E n = srun sX (fun _ => k') id E n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [srun, ih]; cases E _ <;> rfl
  rw [this]
/-- written at every range end: traffic is free of the key under all oracles -/
theorem every_end_free (k k' E n) :
    (run none (pX fun _ => true) (fun _ => k) id E n).out = (run none (pX fun _ => true) (fun _ => k') id E n).out :=
  (scan_memoryless id hits 0 99 _ _ _ (fun _ _ h => h) E _ id n).trans
    ((sX_free k k' _ n).trans (scan_memoryless id hits 0 99 _ _ _ (fun _ _ h => h) E _ id n).symm)
/-- negative: a cache that is written only on a hit still meets the invariant, but the next range shows the arrival, and no keyless E' exists -/
theorem hit_leaks : sent (· != 0) 7 (sc 7 [] [7, 1]) = [100, 0, 101, 1] ∧ sent (· != 0) 8 (sc 7 [] [7, 1]) = [100, 0, 100, 1] := by
  decide +kernel
theorem hit_no_sim : ¬ ∃ E', ∀ k n, (run none (pX (· != 0)) (fun _ => k) id (script (sc 7 [] [7, 1])) n).out =
    (srun sX (fun _ => k) id E' n).out := fun ⟨E', h⟩ => by
  have : sent (· != 0) 7 (sc 7 [] [7, 1]) = sent (· != 0) 8 (sc 7 [] [7, 1]) := by unfold sent; rw [h, h, sX_free]
  rw [hit_leaks.1, hit_leaks.2] at this; cases this

/-- limit of this form: log writes need no condition (entries are named by call), so a wallet that logs only on a hit, or counts
its log, passes the lemma; its leak or repeat is then a fact of G0 and must be excluded there. -/
def N0 : Shape Unit Unit Nat Nat Unit := ⟨(), (), fun _ => (), fun _ l => l, fun _ _ _ _ => (), fun _ => rfl, fun _ _ => rfl⟩
def logP : Nat → Nat → Nat → Prog Unit Unit Nat Unit := fun k q _ =>
  .rlog fun lg => .send (cnt lg) (if q = k then .wlog () .done else .done)
def logS : Nat → Nat → Nat → SProg Unit Unit Nat Unit := fun k q _ =>
  .rlog fun lg => .send (cnt lg) (if q = k then .wlog () .done else .done)
theorem log_ref (k q z) : Ref N0 (fun _ => True) id () (logP k q z) (logS k q z) := by
  refine .rlog (fun _ => rfl) fun _ _ _ => .send (fun _ => rfl) fun _ _ => ?_
  split
  · exact .wlog (fun _ => rfl) fun _ _ => .done (fun _ => rfl) (fun _ _ => rfl)
  · exact .done (fun _ => rfl) (fun _ _ => rfl)
def lsc (mid : List (Op Nat Unit)) : List (Op Nat Unit) := .start 0 (0,0) 7 0 :: steps 0 3 ++ mid ++ .start 1 (0,0) 7 1 :: steps 1 3
def g0 (k : Nat) (l : List (Op Nat Unit)) : List Nat := (srun logS (fun _ => k) id (sim N0 (script l)) l.length).out.filterMap id
theorem log_leaks_diskless : g0 7 (lsc []) = [1, 0] ∧ g0 8 (lsc []) = [0, 0] ∧
    g0 7 (lsc [.install (0,0) 0 0 0 0 fun _ => false]) = [0, 0] := by decide +kernel
/-- limits: a counter kept as the label and coins kept in the log pass refine_shape; G0 itself must then be checked (Same fails for logS) -/
def Nc : Shape (Option Nat × Bool) Nat Unit Nat Unit where
  l0 := 0
  dead := (none, false)
  init _ := (none, true)
  eff t l := match t.1 with | some n => n+1 | none => l
  nxt t l _ _ := if t.2 then (some l, false) else (none, false)
  dead_eff _ := rfl
  dead_nxt _ _ := rfl
theorem ctr_passes : Ref (En := Unit) Nc (fun _ => True) id (Nc.init ()) (.read fun n => .write (fun _ => n+1) (.send n .done))
    (.ask fun n => .tau (.send n .done)) :=
  .read (fun _ => rfl) fun _ _ _ => .write (fun _ _ => ⟨trivial, rfl⟩) fun _ _ => .send (fun _ => rfl) fun _ _ => .done (fun _ => rfl) (fun _ _ => rfl)
theorem sto_passes (z : Nat) : Ref (C := Unit) N0 (fun _ => True) id () (.rlog fun g => .wlog z (.send ((g 2).getD z) .done))
    (.rlog fun g => .wlog z (.send ((g 2).getD z) .done)) :=
  .rlog (fun _ => rfl) fun _ _ _ => .wlog (fun _ => rfl) fun _ _ => .send (fun _ => rfl) fun _ _ => .done (fun _ => rfl) (fun _ _ => rfl)
theorem log_not_same : ¬ Same id (logS 7 7 0) (logS 7 7 0) := fun h => by
  cases h; rename_i h
  have := h (fun _ => none) (fun _ => some ())
  cases this; rename_i x _
  exact absurd x (by decide +kernel)
/-- negative: write on a hit after an opaque keyed message (inr k). No Blind shape fits, whatever the invariant. -/
def hitP : Nat → Nat → Prog (Option Nat) Unit (Nat ⊕ Nat) Unit := fun k q =>
  .read fun c => .send (.inl (c.getD 0)) <| .send (.inr k) <| .write (fun d => if k = q then some q else d) .done
def hitS : Nat → SProg (Option Nat) Unit (Nat ⊕ Nat) Unit := fun k =>
  .ask fun l => .send (.inl (l.getD 0)) <| .send (.inr k) <| .tau .done
theorem hit_not_blind {T : Type} (N : Shape T (Option Nat) Nat (Nat ⊕ Nat) Unit) (b : Blind Sum.getLeft? N)
    (Inv : Nat → Option Nat → Prop) (i0 : ∀ k, Inv k none) : ¬ ∀ k q, Ref N (Inv k) id (N.init q) (hitP k q) (hitS k) := fun h => by
  have : ∀ k, (if k = 7 then some 7 else none) = N.eff (N.nxt (N.nxt (N.nxt (N.init 7) none () none) none () (some (.inl 0)))
      none () (some (.inr k))) none := fun k => by
    have a := h k 7
    cases a; rename_i a
    have a := a none () (i0 k)
    cases a; rename_i a
    have a := a none ()
    cases a; rename_i a
    have a := a none ()
    cases a with | write x y => exact (x none (i0 k)).2
  have a := this 7
  rw [b _ _ _ (some (.inr 7)) (some (.inr 8)) rfl, ← this 8] at a
  cases a
/-- runs, fin = 1, blocks are numbers, setting = birthday; messages: 100 + start of range, then the balance -/
def recProg (chk : Bool) : Nat → QRead Nat Nat Unit → Nat → Prog (CaRec Nat (List Nat) Nat) Unit Nat Unit :=
  recP chk 1 id (fun q l => match l with | some (sg, n, _) => sg != q.2.1 || n ≤ q.1.length - 1 | none => true)
    (fun _ bd s b => if bd ≤ b then s + b else s) 0 99 (fun _ a _ => 100 + a) (fun _ _ _ _ _ => ()) (fun _ s _ _ _ => s)
def sentRec (chk : Bool) (l : List (List Nat × Nat)) : List Nat :=
  let ops := l.flatMap fun x => Op.start 0 (0,0) (x.1, x.2, ()) 0 :: steps 0 7
  ((run none (recProg chk) id id (script ops) ops.length).out.filterMap id).reverse
/-- growth; a tip reorg keeps the record; a stale view does not overwrite it; a lower birthday rescans -/
theorem saneRec : sentRec true [([1,2,3], 0), ([1,2,3,4], 0)] = [100, 6, 102, 10] ∧ sentRec true [([1,2,3], 0), ([1,2,9], 0)] = [100, 6, 102, 12] ∧
    sentRec true [([1,2,3,4], 0), ([1,2], 0), ([1,2,3,4], 0)] = [100, 10, 100, 3, 103, 10] ∧
    sentRec true [([1,2,3], 2), ([1,2,3], 0)] = [100, 5, 100, 6] := by decide +kernel
/-- negative: the record does not fix the setting: after lowering the birthday a note is missed -/
theorem bd_missed : sentRec false [([1,2,3], 2), ([1,2,3], 0)] = [100, 5, 102, 5] := by decide +kernel
def sentUndo (w : Nat) (l : List (List Nat)) : List Nat :=
  let ops := l.flatMap fun x => Op.start 0 (0,0) (x, (), ()) 0 :: steps 0 7
  ((run (En := Unit) none (undoP id (fun (_ : Nat) _ s b => s + b) 0 99 (fun _ a _ => 100 + a)
    (fun _ _ _ _ _ => ()) (fun _ s _ _ (_ : Nat) => s) w fun _ _ => true) id id (script ops) ops.length).out.filterMap id).reverse
/-- w = 3, a scan at every block: reorganizations of one and two blocks are read from the fork, one of three from the start -/
theorem saneUndo :
    sentUndo 3 [[1,2,3], [1,2,3,4], [1,2,3,4,5], [1,2,3,4,5,6], [1,2,3,4,5,9]] = [100, 6, 103, 10, 104, 15, 105, 21, 105, 24] ∧
    sentUndo 3 [[1,2,3], [1,2,3,4], [1,2,3,4,5], [1,2,3,9,9], [1,2,3,7]] = [100, 6, 103, 10, 104, 15, 103, 24, 103, 13] ∧
    sentUndo 3 [[1,2,3,4], [1,2,3,4,5], [1,2,9,9,9]] = [100, 10, 104, 15, 100, 30] := by
  decide +kernel
/-- w = 128: a reorganization of 127 blocks is read from the fork, one of 128 from the start -/
theorem undo128 : (sentUndo 128 [List.range 200, List.range 73 ++ List.replicate 127 999])[2]? = some 173 ∧
    (sentUndo 128 [List.range 200, List.range 72 ++ List.replicate 128 999])[2]? = some 100 := by decide +kernel
/-- A wallet whose log steers a visible refusal: it logs its key and releases a keyed message (inr) if it sees no entry, and refuses
(inl) otherwise. The observer sees which. -/
def waitP : Nat → Unit → Nat → Prog Unit Nat (Unit ⊕ Nat) Unit := fun k _ z =>
  .rlog fun lg => if (List.range 40).any fun t => (lg t).isSome then .send (.inl ()) .done else .wlog k (.send (.inr (k + z)) .done)
def waitS : Nat → Unit → Nat → SProg Unit Nat (Unit ⊕ Nat) Unit := fun k _ z =>
  .rlog fun lg => if (List.range 40).any fun t => (lg t).isSome then .send (.inl ()) .done else .wlog k (.send (.inr (k + z)) .done)
def Nw : Shape Unit Unit Unit (Unit ⊕ Nat) Unit := ⟨(), (), fun _ => (), fun _ l => l, fun _ _ _ _ => (), fun _ => rfl, fun _ _ => rfl⟩
theorem wait_blind (key key' coin coin') (E : List (Option Bool) → Op Unit Unit) (n) :
    view Sum.isLeft (run () waitP key coin (E ∘ view Sum.isLeft) n).out =
      view Sum.isLeft (run () waitP key' coin' (E ∘ view Sum.isLeft) n).out := by
  refine lr_view Sum.isLeft (fun _ => True) Nw (fun _ _ _ _ _ _ => rfl) (fun _ _ => True) id () waitP waitS (fun _ => trivial) rfl
    (fun k q z _ => .rlog (fun _ => rfl) fun _ _ _ => ?_) _ _ _ _
    (g0_alike Sum.isLeft (fun _ => ()) (fun k k' q z z' => .rlog fun g g' e => ?_) _ _ _ _) E n
    (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ => trivial
  · split
    · exact .send (fun _ => rfl) fun _ _ => .done (fun _ => rfl) fun _ _ => rfl
    · exact .wlog (fun _ => rfl) fun _ _ => .send (fun _ => rfl) fun _ _ => .done (fun _ => rfl) fun _ _ => rfl
  · have : (fun t => (g t).isSome) = fun t => (g' t).isSome := funext fun t => by simpa using congrArg Option.isSome (e t)
    rw [this]; split
    · exact .send rfl .done
    · exact .wlog rfl (.send rfl .done)
def waited (mid : List (Op Unit Unit)) : List Bool :=
  let l := .start 0 (0,0) () 0 :: steps 0 3 ++ mid ++ .start 1 (0,0) () 1 :: steps 1 3
  ((view Sum.isLeft (run () waitP (fun _ => 7) id (fun os => l.getD os.length (.kill 9)) l.length).out).filterMap id).reverse
/-- the log changes what is seen, and the wallet is outside Same -/
theorem wait_steers : waited [] = [false, true] ∧ waited [.install (0,0) 0 0 0 0 fun _ => false] = [false, false] ∧
    ¬ Same Sum.isLeft (waitS 7 () 0) (waitS 7 () 0) := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  cases h; rename_i h
  have : Same Sum.isLeft (.wlog 7 (.send (.inr 7) .done)) (.send (.inl ()) .done : SProg Unit Nat (Unit ⊕ Nat) Unit) :=
    h (fun _ => none) (fun _ => some 0)
  cases this
end Ex
end MemorylessLogTrace
