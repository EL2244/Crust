import Proofs.StepEquations
import Proofs.AcceptedChain
import Proofs.Names
import Proofs.Lists
import LedgerSpec.Completeness
import HostPrograms.SharedHost
/-! Completeness calculus and obligations. -/
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop}
/-- C holds of all signature events and of all true product tests. -/
structure Fine (E : Env) (C : Ev → Prop) : Prop extends Good E C where
  sg : ∀ a k m, C (.sig a k m)
  sm : ∀ l r, l.Perm r → C (.same l r)
  comm : ∀ a b l r, l.Perm r → prod a b l = prod a b r
/-- If the calls among the first n events of p lie in C, then p returns within n events, with Q. -/
def Tot (E : Env) (C : Ev → Prop) (p : Pg α) (Q : α → Prop) (n : Nat) : Prop :=
  (∀ x, .call x ∈ (p.log E).take n → C (.call x)) → ∃ a, Ok E C p a ∧ (p.log E).length ≤ n ∧ Q a
theorem log_ok {p : Pg α} {a : α} {f : α → Pg β} (h1 : p.run E = some a) : (p >>= f).log E = p.log E ++ (f a).log E := by
  show (p.bind f).log E = _; rw [log_bind, h1]; rfl
theorem run_ok {p : Pg α} {a : α} {f : α → Pg β} (h1 : p.run E = some a) : (p >>= f).run E = (f a).run E := by
  show (p.bind f).run E = _; rw [run_bind, h1]; rfl
theorem Tot.mono {p : Pg α} {Q R : α → Prop} {n m : Nat} (h1 : Tot E C p Q n) (hq : ∀ a, Ok E C p a → Q a → R a) (hn : n ≤ m) : Tot E C p R m := fun hc =>
  let ⟨a, h2, h3, h4⟩ := h1 fun x hx => hc x ((List.take_subset_take_left _ hn) hx); ⟨a, h2, Nat.le_trans h3 hn, hq a h2 h4⟩
theorem Tot.le {p : Pg α} {Q : α → Prop} {n m : Nat} (h1 : Tot E C p Q n) (hn : n ≤ m := by omega) : Tot E C p Q m := h1.mono (fun _ _ h => h) hn
theorem Tot.bind {p : Pg α} {f : α → Pg β} {Q : α → Prop} {R : β → Prop} {n m : Nat} (h1 : Tot E C p Q n)
    (h2 : ∀ a, Ok E C p a → Q a → Tot E C (f a) R m) : Tot E C (p >>= f) R (n + m) := fun hc => by
  obtain ⟨a, h3, h4, h5⟩ := h1 fun x hx => hc x (by
    show _ ∈ ((p.bind f).log E).take _
    rw [log_bind, List.take_append]; exact List.mem_append_left _ (List.take_subset_take_left _ (Nat.le_add_right _ _) hx))
  rw [log_ok h3.1] at hc ⊢
  obtain ⟨b, h6, h7, h8⟩ := h2 a h3 h5 fun x hx => hc x (by
    rw [List.take_append]; exact List.mem_append_right _ (List.take_subset_take_left _ (by omega) hx))
  exact ⟨b, ok_bind.mpr ⟨a, h3, h6⟩, by rw [List.length_append]; omega, h8⟩
/-- The same with the budget k given: the rest gets k - n. -/
theorem Tot.then {p : Pg α} {f : α → Pg β} {Q : α → Prop} {R : β → Prop} {n k : Nat} (h1 : Tot E C p Q n)
    (h2 : ∀ a, Ok E C p a → Q a → Tot E C (f a) R (k - n)) (hn : n ≤ k := by omega) : Tot E C (p >>= f) R k := (h1.bind h2).le
theorem Tot.pure {a : α} {Q : α → Prop} {n : Nat} (h1 : Q a) : Tot E C (pure a) Q n := fun _ => ⟨a, ok_pure.mpr rfl, Nat.zero_le _, h1⟩
theorem Tot.h {t : Tag} {l : List W} : Tot E C (h t l) (Hs E C t l) 1 := fun hc =>
  have : Hs E C t l _ := ⟨hc _ (by simp [PrimeDesign.h, Pg.log]), rfl⟩; ⟨_, ok_h.mpr this, by simp [PrimeDesign.h, Pg.log], this⟩
/-- Rules for the head of a do-block. -/
theorem Tot.h_ {t : Tag} {l : List W} {f : W → Pg β} {R : β → Prop} {k : Nat} (h2 : ∀ w, Hs E C t l w → Tot E C (f w) R (k - 1)) (hn : 1 ≤ k := by omega) :
    Tot E C (PrimeDesign.h t l >>= f) R k := Tot.h.then (fun w _ => h2 w) hn
theorem Tot.need_ {p : Prop} [Decidable p] {f : Unit → Pg β} {R : β → Prop} {k : Nat} (h1 : p) (h2 : Tot E C (f ()) R k) : Tot E C (need p >>= f) R k := by
  unfold need; split; exact h2; contradiction
theorem Tot.get_ {o : Option α} {a : α} {f : α → Pg β} {R : β → Prop} {k : Nat} (h1 : o = some a) (h2 : Tot E C (f a) R k) : Tot E C (get o >>= f) R k := by
  subst h1; exact h2
/-- At most n events, whatever happens. A program known to run is total at its cost. -/
def Cost (E : Env) (p : Pg α) (n : Nat) : Prop := (p.log E).length ≤ n
theorem Ok.tot {p : Pg α} {a : α} {n : Nat} (h1 : Ok E C p a) (h2 : Cost E p n) : Tot E C p (· = a) n := fun _ => ⟨a, h1, h2, rfl⟩
theorem Cost.bind {p : Pg α} {f : α → Pg β} {n m : Nat} (h1 : Cost E p n) (h2 : ∀ a, p.run E = some a → Cost E (f a) m) : Cost E (p >>= f) (n + m) := by
  show ((p.bind f).log E).length ≤ _
  rw [log_bind, List.length_append]
  cases hp : p.run E with
  | none => exact Nat.add_le_add h1 (Nat.zero_le _)
  | some a => exact Nat.add_le_add h1 (h2 a hp)
theorem Cost.le {p : Pg α} {n m : Nat} (h1 : Cost E p n) (hn : n ≤ m := by omega) : Cost E p m := Nat.le_trans h1 hn
theorem Cost.pure {a : α} : Cost E (pure a : Pg α) 0 := Nat.le_refl _
theorem Cost.h {t : Tag} {l : List W} : Cost E (h t l) 1 := Nat.le_refl _
theorem Cost.need {p : Prop} [Decidable p] : Cost E (need p) 0 := by unfold PrimeDesign.need; split <;> exact Nat.le_refl _
theorem Cost.get {o : Option α} : Cost E (get o) 0 := by cases o <;> exact Nat.le_refl _
theorem Cost.mapM {f : α → Pg β} {n : Nat} : ∀ {l : List α}, (∀ a ∈ l, Cost E (f a) n) → Cost E (l.mapM f) (l.length * n)
  | [], _ => by rw [List.mapM_nil]; exact Cost.pure.le
  | a :: l, h1 => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul]
    exact ((h1 a List.mem_cons_self).bind fun _ _ => (Cost.mapM fun a ha => h1 a (List.mem_cons_of_mem _ ha)).bind fun _ _ => .pure).le
theorem Tot.mapM {f : α → Pg β} {R : α → β → Prop} {n : Nat} : ∀ {l : List α}, (∀ a ∈ l, Tot E C (f a) (R a) n) → Tot E C (l.mapM f) (All2 R l) (l.length * n)
  | [], _ => by rw [List.mapM_nil]; exact .pure .nil
  | a :: l, h1 => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul]
    exact ((h1 a List.mem_cons_self).bind fun _ _ h2 => (Tot.mapM fun a ha => h1 a (List.mem_cons_of_mem _ ha)).bind fun _ _ h3 =>
      .pure (n := 0) (.cons h2 h3)).le
theorem Tot.foldlM {f : β → α → Pg β} {g : β → Nat} (h1 : ∀ s a, Tot E C (f s a) (fun t => g t ≤ g s + 1) 1) :
    ∀ (l : List α) (s : β), Tot E C (l.foldlM f s) (fun t => g t ≤ g s + l.length) l.length
  | [], _ => .pure (Nat.le_refl _)
  | a :: l, s => by
    rw [List.foldlM_cons, List.length_cons]
    exact ((h1 s a).bind fun t _ k => (Tot.foldlM h1 l t).mono (fun _ _ _ => by omega) (Nat.le_refl _)).le
/-- p returns, whatever the hash does. -/
def Runs (E : Env) (p : Pg α) : Prop := (p.run E).isSome
theorem Tot.runs {p : Pg α} {Q n} (h1 : Tot E (fun _ => True) p Q n) : Runs E p := let ⟨_, h, _⟩ := h1 fun _ _ => trivial; Option.isSome_iff_exists.mpr ⟨_, h.1⟩
theorem Runs.bind {p : Pg α} {f : α → Pg β} (h1 : Runs E p) (h2 : ∀ a, Runs E (f a)) : Runs E (p >>= f) := by
  obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp h1; unfold Runs; rw [run_ok h]; exact h2 a
theorem find_uniq {l : List (Nat × W)} {e a} (h1 : (e, a) ∈ l) (h2 : ∀ f, (f, a) ∈ l → f = e) : l.find? (·.2 = a) = some (e, a) := by
  obtain ⟨⟨f, b⟩, hz⟩ := Option.isSome_iff_exists.mp (List.find?_isSome (p := (·.2 = a)).mpr ⟨_, h1, decide_eq_true rfl⟩)
  obtain rfl : b = a := of_decide_eq_true (List.find?_some (p := fun y : Nat × W => decide (y.2 = a)) hz)
  rw [hz, h2 f (List.mem_of_find?_eq_some hz)]
/-- No product test is logged. -/
def Quiet (E : Env) (p : Pg α) : Prop := ∀ l r, .same l r ∉ p.log E
theorem Quiet.bind {p : Pg α} {f : α → Pg β} (h1 : Quiet E p) (h2 : ∀ a, Quiet E (f a)) : Quiet E (p >>= f) := fun l r hm => by
  change _ ∈ (p.bind f).log E at hm
  rw [log_bind] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h1 l r hm
  · cases hp : p.run E <;> rw [hp] at hm
    · cases hm
    · exact h2 _ l r hm
theorem Quiet.pure {a : α} : Quiet E (pure a : Pg α) := fun _ _ hm => by cases hm
theorem Quiet.fail : Quiet E (.fail : Pg α) := fun _ _ hm => by cases hm
theorem Quiet.h {t : Tag} {l : List W} : Quiet E (h t l) := fun _ _ hm => by simp [PrimeDesign.h, Pg.log] at hm
theorem Quiet.need {p : Prop} [Decidable p] : Quiet E (need p) := by unfold PrimeDesign.need; split; exact .pure; exact .fail
theorem Quiet.get {o : Option α} : Quiet E (get o) := by cases o; exact .fail; exact .pure
theorem Quiet.sig {a : Nat} {y g : Str} {m : W} : Quiet E (.sig a y m g (Pure.pure ())) := fun _ _ hm => by
  simp only [Pg.log] at hm; split at hm <;> simp [Pure.pure, Pg.log] at hm
theorem Quiet.ite {p : Prop} [Decidable p] {x y : Pg α} (h1 : Quiet E x) (h2 : Quiet E y) : Quiet E (if p then x else y) := by split <;> assumption
theorem Quiet.mapM {f : α → Pg β} (h1 : ∀ a, Quiet E (f a)) : ∀ {l : List α}, Quiet E (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure
  | a :: l => by rw [List.mapM_cons]; exact (h1 a).bind fun _ => (Quiet.mapM h1).bind fun _ => .pure
theorem Quiet.foldlM {f : β → α → Pg β} (h1 : ∀ s a, Quiet E (f s a)) : ∀ {l : List α} {s : β}, Quiet E (l.foldlM f s)
  | [], _ => .pure
  | a :: l, s => by rw [List.foldlM_cons]; exact (h1 s a).bind fun _ => Quiet.foldlM h1
/-- Closes Quiet goals on unfolded do-blocks, with extra lemmas from the context. -/
macro "quiet" : tactic => `(tactic| repeat' (first | assumption | exact Quiet.pure | exact Quiet.h | exact Quiet.need | exact Quiet.get | exact Quiet.sig | exact Quiet.fail | apply Quiet.bind | apply Quiet.mapM | apply Quiet.foldlM | apply Quiet.ite | intro _))

variable {c : Cfg} {Hi : Hist} {ob : Nat → Option (Obj Hi)}
/-- b builds, within n events, a tree that evaluates within n events to an object with P. -/
def Mk (c : Cfg) (E : Env) (C : Ev → Prop) (ob : Nat → Option (Obj Hi)) (b : Bld Hi) (P : Option (Obj Hi) → Prop) (n : Nat) : Prop :=
  Tot E C b (fun d => P d.2 ∧ Ok E C (d.1.ev c ob) d.2 ∧ Cost E (d.1.ev c ob) n) n
theorem Mk.mono {b : Bld Hi} {P Q} {n m : Nat} (h1 : Mk c E C ob b P n) (hq : ∀ o, P o → Q o) (hn : n ≤ m := by omega) : Mk c E C ob b Q m :=
  Tot.mono h1 (fun _ _ h => ⟨hq _ h.1, h.2.1, h.2.2.le⟩) hn
theorem Mk.nil : Mk c E C ob .nil (· = none) 0 := Tot.pure ⟨rfl, ok_pure.mpr rfl, Cost.pure⟩
theorem Mk.pre {p : Pg α} {f : α → Bld Hi} {Q P} {n m : Nat} (h1 : Tot E C p Q n) (h2 : ∀ a, Ok E C p a → Q a → Mk c E C ob (f a) P m) :
    Mk c E C ob (p >>= f) P (n + m) := h1.bind fun a h3 h4 => Tot.mono (h2 a h3 h4) (fun _ _ h => ⟨h.1, h.2.1, h.2.2.le⟩) (Nat.le_refl _)
theorem Mk.node {wit} {l r : Bld Hi} {P Q : Option (Obj Hi) → Prop} {R : Obj Hi → Prop} {n m k : Nat} (h1 : Mk c E C ob l P n) (h2 : Mk c E C ob r Q m)
    (h3 : ∀ x y, P x → Q y → Tot E C (wit x y >>= fun w => step c w x y) R k) : Mk c E C ob (node c wit l r) (fun o => ∃ z, o = some z ∧ R z) (n + m + k) := by
  refine (Tot.bind h1 fun x _ hx => Tot.bind h2 fun y _ hy (hc : _) => ?_ : Tot _ _ _ _ (n + (m + k))).le
  have e : ((wit x.2 y.2 >>= fun w => step c w x.2 y.2 >>= fun o => Pure.pure (Tr.node w x.1 y.1, some o) : Bld Hi)).log E =
      (wit x.2 y.2 >>= fun w => step c w x.2 y.2).log E := by
    show (Pg.bind _ _).log E = (Pg.bind _ _).log E
    rw [log_bind, log_bind]; congr 3; funext w
    show (Pg.bind _ _).log E = _
    rw [log_bind]; cases (step c w x.2 y.2).run E <;> simp [Pure.pure, Pg.log]
  rw [e] at hc
  obtain ⟨z, h4, h5, h6⟩ := h3 _ _ hx.1 hy.1 hc
  obtain ⟨w, h7, h8⟩ := ok_bind.mp h4
  rw [log_ok h7.1, List.length_append] at h5
  refine ⟨(.node w x.1 y.1, some z), by simpa using ⟨h7, h8⟩, by rw [e, log_ok h7.1, List.length_append]; exact h5, ⟨z, rfl, h6⟩,
    by simpa [Tr.ev] using ⟨_, hx.2.1, _, hy.2.1, h8⟩, ?_⟩
  refine (hx.2.2.bind fun a ha => hy.2.2.bind fun b hb => Cost.bind (n := k) ?_ fun _ _ => .pure).le
  cases ha.symm.trans hx.2.1.1; cases hb.symm.trans hy.2.1.1
  exact Nat.le_trans (Nat.le_add_left _ _) h5
/-- A header that lift steps move. -/
def Lifts (c : Cfg) (f : W → Obj Hi) : Prop := ∀ w a r, step c (.lift w) (some (f a)) r = do Pure.pure (f (← Hi.lift (← kid r) w a))
/-- The words of epoch e; the budget of one service. -/
def epw (c : Cfg) (B : List Blk) (e : Nat) : List W := (B.zipIdx.filter (c.ep ·.2 = e)).flatMap (·.1.flatMap (·.2))
def unit (c : Cfg) (B : List Blk) : Nat := 2 ^ (c.cb + c.cd + 12) * ((B.flatMap (·.flatMap (·.2))).length + B.length + 2 ^ 16)
def Room (c : Cfg) (f : List W → W → W → Bool) (B : List Blk) (R x : W) (e : Nat) : Prop := (∀ b ∈ B, b.length * 2 ^ c.lgE ≤ 2 ^ c.dj) ∧ f (epw c B e) R x
theorem thin_of {v : View Hi} {R k} (few : ∀ b ∈ v.arch, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) (h1 : thin c Hi v R k) {x e}
    (hx : (x, e) ∈ (k.cm, k.e0) :: k.nfs.zipIdx) (h2 : k.e0 ≤ e) (h3 : e < c.ep v.ch.len) : Room c Hi.room v.arch (R x e) x e :=
  ⟨fun b hb => Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 2)) (few b hb), of_decide_eq_true (List.all_eq_true.mp h1 _ hx) ⟨h2, h3⟩⟩
def Serves (c : Cfg) (E : Env) (C : Ev → Prop) (ob : Nat → Option (Obj Hi)) (s : Svc Hi) (f : Option Hi.Ob → Hi.Wt → Pg Ext) (y : Ext) (n : Nat) : Prop :=
  ∃ P, Mk c E C ob s.b P n ∧ ∀ o, P o → Tot E C (s.w o) (fun w => ∃ k, kid o = Pure.pure k ∧ Tot E C (f k w) (· = y) n) n
/-- bd e: the boundary word into e. Pos a e: a can be lifted to tip e. -/
structure HLaws (c : Cfg) (K : HHost Hi) (E : Env) (C : Ev → Prop) (B : List Blk) (s : Hi.St) (bd : Nat → W) (Pos : W → Nat → Prop) : Prop where
  now : (Hi.seen s).find? (·.2 = K.tip s (K.now s)) = some (K.now s, K.tip s (K.now s)) ∧ c.ep B.length ≤ K.now s + 1 ∧ K.now s ≤ c.ep B.length ∧
    Pos (bd (K.now s)) (K.now s)
  seen : ∀ e a, (e, a) ∈ Hi.seen s → Pos a e ∧ (e, K.tip s e) ∈ Hi.seen s
  lift : ∀ ob f b e a n, Lifts c f → Pos a e → Mk c E C ob b (· = some (f a)) n → Mk c E C ob (K.lift B s e a b) (· = some (f (K.tip s e))) (n + unit c B)
  born : ∀ cm e0 l, (∀ b ∈ B, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) → Hs E C .cm l cm → cm ∈ epw c B e0 → K.now s ≤ e0 →
    c.hold ≤ B.length % 2 ^ c.lgE ∨ e0 < c.ep B.length →
    Tot E C (K.born B s cm e0) (fun w => Tot E C (Hi.born w cm e0) (fun r => r.1 = K.now s ∧ Pos r.2 r.1) (unit c B)) (unit c B)
  absent : ∀ ob R x e, e < K.now s → e < c.emax → Room c Hi.room B R x e → x ≠ 0 → x ∉ epw c B e →
    Serves c E C ob (K.absent B s R x e) (Hi.absent · · x) ⟨e, bd e, bd (e + 1)⟩ (unit c B)
  member : ∀ ob R x e, e < K.now s → e < c.emax → Room c Hi.room B R x e → x ∈ epw c B e →
    Serves c E C ob (K.member B s R x e) (Hi.member · · x) ⟨e, bd e, bd (e + 1)⟩ (unit c B)
  tick : ∀ b : Blk, b.length ≤ 2 ^ 16 → (b.flatMap (·.2)).length ≤ 2 ^ 16 → c.ep B.length ≤ c.emax → Tot E C (Hi.tick s B.length b) (fun _ => True) (unit c B)
  uniq : ∀ e a, (e, a) ∈ Hi.seen s → (Hi.seen s).find? (·.2 = a) = some (e, a)
  back : ∀ e, K.now s = e + 1 → c.ep B.length = e + 1 → B.length % 2 ^ c.lgE < c.hold → (∃ a, (e, a) ∈ Hi.seen s) ∧ Pos (bd e) e ∧
    ∀ cm, (∀ b ∈ B, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) → cm ∈ epw c B e →
      Tot E C (K.born B s cm e) (fun w => Tot E C (Hi.born w cm e) (fun r => r.1 = e ∧ Pos r.2 r.1) (unit c B)) (unit c B)
theorem HLaws.held {K : HHost Hi} {B s bd Pos} (L : HLaws c K E C B s bd Pos) : HLaws c (K.held c B.length) E C B s bd Pos ∧
    (c.hold ≤ B.length % 2 ^ c.lgE ∨ 0 < c.ep B.length → c.names B.length ((K.held c B.length).now s)) := by
  have n := L.now.2
  by_cases k : K.now s = c.ep B.length ∧ B.length % 2 ^ c.lgE < c.hold ∧ 0 < c.ep B.length
  · have e : (K.held c B.length).now s = c.ep B.length - 1 := if_pos k
    obtain ⟨⟨a, b1⟩, b2, b3⟩ := L.back (c.ep B.length - 1) (by omega) (by omega) k.2.1
    refine ⟨⟨e ▸ ⟨L.uniq _ _ (L.seen _ _ b1).2, by omega, by omega, b2⟩, L.seen, L.lift, fun cm e0 _ f _ h2 h3 h4 => ?_,
      fun ob R x f h2 => L.absent ob R x f (by omega), fun ob R x f h2 => L.member ob R x f (by omega), L.tick, L.uniq, fun f _ _ => by omega⟩,
      fun _ => decide_eq_true (by omega)⟩
    obtain rfl : e0 = c.ep B.length - 1 := by omega
    rw [e]; exact b3 cm f h2
  · have e : (K.held c B.length).now s = K.now s := if_neg k
    exact ⟨⟨e ▸ L.now, L.seen, L.lift, e ▸ L.born, e ▸ L.absent, e ▸ L.member, L.tick, L.uniq, e ▸ L.back⟩, fun _ => decide_eq_true (by omega)⟩
/-- What completeness asks of a history and its host. liveFile and liveBuilder prove it for the two histories. -/
def LiveHist (c : Cfg) (Hi : Hist) (K : HHost Hi) : Prop := ∀ E, ((Quiet E Hi.init ∧ ∀ s t b, Quiet E (Hi.tick s t b)) ∧
  ∀ s t, c.ep t ≤ c.emax → ((Hi.tick s t []).run E).isSome) ∧ ∀ C, Fine E C → ∀ B s,
  Run c Hi E C B s → (∀ t, t < B.length → c.ep t ≤ c.emax) → (∀ b ∈ B, b.words.length ≤ 2 ^ 25) → ∃ bd Pos, HLaws c K E C B s bd Pos
def Small (x : Eff) (sg : List Str) : Prop :=
  x.on ∧ (x.rest ++ x.memo ++ x.ins.flatMap TIn.key ++ sg.flatten).length + 96 * (x.rks.length + x.ins.length + x.outs.length) ≤ 1500000
/-- OBLIGATION of the wire. -/
structure LiveWire (c : Cfg) (Hi : Hist) (ser : Tx → Str) (E : Env) : Prop where
  arch : ∀ C acc bs v, Ok E C (validate c Hi acc bs) v →
    Accepted c Hi E C v v.arch ∧ (∀ t, t < v.arch.length → c.ep t ≤ c.emax) ∧ (∀ b ∈ v.arch, (Blk.words b).length ≤ 2 ^ 25) ∧
      ∀ b ∈ v.arch, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj
  quiet : (Quiet E Hi.init ∧ ∀ s t b, Quiet E (Hi.tick s t b)) → (∀ acc bs, Quiet E (validate c Hi acc bs)) ∧ ∀ v s o, Quiet E (ready c Hi v s o)
  blk : ∀ (v : View Hi) b sg a pf acc n Y, Small b.eff sg → pf.length ≤ 400000 → (one c Hi v.st v.ch.len a b sg).run E = some (n, Y) →
    let p := block c Hi acc v (ser ⟨b, sg, some ⟨a, n, [], pf⟩⟩)
    (p.log E).length ≤ ((one c Hi v.st v.ch.len a b sg).log E).length ∧ ∀ e, c.ep v.ch.len ≤ c.emax → b.words.length < c.room →
      (∀ u ∈ v.ch.bodies, c.ep v.ch.len ≤ c.ep u.1 + 1 → ∀ w ∈ u.2.words, w ∉ b.words) → ((v.ch.all.flatMap (·.2.eff.ins) ++ b.eff.ins).map (·.id)).Nodup →
      (Hi.seen v.st).find? (·.2 = a) = some (e, a) → c.names v.ch.len e → acc a Y pf →
      (b.eff.exp = 0 ∨ v.ch.len ≤ b.eff.exp) → ∃ v', p.run E = some v' ∧ v'.ch.all = v.ch.all ++ [(v.ch.len, b)]
  ok : ∀ C (b : Body) sg id, Small b.eff sg → Ok E C (Tx.mk ⟨b.eff, b.eff.rks.map fun _ => (1, 1), b.fee, 1⟩ sg none).ok id →
    b.pairs.length = b.eff.rks.length → 0 ∉ b.words → Ok E C (Tx.mk b sg none).ok id ∧ Cost E (Tx.mk b sg none).ok (2 ^ 18) ∧ Cost E b.eff.m (2 ^ 16)
end PrimeDesign
