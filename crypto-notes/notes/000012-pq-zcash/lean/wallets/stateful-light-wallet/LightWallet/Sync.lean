import LightWallet.Dead
namespace LightWalletModel
/-! Sync as a machine on names. M n j: name n has a fitting row at height j of the present chain. -/
section Machine
variable {N : Type} (root : N → Prop) (en kills : N → N → Prop)
inductive Reach (M : N → Nat → Prop) : N → Nat → Prop
  | root {n j} : root n → Reach M n j
  | via {a n j' j} : M a j' → j' ≤ j → Reach M a j' → en a n → Reach M n j
structure Good (M : N → Nat → Prop) : Prop where
  reach : ∀ n j, M n j → Reach root en M n j
  uniq : ∀ n j j', M n j → M n j' → j = j'
  order : ∀ t jt n j, M t jt → M n j → kills t n → j ≤ jt
structure St (N : Type) where
  M : N → Nat → Prop
  seen : N → Nat → Prop
  intro : N → Prop
  gone : N → Prop
  up : N → Nat
def St.need (s : St N) (n : N) : Prop := s.intro n ∧ (∀ j, ¬ s.seen n j) ∧ ¬ s.gone n
/-- a fit goes to Audit if a LOWER BLOCK holds a seen fit of this name or of a number ≥ m + 8 -/
def St.skip (s : St N) (n : N) (j : Nat) : Prop := ∃ t jt, s.seen t jt ∧ (t = n ∨ kills t n) ∧ jt < j
inductive Step : St N → St N → Prop
  /-- the asked height also passes skipped fits -/
  | pass {s up'} : (∀ n, s.up n ≤ up' n) → (∀ n j, s.M n j → s.up n ≤ j → j < up' n → s.seen n j ∨ s.skip kills n j) →
      Step s {s with up := up'}
  /-- fits are retested before credits show -/
  | retest {s} : Step s {s with seen := fun a i => s.seen a i ∧ ¬ s.skip kills a i}
  /-- true tables: the asked height never passes an unread hit -/
  | ask {s up'} : (∀ n, s.up n ≤ up' n) → (∀ n j, s.M n j → s.up n ≤ j → j < up' n → s.seen n j) →
      Step s {s with up := up'}
  /-- read a row (a need or a deeper look); names it enables start at c, at most the least need BEFORE the read -/
  | read {s n j c} {intro' : N → Prop} {up'} : s.M n j → (∀ a, s.need a → c ≤ s.up a) → (∀ a, s.intro a → intro' a) →
      (∀ a i b, intro' a → (s.seen a i ∨ (a = n ∧ i = j)) → en a b → intro' b) →
      (∀ a, s.intro a → up' a = s.up a) → (∀ a, ¬ s.intro a → up' a = c) →
      Step s {s with seen := fun a i => s.seen a i ∨ (a = n ∧ i = j), intro := intro', up := up'}
  /-- more names are asked (unread hits, g doubled): they start at most at the least need -/
  | grow {s c} {intro' : N → Prop} {up'} : (∀ a, s.need a → c ≤ s.up a) → (∀ a, s.intro a → intro' a) →
      (∀ a i b, intro' a → s.seen a i → en a b → intro' b) →
      (∀ a, s.intro a → up' a = s.up a) → (∀ a, ¬ s.intro a → up' a = c) → Step s {s with intro := intro', up := up'}
  /-- a name leaves once asked past a seen name that kills it -/
  | leave {s n t jt} : s.intro n → s.seen t jt → kills t n → jt < s.up n → Step s {s with gone := fun a => s.gone a ∨ a = n}
  /-- growth or fork of ANY depth: blocks below k stand; names left on a block that fell come back -/
  | move {s k M'} {intro' gone' : N → Prop} : (∀ n, intro' n → s.intro n) → (∀ n, root n → intro' n) →
      (∀ a i b, intro' a → s.seen a i ∧ i < k → en a b → intro' b) → Good root en kills M' → (∀ n j, j < k → (M' n j ↔ s.M n j)) →
      (∀ n, gone' n → intro' n ∧ ∃ t jt, s.seen t jt ∧ kills t n ∧ jt < s.up n ∧ jt < k) →
      Step s ⟨M', fun a i => s.seen a i ∧ i < k, intro', gone', fun a => min (s.up a) k⟩
structure Inv (s : St N) : Prop where
  good : Good root en kills s.M
  seen : ∀ n j, s.seen n j → s.M n j
  root : ∀ n, root n → s.intro n
  clo : ∀ a i b, s.intro a → s.seen a i → en a b → s.intro b
  low : ∀ n j, s.intro n → s.M n j → s.seen n j ∨ s.up n ≤ j
  gone : ∀ n, s.gone n → s.intro n ∧ ∃ t jt, s.M t jt ∧ kills t n ∧ jt < s.up n
variable {root en kills}
theorem Inv.hit {s : St N} (I : Inv root en kills s) {n j} (hi : s.intro n) (hm : s.M n j) :
    s.seen n j ∨ (s.need n ∧ s.up n ≤ j) := by
  by_cases c : s.seen n j
  · exact .inl c
  · have hl := (I.low n j hi hm).resolve_left c
    refine .inr ⟨⟨hi, fun i h => c (I.good.uniq _ _ _ (I.seen _ _ h) hm ▸ h), fun g => ?_⟩, hl⟩
    obtain ⟨_, t, jt, h1, h2, h3⟩ := I.gone n g
    have := I.good.order _ _ _ _ h1 hm h2; omega
theorem Inv.noskip {s : St N} (I : Inv root en kills s) {n j} (hm : s.M n j) : ¬ s.skip kills n j := by
  rintro ⟨t, jt, a, rfl | b, c⟩
  · have := I.good.uniq _ _ _ (I.seen _ _ a) hm; omega
  · have := I.good.order _ _ _ _ (I.seen _ _ a) hm b; omega
theorem Inv.cover {s : St N} (I : Inv root en kills s) {n j} (hr : Reach root en s.M n j) :
    s.intro n ∨ ∃ a, s.need a ∧ s.up a ≤ j := by
  induction hr with
  | root h => exact .inl (I.root _ h)
  | via hm hj _ he ih =>
    rcases ih with h | ⟨a, h1, h2⟩
    · rcases I.hit h hm with h' | h'
      · exact .inl (I.clo _ _ _ h h' he)
      · exact .inr ⟨_, h'.1, by omega⟩
    · exact .inr ⟨a, h1, by omega⟩
theorem Inv.step {s s' : St N} (I : Inv root en kills s) (st : Step root en kills s s') : Inv root en kills s' := by
  cases st with
  | pass h1 h2 =>
    refine ⟨I.good, I.seen, I.root, I.clo, fun n j hi hm => ?_, fun n g => ?_⟩
    · rcases I.low n j hi hm with h | h
      · exact .inl h
      · exact (Nat.lt_or_ge _ _).imp (fun c => (h2 n j hm h c).resolve_right (I.noskip hm)) id
    · obtain ⟨a, t, jt, b, c, d⟩ := I.gone n g; exact ⟨a, t, jt, b, c, Nat.lt_of_lt_of_le d (h1 n)⟩
  | retest =>
    exact ⟨I.good, fun n j h => I.seen n j h.1, I.root, fun a i b x h => I.clo a i b x h.1,
      fun n j hi hm => (I.low n j hi hm).imp (⟨·, I.noskip hm⟩) id, I.gone⟩
  | ask h1 h2 =>
    refine ⟨I.good, I.seen, I.root, I.clo, fun n j hi hm => ?_, fun n g => ?_⟩
    · rcases I.low n j hi hm with h | h
      · exact .inl h
      · exact (Nat.lt_or_ge _ _).imp (h2 n j hm h) id
    · obtain ⟨a, t, jt, b, c, d⟩ := I.gone n g; exact ⟨a, t, jt, b, c, Nat.lt_of_lt_of_le d (h1 n)⟩
  | read hm hc h1 h2 h3 h4 =>
    refine ⟨I.good, ?_, fun n h => h1 _ (I.root n h), h2, fun a i _ ha => ?_, fun a g => ?_⟩
    · rintro a i (h | ⟨rfl, rfl⟩); exact I.seen _ _ h; exact hm
    · by_cases c : s.intro a
      · exact (I.low a i c ha).imp .inl fun h => by simpa [h3 a c] using h
      · obtain ⟨b, h5, h6⟩ := (I.cover (I.good.reach a i ha)).resolve_left c
        have := hc b h5
        exact .inr (by simp only [h4 a c]; omega)
    · obtain ⟨b, t, jt, x, y, z⟩ := I.gone a g; exact ⟨h1 _ b, t, jt, x, y, by simpa [h3 a b] using z⟩
  | grow hc h1 h2 h3 h4 =>
    refine ⟨I.good, I.seen, fun n h => h1 _ (I.root n h), h2, fun a i _ ha => ?_, fun a g => ?_⟩
    · by_cases c : s.intro a
      · exact (I.low a i c ha).imp id fun h => by simpa [h3 a c] using h
      · obtain ⟨b, h5, h6⟩ := (I.cover (I.good.reach a i ha)).resolve_left c
        have := hc b h5
        exact .inr (by simp only [h4 a c]; omega)
    · obtain ⟨b, t, jt, x, y, z⟩ := I.gone a g; exact ⟨h1 _ b, t, jt, x, y, by simpa [h3 a b] using z⟩
  | leave h0 h1 h2 h3 =>
    refine ⟨I.good, I.seen, I.root, I.clo, I.low, ?_⟩
    rintro a (g | rfl); exact I.gone a g; exact ⟨h0, _, _, I.seen _ _ h1, h2, h3⟩
  | @move k M' intro' gone' fvo g2 g3 hg hk h3 =>
    refine ⟨hg, fun n j h => (hk n j h.2).2 (I.seen _ _ h.1), g2, g3,
      fun n j hi hm => ?_, fun n g => ?_⟩
    · by_cases c : j < k
      · exact (I.low n j (fvo _ hi) ((hk n j c).1 hm)).imp (⟨·, c⟩) fun h => by simp only; omega
      · exact .inr (by simp only; omega)
    · obtain ⟨a, t, jt, b, c, d, e⟩ := h3 n g
      exact ⟨a, t, jt, (hk _ _ e).2 (I.seen _ _ b), c, by simp only; omega⟩
inductive Run (s0 : St N) : St N → Prop
  | nil : Run s0 s0
  | cons {s s'} : Run s0 s → Step root en kills s s' → Run s0 s'
/-- start: roots only, from a height c0 below which nothing is mined for them -/
theorem Inv.init {M c0} (hg : Good root en kills M) (h0 : ∀ n j, M n j → c0 ≤ j) :
    Inv root en kills ⟨M, fun _ _ => False, root, fun _ => False, fun _ => c0⟩ :=
  ⟨hg, by simp, fun _ h => h, by simp, fun n j _ h => .inr (h0 n j h), by simp⟩
theorem Inv.run {s0 s : St N} (I : Inv root en kills s0) (r : Run (root := root) (en := en) (kills := kills) s0 s) :
    Inv root en kills s := by
  induction r with
  | nil => exact I
  | cons _ st ih => exact ih.step st
/-- Safety: after any run, every hit below the cursor (least need) is seen; at rest (c = tip) all are -/
theorem sync_complete {s0 s : St N} (I : Inv root en kills s0) (r : Run (root := root) (en := en) (kills := kills) s0 s)
    {c n j} (hc : ∀ a, s.need a → c ≤ s.up a) (hm : s.M n j) (hj : j < c) : s.seen n j ∧ ¬ s.skip kills n j := by
  have I := I.run r
  refine ⟨?_, I.noskip hm⟩
  rcases I.cover (I.good.reach n j hm) with h | ⟨a, h1, h2⟩
  · rcases I.hit h hm with h' | h'
    · exact h'
    · have := hc _ h'.1; omega
  · have := hc _ h1; omega
/-! A session on a true table that ends at t, and a rewind to k, as named moves. -/
/-- the names asked once the row (n, j) has been read -/
inductive Asks (en : N → N → Prop) (s : St N) (n : N) (j : Nat) : N → Prop
  | old {a} : s.intro a → Asks en s n j a
  | new {a i b} : Asks en s n j a → (s.seen a i ∨ (a = n ∧ i = j)) → en a b → Asks en s n j b
open Classical in
noncomputable def St.read (en : N → N → Prop) (s : St N) (n : N) (j c : Nat) : St N :=
  {s with seen := fun a i => s.seen a i ∨ (a = n ∧ i = j), intro := Asks en s n j, up := fun a => if s.intro a then s.up a else c}
open Classical in
noncomputable def St.rest (s : St N) (t : Nat) : St N := {s with up := fun a => if s.need a then max (s.up a) t else s.up a}
/-- Sess t s k s': the session reads k rows, each the hit of a need at or above its height, and stops only when no need has one below t -/
inductive Sess (en : N → N → Prop) (t : Nat) : St N → Nat → St N → Prop
  | stop {s} : (∀ n j, s.need n → s.M n j → s.up n ≤ j → t ≤ j) → Sess en t s 0 (s.rest t)
  | more {s n j c k s'} : s.need n → s.M n j → s.up n ≤ j → j < t → (∀ a, s.need a → c ≤ s.up a) →
      Sess en t (s.read en n j c) k s' → Sess en t s (k + 1) s'
/-- a session is a run, and it leaves no need below t -/
theorem sess_run {t k} {s0 s s' : St N} (h : Sess en t s k s') (r : Run (root := root) (en := en) (kills := kills) s0 s) :
    Run (root := root) (en := en) (kills := kills) s0 s' ∧ s'.M = s.M ∧ ∀ a, s'.need a → t ≤ s'.up a := by
  induction h with
  | @stop s h =>
    refine ⟨.cons r (.ask (fun n => ?_) fun n j hm h1 h2 => ?_), rfl, fun a (ha : s.need a) => ?_⟩
    · split <;> omega
    · split at h2
      · rename_i hn; have := h n j hn hm h1; omega
      · omega
    · simp only [St.rest, if_pos ha]; omega
  | more _ hm _ _ hc _ ih =>
    exact ih (.cons r (.read hm hc (fun _ => .old) (fun _ _ _ => .new) (fun _ h => if_pos h) fun _ h => if_neg h))
theorem countP_lt {α} {p q : α → Bool} (h : ∀ x, q x → p x) {x} (hp : p x) (hq : ¬ q x) :
    ∀ {l : List α}, x ∈ l → l.countP q < l.countP p
  | a :: l, hx => by
    have m : l.countP q ≤ l.countP p := List.countP_mono_left fun x _ => h x
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hp, hq]; omega
    · have := countP_lt h hp hq hx
      have := h a
      cases e : q a <;> cases e' : p a <;> simp_all <;> omega
open Classical in
noncomputable def St.unread (s : St N) (H : List (N × Nat)) : Nat := H.countP fun x => decide (¬ s.seen x.1 x.2)
theorem unread_lt {s : St N} {H n j c} (hn : s.need n) (h : (n, j) ∈ H) : (s.read en n j c).unread H < s.unread H :=
  countP_lt (fun _ => by simp only [decide_eq_true_eq]; exact fun a b => a (.inl b)) (by simpa using hn.2.1 j) (by simp [St.read]) h
/-- if the list H holds the hits below t, a session exists from every state, and each one reads at most H.length rows -/
theorem session_ends {t} {H : List (N × Nat)} {s : St N} (hH : ∀ n j, s.M n j → j < t → (n, j) ∈ H) :
    (∃ k s', Sess en t s k s') ∧ ∀ k s', Sess en t s k s' → k ≤ H.length := by
  constructor
  · induction hu : s.unread H using Nat.strongRecOn generalizing s with
    | _ u ih =>
    by_cases c : ∃ n j, s.need n ∧ s.M n j ∧ s.up n ≤ j ∧ j < t
    · obtain ⟨n, j, a, b, d, e⟩ := c
      obtain ⟨k, s', h⟩ := ih _ (hu ▸ unread_lt (c := 0) a (hH n j b e)) (s := s.read en n j 0) hH rfl
      exact ⟨_, _, .more a b d e (fun _ _ => Nat.zero_le _) h⟩
    · exact ⟨_, _, .stop fun n j a b d => Nat.le_of_not_lt fun e => c ⟨n, j, a, b, d, e⟩⟩
  · intro k s' h
    refine Nat.le_trans (?_ : k ≤ s.unread H) List.countP_le_length
    induction h with
    | stop => exact Nat.zero_le _
    | more a b _ e _ _ ih => exact Nat.lt_of_le_of_lt (ih hH) (unread_lt a (hH _ _ b e))
/-- the names that still qualify after a rewind to k -/
inductive Kept (root : N → Prop) (en : N → N → Prop) (s : St N) (k : Nat) : N → Prop
  | root {n} : root n → Kept root en s k n
  | via {a i b} : Kept root en s k a → s.seen a i → i < k → en a b → Kept root en s k b
/-- the rewind of section 7: marks from blocks at or above k go, numbers dropped on such blocks return, heights are lowered to k -/
def St.rewind (root : N → Prop) (en kills : N → N → Prop) (s : St N) (k : Nat) (M' : N → Nat → Prop) : St N :=
  ⟨M', fun a i => s.seen a i ∧ i < k, Kept root en s k,
   fun n => s.gone n ∧ Kept root en s k n ∧ ∃ t jt, s.seen t jt ∧ kills t n ∧ jt < s.up n ∧ jt < k, fun a => min (s.up a) k⟩
theorem rewind_step {s : St N} {k M'} (I : Inv root en kills s) (G : Good root en kills M') (h : ∀ n j, j < k → (M' n j ↔ s.M n j)) :
    Step root en kills s (s.rewind root en kills k M') :=
  .move (fun n h => by
      induction h with
      | root h => exact I.root _ h
      | via _ a _ b ih => exact I.clo _ _ _ ih a b)
    (fun _ => .root) (fun _ _ _ a b c => .via a b.1 b.2 c) G h fun _ g => g.2
/-- Audit repeats until a pass finds nothing new: the set F of fits that it has then read holds every reachable one -/
theorem closed_reach {M F : N → Nat → Prop} (h0 : ∀ n j, root n → M n j → F n j)
    (h1 : ∀ a i n j, F a i → en a n → M n j → F n j) {n j} (r : Reach root en M n j) (hm : M n j) : F n j := by
  induction r with
  | root h => exact h0 _ _ h hm
  | via a _ _ b ih => exact h1 _ _ _ _ (ih a) b hm
end Machine
variable (P : Prim)
/-! names of one address string s, by channel: (i, none) is the opening of channel i, (i, some m) its number m -/
abbrev Nm := Nat × Option Nat
def rootN (n : Nm) : Prop := n.2 = none
def enN (g : Nat) (a b : Nm) : Prop := a.1 = b.1 ∧ ∃ m, b.2 = some m ∧ m ≤ a.2.getD 0 + g
def killN (t n : Nm) : Prop := t.1 = n.1 ∧ ∃ a b, t.2 = some a ∧ n.2 = some b ∧ b + 8 ≤ a
def Num (r : Req) (s : Str) (i m : Nat) : Prop := ∃ g bl v txt, RA.pay s i m g bl v txt ∈ r.acts
def Hit (y : Keys) (plan : Nat → Req) (s : Str) (C : Chain) (n : Nm) (j : Nat) : Prop :=
  ∃ k f, Mined C j f ∧ f.b = build P y (plan k) ∧ Num (plan k) s n.1 (n.2.getD 0)
/-- the parent clause of RuleP for number m of plan k; Sf k' = plan k' read safe -/
inductive Par' (plan : Nat → Req) (s : Str) (g i k : Nat) (Sf : Nat → Prop) : Nat → Prop
  | zero : Par' plan s g i k Sf 0
  | here {m m'} : Num (plan k) s i m' → Par' plan s g i k Sf m' → m ≤ m' + g → Par' plan s g i k Sf m
  | safe {m m' k'} : Sf k' → Num (plan k') s i m' → m ≤ m' + g → Par' plan s g i k Sf m
/-- RuleP behind every mined form of an intact sender (plan k = k-th filed request) -/
structure RuleP (p : Par) (y : Keys) (plan : Nat → Req) (s : Str) (g : Nat)
    (C : Chain) : Prop where
  test : ∀ k j f i m, Mined C j f → f.b = build P y (plan k) → Num (plan k) s i m →
    let Sf := fun k' => ∃ t φ, Env p t C j f ∧ Safe P p y t f.b true (.filed (plan k') φ)
    let Dd := fun k' => ∃ t, Env p t C j f ∧ Dead P p y t f.b (plan k')
    Par' plan s g i k Sf m ∧ (∀ k' m', k' < k → Num (plan k') s i m' → m' + 8 ≤ m → Sf k' ∨ Dd k') ∧
      (∀ k' m', k' < k → Num (plan k') s i m' → m' = m ∨ m + 8 ≤ m' → Dd k')
theorem safe_plan {p y Pr C j f r} (L : Led P p y Pr C) (hm : Mined C j f) :
    (∃ t φ, Env p t C j f ∧ Safe P p y t f.b true (.filed r φ)) → ∃ j' f', j' < j ∧ Mined C j' f' ∧ f'.b = build P y r := by
  rintro ⟨t, φ, E, hs⟩
  obtain ⟨j', f', h1, h2, h3⟩ := safe_mined P L.valid L.auth hm E.link E.depth hs
  exact ⟨j', f', h1, h2, twin_eq P L.auth h2 h3.1.2⟩
/-- the parent clause alone, on plans of honest code in ANY order (clones, rollbacks, reuse), makes every
    hit reachable from its label in steps ≤ g through mined rows; this closure is what the audit reads -/
theorem audit_reach {p y Pr} {plan : Nat → Req} {s g C} (L : Led P p y Pr C)
    (R : ∀ k j f i m, Mined C j f → f.b = build P y (plan k) → Num (plan k) s i m → Par' plan s g i k
      (fun k' => ∃ t φ, Env p t C j f ∧ Safe P p y t f.b true (.filed (plan k') φ)) m) (n j) :
    Hit P y plan s C n j → Reach rootN (enN g) (Hit P y plan s C) n j := by
    induction j using Nat.strongRecOn generalizing n with
    | _ j ih =>
    obtain ⟨i, _ | m⟩ := n
    · exact fun _ => .root rfl
    · rintro ⟨k, f, hm, hb, hn⟩
      have hp := R k j f i m hm hb hn
      simp only [Option.getD] at hn
      induction hp with
      | zero => exact .via (a := (i, none)) ⟨k, f, hm, hb, hn⟩ (Nat.le_refl _) (.root rfl) ⟨rfl, 0, rfl, by simp⟩
      | @here m m' h1 _ h3 ih2 =>
        exact .via (a := (i, some m')) ⟨k, f, hm, hb, h1⟩ (Nat.le_refl _) (ih2 h1) ⟨rfl, m, rfl, h3⟩
      | @safe m m' k' h1 h2 h3 =>
        obtain ⟨j', f', a, b, c⟩ := safe_plan P L hm h1
        have hh : Hit P y plan s C (i, some m') j' := ⟨k', f', b, c, h2⟩
        exact .via hh (Nat.le_of_lt a) (ih j' a _ hh) ⟨rfl, m, rfl, h3⟩
/-- FIND-2 for payments: a set of fits that is closed under a pass of Audit holds every mined payment of these plans -/
theorem audit_finds {p y Pr} {plan : Nat → Req} {s g C} {F : Nm → Nat → Prop} (L : Led P p y Pr C)
    (R : ∀ k j f i m, Mined C j f → f.b = build P y (plan k) → Num (plan k) s i m → Par' plan s g i k
      (fun k' => ∃ t φ, Env p t C j f ∧ Safe P p y t f.b true (.filed (plan k') φ)) m)
    (h0 : ∀ n j, rootN n → Hit P y plan s C n j → F n j)
    (h1 : ∀ a i n j, F a i → enN g a n → Hit P y plan s C n j → F n j) (n j) (hm : Hit P y plan s C n j) : F n j :=
  closed_reach h0 h1 (audit_reach P L R n j hm) hm
/-- RuleP makes every valid chain Good for the reader's window -/
theorem ruleP_good {p y Pr plan s g C} (L : Led P p y Pr C) (R : RuleP P p y plan s g C) :
    Good rootN (enN g) killN (Hit P y plan s C) := by
  have dd : ∀ {j f k' j' f'}, Mined C j f → (∃ t, Env p t C j f ∧ Dead P p y t f.b (plan k')) →
      Mined C j' f' → f'.b = build P y (plan k') → False := by
    rintro j f k' j' f' hm ⟨t, E, hd⟩ hm' hb
    exact dead_sound P L hm E hd j' f' hm' (hb ▸ ⟨rfl, rfl⟩)
  refine ⟨audit_reach P L fun k j f i m a b c => (R.test k j f i m a b c).1, ?_, ?_⟩
  · rintro n j j' ⟨k, f, hm, hb, hn⟩ ⟨k', f', hm', hb', hn'⟩
    rcases Nat.lt_trichotomy k k' with h | rfl | h
    · exact (dd hm' ((R.test _ _ _ _ _ hm' hb' hn').2.2 k _ h hn (.inl rfl)) hm hb).elim
    · exact (one_effect L.valid hm hm' (by rw [hb, hb'])).1
    · exact (dd hm ((R.test _ _ _ _ _ hm hb hn).2.2 k' _ h hn' (.inl rfl)) hm' hb').elim
  · rintro ⟨i, _⟩ jt ⟨_, _⟩ j ⟨k, f, hm, hb, hn⟩ ⟨k', f', hm', hb', hn'⟩ ⟨rfl, a, b, rfl, rfl, hab⟩
    rcases Nat.lt_trichotomy k k' with h | rfl | h
    · exact (dd hm' ((R.test _ _ _ _ _ hm' hb' hn').2.2 k _ h hn (.inr hab)) hm hb).elim
    · exact Nat.le_of_eq (one_effect L.valid hm' hm (by rw [hb, hb'])).1
    · rcases (R.test _ _ _ _ _ hm hb hn).2.1 k' b h hn' hab with h1 | h1
      · obtain ⟨j2, f2, x, z, w⟩ := safe_plan P L hm h1
        have := (one_effect L.valid hm' z (by rw [hb', w])).1; omega
      · exact (dd hm h1 hm' hb').elim
/-- rows read for the label and for the number credit the note (and sync_sub puts it in Rec) -/
theorem seen_credits {y q a i m r r0 f f0 g bl v txt} {R : List Row} (hb : Form.b f = build P y r)
    (ha : RA.pay (addr P q a) i m g bl v txt ∈ r.acts) (hb0 : Form.b f0 = build P y r0) (h0 : Num r0 (addr P q a) i 0)
    (hR : f0.row ∈ R) (hM : m < P.M) (hv : 0 < v) :
    payNote P y q a i m (pad g bl) v txt ∈ creds P q (opened P q R) f.row := by
  obtain ⟨_, _, _, _, h0⟩ := h0
  exact creds_pay P (pay_fits P hb ha) hM hv (opened_mem P hR (pay_opens P hb0 h0))
theorem hit_prefix {y plan s C C' n j} (e : blk C' j = blk C j) : Hit P y plan s C' n j ↔ Hit P y plan s C n j := by
  simp [Hit, Mined, e]
theorem reach_label {g M} {n : Nm} {j} (hr : Reach rootN (enN g) M n j) (hm : M n j) : ∃ j0, j0 ≤ j ∧ M (n.1, none) j0 := by
  induction hr with
  | @root n j h => exact ⟨j, Nat.le_refl _, by cases n; cases h; exact hm⟩
  | via h1 h2 _ he ih => obtain ⟨j0, a, b⟩ := ih h1; exact ⟨j0, by omega, he.1 ▸ b⟩
/-- names by label: (l, none) for l < 4 is the label; sg l is the byte of the one channel on it -/
def rootL (n : Nm) : Prop := n.2 = none ∧ n.1 < 4
def enL (sg : Nat → Nat) (g : Nat) (a b : Nm) : Prop :=
  ∃ m, b.2 = some m ∧ m ≤ a.2.getD 0 + g ∧ (if a.2 = none then b.1 = a.1 + 4 * sg a.1 else b.1 = a.1)
def HitL (y : Keys) (plan : Nat → Req) (s : Str) (C : Chain) (n : Nm) (j : Nat) : Prop :=
  if n.2 = none then ∃ i, i % 4 = n.1 ∧ Hit P y plan s C (i, none) j else Hit P y plan s C n j
/-- with one channel to a label, RuleP makes the chain Good for a reader that sees each label once -/
theorem ruleP_good_label {p y Pr plan s g C sg} (L : Led P p y Pr C) (R : RuleP P p y plan s g C)
    (one : ∀ k i m, Num (plan k) s i m → i = i % 4 + 4 * sg (i % 4)) : Good rootL (enL sg g) killN (HitL P y plan s C) := by
  have G := ruleP_good P L R
  have own : ∀ {n j}, Hit P y plan s C n j → n.1 = n.1 % 4 + 4 * sg (n.1 % 4) := fun ⟨k, _, _, _, h⟩ => one k _ _ h
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ n j, Reach rootN (enN g) (Hit P y plan s C) n j → ∀ m, n.2 = some m → Reach rootL (enL sg g) (HitL P y plan s C) n j := by
      intro n j r
      induction r with
      | root h => intro m e; rw [h] at e; cases e
      | @via a n j' j h1 h2 _ he ih =>
        intro m e
        obtain ⟨e1, m', e2, e3⟩ := he
        obtain ⟨i, _ | b⟩ := a
        · refine .via (a := (i % 4, none)) (j' := j') ?_ h2 (.root ⟨rfl, Nat.mod_lt _ (by decide)⟩) ⟨m', e2, e3, ?_⟩
          · simp only [HitL, if_true]; exact ⟨i, rfl, h1⟩
          · have := own h1; simp only [if_true] at *; omega
        · exact .via (a := (i, some b)) (by simpa [HitL] using h1) h2 (ih b rfl) ⟨m', e2, e3, by simpa using e1.symm⟩
    rintro ⟨i, _ | m⟩ j h
    · simp only [HitL, if_true] at h; obtain ⟨i', rfl, _⟩ := h; exact .root ⟨rfl, Nat.mod_lt _ (by decide)⟩
    · simp only [HitL, reduceCtorEq, if_false] at h; exact key _ _ (G.reach _ _ h) m rfl
  · rintro ⟨i, _ | m⟩ j j' h h'
    · simp only [HitL, if_true] at h h'
      obtain ⟨a, ea, h⟩ := h; obtain ⟨b, eb, h'⟩ := h'
      have x := own h; have z := own h'
      simp only [ea, eb] at x z
      obtain rfl : a = b := by omega
      exact G.uniq _ _ _ h h'
    · simp only [HitL, reduceCtorEq, if_false] at h h'; exact G.uniq _ _ _ h h'
  · rintro ⟨i, _⟩ jt ⟨i', _⟩ j h h' ⟨e, a, b, rfl, rfl, hab⟩
    simp only [HitL, reduceCtorEq, if_false] at h h'
    exact G.order _ _ _ _ h h' ⟨e, a, b, rfl, rfl, hab⟩
/-- intact pair, true tables, any run with forks, a reader that sees each label once: each payee note mined below the cursor c is
    credited from the rows R that the reader has read. ruleP_good_label gives the Good that Inv and each move ask for. -/
theorem sync_finds {p y q Pr plan a g C sg s0 st c k j f i m gr bl v txt} {R : List Row}
    (L : Led P p y Pr C) (rp : RuleP P p y plan (addr P q a) g C)
    (I : Inv rootL (enL sg g) killN s0) (run : Run (root := rootL) (en := enL sg g) (kills := killN) s0 st)
    (hM : st.M = HitL P y plan (addr P q a) C) (hc : ∀ n, st.need n → c ≤ st.up n)
    (hR : ∀ n j k f i, st.seen n j ∧ ¬ st.skip killN n j → Mined C j f → f.b = build P y (plan k) →
      (if n.2 = none then i % 4 = n.1 else i = n.1) → Num (plan k) (addr P q a) i (n.2.getD 0) → f.row ∈ R)
    (hm : Mined C j f) (hb : f.b = build P y (plan k)) (ha : RA.pay (addr P q a) i m gr bl v txt ∈ (plan k).acts)
    (hj : j < c) (hmM : m < P.M) (hv : 0 < v) :
    f.row ∈ R ∧ payNote P y q a i m (pad gr bl) v txt ∈ creds P q (opened P q R) f.row := by
  have hh : Hit P y plan (addr P q a) C (i, some m) j := ⟨k, f, hm, hb, _, _, _, _, ha⟩
  obtain ⟨j0, h0, h1⟩ := reach_label ((ruleP_good P L rp).reach _ _ hh) hh
  have s1 := sync_complete I run hc (n := (i, some m)) (hM ▸ by simpa [HitL] using hh) hj
  have s2 := sync_complete I run hc (n := (i % 4, none)) (j := j0) (hM ▸ by simp only [HitL, if_true]; exact ⟨i, rfl, h1⟩) (by omega)
  obtain ⟨k0, f0, a0, b0, c0⟩ := h1
  exact ⟨hR _ _ k f i s1 hm hb (by simp) ⟨_, _, _, _, ha⟩, seen_credits P hb ha b0 c0 (hR _ _ k0 f0 i s2 a0 b0 (by simp) c0) hmM hv⟩
/-- after any run, a session on a table that ends at t credits each payee note mined below t -/
theorem session_finds {p y q Pr plan a g C sg s0 st st' t n k j f i m gr bl v txt} {R : List Row}
    (L : Led P p y Pr C) (rp : RuleP P p y plan (addr P q a) g C)
    (I : Inv rootL (enL sg g) killN s0) (run : Run (root := rootL) (en := enL sg g) (kills := killN) s0 st)
    (hM : st.M = HitL P y plan (addr P q a) C) (ses : Sess (enL sg g) t st n st')
    (hR : ∀ n j k f i, st'.seen n j ∧ ¬ st'.skip killN n j → Mined C j f → f.b = build P y (plan k) →
      (if n.2 = none then i % 4 = n.1 else i = n.1) → Num (plan k) (addr P q a) i (n.2.getD 0) → f.row ∈ R)
    (hm : Mined C j f) (hb : f.b = build P y (plan k)) (ha : RA.pay (addr P q a) i m gr bl v txt ∈ (plan k).acts)
    (hj : j < t) (hmM : m < P.M) (hv : 0 < v) :
    f.row ∈ R ∧ payNote P y q a i m (pad gr bl) v txt ∈ creds P q (opened P q R) f.row :=
  let ⟨a, b, c⟩ := sess_run ses run
  sync_finds P L rp I a (b.trans hM) c hR hm hb ha hj hmM hv
/-- Compare finds a height k below which the blocks of C and C' agree, memos included; the rewind to k is then a move -/
theorem compare_step {p y Pr plan s g C C' sg k} {st : St Nm} (I : Inv rootL (enL sg g) killN st) (hM : st.M = HitL P y plan s C)
    (L : Led P p y Pr C') (R : RuleP P p y plan s g C') (one : ∀ k i m, Num (plan k) s i m → i = i % 4 + 4 * sg (i % 4))
    (h : ∀ j, j < k → blk C' j = blk C j) :
    Step rootL (enL sg g) killN st (st.rewind rootL (enL sg g) killN k (HitL P y plan s C')) :=
  rewind_step I (ruleP_good_label P L R one) fun n j hj => by
    rw [hM]; unfold HitL; simp only [hit_prefix P (h j hj)]
/-- and the credits that rest on rows below k are in Rec on the new chain -/
theorem rewind_true {q C C' k i f x} {R : List Row} (h : ∀ j, j < k → blk C' j = blk C j)
    (hR : ∀ r ∈ R, ∃ j f, j < k ∧ Mined C j f ∧ r = f.row) (hm : Mined C i f) (hi : i < k)
    (hx : x ∈ creds P q (opened P q R) f.row) : Rec P q C' i x :=
  have mv : ∀ {j f}, j < k → Mined C j f → Mined C' j f := fun a b => by unfold Mined at *; rwa [h _ a]
  sync_sub P (fun r hr => let ⟨_, _, a, b, c⟩ := hR r hr; c ▸ mined_rows (mv a b)) (mv hi hm) hx
/-! the sweep (RuleW) -/
/-- RuleW's last case (no loan): a note absent from files lo..x + 2 under the anchor has no spender with
    e ≤ x + 1 mined from epoch lo on; any tip -/
theorem sweep_absent {p C i t x lo a j f'} {n : Note} (hV : Valid p C) (hL : ∃ l, l ≤ i ∧ Test.anc p t = ancAt p C l)
    (hx : x + 2 < (t.anc p).hist.length) (ha : ∀ e, lo ≤ e → e ≤ x + 2 → n.nf a e ∉ (t.anc p).hist.getD e [])
    (hm' : Mined C j f') (hw : n.cm a ∈ f'.b.ins) : x + 1 < f'.e ∨ j / p.E < lo := by
  obtain ⟨a', n', hz, e⟩ := ins_mem.1 hw
  obtain ⟨rfl, rfl⟩ := cm_inj e
  obtain ⟨h1, w, h2, h3⟩ := word_filed hV hm' hm' hz
  obtain ⟨l, _, e⟩ := hL
  rw [e] at hx ha
  simp [words] at h2; subst h2
  refine Classical.byContradiction fun c => ha (j / p.E) (by omega) (by omega) (by rwa [hist_get (by omega)])
/-- own side: a spend of a credit lies above it, files nf_y, and is a press (then find_chg, find_own) -/
theorem own_walk {p y Pr C i j x f} (hV : Valid p C) (hA : Auth P y Pr C) (hr : Rec P y C i x) (hm : Mined C j f)
    (hw : x.cm y.avk ∈ f.b.ins) :
    i < j ∧ x.nf y.avk (j / p.E) ∈ Tf p C (j / p.E) ∧ ∃ r, Pr r ∧ f.b = build P y r := by
  refine ⟨?_, ?_, word_built P hA hm ((spent_iff P hV hr hm).2 hw)⟩
  · obtain ⟨f0, hm0, hx⟩ := hr
    have h0 := (creds_true P hx).2.2.2
    obtain ⟨j1, hj, hl⟩ := in_leaf hV hm hw
    rcases leaf_made hl with ⟨f1, h1, ⟨a1, g, bl, h2, e2⟩ | ⟨e2, e3⟩⟩ | ⟨d, e2⟩
    · have := (hV.psi _ _ _ _ h1 hm0 _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, h2, rfl⟩)) _ h0 e2.symm).1
      omega
    · have := (hV.psi _ _ _ _ h1 hm0 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) _ h0 e2.symm).1
      omega
    · exact absurd e2 (made_psi h0)
  · obtain ⟨a', n', hz, e⟩ := ins_mem.1 hw
    obtain ⟨rfl, rfl⟩ := cm_inj e
    obtain ⟨_, w, h2, h3⟩ := word_filed hV hm hm hz
    simp [words] at h2; exact h2 ▸ h3
/-- w in the change key: a served row that fits a build's fee leaf shows the true w, w - fee, D, ids and tags, whatever
    its tie, for any malleable pad; it is then the file r at φ -/
theorem row_w {y r φ en z} {ρ : Row} (fit : tryF P y ρ en = some z) (hon : ρ.cmc = (build P y r).feeCm φ) :
    rowW P y ρ en = r.w ∧ r.w - ρ.fee = r.w - φ ∧ (build P y r).D = ρ.D ∧ r.ids = ρ.ids ∧
      (build P y r).ents.map (·.tag) = ρ.ents.map (·.tag) := by
  simp only [tryF] at fit; split at fit
  · rename_i h1
    have := h1.2; rw [hon, fee_cm] at this
    have := (cm_inj this).2
    simp only [feeNote, Note.mk.injEq, h_inj, List.cons.injEq, L_inj, W.c.injEq, W.n.injEq] at this
    have a := this.2.1.2.2.2.1.1.2; have b := this.2.2.2
    exact ⟨a.symm, by rw [b, ← a], this.2.2.1, this.2.1.2.2.2.1.1.1, this.2.1.2.2.1⟩
  · cases fit
/-- Lemma 9.2 for a row read without (V): any served row, no tie. hon: only honest code holds vr, so a fee note that fits is
    that of a build. acc: no other entry of that build bears the tag by accident. -/
theorem safe_row_honest {p y Pr C j t f r φ en z s i m} {ρ : Row} (hV : Valid p C) (hA : Auth P y Pr C) (hm : Mined C j f)
    (hl : t.lent = false) (hB : t.bel = false) (hL : Link p t C j) (fit : tryF P y ρ en = some z)
    (hon : ρ.cmc = (build P y r).feeCm φ) (path : (t.anc p).has ρ.cmc) (tag : name P (chan P y s i) m ∈ ρ.ents.map (·.tag))
    (acc : name P (chan P y s i) m ∈ (build P y r).ents.map (·.tag) → Num r s i m) :
    ∃ j' f', j' < j ∧ Mined C j' f' ∧ f'.b.D = ρ.D ∧ (Ev.row 0 f').num P y s i m := by
  obtain ⟨_, _, hD, _, ht⟩ := row_w P fit hon
  obtain ⟨j', f', a, b, c⟩ := safe_mined P (bOK := false) (ev := .filed r φ) hV hA hm hL (by simp [hB])
    ⟨trivial, by simpa only [Ev.cm, ← hon] using path, .inr (.inr hl)⟩
  exact ⟨j', f', a, b, c.1.2.symm.trans hD, c.2.2.1 s i m (acc (ht ▸ tag))⟩
/-- RuleW for one note; X is an epoch bound; birth b is read under the same anchor; nofar guards the third case, which needs e ≤ X + 1 of the lost FORM
    (lent: e at most emax; unlent, far too: the form keeps a released e) -/
def RuleW (p : Par) (y : Keys) (t : Test) (q : Bun) (listed : W → Prop) (nofar : Prop) (X : Nat) (x : Note) : Prop :=
  x.cm y.avk ∈ q.ins ∨ (∃ ev, Safe P p y t q true ev ∧ listed (ev.b P y).D ∧ x.cm y.avk ∈ (ev.b P y).ins) ∨
  (t.lent = false ∧ nofar ∧ X + 2 < (t.anc p).hist.length ∧ ∃ b, x.cm y.avk ∈ (t.anc p).lv.getD b [] ∧
    ∀ e, b / p.E ≤ e → e ≤ X + 2 → x.nf y.avk e ∉ (t.anc p).hist.getD e [])
/-- a lost plan (any form f') with an input in RuleW's set is mined beside q only if listed -/
theorem sweep_bars {p y Pr C i t f listed nofar X x j f'} (hV : Valid p C) (hA : Auth P y Pr C) (hm : Mined C i f)
    (E : Env p t C i f) (hW : RuleW P p y t f.b listed nofar X x) (hm' : Mined C j f') (hw : x.cm y.avk ∈ f'.b.ins)
    (he : nofar → f'.e ≤ X + 1) : f' = f ∨ listed f'.b.D := by
  rcases hW with h | ⟨ev, hs, hl, h⟩ | ⟨hl, nf, hx, b, hb, ha⟩
  · exact .inl (hV.once _ _ _ _ hm' hm _ (.inl ⟨hw, h⟩)).2
  · obtain ⟨j2, f2, _, hm2, hr⟩ := safe_mined P hV hA hm E.link E.depth hs
    obtain ⟨_, rfl⟩ := hV.once _ _ _ _ hm' hm2 _ (.inl ⟨hw, hr.1.ins ▸ h⟩)
    exact .inr (hr.1.2 ▸ hl)
  · have := he nf
    have h2 := (sweep_absent hV (E.link hl) hx ha hm' hw).resolve_left (by omega)
    obtain ⟨l, _, e⟩ := E.link hl
    rw [e] at hb
    rw [(lv_get hb).1] at hb
    obtain ⟨j1, hj, hl1⟩ := in_leaf hV hm' hw
    have := (hV.leaf1 _ _ _ _ _ _ _ hb hl1).1
    have := Nat.div_le_div_right (c := p.E) (show b ≤ j by omega); omega
/-- q doubted (own proof, anchor past T). An input x of a lost form f' with a path under a released anchor on C no longer than T, or
    that C holds below T (a loan's final input), lies under q's anchor below T: no orphans. If read, RuleW bars f'. -/
theorem sweep_doubted {p y Pr C i t f listed nofar X T x j f'} {Read : Note → Prop} (hV : Valid p C) (hA : Auth P y Pr C)
    (hm : Mined C i f) (E : Env p t C i f) (hl : t.lent = false) (hT : T ≤ (t.anc p).lv.length)
    (hW : ∀ x, Read x → RuleW P p y t f.b listed nofar X x) (hm' : Mined C j f') (hw : x.cm y.avk ∈ f'.b.ins)
    (he : nofar → f'.e ≤ X + 1) (h0 : (∃ l, l ≤ T ∧ (ancAt p C l).has (x.cm y.avk)) ∨ Leaf C T (x.cm y.avk)) :
    (∃ b, b < T ∧ x.cm y.avk ∈ (t.anc p).lv.getD b []) ∧ (Read x → f' = f ∨ listed f'.b.D) := by
  refine ⟨?_, fun h => sweep_bars P hV hA hm E (hW x h) hm' hw he⟩
  obtain ⟨b, h1, h2⟩ : Leaf C T (x.cm y.avk) := h0.elim (fun ⟨_, a, h⟩ => let ⟨b, h1, h2⟩ := anc_leaf h; ⟨b, by omega, h2⟩) id
  obtain ⟨l, _, e⟩ := E.link hl
  rw [e] at hT ⊢
  simp [ancAt] at hT
  exact ⟨b, h1, by simpa [ancAt, List.getD, show b < l by omega] using h2⟩
/-- a reached number, walked whole at one test (parents may be a past host's presses or rows) -/
inductive Walk (H : Nat → Prop) (g : Nat) : Nat → Prop
  | zero : Walk H g 0
  | step {m m'} : H m' → Walk H g m' → m ≤ m' + g → Walk H g m
/-- then Audit's walk from number 0 over mined fitting rows, in steps ≤ g, asks m -/
theorem audit_walk {p y Pr C j t f r b s i g m} (hV : Valid p C) (hA : Auth P y Pr C) (hm : Mined C j f)
    (hb : f.b = build P y r) (E : Env p t C j f) (hw : Walk (Have P p y t r b s i) g m) :
    Walk (fun m' => ∃ j' f', j' ≤ j ∧ Mined C j' f' ∧ (Ev.row 0 f').num P y s i m') g m := by
  induction hw with
  | zero => exact .zero
  | step h _ hg ih => exact .step (have_mined P hV hA hm hb E.link E.depth h) ih hg
/-- a test at a FINAL anchor has Link from Depth alone, so it serves a loan -/
theorem link_final {p t C i} (hD : Depth p t C i) (hl : t.l + p.fin ≤ t.V.length) : Link p t C i := fun _ => by
  have hb : ∀ j, j < t.l → blk t.V j = blk C j := fun j h => (hD j (by omega)).2.symm
  refine ⟨t.l, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t.l with h | h
    · omega
    · have := (hD (t.l - 1) (by omega)).1; omega
  · simp only [Test.anc, ancAt, Anc.mk.injEq]
    refine ⟨List.map_congr_left fun j h => by rw [hb j (List.mem_range.1 h)], List.map_congr_left fun e he => ?_⟩
    simp only [Tf, List.flatMap]; congr 1
    refine List.map_congr_left fun k hk => ?_
    have h1 := Nat.mul_le_of_le_div p.E (e+1) _ (List.mem_range.1 he)
    have h2 := List.mem_range.1 hk
    rw [Nat.succ_mul] at h1
    rw [hb _ (by omega)]
/-- Paying once across wipes, listing timed: listed k is fixed by REQUEST k (files, and rows on its screen), not by the proof.
    Each earlier kin is shown, barred by the list rule, or lost with an input that passed RuleW at a test behind the form. -/
theorem once_wipe {p C} {y : Nat → Keys} {Pr : Nat → Req → Prop} (L : ∀ k, Led P p (y k) (Pr k) C) (plan : Nat → Req)
    (kin : Nat → Prop) (shown : Nat → List Nat) (listed : Nat → W → Prop) (debts : Nat)
    (host : ∀ k i f, kin k → Mined C i f → f.b = build P (y k) (plan k) → ∀ k', k' < k → kin k' →
      k' ∈ shown k ∨ ∃ t, Env p t C i f ∧ (Dead P p (y k') t f.b (plan k') ∨
        f.b ≠ build P (y k') (plan k') ∧ ¬ listed k (build P (y k') (plan k')).D ∧ ∃ x nofar X,
          RuleW P p (y k') t f.b (listed k) nofar X x ∧ x.cm (y k').avk ∈ (build P (y k') (plan k')).ins ∧
          (nofar → ∀ j f', Mined C j f' → f'.b = build P (y k') (plan k') → f'.e ≤ X + 1)))
    (user : ∀ k, kin k → Paid P (y k) C (plan k) → (shown k).length < debts)
    (S : List Nat) (hS : S.Pairwise (· > ·)) (hk : ∀ k ∈ S, kin k ∧ Paid P (y k) C (plan k)) : S.length ≤ debts := by
  cases S with
  | nil => simp
  | cons k S =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hS
    obtain ⟨kk, pk⟩ := hk k (by simp)
    have := user k kk pk
    obtain ⟨i, f, hm, hb⟩ := pk
    have := sub_len (l := S) (m := shown k) (h2.imp fun h => Nat.ne_of_gt h) fun k' hk' => by
      obtain ⟨kk', j, f', hm', hb'⟩ := hk k' (by simp [hk'])
      rcases host k i f kk hm hb k' (h1 _ hk') kk' with h | ⟨t, E, hd | ⟨n1, n2, x, nf, X, hW, hx, he⟩⟩
      · exact h
      · exact absurd (hb' ▸ ⟨rfl, rfl⟩) (dead_sound P (L k') hm E hd j f' hm')
      · rcases sweep_bars P (L k').valid (L k').auth hm E hW hm' (hb' ▸ hx) (fun h => he h _ _ hm' hb') with rfl | h
        · exact absurd hb' n1
        · exact absurd (hb' ▸ h) n2
    simp; omega
/-- a request is doubted if the user marks it, or if it names a doubted record -/
inductive Doubted (marked : Nat → Prop) (named : Nat → Nat → Prop) : Nat → Prop
  | mark {k} : marked k → Doubted marked named k
  | name {k k'} : named k k' → Doubted marked named k' → Doubted marked named k
/-- One wipe: the plans below w are lost, and kin are the tries of one debt. The host runs Meet on named plans and Wipe on the
    requests in Dt, for the notes that it has read. The user names every earlier try on the same side of the wipe, marks the first
    one after it, and stops if a lost try is listed. Each lost try has an input that was read, and its epoch is at most X + 1. -/
structure AfterWipe (p : Par) (C : Chain) (y : Nat → Keys) (plan : Nat → Req) (kin : Nat → Prop) (w X : Nat) (marked Dt : Nat → Prop)
    (named : Nat → Nat → Prop) (listed : Nat → W → Prop) (Read : Nat → Keys → Note → Prop) : Prop where
  meet : ∀ k i f k', Mined C i f → f.b = build P (y k) (plan k) → named k k' → ∃ t, Env p t C i f ∧ Dead P p (y k') t f.b (plan k')
  wipe : ∀ k i f, w ≤ k → Dt k → Mined C i f → f.b = build P (y k) (plan k) →
    ∃ t, Env p t C i f ∧ ∀ a x, Read k a x → RuleW P p a t f.b (listed k) True X x
  names : ∀ k k', kin k → kin k' → k' < k → k < w ∨ w ≤ k' → named k k'
  first : ∀ k, kin k → w ≤ k → (∀ k', w ≤ k' → k' < k → ¬ kin k') → marked k
  stop : ∀ k k', kin k → kin k' → k' < w → w ≤ k → Paid P (y k) C (plan k) → ¬ listed k (build P (y k') (plan k')).D
  new : ∀ k k', kin k → kin k' → k' < w → w ≤ k → build P (y k) (plan k) ≠ build P (y k') (plan k')
  read : ∀ k k', kin k → kin k' → k' < w → w ≤ k → ∃ x, Read k (y k') x ∧ x.cm (y k').avk ∈ (build P (y k') (plan k')).ins
  epoch : ∀ k', kin k' → k' < w → (plan k').emax ≤ X + 1 ∨ ∀ j f, Mined C j f → f.b = build P (y k') (plan k') → f.e ≤ X + 1
/-- the last claim of ONCE-2: with doubt passed on by naming, the debt is paid at most once -/
theorem once_doubted {p C} {y : Nat → Keys} {Pr : Nat → Req → Prop} (L : ∀ k, Led P p (y k) (Pr k) C) {plan kin w X marked named listed Read}
    (h : AfterWipe P p C y plan kin w X marked (Doubted marked named) named listed Read)
    (S : List Nat) (hS : S.Pairwise (· > ·)) (hk : ∀ k ∈ S, kin k ∧ Paid P (y k) C (plan k)) : S.length ≤ 1 := by
  have dt : ∀ k, kin k → w ≤ k → Doubted marked named k := fun k => by
    induction k using Nat.strongRecOn with
    | _ k ih =>
    intro a b
    by_cases c : ∃ k', w ≤ k' ∧ k' < k ∧ kin k'
    · obtain ⟨k', c1, c2, c3⟩ := c
      exact .name (h.names k k' a c3 c2 (.inr c1)) (ih k' c2 c3 c1)
    · exact .mark (h.first k a b fun k' c1 c2 c3 => c ⟨k', c1, c2, c3⟩)
  refine once_wipe P L plan kin (fun _ => []) listed 1 (fun k i f a hm hb k' lt a' => .inr ?_) (by simp) S hS hk
  by_cases c : k < w ∨ w ≤ k'
  · obtain ⟨t, E, d⟩ := h.meet k i f k' hm hb (h.names k k' a a' lt c)
    exact ⟨t, E, .inl d⟩
  · have c1 : w ≤ k := by omega
    have c2 : k' < w := by omega
    obtain ⟨t, E, d⟩ := h.wipe k i f c1 (dt k a c1) hm hb
    obtain ⟨x, x1, x2⟩ := h.read k k' a a' c2 c1
    refine ⟨t, E, .inr ⟨hb ▸ h.new k k' a a' c2 c1, h.stop k k' a a' c2 c1 ⟨i, f, hm, hb⟩, x, True, X, d _ x x1, x2, fun _ j f' m e => ?_⟩⟩
    rcases h.epoch k' a' c2 with z | z
    · exact Nat.le_trans ((L k').valid.life j f' m).1 (by rw [e]; exact z)
    · exact z j f' m e
end LightWalletModel
