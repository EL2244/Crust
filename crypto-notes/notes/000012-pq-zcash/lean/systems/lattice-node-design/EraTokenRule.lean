/- Rule TK across eras (Appendix F, retries, Theorem 2), for one account and one id, at the level of versions.
Indices name builds, and C is the set of those that a chain has mined. Option I is a parameter.
Hypotheses: the window (Lemma PW), one spender for each note, the ranges that circuit and device check,
the host rules H1 to H3, and the bound on forks. -/
namespace EraTokens
structure Ver where
  t : Nat             -- height at which it is mined
  x : Nat             -- expiry
  dl : Nat            -- deadline
  T : Nat             -- tip in the view of the host that built it
  pads : Nat → Prop   -- eras whose pad the version records
  pay : Option Nat    -- era under which it pays the debt, or holds it with the deadline in that era's range
  ins : Nat → Prop    -- notes spent
  view : Nat → Prop   -- versions that its host has read
structure Par where
  E : Nat
  Lam : Nat
  Om : Nat
  fin : Nat
  xp : Nat → Nat
  opt : Prop          -- option I is on
  ks : Nat → Nat      -- k(s); any function
  I : Nat → Prop      -- the inputs logged by the host that drew the code
  step : ∀ k, xp (k+1) = xp k + Om
  om : Om + Lam ≤ E
structure Valid (P : Par) (V : Nat → Ver) (C : Nat → Prop) : Prop where
  rng : ∀ a, C a → (V a).t ≤ (V a).x ∧ (V a).x ≤ (V a).dl ∧ (V a).dl < (V a).x + P.Lam
  win : ∀ a b k, C a → C b → a ≠ b → (V a).pads k → (V b).pads k → (V a).x + P.E < (V b).t ∨ (V b).x + P.E < (V a).t
  once : ∀ a b n, C a → C b → (V a).ins n → (V b).ins n → a = b
  low : ∀ a k, C a → (V a).pads k → P.xp k ≤ (V a).dl + P.Om
  top : ∀ a k, C a → (V a).pay = some k → (V a).pads k ∧ (V a).dl ≤ P.xp k
def Deep (P : Par) (V : Nat → Ver) (p u : Nat) : Prop := (V p).view u ∧ (V u).t + P.fin ≤ (V p).T
def AllSpent (P : Par) (V : Nat → Ver) (p s : Nat) : Prop :=
  (∀ n, P.I n → ∃ u, Deep P V p u ∧ (V u).ins n ∧ (V u).t ≤ s) ∧ ∃ n u, P.I n ∧ Deep P V p u ∧ (V u).ins n ∧ (V u).t = s
/-- The host of build p, under era k, looked up the eras from lo on and saw no payment (H1, H2, and k = k(dl)). -/
structure Reads (P : Par) (V : Nat → Ver) (C : Nat → Prop) (p k lo : Nat) : Prop where
  agree : ∀ u, (V u).t + P.fin ≤ (V p).T → ((V p).view u ↔ C u)
  near : (V p).dl + P.fin ≤ (V p).T + P.Om
  least : ∀ j, j + 1 = k → P.xp j < (V p).dl
  unpaid : ∀ u j, (V p).view u → (V u).pay = some j → j < lo
/-- The era from which a log starts: 0 for the host that drew the code, and k - 1 for a host that took it from
a build under era k. That build need not be mined. -/
inductive Log (P : Par) (V : Nat → Ver) (C : Nat → Prop) : Nat → Prop
  | drawn : Log P V C 0
  | taken {p k lo} : Log P V C lo → Reads P V C p k lo → Log P V C (k - 1)
/-- All the rules for build p under era k. -/
structure Host (P : Par) (V : Nat → Ver) (C : Nat → Prop) (p k : Nat) : Prop where
  reads : ∃ lo, Log P V C lo ∧ Reads P V C p k lo
  input : P.opt → (∃ n, P.I n ∧ (V p).ins n) ∨ ∃ s, AllSpent P V p s ∧ P.ks s < k
  hold : ∀ j, j + 1 = k → (V p).T < P.xp j + P.fin →
    (V p).pads j ∨ (∃ f, Deep P V p f ∧ (V f).pads j) ∨ (P.opt ∧ ∃ s, AllSpent P V p s ∧ j ≤ P.ks s)
variable {P : Par} {V : Nat → Ver} {C : Nat → Prop}
theorem mono (a n : Nat) : P.xp a ≤ P.xp (a+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := P.step (a+n); show P.xp a ≤ P.xp (a+n+1); omega
/-- An era that lies two or more below the era of a build is no longer live for it. -/
theorem far {p k lo a} (R : Reads P V C p k lo) (o : a + 2 ≤ k) : P.xp a + P.fin ≤ (V p).T := by
  obtain ⟨n, rfl⟩ : ∃ n, k = a + 1 + n + 1 := ⟨k - (a+2), by omega⟩
  have := R.least (a+1+n) rfl; have := mono (P := P) (a+1) n; have := P.step a; have := R.near; omega
/-- No log starts above the era of a mined payment. -/
theorem log_le (v : Valid P V C) {A a lo} (hA : C A) (pA : (V A).pay = some a) (L : Log P V C lo) : lo ≤ a := by
  induction L with
  | drawn => exact Nat.zero_le _
  | @taken p k lo _ R ih =>
    apply Classical.byContradiction; intro h
    have := far (a := a) R (by omega); have := v.rng A hA; have := (v.top A a hA pA).2
    have := R.unpaid A a ((R.agree A (by omega)).2 hA) pA; omega
theorem read (v : Valid P V C) {A B a b} (hA : C A) (pA : (V A).pay = some a) (H : Host P V C B b)
    (d : (V A).t + P.fin ≤ (V B).T) : False := by
  obtain ⟨lo, L, R⟩ := H.reads
  have := R.unpaid A a ((R.agree A d).2 hA) pA; have := log_le v hA pA L; omega
theorem deep_mined {B b u} (H : Host P V C B b) (d : Deep P V B u) : C u := by
  obtain ⟨_, _, R⟩ := H.reads; exact (R.agree u d.2).1 d.1
theorem s_le (v : Valid P V C) {A B a b s s'} (HA : Host P V C A a) (HB : Host P V C B b)
    (x : AllSpent P V A s) (y : AllSpent P V B s') : s' ≤ s := by
  obtain ⟨n, u, i, d, m, e⟩ := y.2
  obtain ⟨w, d', m', l⟩ := x.1 n i
  have : u = w := v.once u w n (deep_mined HB d) (deep_mined HA d') m m'
  subst this; omega
theorem lt_case (v : Valid P V C) {A B a b} (hA : C A) (hB : C B) (pA : (V A).pay = some a) (pB : (V B).pay = some b)
    (HA : Host P V C A a) (HB : Host P V C B b) (o : a < b) : False := by
  have ne : A ≠ B := by intro e; subst e; rw [pA] at pB; cases pB; omega
  have rA := v.rng A hA; have rB := v.rng B hB; have tA := v.top A a hA pA; have := P.om
  obtain ⟨lo, -, R⟩ := HB.reads
  have h1 := R.near
  have t2 := tA.2
  by_cases lv : (V B).T < P.xp a + P.fin
  · have e : a + 1 = b := by
      apply Classical.byContradiction; intro h
      have := far (a := a) R (by omega); omega
    rcases HB.hold a e lv with h | ⟨f, d, h⟩ | ⟨on, s, h, l⟩
    · have := v.low B a hB h
      rcases v.win A B a hA hB ne tA.1 h with w | w
      · exact read v hA pA HB (by omega)
      · omega
    · have hf := deep_mined HB d
      have d2 := d.2
      by_cases q : A = f
      · subst q; exact read v hA pA HB d2
      · have := v.low f a hf h; have := v.rng f hf
        rcases v.win A f a hA hf q tA.1 h with w | w
        · exact read v hA pA HB (by omega)
        · omega
    · rcases HA.input on with ⟨n, i, m⟩ | ⟨s', h', l'⟩
      · obtain ⟨u, d, m', -⟩ := h.1 n i
        have : A = u := v.once A u n hA (deep_mined HB d) m m'
        subst this; exact read v hA pA HB d.2
      · have : s = s' := Nat.le_antisymm (s_le v HA HB h' h) (s_le v HB HA h h')
        subst this; omega
  · exact read v hA pA HB (by omega)
/-- Theorem 2: two mined payments under one id, each built under the rules, are the same version. -/
theorem pays_once (v : Valid P V C) {A B a b} (hA : C A) (hB : C B) (pA : (V A).pay = some a) (pB : (V B).pay = some b)
    (HA : Host P V C A a) (HB : Host P V C B b) : A = B := by
  rcases Nat.lt_trichotomy a b with o | o | o
  · exact (lt_case v hA hB pA pB HA HB o).elim
  · subst o
    apply Classical.byContradiction; intro ne
    have rA := v.rng A hA; have rB := v.rng B hB; have tA := v.top A a hA pA; have tB := v.top B a hB pB
    have := v.low A a hA tA.1; have := v.low B a hB tB.1; have := P.om; have := tA.2; have := tB.2
    rcases v.win A B a hA hB ne tA.1 tB.1 with w | w <;> omega
  · exact (lt_case v hB hA pB pA HB HA o).elim

/- Instances at E = 4096, Lam = Om = 2048, fin = 128. -/
def P0 (opt : Prop) (I : Nat → Prop) : Par :=
  ⟨4096, 2048, 2048, 128, fun k => 2239 + 2048*k, opt, fun _ => 0, I, fun k => by omega, by omega⟩

/- Option I on: 0 = another payment spends note 0 at 200; 1 = B pays era 1 without a hold; 2 = A pays era 0 on note 1 -/
def V0 : Nat → Ver
  | 0 => ⟨200, 255, 383, 190, fun _ => False, none, fun n => n = 0, fun _ => False⟩
  | 1 => ⟨340, 447, 2240, 330, fun k => k = 1, some 1, fun n => n = 9, fun u => u = 0⟩
  | _ => ⟨345, 447, 575, 330, fun k => k = 0, some 0, fun n => n = 1, fun u => u = 0⟩
theorem val (o I) : Valid (P0 o I) V0 (fun a => a = 0 ∨ a = 1 ∨ a = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a (rfl | rfl | rfl) <;> simp [V0, P0]
  · rintro a b k (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [V0, P0] <;> omega
  · rintro a b n (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [V0] <;> omega
  · rintro a k (rfl | rfl | rfl) <;> simp [V0, P0] <;> omega
  · rintro a k (rfl | rfl | rfl) <;> simp [V0, P0] <;> omega
theorem ag (o I) (p) (hp : p = 1 ∨ p = 2) (u) :
    (V0 u).t + (P0 o I).fin ≤ (V0 p).T → ((V0 p).view u ↔ (u = 0 ∨ u = 1 ∨ u = 2)) := by
  rcases hp with rfl | rfl <;> (match u with | 0 | 1 | n+2 => simp [V0, P0])
theorem rd1 (o I) : Reads (P0 o I) V0 (fun a => a = 0 ∨ a = 1 ∨ a = 2) 1 1 0 :=
  ⟨ag _ _ 1 (.inl rfl), by simp [V0, P0],
   by intro j h; have : j = 0 := by omega
      subst this; simp [V0, P0],
   by rintro u j rfl h; cases h⟩
theorem rd2 (o I) : Reads (P0 o I) V0 (fun a => a = 0 ∨ a = 1 ∨ a = 2) 2 0 0 :=
  ⟨ag _ _ 2 (.inr rfl), by simp [V0, P0], by intro j h; omega, by rintro u j rfl h; cases h⟩
theorem sp : AllSpent (P0 True (· = 0)) V0 1 200 :=
  ⟨fun n i => ⟨0, by simp [Deep, V0, P0], i, by simp [V0]⟩, 0, 0, rfl, by simp [Deep, V0, P0], rfl, rfl⟩
/-- With option I and I = {0}, B skips the live era 0, which the option has closed, and pays on a valid chain. -/
theorem nonvac : Valid (P0 True (· = 0)) V0 (fun a => a = 0 ∨ a = 1) ∧ (V0 1).pay = some 1 ∧
    Host (P0 True (· = 0)) V0 (fun a => a = 0 ∨ a = 1) 1 1 := by
  have v := val True (· = 0)
  have r := rd1 True (· = 0)
  have s : ∀ {a : Nat}, a = 0 ∨ a = 1 → a = 0 ∨ a = 1 ∨ a = 2 := by omega
  exact ⟨⟨fun a h => v.rng a (s h), fun a b k h h' => v.win a b k (s h) (s h'),
      fun a b k h h' => v.once a b k (s h) (s h'), fun a k h => v.low a k (s h), fun a k h => v.top a k (s h)⟩, rfl,
    ⟨0, .drawn, by intro u; match u with | 0 | 1 | n+2 => simp [V0, P0], r.near, r.least, r.unpaid⟩,
    fun _ => .inr ⟨200, sp, by simp [P0]⟩, fun j h _ => .inr (.inr ⟨trivial, 200, sp, by show j ≤ 0; omega⟩)⟩
/-- A valid chain mines both A, under era 0, and B, under era 1. A keeps all the rules, and B keeps those on
reading. -/
def Twice (P : Par) (V : Nat → Ver) (C : Nat → Prop) (A B : Nat) : Prop :=
  Valid P V C ∧ C A ∧ C B ∧ A ≠ B ∧ (V A).pay = some 0 ∧ (V B).pay = some 1 ∧ Host P V C A 0 ∧ Reads P V C B 1 0
/-- I = {0, 1} with only note 0 spent: B closes era 0 on one member. -/
theorem needAll : Twice (P0 True (fun n => n = 0 ∨ n = 1)) V0 (fun a => a = 0 ∨ a = 1 ∨ a = 2) 2 1 ∧
    Deep (P0 True (fun n => n = 0 ∨ n = 1)) V0 1 0 ∧ (V0 0).ins 0 :=
  ⟨⟨val _ _, by simp, by simp, by simp, rfl, rfl,
    ⟨⟨0, .drawn, rd2 _ _⟩, fun _ => .inl ⟨1, .inr rfl, rfl⟩, by intro j h; omega⟩, rd1 _ _⟩,
   by simp [Deep, V0, P0], rfl⟩
/-- Option I off: B keeps all the rules but the hold of the live era 0. -/
theorem needHold : Twice (P0 False (· = 0)) V0 (fun a => a = 0 ∨ a = 1 ∨ a = 2) 2 1 :=
  ⟨val _ _, by simp, by simp, by simp, rfl, rfl, ⟨⟨0, .drawn, rd2 _ _⟩, False.elim, by intro j h; omega⟩, rd1 _ _⟩

/-- Option I off: B takes era 0 as closed by a void that is not yet fin deep (build 3, never mined on this chain). -/
def V2 : Nat → Ver
  | 1 => ⟨340, 447, 2240, 330, fun k => k = 1, some 1, fun n => n = 9, fun u => u = 3⟩
  | 3 => ⟨300, 383, 511, 290, fun k => k = 0, none, fun n => n = 3, fun _ => False⟩
  | _ => ⟨345, 447, 575, 330, fun k => k = 0, some 0, fun n => n = 1, fun _ => False⟩
theorem needDepth : Twice (P0 False (· = 0)) V2 (fun a => a = 1 ∨ a = 2) 2 1 ∧ (V2 1).view 3 ∧ (V2 3).pads 0 := by
  have late : ∀ u, ¬ (V2 u).t + 128 ≤ 330 := by
    intro u; match u with | 0 | 1 | 2 | 3 | n+4 => simp [V2]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, .inr rfl, .inl rfl, by simp, rfl, rfl, ⟨⟨0, .drawn, fun u h => (late u h).elim, by simp [V2, P0], by intro j h; omega,
    by intro u j h; cases h⟩, False.elim, by intro j h; omega⟩,
    ⟨fun u h => (late u h).elim, by simp [V2, P0], ?_, by rintro u j rfl h; cases h⟩⟩, rfl, rfl⟩
  · rintro a (rfl | rfl) <;> simp [V2, P0]
  · rintro a b k (rfl | rfl) (rfl | rfl) <;> simp [V2, P0] <;> omega
  · rintro a b n (rfl | rfl) (rfl | rfl) <;> simp [V2] <;> omega
  · rintro a k (rfl | rfl) <;> simp [V2, P0] <;> omega
  · rintro a k (rfl | rfl) <;> simp [V2, P0] <;> omega
  · intro j h; have : j = 0 := by omega
    subst this; simp [V2, P0]

/- Option I off, with a typed code: 0 = a build under era 2 that is never mined; 1 = a void of era 2, mined;
2 = B, whose host took the code from build 0, sees era 2 closed and pays under era 3. -/
def V1 : Nat → Ver
  | 0 => ⟨9999, 4415, 4543, 4300, fun k => k = 2 ∨ k = 1, some 2, fun n => n = 0, fun _ => False⟩
  | 1 => ⟨4350, 4415, 4543, 4320, fun k => k = 2, none, fun n => n = 1, fun _ => False⟩
  | _ => ⟨4510, 4607, 6399, 4500, fun k => k = 3, some 3, fun n => n = 2, fun u => u = 1⟩
theorem val1 : Valid (P0 False (· = 0)) V1 (fun a => a = 1 ∨ a = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a (rfl | rfl) <;> simp [V1, P0]
  · rintro a b k (rfl | rfl) (rfl | rfl) <;> simp [V1, P0] <;> omega
  · rintro a b n (rfl | rfl) (rfl | rfl) <;> simp [V1] <;> omega
  · rintro a k (rfl | rfl) <;> simp [V1, P0] <;> omega
  · rintro a k (rfl | rfl) <;> simp [V1, P0] <;> omega
theorem nonvac_typed : Valid (P0 False (· = 0)) V1 (fun a => a = 1 ∨ a = 2) ∧ (V1 2).pay = some 3 ∧
    Host (P0 False (· = 0)) V1 (fun a => a = 1 ∨ a = 2) 2 3 := by
  have r0 : Reads (P0 False (· = 0)) V1 (fun a => a = 1 ∨ a = 2) 0 2 0 :=
    ⟨by intro u; match u with | 0 | 1 | n+2 => simp [V1, P0], by simp [V1, P0],
     by intro j h; have : j = 1 := by omega
        subst this; simp [V1, P0],
     by intro u j h; cases h⟩
  refine ⟨val1, rfl, ⟨1, .taken .drawn r0, ?_, by simp [V1, P0], ?_, ?_⟩, False.elim, ?_⟩
  · intro u; match u with | 0 | 1 | n+2 => simp [V1, P0]
  · intro j h; have : j = 2 := by omega
    subst this; simp [V1, P0]
  · rintro u j rfl h; cases h
  · intro j h _; have : j = 2 := by omega
    subst this; exact .inr (.inl ⟨1, by simp [Deep, V1, P0], rfl⟩)

/- Option I off: 0 = A, which pays under era 0, and 1 = the retry B, which pays under era 1 and holds era 0. -/
def V3 : Nat → Ver
  | 0 => ⟨2200, 2239, 2239, 2150, fun k => k = 0, some 0, fun n => n = 0, fun _ => False⟩
  | _ => ⟨2260, 2367, 2495, 2250, fun k => k = 0 ∨ k = 1, some 1, fun n => n = 1, fun _ => False⟩
/-- Both builds keep the rules on either chain, and either can be the one that is mined. -/
theorem nonvac_hold (m : Nat) (hm : m = 0 ∨ m = 1) : Valid (P0 False (· = 0)) V3 (· = m) ∧
    Host (P0 False (· = 0)) V3 (· = m) 0 0 ∧ Host (P0 False (· = 0)) V3 (· = m) 1 1 := by
  have late : ∀ u, ¬ (V3 u).t + 128 ≤ 2250 := by
    intro u; match u with | 0 | n+1 => simp [V3]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨⟨0, .drawn, fun u h => (late u (Nat.le_trans h (by simp [V3]))).elim, by simp [V3, P0],
    by intro j h; omega, by intro u j h; cases h⟩, False.elim, by intro j h; omega⟩,
    ⟨⟨0, .drawn, fun u h => (late u h).elim, by simp [V3, P0], ?_, by intro u j h; cases h⟩, False.elim, ?_⟩⟩
  · rintro a rfl; rcases hm with rfl | rfl <;> simp [V3, P0]
  · rintro a b k rfl rfl h; exact (h rfl).elim
  · rintro a b n rfl rfl _ _; rfl
  · rintro a k rfl; rcases hm with rfl | rfl <;> simp [V3, P0] <;> omega
  · rintro a k rfl; rcases hm with rfl | rfl <;> simp [V3, P0] <;> omega
  · intro j h; have : j = 0 := by omega
    subst this; simp [V3, P0]
  · intro j h _; exact .inl (.inl (by omega))
#print axioms pays_once
#print axioms nonvac_hold
#print axioms nonvac
#print axioms needAll
#print axioms needHold
#print axioms needDepth
#print axioms nonvac_typed
end EraTokens
