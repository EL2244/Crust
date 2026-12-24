set_option linter.deprecated false
/-! `LedgerKernel` is the kernel of Section A, for any slots and links: the weights of some path are
sandwiched between an account's outflow and its credits. `ThinSettlement` is the thin ledger as an
instance, with child records, joins, claims, saved facts, notes received within a unit and many accounts. -/
namespace LedgerKernel
variable {S X : Type}
def sm (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: l => f x + sm f l
theorem sm_app (f : X → Nat) (a b : List X) : sm f (a ++ b) = sm f a + sm f b := by
  induction a with
  | nil => simp [sm]
  | cons x a ih => simp [sm, ih]; omega
theorem sm_le {f g : X → Nat} (h : ∀ x, f x ≤ g x) (l : List X) : sm f l ≤ sm g l := by
  induction l with
  | nil => simp [sm]
  | cons x a ih => have := h x; simp [sm]; omega
inductive Path (nx : S → Option (S × X)) : S → S → List X → Prop
  | nil (s) : Path nx s s []
  | cons {s s' t x l} : nx s = some (s', x) → Path nx s' t l → Path nx s t (x :: l)
theorem Path.app {nx : S → Option (S × X)} {a b c l m} (h : Path nx a b l) (g : Path nx b c m) : Path nx a c (l ++ m) := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)
theorem Path.snoc {nx : S → Option (S × X)} {a b c l x} (h : Path nx a b l) (e : nx b = some (c, x)) : Path nx a c (l ++ [x]) :=
  h.app (.cons e (.nil _))
theorem Path.mono {nx nx' : S → Option (S × X)} (hm : ∀ s y, nx s = some y → nx' s = some y) {a b l} (h : Path nx a b l) : Path nx' a b l := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (hm _ _ e) ih
theorem Path.cmp {nx : S → Option (S × X)} {a b l} (h : Path nx a b l) : ∀ {c m}, Path nx a c m →
    (∃ r, Path nx b c r ∧ m = l ++ r) ∨ (∃ r, Path nx c b r ∧ l = m ++ r) := by
  induction h with
  | nil => intro c m g; exact .inl ⟨m, g, rfl⟩
  | cons e p ih =>
    intro c m g
    cases g with
    | nil => exact .inr ⟨_, .cons e p, rfl⟩
    | cons e' p' =>
      rw [e] at e'; cases e'
      rcases ih p' with ⟨r, q, rfl⟩ | ⟨r, q, rfl⟩
      · exact .inl ⟨r, q, rfl⟩
      · exact .inr ⟨r, q, rfl⟩
/-- one account's view of one ledger state -/
structure View (S X : Type) where
  nx : S → Option (S × X)
  lo : X → Nat
  up : X → Nat
  cr : Nat
structure Grow (v w : View S X) : Prop where
  nx : ∀ s y, v.nx s = some y → w.nx s = some y
  lo : ∀ x, v.lo x ≤ w.lo x
  up : ∀ x, w.up x ≤ v.up x
  cr : v.cr ≤ w.cr
def Inv (s0 : S) (v : View S X) (out : Nat) : Prop :=
  ∃ s l, Path v.nx s0 s l ∧ sm v.up l ≤ v.cr ∧ out ≤ sm v.lo l
theorem inv_solv {s0 : S} {v : View S X} {out} (h : ∀ x, v.lo x ≤ v.up x) (i : Inv s0 v out) : out ≤ v.cr := by
  obtain ⟨_, l, _, a, b⟩ := i; have := sm_le h l; omega
theorem inv_env {s0 : S} {v w : View S X} {out} (g : Grow v w) (i : Inv s0 v out) : Inv s0 w out := by
  obtain ⟨s, l, p, a, b⟩ := i
  have := sm_le g.lo l; have := sm_le g.up l; have := g.cr
  exact ⟨s, l, p.mono g.nx, by omega, by omega⟩
/-- Extend: file at the undefined end of the chain -/
theorem inv_ext {s0 : S} {v w : View S X} {out s s' x l o} (g : Grow v w) (i : Inv s0 v out)
    (p : Path v.nx s0 s l) (e : v.nx s = none) (e' : w.nx s = some (s', x)) (ho : o ≤ w.lo x)
    (hc : sm w.up l + w.up x ≤ w.cr) : Inv s0 w (out + o) := by
  obtain ⟨t, m, q, _, b⟩ := i
  have key : sm v.lo m ≤ sm v.lo l := by
    rcases q.cmp p with ⟨r, _, rfl⟩ | ⟨r, q', rfl⟩
    · rw [sm_app]; omega
    · cases q' with
      | nil => simp
      | cons e2 _ => rw [e] at e2; cases e2
  have := sm_le g.lo l
  exact ⟨s', l ++ [x], (p.mono g.nx).snoc e', by simp [sm_app, sm]; omega, by simp [sm_app, sm]; omega⟩
/-- Raise: consume slack between lo and up of a passed link -/
theorem inv_raise {s0 : S} {v w : View S X} {out s x a b o} (g : Grow v w) (i : Inv s0 v out)
    (p : Path v.nx s0 s (a ++ x :: b)) (ho : v.lo x + o ≤ w.lo x)
    (hc : sm w.up (a ++ x :: b) ≤ w.cr) : Inv s0 w (out + o) := by
  obtain ⟨t, m, q, c, d⟩ := i
  have key : sm v.lo (a ++ x :: b) + o ≤ sm w.lo (a ++ x :: b) := by
    have := sm_le g.lo a; have := sm_le g.lo b; simp [sm_app, sm]; omega
  rcases q.cmp p with ⟨r, _, h⟩ | ⟨r, _, h⟩
  · refine ⟨s, _, p.mono g.nx, hc, ?_⟩
    have : sm v.lo (a ++ x :: b) = sm v.lo m + sm v.lo r := by rw [h, sm_app]
    omega
  · have := sm_le g.up m; have := g.cr; have := sm_le g.lo r
    refine ⟨t, m, q.mono g.nx, by omega, ?_⟩
    have h1 : sm v.lo m = sm v.lo (a ++ x :: b) + sm v.lo r := by rw [h, sm_app]
    have h2 : sm w.lo m = sm w.lo (a ++ x :: b) + sm w.lo r := by rw [h, sm_app]
    omega
/-! many accounts: pointwise implies total -/
def val (a : Nat) (l : List (Nat × Nat)) : Nat := sm (fun y => if y.1 = a then y.2 else 0) l
def tot (l : List (Nat × Nat)) : Nat := sm (fun y => y.2) l
def upto (N : Nat) (l : List (Nat × Nat)) : Nat := sm (fun y => if y.1 < N then y.2 else 0) l
theorem upto_succ (N l) : upto (N+1) l = upto N l + val N l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [upto, val, sm] at *
    rw [ih]; split <;> split <;> split <;> omega
theorem upto_big (l : List (Nat × Nat)) : ∃ N, ∀ M, N ≤ M → upto M l = tot l := by
  induction l with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons y l ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨N + y.1 + 1, fun M hM => ?_⟩
    have := h M (by omega)
    simp only [upto, tot, sm] at *
    rw [this, if_pos (by omega)]
theorem tot_le {P Q : List (Nat × Nat)} (h : ∀ a, val a P ≤ val a Q) : tot P ≤ tot Q := by
  have u : ∀ N, upto N P ≤ upto N Q := by
    intro N; induction N with
    | zero =>
      have : upto 0 P = 0 := by
        unfold upto; induction P with
        | nil => rfl
        | cons y l _ =>
          have : ∀ l : List (Nat × Nat), sm (fun y => if y.1 < 0 then y.2 else 0) l = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons _ _ ih => simp [sm] at *; exact ih
          exact this _
      omega
    | succ N ih => rw [upto_succ, upto_succ]; have := h N; omega
  obtain ⟨a, ha⟩ := upto_big P; obtain ⟨b, hb⟩ := upto_big Q
  rw [← ha (a+b) (by omega), ← hb (a+b) (by omega)]; exact u _
end LedgerKernel

namespace ThinSettlement
open LedgerKernel
/-- Tags and readings are arbitrary functions of the account, the epoch and the counter. -/
structure Par (K R : Type) where
  s0 : Nat → Nat                                    -- first epoch
  stop : Nat → Nat                                  -- first epoch beyond the key tree
  key : Nat → Nat → Nat → K                         -- tag of a main slot
  ckey : Nat → Nat → Nat → Nat → K                  -- tag of a child slot
  own : Nat → Nat → Nat → R → Nat × Nat × Nat       -- (cost, k, B) read at a main slot
  cown : Nat → Nat → Nat → Nat → R → Nat            -- cost read at a child slot
structure Led (K R : Type) where
  now : Nat
  R : Nat → K → Option R
structure Sl where (e n : Nat)
structure Lk where (hit e n cost k x : Nat)
variable {K R : Type}
def nul : Lk := ⟨0,0,0,0,0,0⟩
def nx (p : Par K R) (a : Nat) (L : Led K R) (s : Sl) : Option (Sl × Lk) :=
  if s.e < p.stop a then
    match L.R s.e (p.key a s.e s.n) with
    | some r => some (⟨s.e, s.n+1⟩, ⟨1, s.e, s.n, (p.own a s.e s.n r).1, (p.own a s.e s.n r).2.1, (p.own a s.e s.n r).2.2⟩)
    | none => if s.e < L.now then some (⟨s.e+1, s.n⟩, nul) else none
  else none
def st (p : Par K R) (a : Nat) (L : Led K R) (e n c : Nat) : Option Nat :=
  match L.R e (p.ckey a e n c) with
  | some r => some (p.cown a e n c r)
  | none => if e < L.now then some 0 else none
def Le (L M : Led K R) : Prop :=
  L.now ≤ M.now ∧ (∀ e k r, L.R e k = some r → M.R e k = some r) ∧ ∀ e k, e < L.now → M.R e k = L.R e k
theorem nx_mono {p : Par K R} {a L M} (h : Le L M) (s y) (e : nx p a L s = some y) : nx p a M s = some y := by
  unfold nx at *
  split at e
  case isFalse => cases e
  rename_i hs
  rw [if_pos hs]
  cases hr : L.R s.e (p.key a s.e s.n) with
  | some r => rw [hr] at e; rw [h.2.1 _ _ _ hr]; exact e
  | none =>
    rw [hr] at e
    by_cases hn : s.e < L.now
    · rw [h.2.2 _ _ hn, hr]; have := h.1
      have h2 : s.e < M.now := by omega
      simp only [hn, h2, if_true] at *; exact e
    · simp [hn] at e
theorem st_mono {p : Par K R} {a L M} (h : Le L M) (e n c v) (q : st p a L e n c = some v) : st p a M e n c = some v := by
  unfold st at *
  cases hr : L.R e (p.ckey a e n c) with
  | some r => rw [hr] at q; rw [h.2.1 _ _ _ hr]; exact q
  | none =>
    rw [hr] at q
    by_cases hn : e < L.now
    · rw [h.2.2 _ _ hn, hr]; have := h.1
      have h2 : e < M.now := by omega
      simp only [hn, h2, if_true] at *; exact q
    · simp [hn] at q
def rs (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rs f k + f k
theorem rs_le {f g : Nat → Nat} (h : ∀ c, g c ≤ f c) (k) : rs g k ≤ rs f k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => have := h k; simp [rs]; omega
theorem rs_gap {f g : Nat → Nat} (h : ∀ c, g c ≤ f c) {c d} (hd : g c + d ≤ f c) : ∀ k, c < k → rs g k + d ≤ rs f k := by
  intro k; induction k with
  | zero => omega
  | succ k ih =>
    intro hk; have := h k; have := rs_le h k
    by_cases e : c = k
    · subst e; simp [rs]; omega
    · have := ih (by omega); simp [rs]; omega
theorem rs_const (x k) : rs (fun _ => x) k = k * x := by
  induction k with
  | zero => simp [rs]
  | succ k ih => simp [rs, ih, Nat.succ_mul]
def ch (p : Par K R) (a : Nat) (L : Led K R) (y : Lk) (dflt c : Nat) : Nat :=
  match st p a L y.e y.n c with
  | some v => min y.x v
  | none => dflt
theorem chU_le {p : Par K R} {a L y c} : ch p a L y y.x c ≤ y.x := by unfold ch; split <;> omega
theorem chL_le {p : Par K R} {a L y c} : ch p a L y 0 c ≤ ch p a L y y.x c := by unfold ch; split <;> omega
theorem chU_anti {p : Par K R} {a L M y c} (h : Le L M) : ch p a M y y.x c ≤ ch p a L y y.x c := by
  cases q : st p a L y.e y.n c with
  | some v => unfold ch; rw [q, st_mono h _ _ _ _ q]; exact Nat.le_refl _
  | none => have : ch p a L y y.x c = y.x := by unfold ch; rw [q]
            rw [this]; exact chU_le
theorem chL_mono {p : Par K R} {a L M y c} (h : Le L M) : ch p a L y 0 c ≤ ch p a M y 0 c := by
  cases q : st p a L y.e y.n c with
  | some v => unfold ch; rw [q, st_mono h _ _ _ _ q]; exact Nat.le_refl _
  | none => have : ch p a L y 0 c = 0 := by unfold ch; rw [q]
            omega
def up (p : Par K R) (a : Nat) (L : Led K R) (y : Lk) : Nat := y.cost + rs (ch p a L y y.x) y.k
def lo (p : Par K R) (a : Nat) (L : Led K R) (y : Lk) : Nat := y.cost + rs (ch p a L y 0) y.k
def U (p : Par K R) (a : Nat) (L : Led K R) (y : Lk) (c0 : Nat) : Nat := y.cost + rs (fun c => if c < c0 then ch p a L y y.x c else y.x) y.k
theorem up_U {p : Par K R} {a L y c0} : up p a L y ≤ U p a L y c0 := by
  have := rs_le (f := fun c => if c < c0 then ch p a L y y.x c else y.x) (g := ch p a L y y.x)
    (fun c => by have := chU_le (p := p) (a := a) (L := L) (y := y) (c := c); split <;> omega) y.k
  unfold up U; omega
theorem U_full {p : Par K R} {a L y c0} : U p a L y c0 ≤ y.cost + y.k * y.x := by
  have := rs_le (g := fun c => if c < c0 then ch p a L y y.x c else y.x) (f := fun _ => y.x)
    (fun c => by have := chU_le (p := p) (a := a) (L := L) (y := y) (c := c); split <;> omega) y.k
  rw [rs_const] at this; unfold U; omega
theorem up_anti {p : Par K R} {a L M} (h : Le L M) (y) : up p a M y ≤ up p a L y := by
  have := rs_le (fun c => chU_anti (p := p) (a := a) (y := y) (c := c) h) y.k; unfold up; exact Nat.add_le_add_left this _
theorem lo_mono {p : Par K R} {a L M} (h : Le L M) (y) : lo p a L y ≤ lo p a M y := by
  have := rs_le (fun c => chL_mono (p := p) (a := a) (y := y) (c := c) h) y.k; unfold lo; exact Nat.add_le_add_left this _
theorem U_anti {p : Par K R} {a L M} (h : Le L M) (y c0) : U p a M y c0 ≤ U p a L y c0 := by
  have := rs_le (f := fun c => if c < c0 then ch p a L y y.x c else y.x) (g := fun c => if c < c0 then ch p a M y y.x c else y.x)
    (fun c => by have := chU_anti (p := p) (a := a) (y := y) (c := c) h; split <;> omega) y.k
  unfold U; omega
structure WF where (frm fr : Sl) (D : Nat) (hold : Option (Lk × Nat))
structure CF where (lo hi C : Nat)
/-- What a derivation reads: the entries, the credits (position, owner, value) and the facts saved so far. -/
structure Snap (K R : Type) where
  L : Led K R
  log : List (Nat × Nat × Nat)
  facts : Nat → WF → CF → Prop
structure St (K R : Type) extends Snap K R where
  past : List (Snap K R)            -- earlier snapshots, as anchors see them
  outs : List (Nat × Nat)           -- (account, outflow)
  ex : List (Nat × Nat × Nat)       -- executed nonces (account, n, 0 | c+1)
  fund : Nat                        -- total that entered the pool
  withdrawn : Nat                   -- total that left it
inductive Der (p : Par K R) (s : Snap K R) (a : Nat) : WF → CF → Prop
  | init (z q) : Der p s a ⟨z, z, 0, none⟩ ⟨q, q, 0⟩
  | load {w c} : s.facts a w c → Der p s a w c
  | keep {w c z y} : Der p s a w c → nx p a s.L w.fr = some (z, y) → Der p s a ⟨w.frm, z, w.D + (y.cost + y.k * y.x), w.hold⟩ c
  | new {w c z y} : Der p s a w c → nx p a s.L w.fr = some (z, y) → Der p s a ⟨w.frm, z, w.D + (y.cost + y.k * y.x), some (y, 0)⟩ c
  | settle {f t D y c0 c v} : Der p s a ⟨f, t, D, some (y, c0)⟩ c → c0 < y.k → st p a s.L y.e y.n c0 = some v →
      Der p s a ⟨f, t, D - (y.x - min y.x v), some (y, c0+1)⟩ c
  | claim {w c q v} : Der p s a w c → (q, a, v) ∈ s.log → c.hi ≤ q → Der p s a w ⟨c.lo, q+1, c.C + v⟩
  | mix {w c w' c'} : Der p s a w c → Der p s a w' c' → Der p s a w c'
  | cat1 {w c w' c'} : Der p s a w c → Der p s a w' c' → w.fr = w'.frm → Der p s a ⟨w.frm, w'.fr, w.D + w'.D, w.hold⟩ c
  | cat2 {w c w' c'} : Der p s a w c → Der p s a w' c' → w.fr = w'.frm → Der p s a ⟨w.frm, w'.fr, w.D + w'.D, w'.hold⟩ c
  | add {w c w' c'} : Der p s a w c → Der p s a w' c' → c.hi ≤ c'.lo → Der p s a w ⟨c.lo, c'.hi, c.C + c'.C⟩
def trueWalk (p : Par K R) (a : Nat) (L : Led K R) (w : WF) : Prop :=
  ∃ l, Path (nx p a L) w.frm w.fr l ∧ sm (up p a L) l ≤ w.D ∧
    ∀ y c0, w.hold = some (y, c0) → ∃ u v, l = u ++ y :: v ∧ sm (up p a L) u + U p a L y c0 + sm (up p a L) v ≤ w.D
def rng (a l h : Nat) (g : List (Nat × Nat × Nat)) : Nat := sm (fun y => if y.2.1 = a ∧ l ≤ y.1 ∧ y.1 < h then y.2.2 else 0) g
def trueCredit (a : Nat) (g : List (Nat × Nat × Nat)) (c : CF) : Prop := c.lo ≤ c.hi ∧ c.C ≤ rng a c.lo c.hi g
def cr (a : Nat) (g : List (Nat × Nat × Nat)) : Nat := val a (g.map (·.2))
theorem rng_add {a l m m' h} (g) (h1 : l ≤ m) (h2 : m ≤ m') (h3 : m' ≤ h) : rng a l m g + rng a m' h g ≤ rng a l h g := by
  induction g with
  | nil => simp [rng, sm]
  | cons y g ih => simp only [rng, sm] at *; split <;> split <;> split <;> omega
theorem rng_mem {a q v g} (h : (q, a, v) ∈ g) : v ≤ rng a q (q+1) g := by
  induction g with
  | nil => cases h
  | cons y g ih =>
    rcases List.mem_cons.1 h with e | e
    · subst e; simp [rng, sm]
    · have := ih e; simp only [rng, sm] at *; omega
theorem rng_cr {a l h} (g) : rng a l h g ≤ cr a g := by
  induction g with
  | nil => simp [rng, sm]
  | cons y g ih => simp only [rng, cr, val, List.map, sm] at *; split <;> split <;> omega
/-- every rule preserves truth -/
theorem der_true {p : Par K R} {s a w c} (hf : ∀ w c, s.facts a w c → trueWalk p a s.L w ∧ trueCredit a s.log c)
    (d : Der p s a w c) : trueWalk p a s.L w ∧ trueCredit a s.log c := by
  induction d with
  | init z q => exact ⟨⟨[], .nil _, Nat.le_refl _, fun _ _ h => by cases h⟩, Nat.le_refl _, Nat.zero_le _⟩
  | load h => exact hf _ _ h
  | @keep w c z y _ e ih =>
    obtain ⟨⟨l, q, a1, a2⟩, tc⟩ := ih
    have := up_U (p := p) (a := a) (L := s.L) (y := y) (c0 := 0); have := U_full (p := p) (a := a) (L := s.L) (y := y) (c0 := 0)
    refine ⟨⟨l ++ [y], q.snoc e, by simp [sm_app, sm]; omega, fun y' c0 h => ?_⟩, tc⟩
    obtain ⟨u, v, rfl, b⟩ := a2 y' c0 h
    exact ⟨u, v ++ [y], by simp, by simp [sm_app, sm]; omega⟩
  | @new w c z y _ e ih =>
    obtain ⟨⟨l, q, a1, _⟩, tc⟩ := ih
    have := up_U (p := p) (a := a) (L := s.L) (y := y) (c0 := 0); have := U_full (p := p) (a := a) (L := s.L) (y := y) (c0 := 0)
    refine ⟨⟨l ++ [y], q.snoc e, by simp [sm_app, sm]; omega, fun y' c0 h => ?_⟩, tc⟩
    cases h
    exact ⟨l, [], rfl, by simp [sm]; omega⟩
  | @settle f t D y c0 c v _ hk e ih =>
    obtain ⟨⟨l, q, _, a2⟩, tc⟩ := ih
    obtain ⟨u, v', rfl, b⟩ := a2 y c0 rfl
    have hc : ch p a s.L y y.x c0 = min y.x v := by unfold ch; rw [e]
    have g := rs_gap (f := fun c => if c < c0 then ch p a s.L y y.x c else y.x) (g := fun c => if c < c0+1 then ch p a s.L y y.x c else y.x)
      (fun c => by have := chU_le (p := p) (a := a) (L := s.L) (y := y) (c := c); split <;> split <;> omega)
      (c := c0) (d := y.x - min y.x v) (by simp [hc]; omega) y.k hk
    have g2 : U p a s.L y (c0+1) + (y.x - min y.x v) ≤ U p a s.L y c0 := by unfold U; omega
    have := up_U (p := p) (a := a) (L := s.L) (y := y) (c0 := c0+1)
    simp only at b
    refine ⟨⟨_, q, by simp only [sm_app, sm]; omega, fun y' c1 h => ?_⟩, tc⟩
    cases h
    exact ⟨u, v', rfl, by simp only; omega⟩
  | @claim w c q v _ m h ih =>
    have := rng_add (a := a) s.log ih.2.1 h (Nat.le_succ q); have := rng_mem m; have := ih.2.1; have := ih.2.2
    exact ⟨ih.1, by simp only; omega, by simp only [Nat.succ_eq_add_one] at *; omega⟩
  | mix _ _ i1 i2 => exact ⟨i1.1, i2.2⟩
  | cat1 _ _ e i1 i2 =>
    obtain ⟨⟨l, q, a1, a2⟩, tc⟩ := i1; obtain ⟨⟨m, r, b1, _⟩, _⟩ := i2
    refine ⟨⟨l ++ m, q.app (e ▸ r), by simp only [sm_app]; omega, fun y c0 h => ?_⟩, tc⟩
    obtain ⟨u, v, rfl, b⟩ := a2 y c0 h
    exact ⟨u, v ++ m, by simp, by simp only [sm_app]; omega⟩
  | cat2 _ _ e i1 i2 =>
    obtain ⟨⟨l, q, a1, _⟩, tc⟩ := i1; obtain ⟨⟨m, r, b1, b2⟩, _⟩ := i2
    refine ⟨⟨l ++ m, q.app (e ▸ r), by simp only [sm_app]; omega, fun y c0 h => ?_⟩, tc⟩
    obtain ⟨u, v, rfl, b⟩ := b2 y c0 h
    exact ⟨l ++ u, v, by simp, by simp only [sm_app]; omega⟩
  | add _ _ h i1 i2 =>
    have := rng_add (a := a) s.log i1.2.1 h i2.2.1; have := i1.2.1; have := i1.2.2; have := i2.2.1; have := i2.2.2
    exact ⟨i1.1, by simp only; omega, by simp only; omega⟩
theorem trueWalk_mono {p : Par K R} {a L M w} (h : Le L M) (t : trueWalk p a L w) : trueWalk p a M w := by
  obtain ⟨l, q, a1, a2⟩ := t
  have := sm_le (up_anti (p := p) (a := a) h) l
  refine ⟨l, q.mono (nx_mono h), by omega, fun y c0 e => ?_⟩
  obtain ⟨u, v, r, b⟩ := a2 y c0 e
  have := sm_le (up_anti (p := p) (a := a) h) u; have := sm_le (up_anti (p := p) (a := a) h) v
  have := U_anti (p := p) (a := a) h y c0
  exact ⟨u, v, r, by omega⟩

def g0 (p : Par K R) (a : Nat) : Sl := ⟨p.s0 a, 0⟩
/-- The credit that a spend may count: that of a fact, or that of a fact at an earlier snapshot plus a note credited since (z_in). -/
inductive Avail (p : Par K R) (s : St K R) (a : Nat) : Nat → Prop
  | fact {w c} : Der p s.toSnap a w c → Avail p s a c.C
  | received {σ w c new q v} : σ ∈ s.past → Der p σ a w c → s.log = new ++ σ.log → (q, a, v) ∈ new → Avail p s a (c.C + v)
/-- Filing a record: account a spends o. -/
inductive Spend (p : Par K R) : St K R → Nat → Nat → St K R → Prop
  | main {s M a ep n D h c r cost k x C} : Der p s.toSnap a ⟨g0 p a, ⟨ep, n⟩, D, h⟩ c → ¬ ep < s.L.now → ep < p.stop a →
      s.L.R ep (p.key a ep n) = none → Le s.L M → M.R ep (p.key a ep n) = some r →
      p.own a ep n r = (cost, k, x) → Avail p s a C → D + (cost + k * x) ≤ C →
      Spend p s a cost {s with L := M, outs := (a, cost) :: s.outs, ex := (a, n, 0) :: s.ex}
  | child {s M a t D y c0 c i r C} : Der p s.toSnap a ⟨g0 p a, t, D, some (y, c0)⟩ c → ¬ y.e < s.L.now → i < y.k →
      s.L.R y.e (p.ckey a y.e y.n i) = none → Le s.L M → M.R y.e (p.ckey a y.e y.n i) = some r →
      p.cown a y.e y.n i r ≤ y.x → Avail p s a C → D ≤ C →
      Spend p s a (p.cown a y.e y.n i r) {s with L := M, outs := (a, p.cown a y.e y.n i r) :: s.outs, ex := (a, y.n, i+1) :: s.ex}
/-- One step of the chain. -/
inductive Step (p : Par K R) : St K R → St K R → Prop
  | grow {s M} : Le s.L M → Step p s {s with L := M}                  -- a new block or epoch
  | anchor {s} : Step p s {s with past := s.toSnap :: s.past}
  | save {s a w c} : Der p s.toSnap a w c → Step p s {s with facts := fun a' w' c' => s.facts a' w' c' ∨ (a' = a ∧ w' = w ∧ c' = c)}
  | pay {s t a cost notes out} : Spend p s a cost t → tot (notes.map (·.2)) + out ≤ cost →   -- out is fee + pub
      Step p s {t with log := notes ++ t.log, withdrawn := t.withdrawn + out}
  | fund {s notes} : Step p s {s with log := notes ++ s.log, fund := s.fund + tot (notes.map (·.2))}
def vw (p : Par K R) (a : Nat) (L : Led K R) (g : List (Nat × Nat × Nat)) : View Sl Lk := ⟨nx p a L, lo p a L, up p a L, cr a g⟩
def ind (n : Nat) (y : Lk) : Nat := if (0 < y.hit ∨ 0 < y.k) ∧ y.n = n then 1 else 0
def lon (p : Par K R) (a : Nat) (L : Led K R) (n i : Nat) (y : Lk) : Nat :=
  if i = 0 ∨ (L.R y.e (p.ckey a y.e y.n (i-1))).isSome then ind n y else 0
/-- the same kernel with credit 1 counts executions of one nonce -/
def vn (p : Par K R) (a : Nat) (L : Led K R) (n i : Nat) : View Sl Lk := ⟨nx p a L, lon p a L n i, ind n, 1⟩
def cnt (z : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) : Nat := sm (fun y => if y = z then 1 else 0) l
theorem grow {p : Par K R} {a L M g} (h : Le L M) : Grow (vw p a L g) (vw p a M g) :=
  ⟨nx_mono h, lo_mono h, up_anti h, Nat.le_refl _⟩
theorem grown {p : Par K R} {a L M n i} (h : Le L M) : Grow (vn p a L n i) (vn p a M n i) := by
  refine ⟨nx_mono h, fun y => ?_, fun _ => Nat.le_refl _, Nat.le_refl _⟩
  simp only [vn, lon]
  split
  · next q =>
    have : i = 0 ∨ (M.R y.e (p.ckey a y.e y.n (i-1))).isSome := by
      rcases q with q | q
      · exact .inl q
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 q; rw [h.2.1 _ _ _ hr]; exact .inr rfl
    simp only [this, ite_true]; exact Nat.le_refl _
  · exact Nat.zero_le _
theorem nx_n {p : Par K R} {a L s t y} (e : nx p a L s = some (t, y)) : (y.n = s.n ∧ t.n = s.n + 1) ∨ (y = nul ∧ t.n = s.n) := by
  unfold nx at e
  split at e
  case isFalse => cases e
  split at e
  · cases e; exact .inl ⟨rfl, rfl⟩
  · split at e <;> cases e
    exact .inr ⟨rfl, rfl⟩
theorem path_ind {p : Par K R} {a L s t l} (n) (q : Path (nx p a L) s t l) : sm (ind n) l ≤ (if s.n ≤ n then 1 else 0) := by
  induction q with
  | nil => exact Nat.zero_le _
  | cons e _ ih =>
    rcases nx_n e with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · simp only [sm, ind] at *; split at ih <;> split <;> split <;> omega
    · subst a1; rw [a2] at ih; simpa [sm, ind, nul] using ih
theorem path_one {p : Par K R} {a L s t l} (n) (q : Path (nx p a L) s t l) : sm (ind n) l ≤ 1 := by
  have := path_ind n q; split at this <;> omega
def Sound (p : Par K R) (σ : Snap K R) : Prop := ∀ a w c, σ.facts a w c → trueWalk p a σ.L w ∧ trueCredit a σ.log c
def Good (p : Par K R) (s : St K R) : Prop := Sound p s.toSnap ∧ (∀ σ ∈ s.past, Sound p σ) ∧ ∀ a,
  Inv (g0 p a) (vw p a s.L s.log) (val a s.outs) ∧ ∀ n i, Inv (g0 p a) (vn p a s.L n i) (cnt (a, n, i) s.ex)
theorem cr_app (a) (u v : List (Nat × Nat × Nat)) : cr a (u ++ v) = cr a u + cr a v := by simp [cr, val, sm_app]
theorem avail_le {p : Par K R} {s a C} (G : Good p s) (h : Avail p s a C) : C ≤ cr a s.log := by
  cases h with
  | @fact w c d => have := (der_true (G.1 a) d).2.2; have := rng_cr (a := a) (l := c.lo) (h := c.hi) s.log; omega
  | @received σ w c new q v m d e n =>
    have := (der_true (G.2.1 σ m a) d).2.2; have := rng_cr (a := a) (l := c.lo) (h := c.hi) σ.log
    have := rng_mem n; have := rng_cr (a := a) (l := q) (h := q+1) new
    rw [e, cr_app]; omega
theorem good_log {p : Par K R} {s} (notes f x) (G : Good p s) : Good p {s with log := notes ++ s.log, fund := f, withdrawn := x} := by
  refine ⟨fun a w c h => ⟨(G.1 a w c h).1, (G.1 a w c h).2.1, ?_⟩, G.2.1, fun a => ⟨inv_env (v := vw p a s.L s.log) ⟨fun _ _ e => e, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, ?_⟩ (G.2.2 a).1, (G.2.2 a).2⟩⟩
  · have := (G.1 a w c h).2.2; simp only [rng, sm_app] at *; omega
  · simp only [vw, cr_app]; omega
theorem good_spend {p : Par K R} {s a o t} (m : Spend p s a o t) (G : Good p s) : Good p t := by
  cases m with
  | @main M _ ep n D h c r _ k x C d hp hk h0 le h1 ow av hc =>
    refine ⟨fun b w c f => ⟨trueWalk_mono le (G.1 b w c f).1, (G.1 b w c f).2⟩, G.2.1, fun b => ?_⟩
    obtain ⟨gi, gn⟩ := G.2.2 b; have gf := G.1 b; have u4 := avail_le G av
    by_cases e : a = b
    · subst e
      obtain ⟨⟨l, q, a1, _⟩, _, tc⟩ := der_true gf d
      have e0 : nx p a s.L ⟨ep, n⟩ = none := by simp only [nx, hk, h0, hp, ite_true, ite_false]
      have e1 : nx p a M ⟨ep, n⟩ = some (⟨ep, n+1⟩, ⟨1, ep, n, o, k, x⟩) := by simp [nx, hk, h1, ow]
      refine ⟨?_, fun n' i => ?_⟩
      · have u1 := up_U (p := p) (a := a) (L := M) (y := ⟨1, ep, n, o, k, x⟩) (c0 := 0)
        have u2 := U_full (p := p) (a := a) (L := M) (y := ⟨1, ep, n, o, k, x⟩) (c0 := 0)
        have u3 := sm_le (up_anti (p := p) (a := a) le) l
        have := inv_ext (o := o) (grow le) gi q e0 e1 (by simp only [vw, lo]; omega) (by simp only [vw] at *; omega)
        simpa [val, sm, Nat.add_comm] using this
      · by_cases z : (a, n, 0) = (a, n', i)
        · cases z
          have u := path_one n ((q.mono (nx_mono le)).snoc e1)
          have := inv_ext (o := 1) (grown le) (gn n 0) q e0 e1 (by simp [vn, lon, ind]) (by simpa [vn, sm_app, sm] using u)
          simpa [cnt, sm, Nat.add_comm] using this
        · have := inv_env (grown le) (gn n' i); simpa only [cnt, sm, z, ite_false, Nat.zero_add] using this
    · refine ⟨?_, fun n' i => ?_⟩
      · have := inv_env (grow le) gi; simpa [val, sm, e] using this
      · have := inv_env (grown le) (gn n' i); simpa [cnt, sm, e] using this
  | @child M _ t D y c0 c i r C d he hi h0 le h1 o2 av hc =>
    refine ⟨fun b w c f => ⟨trueWalk_mono le (G.1 b w c f).1, (G.1 b w c f).2⟩, G.2.1, fun b => ?_⟩
    obtain ⟨gi, gn⟩ := G.2.2 b; have gf := G.1 b; have u4 := avail_le G av
    by_cases e : a = b
    · subst e
      obtain ⟨⟨l, q, a1, a2⟩, _, tc⟩ := der_true gf d
      obtain ⟨u, v, rfl, _⟩ := a2 y c0 rfl
      refine ⟨?_, fun n' i' => ?_⟩
      · have c1 : ch p a s.L y 0 i = 0 := by simp only [ch, st, h0, he, ite_false]
        have c2 : ch p a M y 0 i = min y.x (p.cown a y.e y.n i r) := by simp [ch, st, h1]
        have g := rs_gap (fun c => chL_mono (p := p) (a := a) (y := y) (c := c) le) (c := i) (d := p.cown a y.e y.n i r) (by omega) y.k hi
        have u3 := sm_le (up_anti (p := p) (a := a) le) (u ++ y :: v)
        have := inv_raise (o := p.cown a y.e y.n i r) (grow le) gi q (by simp only [vw, lo]; exact Nat.add_assoc .. ▸ Nat.add_le_add_left g _) (by simp only [vw] at *; omega)
        simpa [val, sm, Nat.add_comm] using this
      · by_cases z : (a, y.n, i+1) = (a, n', i')
        · cases z
          have : 0 < y.k := by omega
          have := inv_raise (o := 1) (grown le) (gn y.n (i+1)) q (by simp [vn, lon, ind, h0, h1, this]) (path_one _ q)
          simpa [cnt, sm, Nat.add_comm] using this
        · have := inv_env (grown le) (gn n' i'); simpa only [cnt, sm, z, ite_false, Nat.zero_add] using this
    · refine ⟨?_, fun n' i => ?_⟩
      · have := inv_env (grow le) gi; simpa [val, sm, e] using this
      · have := inv_env (grown le) (gn n' i); simpa [cnt, sm, e] using this
theorem good_step {p : Par K R} {s t} (m : Step p s t) (G : Good p s) : Good p t := by
  cases m with
  | grow h => exact ⟨fun a w c f => ⟨trueWalk_mono h (G.1 a w c f).1, (G.1 a w c f).2⟩, G.2.1,
      fun a => ⟨inv_env (grow h) (G.2.2 a).1, fun n i => inv_env (grown h) ((G.2.2 a).2 n i)⟩⟩
  | anchor => exact ⟨G.1, fun σ m => (List.mem_cons.1 m).elim (fun e => e ▸ G.1) (G.2.1 σ), G.2.2⟩
  | save d =>
    refine ⟨fun b w c f => ?_, G.2⟩
    rcases f with f | ⟨rfl, rfl, rfl⟩
    · exact G.1 b w c f
    · exact der_true (s := s.toSnap) (G.1 b) d
  | pay m _ => exact good_log _ _ _ (good_spend m G)
  | fund => exact good_log _ _ _ G
inductive Star {α} (r : α → α → Prop) : α → α → Prop
  | refl (a) : Star r a a
  | tail {a b c} : Star r a b → r b c → Star r a c
def tc (s : St K R) : Nat := tot (s.log.map (·.2))
def Init (s : St K R) : Prop := s.log = [] ∧ s.outs = [] ∧ s.ex = [] ∧ (∀ a w c, ¬ s.facts a w c) ∧ s.withdrawn = 0 ∧ s.fund = 0 ∧ s.past = []
theorem reach {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) : Good p t ∧ tc t + t.withdrawn ≤ tot t.outs + t.fund := by
  induction h with
  | refl =>
    obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := i
    exact ⟨⟨fun a w c f => (a4 a w c f).elim, by simp [a7], fun a => ⟨⟨_, [], .nil _, Nat.zero_le _, by simp [a2, val, sm]⟩,
      fun n i => ⟨_, [], .nil _, Nat.zero_le _, by simp [a3, cnt, sm]⟩⟩⟩, by simp [tc, a1, a5, tot, sm]⟩
  | tail _ m ih =>
    refine ⟨good_step m ih.1, ?_⟩
    have := ih.2
    cases m with
    | pay m h => cases m <;> (simp only [tc, tot, List.map_append, sm_app, sm] at *; omega)
    | fund => simp only [tc, tot, List.map_append, sm_app] at *; omega
    | _ => exact this
/-- Solvency, per account -/
theorem solvent {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) (a) : val a t.outs ≤ cr a t.log :=
  inv_solv (v := vw p a t.L t.log) (fun y => Nat.add_le_add_left (rs_le (fun _ => chL_le) y.k) _) ((reach i h).1.2.2 a).1
/-- Solvency, pool: fund less withdrawals covers the sum of all balances, which is >= 0 -/
theorem pool {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) :
    tot t.outs ≤ tc t ∧ t.withdrawn + (tc t - tot t.outs) ≤ t.fund := by
  have : tot t.outs ≤ tc t := tot_le (solvent i h)
  have := (reach i h).2; omega
/-- every main or child nonce runs at most once -/
theorem once {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) (a n c) : cnt (a, n, c) t.ex ≤ 1 :=
  inv_solv (v := vn p a t.L n c) (fun y => by simp only [vn, lon]; split <;> omega) (((reach i h).1.2.2 a).2 n c)
#print axioms solvent
#print axioms pool
#print axioms once
end ThinSettlement
