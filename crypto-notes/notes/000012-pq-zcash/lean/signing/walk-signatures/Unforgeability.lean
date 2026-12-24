import ForgeryReduction
import SiblingCollision
open Finset SiblingCounting
set_option linter.unusedSectionVars false
namespace Walk

/-- probability under the uniform distribution -/
noncomputable def pr {Ω : Type} [Fintype Ω] (p : Ω → Prop) : ℝ := (cnt p : ℝ) / Fintype.card Ω

/-- Fixed functions F and G, for paths of N digits and C counters. G returns the digits of an accepted digest and
nothing otherwise. Honest secrets come from X, and the verifier takes any value in X'. -/
structure Scheme (α X X' Lab Pid Rnd Msg : Type) (N C : ℕ) where
  h : ℕ
  w : ℕ
  F : Pid → Addr α N → X' → (α → Lab) → Lab
  G : Rnd → Fin C → Lab × Pid → Msg → Option (Fin N → α)
  emb : X ↪ X'
  zero : X'
  z : α → Lab

structure Sig (α X' Lab Rnd : Type) (C : ℕ) where
  R : Rnd
  c : Fin C
  sx : ℕ → X'
  sB : ℕ → α → Lab

/-- the names of nodes in layers 0 to N -/
abbrev Node (α : Type) (N : ℕ) := Fin (N + 1) × (Fin N → Option α)

/-- at most q distinct messages for each key -/
def Within {U Msg : Type} (q : ℕ) (L : List (U × Msg)) : Prop :=
  ∀ u (T : Finset Msg), (∀ m ∈ T, (u, m) ∈ L) → T.card ≤ q

namespace Scheme
variable {α X X' Lab Pid Rnd Msg : Type} {N C U : ℕ} (S : Scheme α X X' Lab Pid Rnd Msg N C)
  (pid : Fin U → Pid) (coin : Fin U × Msg → Rnd) (ω : Fin U × Node α N → X)

/-! Keys, signing and verification (Section B), with K replaced by the tables pid, coin and ω. -/

def sec (u : Fin U) (a : Addr α N) : X' :=
  if c : S.h ≤ a.1 ∧ a.1 < N + 1 then S.emb (ω (u, ⟨a.1, c.2⟩, a.2)) else S.zero
def label (u : Fin U) : Addr α N → Lab := lab (S.F (pid u)) (S.sec ω u) S.z S.h S.w
def block (u : Fin U) : Addr α N → α → Lab := hblk (S.F (pid u)) (S.sec ω u) S.z S.h S.w
def ak (u : Fin U) : Lab × Pid := (S.label pid ω u (0, fun _ => none), pid u)
/-- the least accepted counter and its digits -/
def digest (R : Rnd) (k : Lab × Pid) (m : Msg) : Option (Fin C × (Fin N → α)) :=
  (List.finRange C).findSome? fun c => (S.G R c k m).map fun D => (c, D)
def sign (p : Fin U × Msg) (R : Rnd) : Option (Sig α X' Lab Rnd C) :=
  (S.digest R (S.ak pid ω p.1) p.2).map fun d => ⟨R, d.1, fun t => S.sec ω p.1 (addr S.h S.w t d.2),
    fun t => S.block pid ω p.1 (addr S.h S.w t d.2)⟩
def Vf (k : Lab × Pid) (m : Msg) (σ : Sig α X' Lab Rnd C) : Prop :=
  ∃ D, S.G σ.R σ.c k m = some D ∧ Accept (S.F k.2) S.h S.w k.1 D σ.sx σ.sB

theorem sign_verifies (p : Fin U × Msg) (R σ) (h : S.sign pid ω p R = some σ) :
    S.Vf (S.ak pid ω p.1) p.2 σ := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some hd
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact ⟨D, hD, correctness _ _ _ _ _ D⟩

/-! The forgery game. The forger has the identifiers and all labels, and calls Sign. -/

abbrev Forger (α X' Lab Pid Rnd Msg : Type) (N C U : ℕ) := (Fin U → Pid) → (Fin U → Addr α N → Lab) →
  Strat (Fin U × Msg) (Option (Sig α X' Lab Rnd C)) ((Fin U × Msg) × Sig α X' Lab Rnd C)
variable (q : ℕ) (A : Forger α X' Lab Pid Rnd Msg N C U)

def play := (A pid (S.label pid ω)).run fun p => S.sign pid ω p (coin p)
def Forge : Prop :=
  let r := S.play pid coin ω A
  Within q r.1 ∧ r.2.1 ∉ r.1 ∧ S.Vf (S.ak pid ω r.2.1.1) r.2.1.2 r.2.2

/-! The cover game. The adversary has all secrets, and its oracle gives randomizers. -/

def Lonely (u : Fin U) (a : Addr α N) : Prop :=
  ∃! s : X, S.F (pid u) a (S.emb s) (S.block pid ω u a) = S.label pid ω u a
def Opened (L : List (Fin U × Msg)) (u : Fin U) (a : Addr α N) : Prop :=
  a.1 < S.h ∨ ∃ m d t, (u, m) ∈ L ∧ S.digest (coin (u, m)) (S.ak pid ω u) m = some d ∧ addr S.h S.w t d.2 = a
abbrev Coverer (α X Pid Rnd Msg : Type) (N C U : ℕ) := (Fin U → Pid) → (Fin U × Node α N → X) →
  Strat (Fin U × Msg) Rnd ((Fin U × Msg) × Rnd × Fin C)
def Cover (B : Coverer α X Pid Rnd Msg N C U) : Prop :=
  let r := (B pid ω).run coin
  Within q r.1 ∧ r.2.1 ∉ r.1 ∧ Function.Injective (S.ak pid ω) ∧
    ∃ D, S.G r.2.2.1 r.2.2.2 (S.ak pid ω r.2.1.1) r.2.1.2 = some D ∧ ∀ t ≤ N,
      S.Opened pid coin ω r.1 r.2.1.1 (addr S.h S.w t D) ∨ S.Lonely pid ω r.2.1.1 (addr S.h S.w t D)
/-- the reduction runs the forger once, and signs with the randomizer that it is given -/
def toCover : Coverer α X Pid Rnd Msg N C U := fun pid ω =>
  (A pid (S.label pid ω)).map (S.sign pid ω) fun o => (o.1, o.2.R, o.2.c)

/-! The second-preimage game. The adversary has all secrets and its own coins, and names a node and a point. -/

def SecPre (u : Fin U) (a : Addr α N) (x : X') (B : α → Lab) : Prop :=
  S.F (pid u) a x B = S.label pid ω u a ∧ (x, B) ≠ (S.sec ω u a, S.block pid ω u a)
/-- a key, the node at layer t of a path, and a point -/
structure Point (α X' Lab : Type) (N U : ℕ) where
  u : Fin U
  D : Fin N → α
  t : Fin (N + 1)
  x : X'
  B : α → Lab
def Hits (p : Point α X' Lab N U) : Prop := S.SecPre pid ω p.u (addr S.h S.w p.t p.D) p.x p.B
abbrev Finder (α X X' Lab Pid Rnd Msg : Type) (N U : ℕ) := (Fin U → Pid) → (Fin U × Node α N → X) →
  (Fin U × Msg → Rnd) → Option (Point α X' Lab N U)
def Found (B : Finder α X X' Lab Pid Rnd Msg N U) : Prop := ∃ p, B pid ω coin = some p ∧ S.Hits pid ω p

open Classical in
/-- the first two keys with one public key -/
noncomputable def clash : Option (Fin U × Fin U) :=
  (List.finRange U ×ˢ List.finRange U).find? fun p => p.1 ≠ p.2 ∧ S.ak pid ω p.1 = S.ak pid ω p.2
/-- The points that the reduction tests. If two keys have one public key, these are the honest points of the second
key on the fixed path D₀. Otherwise it runs the forger once, and they are the rows of the forger's output. -/
noncomputable def cands (D₀ : Fin N → α) : List (Point α X' Lab N U) :=
  match S.clash pid ω with
  | some p => (List.finRange (N + 1)).map fun t =>
      ⟨p.1, D₀, t, S.sec ω p.2 (addr S.h S.w t D₀), S.block pid ω p.2 (addr S.h S.w t D₀)⟩
  | none =>
    let o := (S.play pid coin ω A).2
    match S.G o.2.R o.2.c (S.ak pid ω o.1.1) o.1.2 with
    | some D => (List.finRange (N + 1)).map fun t => ⟨o.1.1, D, t, o.2.sx t, o.2.sB t⟩
    | none => []
open Classical in
/-- the reduction outputs the first point that passes the test -/
noncomputable def toFinder (D₀ : Fin N → α) : Finder α X X' Lab Pid Rnd Msg N U := fun pid ω coin =>
  (S.cands pid coin ω A D₀).find? (S.Hits pid ω)

/-- the reduction tests at most one point for each row -/
theorem cands_length (D₀) : (S.cands pid coin ω A D₀).length ≤ N + 1 := by
  unfold cands
  split
  · simp
  · dsimp only
    split <;> simp

lemma found_iff (D₀) : S.Found pid coin ω (S.toFinder A D₀) ↔ ∃ p ∈ S.cands pid coin ω A D₀, S.Hits pid ω p := by
  classical
  refine ⟨fun ⟨p, a, b⟩ => ⟨p, List.mem_of_find?_eq_some a, b⟩, fun ⟨p, a, b⟩ => ?_⟩
  cases e : S.toFinder A D₀ pid ω coin with
  | none => exact absurd (decide_eq_true b) (List.find?_eq_none.1 e p a)
  | some p' => exact ⟨p', e, by unfold toFinder at e; simpa using List.find?_some e⟩

lemma clash_none : S.clash pid ω = none ↔ Function.Injective (S.ak pid ω) := by
  simp only [clash, List.find?_eq_none, decide_eq_true_eq]
  exact ⟨fun h u u' e => by_contra fun n => h (u, u') (by simp [List.mem_product]) ⟨n, e⟩, fun h p _ c => c.1 (h c.2)⟩

lemma clash_some {p} (h : S.clash pid ω = some p) : p.1 ≠ p.2 ∧ S.ak pid ω p.1 = S.ak pid ω p.2 := by
  unfold clash at h; simpa using List.find?_some h

/-- with distinct public keys, the reduction wins exactly if a row of the forger's output is a second preimage -/
lemma found_rows (D₀) (inj : Function.Injective (S.ak pid ω)) : S.Found pid coin ω (S.toFinder A D₀) ↔
    let o := (S.play pid coin ω A).2
    ∃ D, S.G o.2.R o.2.c (S.ak pid ω o.1.1) o.1.2 = some D ∧
      ∃ t ≤ N, S.SecPre pid ω o.1.1 (addr S.h S.w t D) (o.2.sx t) (o.2.sB t) := by
  rw [found_iff, cands, (S.clash_none pid ω).2 inj]
  dsimp only
  split
  · rename_i D e
    simp only [e, List.mem_map, Option.some.injEq, exists_eq_left']
    exact ⟨fun ⟨_, ⟨t, _, rfl⟩, c⟩ => ⟨t, Nat.lt_succ_iff.1 t.2, c⟩,
      fun ⟨t, a, c⟩ => ⟨_, ⟨⟨t, Nat.lt_succ_iff.2 a⟩, List.mem_finRange _, rfl⟩, c⟩⟩
  · rename_i e
    simp [e]

/-! Proof of Theorem 5. -/

lemma block_congr {ω ω' : Fin U × Node α N → X} (e : S.label pid ω' = S.label pid ω) :
    S.block pid ω' = S.block pid ω := by
  funext u a
  have := congrFun e u
  unfold label at this
  unfold block
  rw [hblk_eq, hblk_eq, this]

lemma sec_at (u : Fin U) (D : Fin N → α) {t} (h1 : S.h ≤ t) (h2 : t < N + 1) :
    S.sec ω u (addr S.h S.w t D) = S.emb (ω (u, ⟨t, h2⟩, (addr S.h S.w t D).2)) := dif_pos ⟨h1, h2⟩

variable [Fintype α] [DecidableEq α] [Fintype X]

lemma sec_update (v : Fin U × Node α N) (s : X) (u a) (h : (u, a) ≠ (v.1, (v.2.1.val, v.2.2))) :
    S.sec (Function.update ω v s) u a = S.sec ω u a := by
  unfold sec
  split_ifs with c
  · rw [Function.update_of_ne]; rintro rfl; exact h rfl
  · rfl

lemma fibre [Nonempty (Fin U)] [Nonempty X] (D₀) :
    cnt (fun ω => S.Forge pid coin ω q A ∧ Function.Injective (S.ak pid ω) ∧ ¬ S.Cover pid coin ω q (S.toCover A))
    ≤ 2 * cnt fun ω => Function.Injective (S.ak pid ω) ∧ S.Found pid coin ω (S.toFinder A D₀) := by
  have cov : ∀ ω, (S.toCover A pid ω).run coin = ((S.play pid coin ω A).1,
      (S.play pid coin ω A).2.1, (S.play pid coin ω A).2.2.R, (S.play pid coin ω A).2.2.c) :=
    fun ω => Strat.run_map _ _ _ _
  have akc : ∀ {ω ω'}, S.label pid ω' = S.label pid ω → S.ak pid ω' = S.ak pid ω := fun e => by
    funext u; simp only [ak, e]
  refine (half (fun ω => (S.label pid ω, S.play pid coin ω A)) _
    (fun ω p => let r := S.play pid coin ω A
      ∃ D, S.G r.2.2.R r.2.2.c (S.ak pid ω r.2.1.1) r.2.1.2 = some D ∧ ∃ t : Fin (N + 1),
        p = ((r.2.1.1, t, (addr S.h S.w t D).2), Function.invFun S.emb (r.2.2.sx t)) ∧
        ¬ S.Opened pid coin ω r.1 r.2.1.1 (addr S.h S.w t D) ∧ ¬ S.Lonely pid ω r.2.1.1 (addr S.h S.w t D))
    ?_ ?_ ?_ ?_).trans (Nat.mul_le_mul_left _ (cnt_mono fun ω hω => ?_))
  · intro x y e h
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simpa only [Forge, Cover, Opened, Lonely, cov, e1, e2, akc e1, S.block_congr pid e1] using h
  · intro x y p e h
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simpa only [Opened, Lonely, e1, e2, akc e1, S.block_congr pid e1] using h
  · rintro x ⟨⟨f1, f2, D, f3, _⟩, inj, nc⟩
    by_contra n
    refine nc (by
      unfold Cover; rw [cov]
      refine ⟨f1, f2, inj, D, f3, fun t ht => ?_⟩
      by_contra c
      rw [not_or] at c
      exact n ⟨_, D, f3, ⟨t, by omega⟩, rfl, c⟩)
  · rintro x _ _ ⟨D, _, t, rfl, no, nl⟩
    set r := S.play pid coin x A with hr
    set a := addr S.h S.w t D with ha
    have ht : S.h ≤ t := not_lt.1 fun c => no (Or.inl c)
    have hs := S.sec_at x r.2.1.1 D ht t.2
    obtain ⟨s, s1, s2⟩ : ∃ s, s ≠ x (r.2.1.1, t, a.2) ∧
        S.F (pid r.2.1.1) a (S.emb s) (S.block pid x r.2.1.1 a) = S.label pid x r.2.1.1 a := by
      by_contra c
      refine nl ⟨x (r.2.1.1, t, a.2), ?_, fun s h => by_contra fun n => c ⟨s, n, h⟩⟩
      show _ = S.F _ _ _ _
      rw [hs]; rfl
    have lb : S.label pid (Function.update x (r.2.1.1, t, a.2) s) = S.label pid x := by
      funext u
      refine lab_sibling _ _ _ _ _ _ fun b => ?_
      by_cases c : (u, b) = (r.2.1.1, a)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
        rw [S.sec_at _ _ D ht t.2, Function.update_self]; exact s2
      · rw [S.sec_update x _ s u b c]; rfl
    refine ⟨s, s1, Prod.ext lb ?_⟩
    show S.play _ _ _ _ = _
    unfold play
    rw [lb]
    refine Strat.run_congr _ fun p hp => ?_
    unfold sign
    rw [akc lb, S.block_congr pid lb]
    cases hd : S.digest (coin p) (S.ak pid x p.1) p.2 with
    | none => rfl
    | some d =>
      simp only [Option.map_some]
      congr 2
      funext t'
      refine S.sec_update x _ s _ _ fun c => no (Or.inr ?_)
      obtain ⟨c1, c2⟩ := Prod.mk.inj c
      rw [← show p.1 = r.2.1.1 from c1]
      exact ⟨p.2, d, t', hp, hd, c2⟩
  · obtain ⟨⟨⟨_, _, D, f3, acc⟩, inj, _⟩, _, ⟨D', g, t, rfl, no, _⟩, ne⟩ := hω
    obtain rfl : D = D' := Option.some.inj (f3.symm.trans g)
    refine ⟨inj, (S.found_rows pid coin ω A D₀ inj).2 ⟨D, f3, ?_⟩⟩
    rcases accept_dichotomy _ _ _ _ _ D _ _ acc t (by omega) with ⟨t', h', c⟩ | ⟨c, _⟩
    · exact ⟨t', by omega, c⟩
    · refine absurd ?_ ne
      show Function.invFun _ _ = _
      rw [c, S.sec_at ω _ D (t := t) (not_lt.1 fun c => no (Or.inl c)) t.2, Function.leftInverse_invFun S.emb.injective]

/-- two keys with one public key: a second preimage among the honest points, or equal identifiers and equal secrets at the layer-h node of path D -/
lemma equal_keys (hh : S.h ≤ N) (D : Fin N → α) {u u'} (k : S.clash pid ω = some (u, u')) :
    S.Found pid coin ω (S.toFinder A D) ∨ (pid u = pid u' ∧ ω (u, ⟨S.h, by omega⟩, (addr S.h S.w S.h D).2)
      = ω (u', ⟨S.h, by omega⟩, (addr S.h S.w S.h D).2)) := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj (S.clash_some pid ω k).2
  dsimp only at e1 e2
  have acc := correctness (S.F (pid u')) (S.sec ω u') S.z S.h S.w D
  rw [show root (S.F (pid u')) (S.sec ω u') S.z S.h S.w = root (S.F (pid u)) (S.sec ω u) S.z S.h S.w from e1.symm,
    show ∀ r sx sB, Accept (S.F (pid u')) S.h S.w r D sx sB = Accept (S.F (pid u)) S.h S.w r D sx sB from
      fun _ _ _ => by rw [e2]] at acc
  rcases accept_dichotomy _ _ _ _ _ D _ _ acc S.h hh with ⟨t, ht, c⟩ | ⟨c, _⟩
  · refine Or.inl ((S.found_iff pid coin ω A D).2 ⟨⟨u, D, ⟨t, by omega⟩, _, _⟩, ?_, c⟩)
    rw [cands, k]
    exact List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩
  · rw [S.sec_at ω _ D le_rfl (by omega), S.sec_at ω _ D le_rfl (by omega)] at c
    exact Or.inr ⟨e2, (S.emb.injective c).symm⟩

variable [Fintype Pid] [Fintype Rnd] [Fintype Msg] [DecidableEq Msg]

/-- identifiers, randomizers and secrets -/
abbrev Tables (α X Pid Rnd Msg : Type) (N U : ℕ) :=
  (Fin U → Pid) × (Fin U × Msg → Rnd) × (Fin U × Node α N → X)

lemma twin_pair {u u' : Fin U} (h : u ≠ u') (v : Node α N) :
    cnt (fun s : Tables α X Pid Rnd Msg N U => s.1 u = s.1 u' ∧ s.2.2 (u, v) = s.2.2 (u', v))
      * (Fintype.card Pid * Fintype.card X) ≤ Fintype.card (Tables α X Pid Rnd Msg N U) := by
  classical
  rw [cnt_eq, ← Fintype.card_prod, ← card_univ, ← card_product, ← card_univ]
  refine card_le_card_of_injOn
    (fun p => (Function.update p.1.1 u p.2.1, p.1.2.1, Function.update p.1.2.2 (u, v) p.2.2)) (by simp) ?_
  have key : ∀ {ι β : Type} [DecidableEq ι] {i j : ι} {f g : ι → β} {a b}, i ≠ j → f i = f j → g i = g j →
      Function.update f i a = Function.update g i b → f = g ∧ a = b := by
    intro ι β _ i j f g a b n e1 e2 e
    have o : ∀ k, k ≠ i → f k = g k := fun k hk => by simpa [Function.update_of_ne hk] using congrFun e k
    refine ⟨funext fun k => ?_, by simpa using congrFun e i⟩
    by_cases c : k = i
    · rw [c, e1, e2, o j n.symm]
    · exact o k c
  rintro ⟨⟨p, c, x⟩, a, b⟩ h1 ⟨⟨p', c', x'⟩, a', b'⟩ h2 e
  simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq] at h1 h2
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := key h h1.1.2.1 h2.1.2.1 e.1
  obtain ⟨rfl, rfl⟩ := key (fun c => h (Prod.mk.inj c).1) h1.1.2.2 h2.1.2.2 e.2.2
  rw [e.2.1]

lemma twins (v : Node α N) :
    2 * (cnt (fun s : Tables α X Pid Rnd Msg N U => ∃ u u', u < u' ∧ s.1 u = s.1 u' ∧ s.2.2 (u, v) = s.2.2 (u', v))
      * (Fintype.card Pid * Fintype.card X)) ≤ U ^ 2 * Fintype.card (Tables α X Pid Rnd Msg N U) := by
  classical
  have h4 : 2 * (univ.filter fun p : Fin U × Fin U => p.1 < p.2).card ≤ U ^ 2 := by
    have : (univ.filter fun p : Fin U × Fin U => p.1 < p.2).card
        = (univ.filter fun p : Fin U × Fin U => p.2 < p.1).card :=
      card_bij' (fun p _ => p.swap) (fun p _ => p.swap) (by simp) (by simp) (by simp) (by simp)
    rw [two_mul]; nth_rw 2 [this]
    rw [← card_union_of_disjoint (disjoint_filter.2 fun p _ a b => lt_asymm a b)]
    exact (card_le_univ _).trans (by simp [sq])
  refine le_trans ?_ (Nat.mul_le_mul_right _ h4)
  rw [mul_assoc, cnt_eq]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ ((card_le_card (t :=
    (univ.filter fun p : Fin U × Fin U => p.1 < p.2).biUnion fun p => univ.filter
      fun s : Tables α X Pid Rnd Msg N U => s.1 p.1 = s.1 p.2 ∧ s.2.2 (p.1, v) = s.2.2 (p.2, v))
    fun s hs => ?_).trans card_biUnion_le)).trans ?_)
  · obtain ⟨u, u', h⟩ := (mem_filter.1 hs).2
    exact mem_biUnion.2 ⟨(u, u'), mem_filter.2 ⟨mem_univ _, h.1⟩, mem_filter.2 ⟨mem_univ _, h.2⟩⟩
  · rw [sum_mul]
    exact sum_le_card_nsmul _ _ _ fun p hp => by rw [← cnt_eq]; exact twin_pair (mem_filter.1 hp).2.ne v

/-- Theorem 5 once K is replaced by random tables and foreign keys are refused, for classical forgers. -/
theorem forge_le [Nonempty Pid] [Nonempty Rnd] [Nonempty X] [NeZero U] (hh : S.h ≤ N) (D : Fin N → α) :
    pr (fun s : Tables α X Pid Rnd Msg N U => S.Forge s.1 s.2.1 s.2.2 q A)
      ≤ pr (fun s : Tables α X Pid Rnd Msg N U => S.Cover s.1 s.2.1 s.2.2 q (S.toCover A))
        + 2 * pr (fun s : Tables α X Pid Rnd Msg N U => S.Found s.1 s.2.1 s.2.2 (S.toFinder A D))
        + (U:ℝ) ^ 2 / (2 * (Fintype.card Pid * Fintype.card X)) := by
  let T := Tables α X Pid Rnd Msg N U
  have h5 := twins (α := α) (X := X) (Pid := Pid) (Rnd := Rnd) (Msg := Msg) (U := U)
    (⟨S.h, by omega⟩, (addr S.h S.w S.h D).2)
  set tw := cnt (Ω := T) _ with htw
  have h1 : cnt (fun s : T => S.Forge s.1 s.2.1 s.2.2 q A ∧ Function.Injective (S.ak s.1 s.2.2) ∧
        ¬ S.Cover s.1 s.2.1 s.2.2 q (S.toCover A))
      ≤ 2 * cnt fun s : T => S.Found s.1 s.2.1 s.2.2 (S.toFinder A D) ∧ Function.Injective (S.ak s.1 s.2.2) := by
    simp only [T, cnt_prod (Ω := Fin U → Pid), cnt_prod (Ω := Fin U × Msg → Rnd), mul_sum, and_comm (a := S.Found _ _ _ _)]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => S.fibre a b q A D
  have h2 := cnt_split (fun s : T => S.Found s.1 s.2.1 s.2.2 (S.toFinder A D)) fun s => Function.Injective (S.ak s.1 s.2.2)
  have h3 : cnt (fun s : T => S.Forge s.1 s.2.1 s.2.2 q A) ≤ _ :=
    (cnt_mono fun s hs => ?_).trans ((cnt_or (fun s : T => S.Cover s.1 s.2.1 s.2.2 q (S.toCover A)) _).trans
      (Nat.add_le_add_left ((cnt_or _ _).trans (Nat.add_le_add h1 ((cnt_or (fun s : T =>
        S.Found s.1 s.2.1 s.2.2 (S.toFinder A D) ∧ ¬ Function.Injective (S.ak s.1 s.2.2)) _).trans
          (Nat.add_le_add_left htw.ge _)))) _))
  swap
  · by_cases c : S.Cover s.1 s.2.1 s.2.2 q (S.toCover A)
    · exact Or.inl c
    by_cases i : Function.Injective (S.ak s.1 s.2.2)
    · exact Or.inr (Or.inl ⟨hs, i, c⟩)
    obtain ⟨⟨u, u'⟩, e⟩ := Option.ne_none_iff_exists'.1 fun c => i ((S.clash_none s.1 s.2.2).1 c)
    have n : u ≠ u' := (S.clash_some s.1 s.2.2 e).1
    rcases S.equal_keys s.1 s.2.1 s.2.2 A hh D e with f | f
    · exact Or.inr (Or.inr (Or.inl ⟨f, i⟩))
    · rcases lt_or_gt_of_ne n with l | l
      · exact Or.inr (Or.inr (Or.inr ⟨u, u', l, f⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u', u, l, f.1.symm, f.2.symm⟩))
  have pT : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have pP : (0:ℝ) < Fintype.card Pid := by exact_mod_cast Fintype.card_pos
  have pX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h7 : (tw : ℝ) / Fintype.card T ≤ (U:ℝ) ^ 2 / (2 * (Fintype.card Pid * Fintype.card X)) := by
    rw [div_le_div_iff₀ pT (by positivity)]
    have := (Nat.cast_le (α := ℝ)).2 h5
    push_cast at this; linarith
  refine le_trans ?_ (add_le_add_right h7 _)
  unfold pr
  rw [← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ pT.le
  exact_mod_cast (by omega : cnt (fun s : T => S.Forge s.1 s.2.1 s.2.2 q A)
      ≤ cnt (fun s : T => S.Cover s.1 s.2.1 s.2.2 q (S.toCover A))
        + 2 * cnt (fun s : T => S.Found s.1 s.2.1 s.2.2 (S.toFinder A D)) + tw)

#print axioms sign_verifies
#print axioms cands_length
#print axioms forge_le
end Scheme
end Walk
