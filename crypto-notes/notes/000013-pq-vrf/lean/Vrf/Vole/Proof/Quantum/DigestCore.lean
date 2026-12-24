import Vrf.Vole.Proof.Quantum.DigestLinks
import Vrf.Vole.Proof.Quantum.DigestFresh
/-! # The prover that writes its first digests -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable (κ : Kit R X ζ)
/-- The chain is that of digests, with the ending ζ. -/
structure Digests : Prop where
  mine : κ.J = digestJ
  same : ∀ (t : Chat R X) g g' hs, (∀ z, z.isAsk → g z = g' z) → t.Gives g hs g (ζ.top R + 1) → t.Gives g hs g' (ζ.top R + 1) →
    val g (κ.C.talk t.s t.σ t.f t.m0 t.say t.u t.v) = val g' (κ.C.talk t.s t.σ t.f t.m0 t.say t.u t.v)
  last : ∀ (t : Chat R X) g hs, t.Gives g hs g (ζ.top R + 1) → κ.d (val g (κ.C.talk t.s t.σ t.f t.m0 t.say t.u t.v)).1 = hs (ζ.top R)
def talkOf (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) : Chat R X :=
  let a := val g (κ.O.commit r.2.1 σ k); ⟨s, σ, a.1, r.2.2.1, r.2.2.2 a.2.1, a.2.2.1, a.2.2.2⟩
def planIf (b : Bool) (h : X.D) (P : Plan X) : Ov X R := if b then planOv h P else fun _ => none
def wrote (n : ℕ) (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) (hs : ℕ → X.D) : Ov X R := (κ.talkOf g s σ r k).written g hs n
def writesAt (n : ℕ) (b : Bool) (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) (hs : ℕ → X.D) (P : Plan X) : Ov X R :=
  (planIf b (κ.lastOf (Late.fill (κ.wrote n g s σ r k hs) g) s σ r k) P).or (κ.wrote n g s σ r k hs)
/-- The digests hs at the first n calls, and with b the plan at the last digest. -/
def coreAt (n : ℕ) (b : Bool) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) (hs : ℕ → X.D) : Kern (Pt.Ans (R := R) (X := X)) (Proof κ.O) := fun g =>
  (unif (Plan X)).map fun P => (κ.reply (Late.fill (κ.writesAt n b g s σ r k hs P) g) s σ r k, κ.writesAt n b g s σ r k hs P)
def Same (σ : X.Salt) (g g' : Tab X R) : Prop := ∀ z, κ.Mine σ z → ¬ z.isDigest → g z = g' z
variable {κ} (dg : κ.Digests) {g g' g₀ : Tab X R} {s : R.St} {σ : X.Salt} {r : Note R X} {k : κ.Coin} {hs : ℕ → X.D} {n : ℕ} {b : Bool}
theorem planIf_ne {h P} {z : Pt R X} (e : planIf b h P z ≠ none) : ∃ i, z = .grind h i ∨ z = .delta h i := by
  cases b
  exacts [(e rfl).elim, planOv_ne e]
theorem wrote_none {z : Pt R X} (h : ¬ z.isDigest) : κ.wrote n g s σ r k hs z = none :=
  by_contra fun c => by obtain ⟨i, -, rfl⟩ := Chat.written_ne c; exact h (Chat.link_digest i).1
theorem same_wrote : κ.Same σ g (Late.fill (κ.wrote n g₀ s σ r k hs) g) := fun _ _ h => (fill_none (wrote_none h)).symm
theorem Gives.swap {t : Chat R X} {G} (h : ∀ z, z.isAsk → g z = g' z) (a : t.Gives g hs G n) : t.Gives g' hs G n :=
  fun i l => by rw [← Chat.link_congr h i fun _ _ => rfl]; exact a i l
theorem follows (m : n ≤ ζ.top R + 1) (G) : ∃ hs', (∀ i < n, hs' i = hs i) ∧
    (κ.talkOf g s σ r k).Gives g hs' (Late.fill (κ.wrote n g s σ r k hs) G) (ζ.top R + 1) := by
  have := (Chat.gives_written (t := κ.talkOf g s σ r k) (g := g) (hs := hs) (m.trans (Nat.succ_le_succ ζ.top_le.2)) G).more (ζ.top R + 1 - n)
  rwa [Nat.add_sub_cancel' m] at this
include dg
theorem Same.asks (h : κ.Same σ g g') (z : Pt R X) (a : z.isAsk) : g z = g' z :=
  h z (.inr (.inr (by rw [dg.mine]; cases z <;> first | exact a.elim | trivial))) (by cases z <;> first | exact a.elim | exact id)
theorem link_mine (i) : κ.Mine σ ((κ.talkOf g s σ r k).link g hs i) := .inr (.inr (by rw [dg.mine]; exact (Chat.link_digest i).2))
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
omit dg in
theorem Same.commit (h : κ.Same σ g g') (w k) : val g (κ.O.commit w σ k) = val g' (κ.O.commit w σ k) :=
  commit_congr ok (fun z a => h z (a.imp_right .inl) (by rcases a with a | a <;> cases z <;> first | exact a.elim | exact id)) w k
omit dg in
theorem Same.talk (h : κ.Same σ g g') : κ.talkOf g s σ r k = κ.talkOf g' s σ r k := by rw [talkOf, talkOf, h.commit ok]
theorem Same.wrote (h : κ.Same σ g g') {hs'} (e : ∀ i < n, hs i = hs' i) : κ.wrote n g s σ r k hs = κ.wrote n g' s σ r k hs' := by
  rw [Kit.wrote, Kit.wrote, ← h.talk ok, Chat.written_congr (h.asks dg) n e]
theorem front_last (h : κ.Same σ g₀ g) (a : (κ.talkOf g₀ s σ r k).Gives g₀ hs g (ζ.top R + 1)) : κ.lastOf g s σ r k = hs (ζ.top R) := by
  rw [h.talk ok] at a
  rw [lastOf, front_val]
  exact dg.last _ g hs (Gives.swap (h.asks dg) a)
theorem front_same (h : κ.Same σ g₀ g) (h' : κ.Same σ g₀ g') (a : (κ.talkOf g₀ s σ r k).Gives g₀ hs g (ζ.top R + 1))
    (a' : (κ.talkOf g₀ s σ r k).Gives g₀ hs g' (ζ.top R + 1)) :
    val g (κ.front (s, r.2.2) r.2.1 σ k) = val g' (κ.front (s, r.2.2) r.2.1 σ k) := by
  have e : κ.Same σ g g' := fun z m n => (h z m n).symm.trans (h' z m n)
  rw [h.talk ok] at a a'
  have := dg.same _ g g' hs (e.asks dg) (Gives.swap (h.asks dg) a) (Gives.swap (h.asks dg) a')
  rw [front_val, front_val, ← e.commit ok]
  simp only [talkOf] at this
  simp only [this]
omit dg in
theorem reply_plan (h P) (e : val g (κ.front (s, r.2.2) r.2.1 σ k) = val g' (κ.front (s, r.2.2) r.2.1 σ k))
    (hn : ∀ z, z.isNode σ → g z = g' z) (hl : ∀ i, g (.grind (κ.lastOf g s σ r k) i) = g' (.grind (κ.lastOf g s σ r k) i) ∧
      g (.delta (κ.lastOf g s σ r k) i) = g' (.delta (κ.lastOf g s σ r k) i)) :
    κ.reply (Late.fill (planIf b h P) g) s σ r k = κ.reply (Late.fill (planIf b h P) g') s σ r k := by
  have f (g : Tab X R) := (front_congr ok (g := Late.fill (planIf b h P) g) (g' := g) (σ := σ) (fun z m => fill_none (by_contra fun c => by
    obtain ⟨i, rfl | rfl⟩ := planIf_ne c <;> exact mine_last ok m trivial)) (s, r.2.2) r.2.1 k).1
  simp only [reply, rest, val_bind, val_map, f, ← e]
  rw [search_same ok (fun z h => fill_congr (hn z h)) fun i => ⟨fill_congr (hl i).1, fill_congr (hl i).2⟩]
/-- After its digests the prover reads the points that they start. -/
theorem coreAt_congr (m : n ≤ ζ.top R + 1) (h : ∀ z, κ.Mine σ z ∨ z.isLast → (∀ i < n, ∀ y, z.after (ζ.top R) = some (i, y) → y = hs i) → g z = g' z) :
    κ.coreAt n b s σ r k hs g = κ.coreAt n b s σ r k hs g' := by
  have e : κ.Same σ g g' := fun z m d => h z (.inl m) fun i _ y a => by
    have := mine_last ok m
    cases z <;> first | exact (d trivial).elim | exact (this trivial).elim | cases a
  obtain ⟨x, hx, a⟩ := follows (κ := κ) (g := g) (s := s) (σ := σ) (r := r) (k := k) (hs := hs) m g
  have a' : (κ.talkOf g s σ r k).Gives g x (Late.fill (κ.wrote n g s σ r k hs) g') (ζ.top R + 1) := fun i l => by
    rw [a i l, fill_congr (h _ (.inl (link_mine dg i)) fun j lt y c => ?_)]
    cases i with
    | zero => cases c
    | succ i => rw [Chat.link_after (by have := ζ.top_le (R := R); omega)] at c; cases c; exact hx _ lt
  have f := front_same dg ok same_wrote (fun z m d => (e z m d).trans (same_wrote z m d)) a a'
  have l := front_last dg ok same_wrote a
  have w : κ.writesAt n b g s σ r k hs = κ.writesAt n b g' s σ r k hs := by
    funext P; simp only [writesAt, lastOf, ← e.wrote dg ok (hs := hs) fun _ _ => rfl, f]
  simp only [coreAt, ← w]
  refine congrArg (PMF.map · _) (funext fun P => congrArg (·, _) ?_)
  rw [writesAt, fill_or, fill_or]
  refine reply_plan ok _ _ f (fun z c => fill_congr (e z (.inl (node_tree c)) (by cases z <;> first | exact c.elim | exact id))) fun i => ?_
  rw [l]
  exact ⟨fill_congr (h _ (.inr trivial) fun j lt y c => by cases c; exact hx _ lt),
    fill_congr (h _ (.inr trivial) fun j lt y c => by cases c; exact hx _ lt)⟩
theorem coreAt_own (m : n ≤ ζ.top R + 1) {x} (hx : x ∈ (κ.coreAt n b s σ r k hs g).support) {z} (c : x.2 z ≠ none) :
    (z.isDigest ∨ z.isLast) ∧ ∀ i < n, ∀ y, z.after (ζ.top R) = some (i, y) → y = hs i := by
  obtain ⟨P, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  by_cases a : κ.wrote n g s σ r k hs z = none
  · obtain ⟨j, e⟩ := planIf_ne (b := b) (h := κ.lastOf (Late.fill (κ.wrote n g s σ r k hs) g) s σ r k) (P := P) (z := z) fun e =>
      c (by simp only [writesAt, Ov.or, a, e]; rfl)
    obtain ⟨x, hx, a⟩ := follows (κ := κ) (g := g) (s := s) (σ := σ) (r := r) (k := k) (hs := hs) m g
    rw [front_last dg ok same_wrote a] at e
    rcases e with rfl | rfl <;> exact ⟨.inr trivial, fun i lt y c => by cases c; exact hx _ lt⟩
  · obtain ⟨j, lt, rfl⟩ := Chat.written_ne a
    refine ⟨.inl (Chat.link_digest j).1, fun i _ y c => ?_⟩
    cases j with
    | zero => cases c
    | succ j => rw [Chat.link_after (by have := ζ.top_le (R := R); omega)] at c; cases c; rfl
end Kit
end Vrf.Vole
