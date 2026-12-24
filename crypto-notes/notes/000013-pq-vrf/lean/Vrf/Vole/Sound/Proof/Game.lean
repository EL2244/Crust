import Vrf.Vole.Rounds.Proof.Line
import Vrf.Vole.Proof.Ending
import Vrf.Math.Rounds.Proof.Reveal
/-! # The game on tables behind classical soundness

A table of known answers is won if it holds a chain of digests with a lucky challenge. A digest's call also reveals the
challenge of the digest that it names, and the first digest's call reveals the points on which its set of points rests. -/
noncomputable section
namespace Vrf.Vole.Sound
open Classical Common Gadget Shape Rounds Function
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {μ : Ending X}

abbrev Tb (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) := Table (Pt.Ans (R := R) (X := X))
abbrev Dg (X : Space (S := S)) := X.Salt ⊕ X.D ⊕ X.Salt × (Σ i, Idx (S.n i)) × S.Com
/-- hs: salts are digests. lc: commitments are. P: the points that a first message fixes, which rest on extra.
μ is the ending of the chain. -/
structure Kit (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (μ : Ending X := .plain) where
  (sa : Salting R.St X.Sent X.Salt) (hs lc : Prop) (extra : X.Salt → S.First → List (Pt R X))
  (P : Tb R X → X.Salt → S.First → Set (Point S)) (cap : Tb R X → Prop)
structure Hd (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) where
  (s : R.St) (σ : X.Salt) (f : S.First) (m : R.M0)
def Hd.pt (x : Hd R X) : Pt R X := .first (if X.binds then some x.s else none) x.σ x.f x.m
structure Hd2 (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) extends Hd R X where
  (M : R.Mat) (α β : Fin S.ln → S.K) (m1 : R.Msg)
def idx (R : Rel S.K S.Wit S.Pad) (r : ℕ) : Fin (R.more + 1) := Fin.ofNat _ (R.more - 1 - r)
abbrev dg (h : X.D) : Dg X := .inr (.inl h)

namespace Kit
variable (κ : Kit R X μ)
def head : (z : Pt R X) → z.Ans → Option (Dg X)
  | .salt .., v => if κ.hs then some (.inl v) else none
  | .first .., v | .second .., v | .next .., v | .third .., v => some (dg v)
  | .leaf σ i j _, v => if κ.lc then some (.inr (.inr (σ, ⟨i, j⟩, v.1))) else none
  | _, _ => none
def names : Pt R X → Finset (Dg X)
  | .first _ σ .. => {.inl σ}
  | .second h .. | .next _ h _ | .third h .. | .one h | .ask _ h | .chi h | .grind h _ | .delta h _ => {dg h}
  | _ => ∅
def links : Links (Pt.Ans (R := R) (X := X)) (Dg X) := ⟨κ.head, names⟩
def cell : Pt R X → List (Pt R X)
  | .first s σ f m => κ.extra σ f ++ [.first s σ f m]
  | .second h α β m => [.one h, .second h α β m]
  | .next k h m => [.ask k h, .next k h m]
  | .third h a a0 => [.chi h, .third h a a0]
  | .grind h i | .delta h i => [.grind h i, .delta h i]
  | z => [z]
variable (T : Tb R X)
def Salted (s : R.St) (σ : X.Salt) : Prop := match κ.sa with
  | .hashed => ∃ r, T (.salt s r) = some σ | .direct e => ∃ r, e (s, r) = σ | .bare _ => True
def Start (x : Hd R X) (h : X.D) : Prop := T x.pt = some h ∧ (X.binds ∨ κ.Salted T x.s x.σ)
def Mid : ℕ → Hd2 R X → X.D → List (R.Ch × R.Msg) → Prop
  | 0, y, h, l => ∃ h₁ c, κ.Start T y.toHd h₁ ∧ T (.one h₁) = some (y.M, c) ∧ T (.second h₁ y.α y.β y.m1) = some h ∧ l = [(c, y.m1)]
  | r + 1, y, h, l => ∃ h' c a l', Mid r y h' l' ∧ T (.ask (idx R r) h') = some c ∧ T (.next (idx R r) h' a) = some h ∧
      l = (c, a) :: l'
def A (y : Hd2 R X) : Set (Point S) := R.passOn y.s y.m μ.takes (κ.P T y.σ y.f) y.M y.α y.β
/-- The challenge χ and the last digest, which are not hashed where there is no third hash. -/
def Chi : Ending X → Tb R X → X.D → (R.NH → S.K) → Prop | .two, _, _, χ | .least .., _, _, χ => χ = 0 | _, T, h, χ => T (.chi h) = some χ
def Third : Ending X → Tb R X → X.D → (Fin S.dm → S.K) → S.K → X.D → Prop
  | .two, _, h', a, a0, h | .least .., _, h', a, a0, h => h' = h ∧ a = 0 ∧ a0 = 0 | _, T, h', a, a0, h => T (.third h' a a0) = some h
variable {ε : ℝ} (D : R.Doom ε)
def At : (z : Pt R X) → z.Ans → Prop
  | .one h, v => ∃ x, κ.Start T x h ∧ R.LuckyLine x.s x.m (κ.P T x.σ x.f) v.1
  | .ask k h, c => ∃ r y l, k = idx R r ∧ κ.Mid T r y h l ∧ D.LuckyAsk y.s y.m (κ.A T y) l c
  | .chi h, χ => ∃ y l, κ.Mid T R.more y h l ∧ R.LuckyChi y.s y.m (κ.A T y) l χ
  | _, _ => False
def AtLast (h : X.D) (v : Fin X.den × S.Chal) : Prop := v.1.val < X.num ∧ ∃ y h' l χ a a0, κ.Mid T R.more y h' l ∧
  Chi μ T h' χ ∧ Third μ T h' a a0 h ∧ LuckyLast (κ.A T y) (R.batch y.s y.m l χ) a a0 (μ.chal v)
def Luck : Prop := (∃ z v, T z = some v ∧ κ.At T D z v) ∨
  ∃ h i n c, T (.grind h i) = some n ∧ T (.delta h i) = some c ∧ κ.AtLast T h (n, c)
def game : Game (Pt.Ans (R := R) (X := X)) (Dg X) := { κ.links with cell := κ.cell, Won := fun T => κ.cap T ∧ κ.Luck T D }
/-- The statement is named by the first digest or by the salt. -/
def Named : Prop := X.binds ∨ match κ.sa with | .hashed => κ.hs | .direct _ => True | .bare _ => False
def Ready : Prop := ∀ z, T z ≠ none → ∀ x ∈ κ.cell z, T x ≠ none

variable {κ T D} {T' : Tb R X} {x x' : Hd R X} {y y' : Hd2 R X} {h : X.D} {l l' : List (R.Ch × R.Msg)} {r r' : ℕ}
theorem Salted.mono (g : Grows T T') {s σ} (a : κ.Salted T s σ) : κ.Salted T' s σ := by
  unfold Salted at *; split at a
  exacts [a.imp fun _ => g _ _, a, a]
theorem Start.mono (g : Grows T T') (a : κ.Start T x h) : κ.Start T' x h := ⟨g _ _ a.1, a.2.imp_right (.mono g)⟩
theorem Mid.mono (g : Grows T T') (a : κ.Mid T r y h l) : κ.Mid T' r y h l := by
  induction r generalizing h l with
  | zero => obtain ⟨h₁, c, a, b, d, e⟩ := a; exact ⟨h₁, c, a.mono g, g _ _ b, g _ _ d, e⟩
  | succ r ih => obtain ⟨h', c, m, l', a, b, d, e⟩ := a; exact ⟨h', c, m, l', ih a, g _ _ b, g _ _ d, e⟩
theorem Mid.start (a : κ.Mid T r y h l) : ∃ h₁, κ.Start T y.toHd h₁ := by
  induction r generalizing h l with
  | zero => obtain ⟨h₁, c, a, -⟩ := a; exact ⟨h₁, a⟩
  | succ r ih => obtain ⟨h', c, m, l', a, -⟩ := a; exact ih a

/-! ## Without a clash, a digest names its chain -/
theorem same_pt (c : ¬ κ.links.Clash T) {z z' : Pt R X} {v v' d} (a : T z = some v) (a' : T z' = some v')
    (b : κ.head z v = some d) (b' : κ.head z' v' = some d) : z = z' :=
  by_contra fun n => c ⟨z, z', d, n, ⟨v, a, b⟩, ⟨v', a', b'⟩⟩
theorem Start.unique (n : κ.Named) (c : ¬ κ.links.Clash T) (a : κ.Start T x h) (a' : κ.Start T x' h) : x = x' := by
  have e := same_pt c a.1 a'.1 rfl rfl
  obtain ⟨s, σ, f, m⟩ := x; obtain ⟨s', σ', f', m'⟩ := x'
  simp only [Hd.pt, Pt.first.injEq] at e
  obtain ⟨e, rfl, rfl, rfl⟩ := e
  suffices s = s' by rw [this]
  by_cases b : X.binds
  · simpa [b] using e
  have p := a.2.resolve_left b; have p' := a'.2.resolve_left b; have n := n.resolve_left b
  unfold Salted at p p'
  split at p <;> simp_all only
  · obtain ⟨r, p⟩ := p; obtain ⟨r', p'⟩ := p'
    have := same_pt c p p' (if_pos n) (if_pos n); simp only [Pt.salt.injEq] at this; exact this.1
  · obtain ⟨r, p⟩ := p; obtain ⟨r', p'⟩ := p'
    exact congrArg Prod.fst (EmbeddingLike.injective _ (p.trans p'.symm))
theorem Third.mono (g : Grows T T') {h' a a0} (d : Third μ T h' a a0 h) : Third μ T' h' a a0 h := by
  cases μ
  exacts [g _ _ d, d, g _ _ d, g _ _ d, d]
theorem Third.unique (c : ¬ κ.links.Clash T) {h₁ a a0 h₂ b b0} (d : Third μ T h₁ a a0 h) (d' : Third μ T h₂ b b0 h) :
    h₁ = h₂ ∧ a = b ∧ a0 = b0 := by
  cases μ
  case two | least => exact ⟨d.1.trans d'.1.symm, d.2.1.trans d'.2.1.symm, d.2.2.trans d'.2.2.symm⟩
  all_goals simpa using same_pt c d d' rfl rfl
theorem Chi.unique {χ χ'} (d : Chi μ T h χ) (d' : Chi μ T h χ') : χ = χ' := by
  cases μ
  case two | least => exact d.trans d'.symm
  all_goals exact Option.some.inj (d.symm.trans d')
theorem Mid.unique (n : κ.Named) (c : ¬ κ.links.Clash T) (a : κ.Mid T r y h l) (a' : κ.Mid T r' y' h l') :
    r = r' ∧ y = y' ∧ l = l' := by
  induction r generalizing r' h l l' with
  | zero =>
    obtain ⟨h₁, k, a, b, d, rfl⟩ := a
    cases r' with
    | succ r' => obtain ⟨h', k', m, l', -, -, d', -⟩ := a'; cases same_pt c d d' rfl rfl
    | zero =>
      obtain ⟨h₁', k', a', b', d', rfl⟩ := a'
      have e := same_pt c d d' rfl rfl
      obtain ⟨x, M, α, β, m⟩ := y; obtain ⟨x', M', α', β', m'⟩ := y'
      simp only [Pt.second.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      cases a.unique n c a'
      cases b.symm.trans b'
      exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    obtain ⟨h₁, k, m, l, a, b, d, rfl⟩ := a
    cases r' with
    | zero => obtain ⟨h', k', -, -, d', -⟩ := a'; cases same_pt c d d' rfl rfl
    | succ r' =>
      obtain ⟨h₁', k', m', l', a', b', d', rfl⟩ := a'
      have e := same_pt c d d' rfl rfl
      simp only [Pt.next.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      obtain ⟨rfl, rfl, rfl⟩ := ih a a'
      cases b.symm.trans b'
      exact ⟨rfl, rfl, rfl⟩

/-! ## Quiet growth brings no new chain -/
variable {B : Finset (Dg X)}
theorem back (q : κ.links.Quiet B T T') {z : Pt R X} {v d} (m : d ∈ B) (a : T' z = some v) (b : κ.head z v = some d) :
    T z = some v := by
  obtain ⟨w, a', -⟩ := (q.has m).1 ⟨v, a, b⟩
  rw [a', ← a, q.1 _ _ a']
theorem old (g : Grows T T') {z : Pt R X} {v} (k : T z ≠ none) (a : T' z = some v) : T z = some v := by
  obtain ⟨w, a'⟩ := Option.ne_none_iff_exists'.1 k
  rw [a', ← a, g _ _ a']
theorem known {z : Pt R X} {v} (a : T z = some v) : T z ≠ none := by simp [a]
theorem Start.back (n : κ.Named) (q : κ.links.Quiet B T T') (m : dg h ∈ B) (a : κ.Start T' x h) : κ.Start T x h := by
  have b : T x.pt = some h := Kit.back q m a.1 rfl
  refine ⟨b, n.elim .inl fun n => a.2.imp_right fun p => ?_⟩
  unfold Salted at *
  split at p <;> simp_all only
  obtain ⟨r, p⟩ := p
  exact ⟨r, Kit.back (q.names (known b)) (Finset.mem_singleton_self _) p (if_pos n)⟩
theorem Mid.back (n : κ.Named) (k : κ.Ready T) (q : κ.links.Quiet B T T') (m : dg h ∈ B) (a : κ.Mid T' r y h l) : κ.Mid T r y h l := by
  induction r generalizing h l B with
  | zero =>
    obtain ⟨h₁, c, a, b, d, e⟩ := a
    have d' := Kit.back q m d rfl
    exact ⟨h₁, c, a.back n (q.names (known d')) (Finset.mem_singleton_self _), old q.1 (k _ (known d') _ (.head _)) b, d', e⟩
  | succ r ih =>
    obtain ⟨h₁, c, k', l', a, b, d, e⟩ := a
    have d' := Kit.back q m d rfl
    exact ⟨h₁, c, k', l', ih (q.names (known d')) (Finset.mem_singleton_self _) a, old q.1 (k _ (known d') _ (.head _)) b, d', e⟩
/-- The sets of points of known first messages are unchanged. -/
def Still (κ : Kit R X μ) (T T' : Tb R X) : Prop := ∀ x : Hd R X, T x.pt ≠ none → κ.P T' x.σ x.f = κ.P T x.σ x.f
theorem Still.A (s : κ.Still T T') (a : κ.Mid T r y h l) : κ.A T' y = κ.A T y := by
  obtain ⟨h₁, a⟩ := a.start; unfold Kit.A; rw [s _ (known a.1)]
theorem At.back (n : κ.Named) (k : κ.Ready T) (s : κ.Still T T') {z : Pt R X} {v} (q : κ.links.Quiet (names z) T T')
    (a : κ.At T' D z v) : κ.At T D z v := by
  cases z with
  | one h =>
    obtain ⟨x, a, b⟩ := a
    have a' := a.back n q (Finset.mem_singleton_self _)
    exact ⟨x, a', s x (known a'.1) ▸ b⟩
  | ask j h =>
    obtain ⟨r, y, l, e, a, b⟩ := a
    have a' := a.back n k q (Finset.mem_singleton_self _)
    exact ⟨r, y, l, e, a', s.A a' ▸ b⟩
  | chi h =>
    obtain ⟨y, l, a, b⟩ := a
    have a' := a.back n k q (Finset.mem_singleton_self _)
    exact ⟨y, l, a', s.A a' ▸ b⟩
  | _ => exact a.elim
theorem AtLast.back (n : κ.Named) (k : κ.Ready T) (s : κ.Still T T') {v} (q : κ.links.Quiet {dg h} T T')
    (a : κ.AtLast T' h v) : κ.AtLast T h v := by
  obtain ⟨p, y, h', l, χ, a, a0, b, c, d, e⟩ := a
  suffices j : κ.Mid T R.more y h' l ∧ Chi μ T h' χ ∧ Third μ T h' a a0 h from ⟨p, y, h', l, χ, a, a0, j.1, j.2.1, j.2.2, s.A j.1 ▸ e⟩
  cases μ
  case two | least => exact ⟨b.back n k q (d.1 ▸ Finset.mem_singleton_self _), c, d⟩
  all_goals
    have d' := Kit.back q (Finset.mem_singleton_self _) d rfl
    exact ⟨b.back n k (q.names (known d')) (Finset.mem_singleton_self _), old q.1 (k _ (known d') _ (.head _)) c, d'⟩
end Kit
end Vrf.Vole.Sound
