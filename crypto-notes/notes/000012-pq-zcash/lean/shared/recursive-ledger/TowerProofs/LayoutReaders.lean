import TowerProofs.IopCompilation
/-! Layouts as reader programs over a mode (strings hashed by several calls). A guided reader gives a binding, closed layout. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
variable {In Out : Type} {σ : Sig In Out}
/-- Ev B s z: z is the last input of the string s, and all earlier calls of s are in B. slot s = the pointers that s holds. -/
structure Mode (σ : Sig In Out) where
  Str : Type
  Ev : Log In Out → Str → In → Prop
  slot : Str → σ.C → σ.Dg → Prop
  mono : ∀ {B B' s z}, (∀ e, B e → B' e) → Ev B s z → Ev B' s z
  uniq : ∀ {B s s' z}, ¬ σ.Col B → Ev B s z → Ev B s' z → s = s'
  cl : ∀ {B P s z}, Ev B s z → (∀ c d, σ.W z c d → σ.Named B P c d) → Ev (σ.Reach B P) s z ∧ ∀ c d, slot s c d → σ.Named B P c d
inductive RP (μ : Mode σ) (α : Type) : Type
  | ret (a : α)
  | fail
  | look (c : σ.C) (d : σ.Dg) (k : μ.Str → Out → RP μ α)
namespace RP
variable {μ : Mode σ} {α β : Type}
def bind : RP μ α → (α → RP μ β) → RP μ β
  | ret a, f => f a
  | fail, _ => fail
  | look c d k, f => look c d fun s y => (k s y).bind f
inductive Reads (B : Log In Out) : RP μ α → α → Prop
  | ret {a} : Reads B (ret a) a
  | look {s z y k a} : μ.Ev B s z → B (z, y) → Reads B (k s y) a → Reads B (look (σ.cls z) (σ.dg (z, y)) k) a
theorem Reads.look' {B : Log In Out} {s z y c d} {k : μ.Str → Out → RP μ α} {a} (e : μ.Ev B s z) (m : B (z, y)) (hc : σ.cls z = c) (hd : σ.dg (z, y) = d)
    (r : Reads B (k s y) a) : Reads B (.look c d k) a := hc ▸ hd ▸ .look e m r
theorem Reads.inv {B : Log In Out} {c d} {k : μ.Str → Out → RP μ α} {a} (r : Reads B (.look c d k) a) :
    ∃ s z y, μ.Ev B s z ∧ B (z, y) ∧ σ.cls z = c ∧ σ.dg (z, y) = d ∧ Reads B (k s y) a := by
  generalize e : RP.look c d k = p at r
  cases r with
  | ret => cases e
  | look a b r => cases e; exact ⟨_, _, _, a, b, rfl, rfl, r⟩
theorem Reads.bind {B : Log In Out} {p : RP μ α} {f : α → RP μ β} {a b} (r : Reads B p a) (s : Reads B (f a) b) : Reads B (p.bind f) b := by
  induction r with
  | ret => exact s
  | look e m _ ih => exact .look e m (ih s)
theorem Reads.mono {B B' : Log In Out} (h : ∀ e, B e → B' e) {p : RP μ α} {a} (r : Reads B p a) : Reads B' p a := by
  induction r with
  | ret => exact .ret
  | look e m _ ih => exact .look (μ.mono h e) (h _ m) ih
theorem Reads.uniq {B : Log In Out} (hc : ¬ σ.Col B) {p : RP μ α} {a a'} (r : Reads B p a) (r' : Reads B p a') : a = a' := by
  induction r with
  | ret => cases r'; rfl
  | look e m _ ih =>
    obtain ⟨s, z, y, e', m', c, d, r'⟩ := r'.inv
    cases Sig.uniq hc m' m c d
    cases μ.uniq hc e e'
    exact ih r'
/-- the reader looks only through K and through slots of strings already read; Φ holds of what is known at the end -/
def Gd (Φ : (σ.C → σ.Dg → Prop) → α → Prop) : RP μ α → (σ.C → σ.Dg → Prop) → Prop
  | ret a, K => Φ K a
  | fail, _ => True
  | look c d k, K => K c d ∧ ∀ s y, Gd Φ (k s y) fun c d => K c d ∨ μ.slot s c d
theorem gd_bind {Φ} (p : RP μ α) (f : α → RP μ β) (K) : Gd Φ (p.bind f) K ↔ Gd (fun K a => Gd Φ (f a) K) p K := by
  induction p generalizing K <;> simp only [bind, Gd, *]
theorem Gd.mono {Φ Ψ : (σ.C → σ.Dg → Prop) → α → Prop} {p : RP μ α} {K} (h : ∀ K' a, (∀ c d, K c d → K' c d) → Φ K' a → Ψ K' a) (g : Gd Φ p K) : Gd Ψ p K := by
  induction p generalizing K with
  | ret => exact h _ _ (fun _ _ => id) g
  | fail => trivial
  | look c d k ih => exact ⟨g.1, fun s y => ih s y (fun K' a m => h K' a fun c d x => m c d (.inl x)) (g.2 s y)⟩
theorem Reads.cl {B : Log In Out} {P Φ} {p : RP μ α} {a K} (r : Reads B p a) (g : Gd Φ p K) (hK : ∀ c d, K c d → σ.Named B P c d) :
    Reads (σ.Reach B P) p a ∧ ∃ K', Φ K' a ∧ ∀ c d, K' c d → σ.Named B P c d := by
  induction r generalizing K with
  | ret => exact ⟨.ret, K, g, hK⟩
  | @look s z y k a e m _ ih =>
    have h1 : σ.Reach B P (z, y) := (hK _ _ g.1).reach m
    have h2 := μ.cl (P := P) e fun c d w => .inr ⟨_, h1, w⟩
    have h3 := ih (g.2 s y) fun c d x => x.elim (hK c d) (h2.2 c d)
    exact ⟨.look h2.1 h1 h3.1, h3.2⟩
end RP
structure Reader (μ : Mode σ) (X Msg S : Type) where
  R : Type
  ptr : X → ℕ → R → σ.C → σ.Dg → Prop
  /-- which inputs are coin inputs of this system -/
  coin : In → Prop
  back : μ.Str → RP μ (X × List (Itm Msg R Out))
  down : X → ℕ → R → ℕ → RP μ S
  back_gd : ∀ s, (back s).Gd (fun K a => ∀ l r c d, (roots a.2)[l]? = some r → ptr a.1 l r c d → K c d) (μ.slot s)
  down_gd : ∀ x l r i, (down x l r i).Gd (fun _ _ => True) (ptr x l r)
def Reader.fmt {μ : Mode σ} {X Msg S : Type} (L : Reader μ X Msg S) : Fmt σ X Msg S where
  R := L.R
  ptr := L.ptr
  Chain B x tr z := L.coin z ∧ ∃ s, μ.Ev B s z ∧ (L.back s).Reads B (x, tr)
  Opens B x l r i s := (L.down x l r i).Reads B s
  chain_mono h := fun ⟨c, s, e, r⟩ => ⟨c, s, μ.mono h e, r.mono h⟩
  opens_mono h r := r.mono h
  chain_cl := fun ⟨c, s, e, r⟩ => have h := μ.cl e fun _ _ w => .inl w; ⟨c, s, h.1, (r.cl (L.back_gd s) h.2).1⟩
  chain_ptr := fun ⟨_, s, e, r⟩ m c d q => have ⟨_, f, n⟩ := (r.cl (L.back_gd s) (μ.cl e fun _ _ w => .inl w).2).2; n c d (f _ _ c d m q)
  chain_uniq hc := fun ⟨_, s, e, r⟩ ⟨_, s', e', r'⟩ => by cases μ.uniq hc e e'; exact Prod.mk.inj (r.uniq hc r')
  opens_cl r := (r.cl (L.down_gd _ _ _ _) fun _ _ w => .inl w).1
  opens_uniq hc r r' := r.uniq hc r'

/-- Chain and tree modes: an input starts a string, continues one (link), or joins two. -/
inductive Role (D : Type) | start | more (d : D) | join (l r : D)
structure Links (σ : Sig In Out) where
  role : In → Role σ.Dg
  /-- the class of the calls that z links to -/
  lk : In → σ.C
  more : ∀ z d, role z = .more d → σ.W z (lk z) d
  join : ∀ z l r, role z = .join l r → σ.W z (lk z) l ∧ σ.W z (lk z) r
namespace Links
variable (Λ : Links σ)
/-- the data calls below z, in order -/
inductive Den (B : Log In Out) : List In → In → Prop
  | start {z} : Λ.role z = .start → Den B [z] z
  | more {z e s} : Λ.role z = .more (σ.dg e) → σ.cls e.1 = Λ.lk z → B e → Den B s e.1 → Den B (s ++ [z]) z
  | join {z e e' s s'} : Λ.role z = .join (σ.dg e) (σ.dg e') → σ.cls e.1 = Λ.lk z → σ.cls e'.1 = Λ.lk z → B e → B e' → Den B s e.1 → Den B s' e'.1 → Den B (s ++ s') z
def mode : Mode σ where
  Str := List In
  Ev := Λ.Den
  slot s c d := ∃ z ∈ s, σ.W z c d
  mono h e := by
    induction e with
    | start r => exact .start r
    | more r c m _ ih => exact .more r c (h _ m) ih
    | join r c c' m m' _ _ i k => exact .join r c c' (h _ m) (h _ m') i k
  uniq {B s s' z} hc e e' := by
    induction e generalizing s' with
    | start r => cases e' with
      | start => rfl
      | more r' => cases r.symm.trans r'
      | join r' => cases r.symm.trans r'
    | more r c m _ ih => cases e' with
      | start r' => cases r.symm.trans r'
      | more r' c' m' d => cases Sig.uniq hc m m' (c.trans c'.symm) (Role.more.inj (r.symm.trans r')); rw [ih d]
      | join r' => cases r.symm.trans r'
    | join r c1 c2 m1 m2 _ _ i k => cases e' with
      | start r' => cases r.symm.trans r'
      | more r' => cases r.symm.trans r'
      | join r' c1' c2' m1' m2' d1 d2 =>
        have := Role.join.inj (r.symm.trans r')
        cases Sig.uniq hc m1 m1' (c1.trans c1'.symm) this.1; cases Sig.uniq hc m2 m2' (c2.trans c2'.symm) this.2; rw [i d1, k d2]
  cl {B P s z} e h := by
    induction e with
    | start r => exact ⟨.start r, fun c d ⟨_, m, w⟩ => h c d (List.mem_singleton.mp m ▸ w)⟩
    | more r c m _ ih =>
      have h1 := Sig.Named.reach (h _ _ (c ▸ Λ.more _ _ r)) m
      have h2 := ih fun c d w => .inr ⟨_, h1, w⟩
      exact ⟨.more r c h1 h2.1, fun c d ⟨u, m, w⟩ => (List.mem_append.mp m).elim (fun m => h2.2 c d ⟨u, m, w⟩) fun m => h c d (List.mem_singleton.mp m ▸ w)⟩
    | join r c1 c2 m1 m2 _ _ i k =>
      have h1 := Sig.Named.reach (h _ _ (c1 ▸ (Λ.join _ _ _ r).1)) m1
      have h2 := Sig.Named.reach (h _ _ (c2 ▸ (Λ.join _ _ _ r).2)) m2
      have h3 := i fun c d w => .inr ⟨_, h1, w⟩
      have h4 := k fun c d w => .inr ⟨_, h2, w⟩
      exact ⟨.join r c1 c2 h1 h2 h3.1 h4.1, fun c d ⟨u, m, w⟩ => (List.mem_append.mp m).elim (fun m => h3.2 c d ⟨u, m, w⟩) fun m => h4.2 c d ⟨u, m, w⟩⟩
end Links
end TowerProofs
