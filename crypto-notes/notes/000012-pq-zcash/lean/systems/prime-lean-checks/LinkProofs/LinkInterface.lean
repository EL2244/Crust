import LinkTest.LoadTest
import Proofs.Names
import Proofs.CubicExtension
import Proofs.ByteSwap
/-! Interface of the link proofs. -/
namespace PrimeDesign.CircuitLink
def Bit (b : K) : Prop := b = 0 ∨ b = 1
/-- What a table that meets the file gives of a context. -/
structure Ctx.Ok (X : Ctx) (y : Tab) : Prop where
  one : y X.one = 1
  m : ∀ f, ev y (N X.m f) = ev y f
  kq : ∀ r ∈ X.kq, r.Holds y
  blk : ∀ q < X.nb, X.one / 256 ≤ q → Blk X.z y (256 * q) ∧ (X.ad → Adds y (256 * q))
  sb : ∀ i f, X.m.getD i none = some f → ev y f = y i
/-- C: calls only, with those that the table spells and those on constants. -/
structure Wd (X : Ctx) (y : Tab) (E : Env) (C : Ev → Prop) : Prop extends X.Ok y where
  fr : Frames X.z E
  sp : ∀ u l, frame u = some l → Spelled X.z y X.nb (tags.idxOf u.1) l → C (.call u)
  fix : PrimeDesign.Ok E C fixed ()
  G : Good E C
  sg : ∀ p ∈ X.sig, C (.sig 1 (bytes (wAt y p.1)) (swap (wAt y p.2))) ∧ ∃ s, E.vf 1 (bytes (wAt y p.1)) (swap (wAt y p.2)) s
variable {α β : Type}
def Sp (g : G α) (P : α → Prop) : Prop := ∀ s k, g s k = true → ∃ a t, P a ∧ k a t = true
theorem Sp.bind {g : G α} {f : α → G β} {P : α → Prop} {Q : β → Prop} (h1 : Sp g P) (h2 : ∀ a, P a → Sp (f a) Q) : Sp (g >>= f) Q := fun s k h =>
  let ⟨a, t, h3, h4⟩ := h1 s _ h; h2 a h3 t k h4
theorem Sp.pure {a : α} {P : α → Prop} (h1 : P a) : Sp (pure a) P := fun s _ h => ⟨a, s, h1, h⟩
theorem Sp.mono {g : G α} {P Q : α → Prop} (h1 : Sp g P) (h2 : ∀ a, P a → Q a) : Sp g Q := fun s k h => let ⟨a, t, h3, h4⟩ := h1 s k h; ⟨a, t, h2 a h3, h4⟩
theorem Sp.chk {b : Bool} : Sp (chk b) fun _ => b = true := fun s _ h => by simp only [CircuitLink.chk, Bool.and_eq_true] at h; exact ⟨(), s, h.1, h.2⟩
theorem Sp.once {g : G Unit} {P} (h : Sp g P) : Sp (once g) P := fun s _ e => by
  simp only [CircuitLink.once, Bool.and_eq_true] at e; obtain ⟨_, _, p, _⟩ := h _ _ e.1; exact ⟨(), s, p, e.2⟩
theorem Sp.any {l : List α} {f : α → Option β} : Sp (pickAny l f) fun b => ∃ a ∈ l, f a = some b := fun s k h => by
  obtain ⟨a, h1, h2⟩ := List.any_eq_true.mp h
  cases e : f a <;> simp only [e] at h2
  · cases h2
  · exact ⟨_, s, ⟨a, h1, e⟩, h2⟩
theorem Sp.next {ord} {nb : Nat} {f : Nat → Option β} : Sp (next ord nb f) fun b => ∃ q < nb, f q = some b := fun s k h => by
  unfold CircuitLink.next at h; split at h
  · rename_i x e
    obtain ⟨q, h1, h2⟩ := List.exists_of_findSome?_eq_some e
    simp only at h2; split at h2
    · obtain ⟨b, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
      exact ⟨b, _, ⟨_, ‹_›, h3⟩, h⟩
    · cases h2
  · cases h
theorem mapM_G (f : α → G β) : ∀ (l : List α) (acc : List β) {R : α → β → Prop}, (∀ a ∈ l, Sp (f a) (R a)) → Sp (List.mapM.loop f l acc) fun r => ∃ m, r = acc.reverse ++ m ∧ All2 R l m
  | [], acc, _, _ => Sp.pure ⟨[], by simp, .nil⟩
  | a :: l, acc, _, h => (h a List.mem_cons_self).bind fun b hb => (mapM_G f l (b :: acc) fun a ha => h a (List.mem_cons_of_mem _ ha)).mono
      fun _ ⟨m, e, h2⟩ => ⟨b :: m, by simp [e], .cons hb h2⟩
theorem Sp.mapM {f : α → G β} {l : List α} {R : α → β → Prop} (h : ∀ a ∈ l, Sp (f a) (R a)) : Sp (l.mapM f) (All2 R l) :=
  (mapM_G f l [] h).mono fun _ ⟨_, e, h2⟩ => by simpa [e] using h2
/-- The word that four forms hold. -/
def Dv.w (y : Tab) (x : Dv) : W := swap (x.val y)
/-- The table calls tag t on l and gets o. -/
def Cl (X : Ctx) (y : Tab) (t : Tag) (l : List W) (o : W) : Prop := Spelled X.z y X.nb (tags.idxOf t) l ∧ o = hx X.z t l
theorem Cl.hs {X y E C t l o m} (w : Wd X y E C) (h1 : Cl X y t l o) (h2 : frame (t, m) = some l) : Hs E C t m (swap o) := ⟨w.sp _ _ h2 h1.1, (w.fr _ _ h2).trans (by rw [h1.2]; rfl)⟩
/-- Given words stay, the others are new. -/
def Fill : List (Option Dv) → List Dv → Prop
  | [], l => l = [] | some a :: r, l => ∃ t, l = a :: t ∧ Fill r t | none :: r, l => ∃ a t, l = a :: t ∧ Fill r t
/-- Objects derived before; all messages met (tag, words, digest). -/
structure Base where (ob : O → Prop) (A : Tag → List W → W → Prop)
structure Raw (X : Ctx) (y : Tab) (A : Tag → List W → W → Prop) : Prop where
  cl : ∀ {t l o}, t ∈ tags.tail → l ≠ [] → l.length ≤ 30 → Cl X y t l o → A t l o
  inj : ∀ {t l s m o}, A t l o → A s m o → t = s ∧ l = m
  nz : ∀ {t l}, ¬ A t l 0
/-- Ranges hold fit headers. -/
inductive RI (A : Tag → List W → W → Prop) : W → Prop
  | zero : RI A 0
  | leaf {x : Hd} {o} : x.t = 8 → x.Fit → A .rl x.words o → RI A o
  | node {l r o} : RI A l → RI A r → A .rn [l, r] o → RI A o
def Deep (A : Tag → List W → W → Prop) (x : Hd) : Prop := x.t = 17 → RI A x.c
/-- What steps derive from base on events of C. -/
inductive Der (E : Env) (C : Ev → Prop) (base : Base) : O → Prop
  | base {o} : base.ob o → Der E C base o
  | step (w : Wit (histFile cf)) (l r : Option O) {o} : (∀ x ∈ l, Der E C base x) → (∀ x ∈ r, Der E C base x) → Ok E C (step cf w l r) o → Der E C base o
def Has (E : Env) (C : Ev → Prop) (base : Base) (x : Hd) : Prop := x.Fit ∧ Deep base.A x ∧ Der E C base x.obj
def Rule.Sound (p : Rule) : Prop := ∀ X y E C (base : Base) l r o, Wd X y E C → Raw X y base.A → (p.tl ≠ 0 → ev y l.t = p.tl ∧ Has E C base (l.val y)) → (p.tr ≠ 0 → ev y r.t = p.tr ∧ Has E C base (r.val y)) →
  Sp (p.run X l r o) fun _ => Has E C base (o.val y)
end PrimeDesign.CircuitLink
