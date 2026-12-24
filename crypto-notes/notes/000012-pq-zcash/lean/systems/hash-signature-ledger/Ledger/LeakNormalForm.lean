import Ledger.BadEventBound
import Ledger.LeakOffBadTerms
/-! Off Bad, Leak's table reads as a normal form of terms. -/
namespace Hide
open Function
variable {τ : Type}
abbrev Rel (τ : Type) := K τ Ref → Ref → Prop
mutual
def Res (S : Rel τ) : Tm τ → Ref → Prop
  | .w n, r => r = .w n
  | .atom i, r => S (.atom i) r
  | .h t a, r => ∃ rs, Ress S a rs ∧ S (.call t rs) r
def Ress (S : Rel τ) : List (Tm τ) → List Ref → Prop
  | [], rs => rs = []
  | x :: a, rs => ∃ r rs', rs = r :: rs' ∧ Res S x r ∧ Ress S a rs'
end
def KeyR (S : Rel τ) : Tm τ → K τ Ref → Prop
  | .w _, _ => False | .atom i, c => c = .atom i | .h t a, c => ∃ rs, Ress S a rs ∧ c = .call t rs
variable {S S' : Rel τ}
mutual
theorem Res.map {f : Ref → Ref} (hf : ∀ n, f (.w n) = .w n) (h : ∀ c r, S c r → S' (c.map f) (f r)) :
    ∀ (x : Tm τ) r, Res S x r → Res S' x (f r)
  | .w n, r, e => by simp only [Res] at e ⊢; rw [e, hf]
  | .atom i, r, e => h _ _ e
  | .h t a, r, e => by simp only [Res] at e ⊢; obtain ⟨rs, e1, e2⟩ := e; exact ⟨_, Ress.map hf h a rs e1, h _ _ e2⟩
theorem Ress.map {f : Ref → Ref} (hf : ∀ n, f (.w n) = .w n) (h : ∀ c r, S c r → S' (c.map f) (f r)) :
    ∀ (a : List (Tm τ)) rs, Ress S a rs → Ress S' a (rs.map f)
  | [], rs, e => by simp only [Ress] at e ⊢; simp [e]
  | x :: a, rs, e => by
    simp only [Ress] at e ⊢; obtain ⟨r, rs, rfl, e1, e2⟩ := e; exact ⟨_, _, rfl, Res.map hf h x r e1, Ress.map hf h a rs e2⟩
end
theorem KeyR.map {f : Ref → Ref} (hf : ∀ n, f (.w n) = .w n) (h : ∀ c r, S c r → S' (c.map f) (f r)) {x c}
    (e : KeyR S x c) : KeyR S' x (c.map f) := by
  cases x with
  | w => exact e
  | atom i => cases e; rfl
  | h t a => obtain ⟨rs, e, rfl⟩ := e; exact ⟨_, Ress.map hf h a rs e, rfl⟩
theorem idm (h : ∀ c r, S c r → S' c r) : ∀ c r, S c r → S' (c.map fun x => x) r := fun c r e => by rw [K.map_id']; exact h c r e
theorem Res.mono (h : ∀ c r, S c r → S' c r) {x r} (e : Res S x r) : Res S' x r := Res.map (f := fun x => x) (fun _ => rfl) (idm h) x r e
theorem Ress.mono (h : ∀ c r, S c r → S' c r) {x r} (e : Ress S x r) : Ress S' x r := by
  simpa using Ress.map (f := fun x => x) (fun _ => rfl) (idm h) x r e
theorem KeyR.mono (h : ∀ c r, S c r → S' c r) {x c} (e : KeyR S x c) : KeyR S' x c := by
  simpa only [K.map_id'] using KeyR.map (f := fun x => x) (fun _ => rfl) (idm h) e
theorem Res.key {x i} (e : Res S x (.s i)) : ∃ c, KeyR S x c ∧ S c (.s i) := by
  cases x with
  | w => simp [Res] at e
  | atom j => exact ⟨_, rfl, e⟩
  | h t a => simp only [Res] at e; obtain ⟨rs, e1, e2⟩ := e; exact ⟨_, ⟨rs, e1, rfl⟩, e2⟩
mutual
theorem Res.new {m} (h : ∀ c r, S' c r → S c r ∨ r = .s m) (h' : ∀ c r, S c r → .s m ∉ c.args) :
    ∀ (x : Tm τ) r, Res S' x r → Res S x r ∨ r = .s m
  | .w _, _, e => .inl e
  | .atom _, _, e => h _ _ e
  | .h t a, r, e => by
    simp only [Res] at e ⊢; obtain ⟨rs, e1, e2⟩ := e
    exact (h _ _ e2).imp_left fun e => ⟨rs, (Ress.new h h' a rs e1).resolve_right (h' (.call t rs) r e), e⟩
theorem Ress.new {m} (h : ∀ c r, S' c r → S c r ∨ r = .s m) (h' : ∀ c r, S c r → .s m ∉ c.args) :
    ∀ (a : List (Tm τ)) rs, Ress S' a rs → Ress S a rs ∨ .s m ∈ rs
  | [], _, e => .inl e
  | x :: a, rs, e => by
    simp only [Ress] at e ⊢; obtain ⟨r, rs, rfl, e1, e2⟩ := e
    rcases Res.new h h' x r e1 with g | g
    · exact (Ress.new h h' a rs e2).imp (fun g' => ⟨_, _, rfl, g, g'⟩) (List.mem_cons_of_mem _)
    · simp [g]
end
def Func (S : Rel τ) : Prop := ∀ c r r', S c r → S c r' → r = r'
mutual
theorem Res.func (h : Func S) : ∀ (x : Tm τ) r r', Res S x r → Res S x r' → r = r'
  | .w _, _, _, e, e' => e.trans e'.symm
  | .atom _, _, _, e, e' => h _ _ _ e e'
  | .h t a, r, r', e, e' => by
    simp only [Res] at e e'; obtain ⟨rs, e1, e2⟩ := e; obtain ⟨rs', e3, e4⟩ := e'
    cases Ress.func h a _ _ e1 e3; exact h _ _ _ e2 e4
theorem Ress.func (h : Func S) : ∀ (a : List (Tm τ)) r r', Ress S a r → Ress S a r' → r = r'
  | [], _, _, e, e' => e.trans e'.symm
  | x :: a, _, _, e, e' => by
    simp only [Ress] at e e'; obtain ⟨_, _, rfl, e1, e2⟩ := e; obtain ⟨_, _, rfl, e3, e4⟩ := e'
    rw [Res.func h x _ _ e1 e3, Ress.func h a _ _ e2 e4]
end
mutual
def nO (wd : Tm τ → Option Nat) : Tm τ → Tm τ
  | .w n => .w n
  | .atom i => match wd (.atom i) with | some v => .w v | none => .atom i
  | .h t a => match wd (.h t a) with | some v => .w v | none => .h t (nOs wd a)
def nOs (wd : Tm τ → Option Nat) : List (Tm τ) → List (Tm τ)
  | [] => [] | x :: a => nO wd x :: nOs wd a
end
theorem nOs_eq (wd : Tm τ → Option Nat) : ∀ a, nOs wd a = a.map (nO wd)
  | [] => rfl | x :: a => by simp [nOs, nOs_eq wd a]
open Classical in
noncomputable def pickW (p : Nat → Prop) : Option Nat := if h : ∃ v, p v then some h.choose else none
noncomputable def nOf (S : Rel τ) : Tm τ → Tm τ := nO fun x => pickW fun v => Res S x (.w v)
theorem pickW_some (h : Func S) {x v} : pickW (fun v => Res S x (.w v)) = some v ↔ Res S x (.w v) := by
  unfold pickW; split
  · rename_i g; have := g.choose_spec
    exact ⟨fun e => by cases e; exact this, fun e => by have := Res.func h x _ _ this e; simpa using this⟩
  · rename_i g; exact ⟨nofun, fun e => absurd ⟨v, e⟩ g⟩
theorem n_w (h : Func S) {x v} : nOf S x = .w v ↔ Res S x (.w v) := by
  cases x with
  | w n => simp [nOf, nO, Res, eq_comm]
  | atom i => rw [← pickW_some h]; simp only [nOf, nO]; split <;> simp [*]
  | h t a => rw [← pickW_some h]; simp only [nOf, nO]; split <;> simp [*]
theorem n_cases (S : Rel τ) (x : Tm τ) : (∃ v, nOf S x = .w v) ∨ (∃ i, x = .atom i ∧ nOf S x = .atom i) ∨
    ∃ t a, x = .h t a ∧ nOf S x = .h t (a.map (nOf S)) := by
  cases x with
  | w n => exact .inl ⟨n, rfl⟩
  | atom i => simp only [nOf, nO]; split <;> simp
  | h t a => simp only [nOf, nO, nOs_eq]; split <;> simp
mutual
theorem k1 (h : Func S) : ∀ (x y : Tm τ) r, nOf S x = nOf S y → Res S x r → Res S y r
  | .w n, y, r, e, g => by cases g; exact (n_w h).1 e.symm
  | .atom i, y, r, e, g => by
    rcases n_cases S (.atom i) with ⟨v, a⟩ | ⟨j, _, a⟩ | ⟨_, _, ⟨⟩, _⟩
    · rw [Res.func h _ _ _ g ((n_w h).1 a)]; exact (n_w h).1 (e ▸ a)
    · rename_i q; cases q
      rcases n_cases S y with ⟨v, b⟩ | ⟨j, rfl, b⟩ | ⟨_, _, _, b⟩ <;> rw [a, b] at e <;> cases e; exact g
  | .h t l, y, r, e, g => by
    rcases n_cases S (.h t l) with ⟨v, a⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, _, q, a⟩
    · rw [Res.func h _ _ _ g ((n_w h).1 a)]; exact (n_w h).1 (e ▸ a)
    · cases q
      rcases n_cases S y with ⟨v, b⟩ | ⟨j, rfl, b⟩ | ⟨t', l', rfl, b⟩ <;> rw [a, b] at e
      · cases e
      · cases e
      · simp only [Tm.h.injEq] at e; obtain ⟨rfl, e⟩ := e
        simp only [Res] at g ⊢; obtain ⟨rs, g1, g2⟩ := g; exact ⟨rs, k1s h l l' rs e g1, g2⟩
theorem k1s (h : Func S) : ∀ (a b : List (Tm τ)) rs, a.map (nOf S) = b.map (nOf S) → Ress S a rs → Ress S b rs
  | [], [], _, _, g => g
  | [], _ :: _, _, e, _ => by simp at e
  | _ :: _, [], _, e, _ => by simp at e
  | x :: a, y :: b, rs, e, g => by
    simp only [Ress, List.map_cons, List.cons.injEq] at e g ⊢; obtain ⟨r, rs, rfl, g1, g2⟩ := g
    exact ⟨r, rs, rfl, k1 h x y r e.1 g1, k1s h a b rs e.2 g2⟩
end
def Uniq (S : Rel τ) : Prop := ∀ c c' i, S c (.s i) → S c' (.s i) → c = c'
theorem n_sec (h : Func S) {x i} (g : Res S x (.s i)) (v) : nOf S x ≠ .w v := fun e => by
  cases Res.func h _ _ _ g ((n_w h).1 e)
theorem n_h (S : Rel τ) {t a} (g : ∀ v, nOf S (.h t a) ≠ .w v) : nOf S (.h t a) = .h t (a.map (nOf S)) := by
  rcases n_cases S (.h t a) with ⟨v, a⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, _, q, a⟩
  exact absurd a (g v); cases q; exact a
mutual
theorem k2 (h : Func S) (u : Uniq S) : ∀ (x y : Tm τ) r, Res S x r → Res S y r → nOf S x = nOf S y
  | _, _, .w _, g, g' => ((n_w h).2 g).trans ((n_w h).2 g').symm
  | .w _, _, .s _, g, _ => by simp [Res] at g
  | _, .w _, .s _, _, g => by simp [Res] at g
  | .atom _, .atom _, .s _, g, g' => by cases u _ _ _ g g'; rfl
  | .atom _, .h _ _, .s _, g, g' => by simp only [Res] at g g'; obtain ⟨_, _, g'⟩ := g'; cases u _ _ _ g g'
  | .h _ _, .atom _, .s _, g, g' => by simp only [Res] at g g'; obtain ⟨_, _, g⟩ := g; cases u _ _ _ g g'
  | .h t a, .h t' a', .s i, g, g' => by
    rw [n_h S (n_sec h g), n_h S (n_sec h g')]
    simp only [Res] at g g'; obtain ⟨_, g1, g⟩ := g; obtain ⟨_, g2, g'⟩ := g'
    cases u _ _ _ g g'; rw [k2s h u a a' _ g1 g2]
theorem k2s (h : Func S) (u : Uniq S) : ∀ (a b : List (Tm τ)) rs, Ress S a rs → Ress S b rs → a.map (nOf S) = b.map (nOf S)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, g, g' => by simp only [Ress] at g g'; obtain ⟨_, _, rfl, _⟩ := g'; cases g
  | _ :: _, [], _, g, g' => by simp only [Ress] at g g'; obtain ⟨_, _, rfl, _⟩ := g; cases g'
  | x :: a, y :: b, rs, g, g' => by
    simp only [Ress] at g g'; obtain ⟨r, rs, rfl, g1, g2⟩ := g; obtain ⟨_, _, ⟨⟩, g3, g4⟩ := g'
    simp only [List.map_cons, k2 h u x y r g1 g3, k2s h u a b rs g2 g4]
end
theorem ress_w (S : Rel τ) : ∀ vs : List Nat, Ress S (vs.map .w) (vs.map .w)
  | [] => rfl | _ :: vs => ⟨_, _, rfl, rfl, ress_w S vs⟩
theorem map_n_w (S : Rel τ) (vs : List Nat) : (vs.map Tm.w).map (nOf S) = vs.map .w := by
  simp [nOf, nO]
end Hide
