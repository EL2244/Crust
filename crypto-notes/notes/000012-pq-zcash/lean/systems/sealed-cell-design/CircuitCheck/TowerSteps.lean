import CircuitCheck.Step
import SealedCellSteps.Tower
/-! The checkers for the applications of the tower's steps: what they export lies in Tw if their children's roots do. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace SealedCell.Check
open TowerField RowChecker Leaf Cell ClearedLeafRows Recursion
variable [X : Ctx] {P : Cell.Par} {Vf : Dg → Dg → (Nat → K) → Prop} {H : Wv → (Qy → Prop) → (Dg → Prop) → Prop}
/-- a digest that lies in Tw under the hypothesis H on the children, given the hash inputs q -/
structure Fact (P : Cell.Par) (Vf) (H : Wv → (Qy → Prop) → (Dg → Prop) → Prop) where
  d : D Kv
  q : Wv → List Qy
  h : ∀ w, V w → ∀ Q A, All Q (q w) → H w Q A → Tw (real P Vf) Q A (d.e w)
def Fact.zero : Fact P Vf H := ⟨cd Z, fun _ => [], fun _ _ _ _ _ _ => e_cd .. ▸ .zero⟩
instance : Inhabited (Fact P Vf H) := ⟨.zero⟩
omit X in theorem all_app {Q : Qy → Prop} {a b} : All Q (a ++ b) ↔ All Q a ∧ All Q b := List.forall_mem_append
def sn (a b : Fact P Vf H) : M (Fact P Vf H) := do
  let ⟨y, h⟩ ← Cell.HG P "st" (a.d.l ++ b.d.l)
  pure ⟨y, fun w => [snQ (a.d.e w) (b.d.e w)] ++ (a.q w ++ b.q w), fun w hw Q A q g => by
    simp only [all_app] at q; rw [h w hw, ev_app, ev_l, ev_l]; exact .sn (a.h w hw Q A q.2.1 g) (b.h w hw Q A q.2.2 g) (q.1 _ (by simp))⟩
def either (a b : Fact P Vf H) : M (Fact P Vf H) := fun s => (do
  let c ← bit; let ⟨y, h⟩ ← seld c a.d b.d
  pure ⟨y, fun w => if c.b w then b.q w else a.q w, fun w hw Q A q g => by
    rw [h w hw]; split at q <;> simp only [*, if_true, if_false, Bool.false_eq_true]
    exacts [b.h w hw Q A q g, a.h w hw Q A q g]⟩ : M _) s
def level : List (Fact P Vf H) → M (List (Fact P Vf H))
  | a :: b :: l => do
    let c ← bit; let j ← sn a b; let ⟨y, h⟩ ← seld c a.d j.d
    let t ← level l
    pure (⟨y, fun w => if c.b w then j.q w else a.q w, fun w hw Q A q g => by
      rw [h w hw]; split at q <;> simp only [*, if_true, if_false, Bool.false_eq_true]
      exacts [j.h w hw Q A q g, a.h w hw Q A q g]⟩ :: t)
  | l => pure l
def tree (l : List (Fact P Vf H)) : M (Fact P Vf H) := do
  let l ← (List.range l.length.log2).foldlM (fun l _ => level l) l; pure (l.headD default)
def within {α} (m : Marks) (k : Nat) (f : M α) : M α := do jump m k; let a ← f; jump m (k + 1); pure a
/-- the two halves of a root -/
def halves (x : Fact P Vf H) : M (Fact P Vf H × Fact P Vf H) := do
  let l ← nd; let r ← nd; let ⟨y, h⟩ ← Cell.HG P "st" (l.l ++ r.l); let ⟨e⟩ ← eqd y x.d
  have key : ∀ w, V w → x.d.e w = SealedCell.ev (real P Vf) (snQ (l.e w) (r.e w)) := fun w hw => by rw [← e w hw, h w hw, ev_app, ev_l, ev_l]; rfl
  let q := fun w => [snQ (l.e w) (r.e w)] ++ x.q w
  pure (⟨l, q, fun w hw Q A a g => .left (key w hw ▸ x.h w hw Q A (all_app.1 a).2 g) (a _ (by simp [q]))⟩,
    ⟨r, q, fun w hw Q A a g => .right (key w hw ▸ x.h w hw Q A (all_app.1 a).2 g) (a _ (by simp [q]))⟩)
/-- a node above v -/
structure Above (P : Cell.Par) (Vf) (v : D Kv) where
  d : D Kv
  q : Wv → List Qy
  h : ∀ w, V w → ∀ Q A, All Q (q w) → Tw (real P Vf) Q A (d.e w) → Tw (real P Vf) Q A (v.e w)
def Above.self (v : D Kv) : Above P Vf v := ⟨v, fun _ => [], fun _ _ _ _ _ h => h⟩
def climbUp (v : D Kv) : Nat → M (Array (Above P Vf v))
  | 0 => pure #[.self v]
  | n+1 => do
    let a ← climbUp v n; let x := a.back?.getD (.self v); let ⟨y, h⟩ ← binG P "st" x.d
    pure (a.push ⟨y.2.2, fun w => [if y.1.b w then snQ (y.2.1 w) (x.d.e w) else snQ (x.d.e w) (y.2.1 w)] ++ x.q w, fun w hw Q A q t => by
      refine x.h w hw Q A (all_app.1 q).2 ?_
      have q := (all_app.1 q).1 _ List.mem_cons_self; rw [h w hw] at t; revert q t; cases y.1.b w <;> intro t q
      exacts [.left t q, .right t q]⟩)
def pairs (s p : Nat → Kv) (lo n : Nat) : List (Kv × Kv) := (List.range' lo n).map fun i => (s i, p i)
omit X in theorem dot_hot {s p : Nat → Kv} {n j w} (h : Hot s n j w) : ∀ k lo, lo + k ≤ n → Leaf.dot w (pairs s p lo k) = if lo ≤ j ∧ j < lo + k then (p j).e w else 0
  | 0, _, _ => by rw [if_neg (by omega)]; rfl
  | k+1, lo, a => by
    have := dot_hot (p := p) h k (lo + 1) (by omega)
    simp only [pairs, List.range'_succ, List.map_cons, Leaf.dot] at *; rw [this, h.2 lo (by omega)]
    by_cases c : lo = j
    · simp [c]
    · have : (lo ≤ j ∧ j < lo + (k + 1)) ↔ (lo + 1 ≤ j ∧ j < lo + 1 + k) := by omega
      simp [c, this]
/-- three sums of products, eight products to a row -/
def dot3 (s : Nat → Kv) (n : Nat) (p q r : Nat → Kv) : G F3 fun o w => ∀ j, Hot s n j w → o.1.e w = (p j).e w ∧ o.2.1.e w = (q j).e w ∧ o.2.2.e w = (r j).e w := do
  let ⟨o, h⟩ ← fold (fun k (o : F3) w => ∀ j, Hot s n j w → o.1.e w = (if j < 8 * k then (p j).e w else 0) ∧ o.2.1.e w = (if j < 8 * k then (q j).e w else 0) ∧
      o.2.2.e w = (if j < 8 * k then (r j).e w else 0)) (ck 0, ck 0, ck 0) (fun k c =>
    if hk : 8 * k < n then do
      let a ← nw; let b ← nw; let d ← nw; let m := min 8 (n - 8 * k)
      let ⟨x⟩ ← req (pairs s p (8 * k) m) (a ^^^ c.1); let ⟨y⟩ ← req (pairs s q (8 * k) m) (b ^^^ c.2.1); let ⟨z⟩ ← req (pairs s r (8 * k) m) (d ^^^ c.2.2)
      pure ⟨(a, b, d), fun w hw ih j g => by
        have key : ∀ (f : Nat → Kv) (a c : Kv), Leaf.dot w (pairs s f (8 * k) m) = (a ^^^ c).e w → c.e w = (if j < 8 * k then (f j).e w else 0) →
            a.e w = if j < 8 * (k + 1) then (f j).e w else 0 := fun f a c u v => by
          rw [dot_hot g _ _ (by omega), e_xor, v] at u; have := g.1
          by_cases c1 : j < 8 * k
          · rw [if_neg (by omega), if_pos c1] at u; rw [if_pos (by omega)]; exact xz.1 u.symm
          · rw [if_neg c1] at u; simp only [BitVec.ofNat_eq_ofNat, BitVec.xor_zero] at u; rw [← u]; congr 1; apply propext; omega
        exact ⟨key p a _ (x w hw) (ih j g).1, key q b _ (y w hw) (ih j g).2.1, key r d _ (z w hw) (ih j g).2.2⟩⟩
    else throw "dot") ((n + 7) / 8)
  pure ⟨o, by sp; intro j g; have := h (fun _ _ => by simp) j g; have c : j < 8 * ((n + 7) / 8) := by have := g.1; omega
              simpa only [c, if_true] using this⟩
/-- a value that lies at most n levels below u -/
def under (n : Nat) (u : Fact P Vf H) : M (Fact P Vf H) := do
  let v ← nd; let a ← climbUp (P := P) (Vf := Vf) v n; let pt := fun i => a.getD i (.self v)
  let ⟨s, hs⟩ ← oneHot (n + 1)
  let ⟨x, hx⟩ ← dot3 s (n + 1) (fun i => (pt i).d.a) (fun i => (pt i).d.b) (fun i => (pt i).d.c)
  let ⟨y, hy⟩ ← dot3 s (n + 1) (fun i => (pt i).d.d) (fun _ => ck 0) (fun _ => ck 0)
  let ⟨e⟩ ← eqd ⟨x.1, x.2.1, x.2.2, y.1⟩ u.d; let _ ← eqk y.2.1 (ck 0); let _ ← eqk y.2.2 (ck 0)
  pure ⟨v, fun w => (List.range (n + 1)).flatMap (fun i => (pt i).q w) ++ u.q w, fun w hw Q A q g => by
    obtain ⟨j, hj⟩ := hs w hw; have e := e w hw; have a := hx w hw j hj; have b := hy w hw j hj
    refine (pt j).h w hw Q A (fun z hz => (all_app.1 q).1 z (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj.1, hz⟩)) ?_
    have : (pt j).d.e w = u.d.e w := by rw [← e]; simp only [D.e, a, b]
    exact this ▸ u.h w hw Q A (all_app.1 q).2 g⟩
inductive Kind | first (authority : Bool) | zip | canon (values climb : Nat) | pass
/-- child i sits in a slot for authority proofs -/
def Kind.au : Kind → Nat → Bool
  | .first true, i => i % 2 = 1
  | _, _ => false
def Kids (P : Cell.Par) (Vf : Dg → Dg → (Nat → K) → Prop) (k : Kind) (n : Nat) (r : Nat → Dg) (Q : Qy → Prop) (A : Dg → Prop) : Prop := ∀ i < n, if k.au i then A (r i) else Tw (real P Vf) Q A (r i)
/-- n children; the marks from 2n on enclose the application's parts in copies -/
def towerM (k : Kind) (n : Nat) (m : Marks) (r : Nat → D Kv) : M (Fact P Vf fun w => Kids P Vf k n fun i => (r i).e w) := do
  let kid (i : Nat) : Fact P Vf fun w => Kids P Vf k n fun i => (r i).e w :=
    if h : i < n ∧ k.au i = false then ⟨r i, fun _ => [], fun w _ Q A _ g => by simpa [h.2] using g i h.1⟩ else .zero
  let all := (List.range n).map kid
  match k with
  | .first false => do let v ← tree all; sn v .zero
  | .first true => do
    let a ← (List.range (n / 2)).mapM fun i => within m (2 * n + 2 * i) do
      if h : 2 * i + 1 < n ∧ k.au (2 * i + 1) then
        let ⟨y, hy⟩ ← Cell.HG P "st" ([ck 5] ++ (r (2 * i + 1)).l)
        pure ⟨y, fun w => [auQ ((r (2 * i + 1)).e w)], fun w hw Q A q g => by
          rw [hy w hw, ev_app, ev_l, ev_cons, ev_nil, e_ck]; exact .au (by simpa [h.2] using g _ h.1) (q _ (by simp))⟩
      else throw "slot"
    let v ← tree ((List.range (n / 2)).map fun i => kid (2 * i)); let a ← tree a; sn v a
  | .zip => do
    let h ← (List.range n).mapM fun i => within m (2 * n + 2 * i) (halves (kid i))
    let v ← tree (h.map (·.1)); let a ← tree (h.map (·.2)); sn v a
  | .canon values climb => do
    let j ← tree all; let u ← nd; let ⟨e⟩ ← eqd u j.d
    let u : Fact P Vf _ := ⟨u, j.q, fun w hw Q A q g => e w hw ▸ j.h w hw Q A q g⟩
    let t ← (List.range n).mapM fun i => within m (2 * n + 2 * i) do tree (← (List.range (values / n)).mapM fun _ => under climb u)
    let t ← tree t; let lone ← sn t .zero; either t lone
  | .pass => pure (kid 0)
def towerG (k : Kind) (n : Nat) (m : Marks) (r : Nat → D Kv) : G (D Kv × (Wv → List Qy)) fun o w =>
    ∀ Q A, All Q (o.2 w) → Kids P Vf k n (fun i => (r i).e w) Q A → Tw (real P Vf) Q A (o.1.e w) := do
  let f ← towerM k n m r; pure ⟨(f.d, f.q), f.h⟩
end SealedCell.Check
