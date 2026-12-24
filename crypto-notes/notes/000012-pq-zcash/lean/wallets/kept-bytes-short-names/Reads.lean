/- Withheld receipts and running totals of capped payments (the collateral of Section D), and the tree of Theorem 11(b), whose cells act as switches. -/
namespace SwitchTreeCores
-- Receipts read: (value, isFalse). Those credited are at most θ, those withheld at least θ.
def tot : List (Nat × Bool) → Nat | [] => 0 | (v,_)::l => v + tot l
def tru : List (Nat × Bool) → Nat | [] => 0 | (v,false)::l => v + tru l | (_,true)::l => tru l
def nf : List (Nat × Bool) → Nat | [] => 0 | (_,false)::l => nf l | (_,true)::l => nf l + 1
theorem cr_le (θ : Nat) (l : List (Nat × Bool)) (h : ∀ x ∈ l, x.1 ≤ θ) : tot l ≤ tru l + θ * nf l := by
  induction l with
  | nil => simp [tot]
  | cons x l ih =>
    have h1 := h x (by simp); have h2 := ih (fun y hy => h y (by simp [hy]))
    rcases x with ⟨v, _ | _⟩ <;> simp only [tot, tru, nf, Nat.mul_add] at * <;> omega
theorem wh_ge (θ : Nat) (l : List (Nat × Bool)) (h : ∀ x ∈ l, θ ≤ x.1) : θ * l.length ≤ tru l + θ * nf l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (by simp); have h2 := ih (fun y hy => h y (by simp [hy]))
    rcases x with ⟨v, _ | _⟩ <;> simp only [tru, nf, List.length_cons, Nat.mul_add] at * <;> omega
theorem trim (θ : Nat) (cr wh : List (Nat × Bool)) (hc : ∀ x ∈ cr, x.1 ≤ θ) (hw : ∀ x ∈ wh, θ ≤ x.1)
    (hm : nf cr + nf wh ≤ wh.length) : tot cr ≤ tru cr + tru wh := by
  have a := cr_le θ cr hc; have b := wh_ge θ wh hw
  have c := Nat.mul_le_mul_left θ hm
  rw [Nat.mul_add] at c; omega
-- Running totals: link x means cells x and x+1 are read and 0 <= step <= D; the true cells are 0..js
structure Chan (D : Nat) where
  val : Nat → Nat
  link : Nat → Prop
  js : Nat
  step : ∀ x, link x → val x ≤ val (x+1) ∧ val (x+1) ≤ val x + D
  gen : ∀ x, x < js → link x
def Win {D} (c : Chan D) (i j : Nat) : Prop := i ≤ c.js ∧ ∀ x, i ≤ x → x < j → c.link x
theorem all_links {D} (c : Chan D) {i j} (w : Win c i j) : ∀ x, x < j → c.link x := by
  intro x hx
  by_cases h : x < c.js
  · exact c.gen x h
  · exact w.2 x (by have := w.1; omega) hx
theorem run {D} (c : Chan D) (a n : Nat) (h : ∀ x, x < a + n → c.link x) :
    c.val a ≤ c.val (a+n) ∧ c.val (a+n) ≤ c.val a + n * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have i := ih (fun x hx => h x (by omega)); have s := c.step (a+n) (h _ (by omega))
    rw [← Nat.add_assoc, Nat.succ_mul]; omega
theorem excess {D} (c : Chan D) {i j} (w : Win c i j) : c.val j ≤ c.val c.js + (j - c.js) * D := by
  by_cases h : c.js ≤ j
  · have r := run c c.js (j - c.js) (fun x hx => all_links c w x (by omega))
    have e : c.js + (j - c.js) = j := by omega
    rw [e] at r; exact r.2
  · have r := run c j (c.js - j) (fun x hx => c.gen x (by omega))
    have e : j + (c.js - j) = c.js := by omega
    rw [e] at r; have := r.1; omega
-- Switch tree with arbitrary cell contents
inductive Tr | leaf | node (s : Bool) (l r : Tr)
def size : Tr → Nat | .leaf => 1 | .node _ l r => size l + size r
def g : Tr → Nat | .leaf => 0 | .node false l _ => g l | .node true l r => size l + g r
inductive Lo : Tr → Nat → Prop
  | leaf : Lo .leaf 0
  | left {s l r y} : Lo l y → Lo (.node s l r) y
  | right {l r y} : Lo r y → Lo (.node true l r) (size l + y)
inductive Up : Tr → Nat → Prop
  | leaf : Up .leaf 0
  | left {l r y} : Up l y → Up (.node false l r) y
  | right {s l r y} : Up r y → Up (.node s l r) (size l + y)
theorem g_lt (t : Tr) : g t < size t := by
  induction t with
  | leaf => simp [g, size]
  | node s l r a b => cases s <;> simp only [g, size] <;> omega
theorem lo_le {t y} (h : Lo t y) : y ≤ g t := by
  induction h with
  | leaf => simp [g]
  | @left s l r y _ ih => have := g_lt l; cases s <;> simp only [g] <;> omega
  | right _ ih => simp only [g]; omega
theorem le_up {t y} (h : Up t y) : g t ≤ y := by
  induction h with
  | leaf => simp [g]
  | left _ ih => simp only [g]; omega
  | @right s l r y _ ih => have := g_lt l; cases s <;> simp only [g] <;> omega
-- the switch tree has C(a+b,a) leaves, at most a right and b left turns
def ch : Nat → Nat → Nat | _, 0 => 1 | 0, _+1 => 0 | n+1, k+1 => ch n k + ch n (k+1)
inductive Sh : Nat → Nat → Tr → Prop
  | a0 {b} : Sh 0 b .leaf
  | b0 {a} : Sh a 0 .leaf
  | nd {a b s l r} : Sh (a+1) b l → Sh a (b+1) r → Sh (a+1) (b+1) (.node s l r)
theorem ch_gt : ∀ n k, n < k → ch n k = 0
  | _, 0, h => by omega
  | 0, _+1, _ => by simp [ch]
  | n+1, k+1, h => by simp [ch, ch_gt n k (by omega), ch_gt n (k+1) (by omega)]
theorem ch_self : ∀ n, ch n n = 1
  | 0 => by simp [ch]
  | n+1 => by simp [ch, ch_self n, ch_gt n (n+1) (by omega)]
def rt : Tr → Nat | .leaf => 0 | .node _ l r => max (rt l) (rt r + 1)
def lt : Tr → Nat | .leaf => 0 | .node _ l r => max (lt l + 1) (lt r)
theorem pascal {a b t} (h : Sh a b t) : size t = ch (a+b) a ∧ rt t ≤ a ∧ lt t ≤ b := by
  induction h with
  | a0 => simp [size, ch, rt, lt]
  | b0 => simp [size, ch_self, rt, lt]
  | @nd a b s l r _ _ i1 i2 =>
    have e1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
    have e2 : a + 1 + b = a + b + 1 := by omega
    have e3 : a + (b + 1) = a + b + 1 := by omega
    rw [e2] at i1; rw [e3] at i2; rw [e1]
    have p : ch (a + b + 1 + 1) (a + 1) = ch (a + b + 1) a + ch (a + b + 1) (a + 1) := by rw [ch]
    rw [p]
    simp only [size, rt, lt]; omega
#print axioms pascal
#print axioms trim
#print axioms excess
#print axioms g_lt
#print axioms lo_le
#print axioms le_up
end SwitchTreeCores
