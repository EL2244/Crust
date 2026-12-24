import Vrf.Core.Statement.Work
/-! # The sample lemma: quadratically many samples

An oracle holds an independent sample of `ν` at each point of `X`. The attacker `B` reads it in superposition or classically, beside
oracles and messages `G` below. `simulator` is a circuit that holds `r` classical samples and reads no such oracle. Its own steps
only move registers, compare them, or read the sample that one holds. Queries are counted, and gates are not.

A register holds the number of a sample. The cache is written with one place for each point, and `n` of the places for points
and spare cells are filled at any time (`Cached`), so a circuit keeps it as a sorted list of `n` cells. -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Common Quantum Quantum.Unrolled Matrix Finset
variable {I G X Y α β : Type} {RG : G → Type} {S : Regs} {n m r : ℕ}

/-- The calls below, and the oracle of samples. -/
abbrev Both (RG : G → Type) (X Y : Type) : G ⊕ X → Type := Two RG fun _ : X => Y
/-- Independent samples. -/
def iid (J : Type) [Fintype J] [Fintype Y] (ν : PMF Y) : PMF (J → Y) := .ofFintype (fun s => ∏ j, ν (s j)) (by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_eq_one fun _ _ => (tsum_fintype _).symm.trans ν.tsum_coe)

/-! ## What the attacker may do -/
/-- The point whose sample a routine reads first. -/
def point : Prog (G ⊕ X) (Both RG X Y) β → Option X | .ask (.inr x) _ => some x | _ => none
/-- A routine reads at most one sample, and then makes at most `k` calls of oracles below, which may depend on it. -/
def Lead (a : G → Bool) (k : ℕ) : Prog (G ⊕ X) (Both RG X Y) β → Prop
  | .ask (.inr _) f => ∀ y, Law.Plain (Sum.elim a fun _ => false) (f y) k
  | f => Law.Plain (Sum.elim a fun _ => false) f k
/-- The slots of a layer that count: none if no routine reads a sample. -/
def readers (l : Finset (Fin S.K)) (f : S.X → Prog (G ⊕ X) (Both RG X Y) S.V) : Finset (Fin S.K) :=
  if ∃ x, (point (f x)).isSome then l else ∅
/-- On each branch, at most `n` slots and classical calls read a sample. -/
def Reads : Tree S (G ⊕ X) (Both RG X Y) α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Reads (k b) n
  | .ask x k, n => x.isRight.toNat ≤ n ∧ ∀ y, Reads (k y) (n - x.isRight.toNat)
  | .act _ _ k, n => ∀ o, Reads (k o) n
  | .layer l f k, n => #(readers l f) ≤ n ∧ Reads k (n - #(readers l f))

/-! ## The simulator -/
/-- One place for each point, a stack of `n` spare cells, and `m` copies for each of `2 n` tests. -/
abbrev Place (X : Type) (n m : ℕ) := (X ⊕ Fin n) ⊕ Fin (2 * n) × Fin m
variable [Fintype X]
/-- Of the place of `x` and the top of the stack: the one that is filled (the cell), and the other. Which is filled is the flag. -/
def ends (full : Place X n m → Bool) (x : X) : Option (Place X n m × Place X n m) :=
  if h : #{x' | x' ≠ x ∧ full (.inl (.inl x'))} < n ∧ ∀ c, full (.inr c) then
    let a := .inl (.inl x); let b := .inl (.inr ⟨_, h.1⟩)
    if full a ∧ ¬full b then some (a, b) else if full b ∧ ¬full a then some (b, a) else none
  else none
/-- Flips the flag: moves the cell between the place of `x` and the stack. -/
def flip (full : Place X n m → Bool) (x : X) : Equiv.Perm (Place X n m) := (ends full x).elim 1 fun e => .swap e.1 e.2
/-- Swaps the cell with copy number `i` of test `t`, where 0 means itself. -/
def trade (t : Fin (2 * n)) (i : Fin (m + 1)) (full : Place X n m → Bool) (x : X) : Equiv.Perm (Place X n m) :=
  (ends full x).elim 1 fun e => .swap e.1 (i.cases e.1 fun j => .inr (t, j))
/-- Each slot's input gets room for the number of a sample, and the memory gets the places. -/
abbrev regs (S : Regs) (X : Type) [Fintype X] (n m r : ℕ) : Regs :=
  { X := S.X × Option (Fin r), V := S.V, W := S.W × (Place X n m → Option (Fin r)), K := S.K }
def split : (regs S X n m r).Basis ≃ S.Basis × (Fin S.K → Option (Fin r)) × (Place X n m → Option (Fin r)) where
  toFun z := ((fun i => (z.1 i).1, z.2.1, z.2.2.1), fun i => (z.1 i).2, z.2.2.2)
  invFun y := (fun i => (y.1.1 i, y.2.1 i), y.1.2.1, y.1.2.2, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
/-- Moves the contents of places by `τ`, at the point that `p` reads from the inputs. -/
def move (p : (Fin S.K → S.X) → Option X) (τ : (Place X n m → Bool) → X → Equiv.Perm (Place X n m))
    (z : (regs S X n m r).Basis) : (regs S X n m r).Basis :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2 ∘ ⇑((p fun i => (z.1 i).1).elim 1 (τ fun c => (z.2.2.2 c).isSome)))
/-- **Test number `t`.** An index is uniform on `0, …, m`. Swap the cell with that copy, flip the flag if the index is still uniform,
swap back, and measure the index. -/
def test (t : ℕ) (p : (Fin S.K → S.X) → Option X) (k : Tree (regs S X n m r) G RG α) : Tree (regs S X n m r) G RG α :=
  if h : t < 2 * n then .act m (fun i => ((√(m + 1) : ℝ) : ℂ)⁻¹ • (1 + pull (move p (trade ⟨t, h⟩ i)) * (pull (move p flip) - 1) *
    ((m + 1 : ℂ)⁻¹ • ∑ j, pull (move p (trade ⟨t, h⟩ j))))) fun _ => k else k
def tests : List ((Fin S.K → S.X) → Option X) → ℕ → Tree (regs S X n m r) G RG α → Tree (regs S X n m r) G RG α
  | [], _, k => k
  | p :: L, t, k => test t p (tests L (t + 1) k)
section
variable (l : Finset (Fin S.K)) (f : S.X → Prog (G ⊕ X) (Both RG X Y) S.V)
/-- One test for each slot, at the point that it reads unless an earlier slot reads the same. -/
def firsts : List ((Fin S.K → S.X) → Option X) := (readers l f).toList.map fun i xs =>
  if ∃ j ∈ l, j < i ∧ point (f (xs j)) = point (f (xs i)) then none else point (f (xs i))
/-- Copies into each slot the number at the place of its point, or erases it again. -/
def load (z : (regs S X n m r).Basis) : (regs S X n m r).Basis :=
  (fun i => ((z.1 i).1, Equiv.swap none (if i ∈ l then (point (f (z.1 i).1)).bind fun x => z.2.2.2 (.inl (.inl x)) else none) (z.1 i).2), z.2)
end
/-- The routine on a given sample. With none it adds nothing. -/
def feed [Zero β] (y : Option Y) : Prog (G ⊕ X) (Both RG X Y) β → Prog G RG β
  | .ret b => .ret b
  | .draw p k => .draw p fun b => feed y (k b)
  | .ask (.inl g) k => .ask g fun u => feed y (k u)
  | .ask (.inr _) k => match y with | some v => feed y (k v) | none => .ret 0
variable [Fintype Y]
def outcome (o : Fin (Fintype.card Y + 1)) : Option Y := (finSuccEquiv _ o).map (Fintype.equivFin Y).symm
/-- The attacker's own steps, with tests before and after each reading of samples. `t` is the number of tests so far. A classical
call measures the sample at the place of its point, and the run stops with `b` if that place is empty. -/
def pool (s : Fin r → Y) (b : α) : Tree S (G ⊕ X) (Both RG X Y) α → ℕ → Tree (regs S X n m r) G RG α
  | .ret a, _ => .ret a
  | .draw p k, t => .draw p fun c => pool s b (k c) t
  | .ask (.inl g) k, t => .ask g fun u => pool s b (k u) t
  | .ask (.inr x) k, t => test t (fun _ => some x) (.act _
      (fun o => diagonal fun z => if (z.2.2.2 (.inl (.inl x))).map s = outcome o then 1 else 0) fun o =>
      (outcome o).elim (.ret b) fun y => if y ∈ Set.range s then test (t + 1) (fun _ => some x) (pool s b (k y) (t + 2)) else .ret b)
  | .act j op k, t => .act j (fun o => widen split (op o)) fun o => pool s b (k o) t
  | .layer l f k, t => tests (firsts l f) t (step (load l f) (.layer l (fun x => feed (x.2.map s) (f x.1))
      (step (load l f) (tests (firsts l f) (t + #(readers l f)) (pool s b k (t + 2 * #(readers l f)))))))
/-- Spare cells and copies hold distinct numbers, and no point has a cell. -/
def fresh (X : Type) [Fintype X] (n m r : ℕ) : Finset (Place X n m → Option (Fin r)) :=
  {κ | (∀ c, κ c = none ↔ ∃ x, c = .inl (.inl x)) ∧ ∀ c c', κ c = κ c' → κ c = none ∨ c = c'}
/-- **The simulator** for `n` readings with `m` copies a test. It gets `r` samples, and starts in
the uniform superposition of all orders. -/
def simulator (B : Attacker I (G ⊕ X) (Both RG X Y) α) (n m r : ℕ) (b : α) : Attacker (I × (Fin r → Y)) G RG α :=
  ⟨regs B.S X n m r, fun z => if (∀ i, (z.1 i).2 = none) ∧ z.2.2.2 ∈ fresh X n m r then B.start (split z).1 / (√(#(fresh X n m r)) : ℝ) else 0,
    fun i => pool i.2 b (B.tree i.1) 0⟩

/-! ## Claims -/
/-- A claim on each attacker with `q` slots in `d` layers, `h` classical calls that `c` marks below, and `n` readings of samples. -/
def Each (P : {I G X Y α : Type} → {RG : G → Type} → [Fintype X] → [Fintype Y] → Attacker I (G ⊕ X) (Both RG X Y) α →
    (a c : G → Bool) → (k q d h n : ℕ) → Prop) : Prop :=
  ∀ (I G X Y α : Type) (RG : G → Type) [Fintype X] [Fintype Y] (B : Attacker I (G ⊕ X) (Both RG X Y) α) a c k q d h n,
    B.Meets (Sum.elim c fun _ => false) (Lead a k) q d h → (∀ i, Reads (B.tree i) n) → P B a c k q d h n
/-- The two chances are within `η` in the root, from the true oracle to the simulator, and within `2 η` both ways. -/
def Within (real sim η : ℝ) : Prop := √real ≤ √sim + η ∧ |real - sim| ≤ 2 * η
/-- **The bound at `m` copies a test,** under a host whose oracles follow its state, for events on the output and that state. -/
def Tested : Prop := Each fun {_ G _ Y _ RG} _ _ B a _ _ _ _ _ n => ∀ (ν : PMF Y) (m r : ℕ) b i (E : Env G RG) T, n + 2 * n * m ≤ r → Still a E.answer →
  Within (Core.mass (E.start.bind (lawWith E.answer (aside (fun _ => ν) (B.shadow i)))) T)
    (Core.mass ((iid (Fin r) ν).bind fun s => E.start.bind (lawWith E.answer ((simulator B n m r b).shadow (i, s)))) T)
    (2 * √2 * n / (m + 1))
/-- **The sample lemma.** From `r` samples, `n` readings are simulated within `12 n²/r`, and half of that in the root,
under such a host and in each mixture of tables. -/
def Simulates : Prop := Each fun {_ G _ Y _ RG} _ _ B a _ _ _ _ _ n => ∀ (ν : PMF Y) (r : ℕ) b i (E : Env G RG), n ≤ r →
  let real := aside (fun _ => ν) (B.shadow i)
  let sim := sample (iid (Fin r) ν) >>= fun s => (simulator B n ((r - n) / (2 * n)) r b).shadow (i, s)
  (Still a E.answer → ∀ T, Within (Core.mass (E.start.bind (lawWith E.answer real)) T)
    (Core.mass (E.start.bind (lawWith E.answer sim)) T) (6 * n ^ 2 / r)) ∧
  (Tabled E a → ∀ T, Within (Core.mass (E.law real) T) (Core.mass (E.law sim) T) (6 * n ^ 2 / r))
/-- The simulator keeps the slots, the layers and the classical calls below, and its routines make `k` calls. -/
def Keeps : Prop := Each fun B a c k q d h n => ∀ (m r : ℕ) b, n + 2 * n * m ≤ r →
  (simulator B n m r b).Meets c (Law.Plain a · k) q d h
/-- An attacker with `q` slots and `h` classical calls for samples has `q + h` readings. -/
def Counted : Prop := ∀ (G X Y α : Type) (RG : G → Type) (S : Regs) (t : Tree S (G ⊕ X) (Both RG X Y) α) c ok q d h,
  (∀ x, c (.inr x)) → t.Caps c ok q d h → Reads t (q + h)
/-- Code that answers each oracle call by such a routine gives such an attacker. With `u` the calls for samples, `Counted` gives the
readings, where `w` marks the attacker's classical calls whose answers read a sample. -/
def Inside : Prop := ∀ (I J Q G X Y α β : Type) (R : Q → Type) (RG : G → Type) (A : Attacker I Q R α) (c : Code I R α J (Both RG X Y) β)
  o w u a k q d h j n₁ n₂, A.Meets w (Law.Plain o · 1) q d h → (∀ x s, o x → ∃ f, Lead a k f ∧ c.host x s = (·, s) <$> f) →
  (∀ i, Law.Calls u (c.first i) n₁) → (∀ x s, Law.Calls u (c.host x s) (j * (w x).toNat)) → (∀ y s, Law.Calls u (c.last y s) n₂) →
  (A.inside c).Meets u (Lead a k) q d (n₁ + j * h + n₂)

/-- On each path whose samples lie in `T`, each call below meets `M` and the result meets `P`. -/
def Stays (T : Set Y) (M : G → Prop) (P : β → Prop) : Prog (G ⊕ X) (Both RG X Y) β → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Stays T M P (k b)
  | .ask (.inl g) k => M g ∧ ∀ u, Stays T M P (k u)
  | .ask (.inr _) k => ∀ y ∈ T, Stays T M P (k y)
/-- Each routine of the tree, on such paths, makes calls that meet `M`. -/
def Routines (T : Set Y) (M : G → Prop) : Tree S (G ⊕ X) (Both RG X Y) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Routines T M (k b)
  | .ask (.inl _) k => ∀ u, Routines T M (k u)
  | .ask (.inr _) k => ∀ y ∈ T, Routines T M (k y)
  | .act _ _ k => ∀ o, Routines T M (k o)
  | .layer _ f k => (∀ x, Stays T M (fun _ => True) (f x)) ∧ Routines T M k
/-- The simulator hands out members of its pool alone: what holds of the attacker's calls and result whenever its samples come
from the pool holds of the simulator's on each path, if it holds of the stop value `b`. -/
def FromPool : Prop := ∀ (I G X Y α : Type) (RG : G → Type) [Fintype X] [Fintype Y] (B : Attacker I (G ⊕ X) (Both RG X Y) α) n m r b i s
  (M : G → Prop) (P : α → Prop), Stays (Set.range s) M P (B.tree i).skel → Routines (Set.range s) M (B.tree i) → P b →
  Leaves P ((simulator B n m r b).shadow (i, s)) ∧ ∀ c : G → Bool, (∀ g, M g → ¬c g) → Law.Calls c ((simulator B n m r b).shadow (i, s)) 0
/-- The simulator's moves keep the number of filled cells, which starts at `n`. -/
def Cached : Prop := ∀ (X : Type) [Fintype X] (n m r : ℕ), let cells (full : Place X n m → Bool) := #{c | full (.inl c)}
  (∀ κ ∈ fresh X n m r, cells (fun c => (κ c).isSome) = n) ∧
  ∀ full x, cells (full ∘ flip full x) = cells full ∧ ∀ t i, cells (full ∘ trade t i full x) = cells full
def Claim : Prop := Tested ∧ Simulates ∧ Keeps ∧ Counted ∧ Inside ∧ FromPool
end Vrf.Qrom.Samples
