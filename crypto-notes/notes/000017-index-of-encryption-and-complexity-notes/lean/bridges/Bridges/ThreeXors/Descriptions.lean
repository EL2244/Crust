import Bridges.ThreeXors.Probability
import Shared.Complexity.PolyTime.Circuit.Gates

/-! # From a list of gates to a description of Three XORs

In a description, wire `i` passes over all the earlier wires and applies a truth table at each. To evaluate a gate, it copies
the first of the gate's two arguments that it meets, and applies the gate's operation at the second. -/

noncomputable section
namespace Bridges
open Complexity Cryptography

/-- The truth table at wire `j`, for a gate that applies `op` to the wires `p` and `q`. -/
def chainStep (op : F2 → F2 → F2) (p q j : ℕ) (v w : F2) : F2 :=
  if j = max p q then op (if j = p then w else v) (if j = q then w else v) else if j = min p q then w else v

theorem foldl_chainStep (op : F2 → F2 → F2) (p q : ℕ) (w : ℕ → F2) (i : ℕ) :
    Fin.foldl i (fun v j => chainStep op p q j v (w j)) 0 =
      if max p q < i then op (w p) (w q) else if min p q < i then w (min p q) else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    unfold chainStep
    grind

variable {l t m : ℕ}

/-- The wire of the description that gate number `g` reads for its argument `v`. For a constant it reads wire 0. -/
def position (g : ℕ) (v : Fin l ⊕ F2 ⊕ Fin t) : ℕ :=
  v.elim (fun i => i.val) (Sum.elim (fun _ => 0) fun j => if j.val < g then l + j.val else 0)

/-- The value of that argument, if the wire that is read holds `w`. -/
def argument (g : ℕ) (v : Fin l ⊕ F2 ⊕ Fin t) (w : F2) : F2 :=
  v.elim (fun _ => w) (Sum.elim (fun c => c) fun j => if j.val < g then w else 0)

/-- The operation and the arguments of node `g`. The gates come first, and then the outputs, each of which copies a wire. -/
def node (C : Gates (Fin l) (Fin m) t) (g : ℕ) : (F2 → F2 → F2) × (Fin l ⊕ F2 ⊕ Fin t) × (Fin l ⊕ F2 ⊕ Fin t) :=
  ((List.ofFn fun g => (C.op g, C.left g, C.right g)) ++ List.ofFn fun k => (fun a _ => a, C.out k, C.out k)).getD g
    (fun a _ => a, .inr (.inl 0), .inr (.inl 0))

/-- The truth table of node `g` at wire `j`. -/
def table (C : Gates (Fin l) (Fin m) t) (g j : ℕ) (v w : F2) : F2 :=
  chainStep (fun a b => (node C g).1 (argument g (node C g).2.1 a) (argument g (node C g).2.2 b))
    (position g (node C g).2.1) (position g (node C g).2.2) j v w

/-- The description of the circuit `C`. -/
def describe (C : Gates (Fin l) (Fin m) t) : Str (4 * (l + t + m) ^ 2) := fun p =>
  table C (p.val / 4 / (l + t + m) - l) (p.val / 4 % (l + t + m)) (if p.val / 2 % 2 = 1 then 1 else 0)
    (if p.val % 2 = 1 then 1 else 0)

variable (C : Gates (Fin l) (Fin m) t) (x : Str l)

/-- The value of wire `i` of the description. -/
def wireOf (i : ℕ) : F2 := ThreeXors.wire (n := l) (L := 4 * (l + t + m) ^ 2) (l + t + m) (describe C) x i

theorem nth_describe {g j : ℕ} (hg : g < t + m) (hj : j < l + g) (v w : F2) :
    ThreeXors.nth (k := 4 * (l + t + m) ^ 2) (describe C) (4 * ((l + t + m) * (l + g) + j) + 2 * v.val + w.val) =
      table C g j v w := by
  have hv := v.val_lt
  have hw := w.val_lt
  have row : (l + t + m) * (l + g) + (l + t + m) ≤ (l + t + m) ^ 2 := by
    rw [sq, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have bit (c : F2) : (if c.val = 1 then 1 else 0) = c := by revert c; decide
  refine (dite_eq_left (by omega)).trans ?_
  have e₁ (q : ℕ) : (4 * q + 2 * v.val + w.val) / 4 = q := by omega
  have e₂ (q : ℕ) : (4 * q + 2 * v.val + w.val) / 2 % 2 = v.val := by omega
  have e₃ (q : ℕ) : (4 * q + 2 * v.val + w.val) % 2 = w.val := by omega
  have small : j < l + t + m := by omega
  change table C _ _ _ _ = table C g j v w
  simp only [e₁, e₂, e₃, bit, Nat.mul_add_mod, Nat.mod_eq_of_lt small, Nat.mul_add_div (Nat.zero_lt_of_lt small),
    Nat.div_eq_of_lt small, Nat.add_zero, Nat.add_sub_cancel_left]

theorem wireOf_input (i : Fin l) : wireOf C x i = x i := (ThreeXors.wire.eq_1 ..).trans (dite_eq_left i.2)

theorem wireOf_node (hl : 0 < l) {g : ℕ} (hg : g < t + m) :
    wireOf C x (l + g) = (node C g).1 (argument g (node C g).2.1 (wireOf C x (position g (node C g).2.1)))
      (argument g (node C g).2.2 (wireOf C x (position g (node C g).2.2))) := by
  have earlier (v : Fin l ⊕ F2 ⊕ Fin t) : position g v < l + g := by
    rcases v with i | c | j <;> simp only [position, Sum.elim_inl, Sum.elim_inr] <;> grind
  have fold : wireOf C x (l + g) = Fin.foldl (l + g) (fun v j => table C g j v (wireOf C x j)) 0 :=
    ((ThreeXors.wire.eq_1 ..).trans (dite_eq_right (by omega))).trans <|
      congrArg (Fin.foldl (l + g) · (0 : F2)) (funext₂ fun v j => nth_describe C hg j.2 v (wireOf C x j))
  exact fold.trans ((foldl_chainStep ..).trans (ite_eq_left (max_lt (earlier _) (earlier _))))

theorem node_gate (g : Fin t) : node C g = (C.op g, C.left g, C.right g) := by
  simp [node, List.getElem?_append_left]

theorem node_output (k : Fin m) : node C (t + k) = (fun a _ => a, C.out k, C.out k) := by
  simp [node]

theorem wireOf_gate (hl : 0 < l) : C.value x = fun g : Fin t => wireOf C x (l + g) := by
  refine Gates.value_unique _ _ fun g => ?_
  have read (v : Fin l ⊕ F2 ⊕ Fin t) :
      argument g v (wireOf C x (position g v)) = Gates.read x (fun g : Fin t => wireOf C x (l + g)) g v := by
    rcases v with i | c | j
    · exact wireOf_input C x i
    · rfl
    · by_cases h : j < g <;> simp [argument, position, Gates.read, h]
  rw [wireOf_node C x hl (by omega), node_gate, read, read]

theorem wireOf_output (hl : 0 < l) (k : Fin m) : wireOf C x (l + t + k) = C.run x k := by
  rw [add_assoc, wireOf_node C x hl (by omega), node_output, Gates.run_apply, wireOf_gate C x hl]
  rcases C.out k with i | c | j
  · exact wireOf_input C x i
  · rfl
  · simp [argument, position, show j.val < t + k by omega]

/-- The description computes the same function as the circuit. -/
theorem run_describe (C : Gates (Fin l) (Fin t) t) (x : Str l) (hl : 0 < l) :
    CircuitObfuscation.run (l := l) (t := t) (describe C) x = C.run x :=
  funext (wireOf_output C x hl)

theorem ptime_describe {α : Type} {e : α → Tree} {l t m : α → ℕ} {C : ∀ a, Gates (Fin (l a)) (Fin (m a)) (t a)}
    (hl : PTime e l) (ht : PTime e t) (hC : PTime e C) : PTime e fun a => describe (C a) := by
  have parts : PTime e fun a => ((C a).op, (C a).left, (C a).right, (C a).out) := hC
  have h₁ : PTime e fun a => (C a).op := parts.fst
  have h₂ : PTime e fun a => (C a).left := parts.snd.fst
  have h₃ : PTime e fun a => (C a).right := parts.snd.snd.fst
  have h₄ : PTime e fun a => (C a).out := parts.snd.snd.snd
  have hm := PTime.of_listed_fin h₄.listed
  have hnode : PTime (ext e fun _ => ℕ) fun p => node (C p.1) p.2 := by
    unfold node
    ptime
  unfold describe table chainStep position argument
  ptime

end Bridges
