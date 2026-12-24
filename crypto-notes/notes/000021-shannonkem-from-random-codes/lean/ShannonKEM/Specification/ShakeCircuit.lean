import ShannonKEM.Background.Circuits.HashCalls
import ShannonKEM.Definitions.Shake
/-!
# The gates of SHAKE256

A round takes four gates for each of the 320 parities, and two for each bit in each of the steps θ
and χ. The steps ρ and π only rename wires, and the round constant changes the type of some gates.
-/
namespace ShannonKEM.Keccak
variable {X : Type} {V : Wires X} {n : ℕ} {A : X → State}

/-- The wires that hold a state. -/
def stateWires (A : X → State) : Wires X := fun g => ∃ x y z, g = fun a => (A a).bit x y z

/-- Every bit of the state is on a wire, or is constant. -/
abbrev HasState (V : Wires X) (A : X → State) : Prop := ∀ g, stateWires A g → Has V g

theorem HasState.bit (h : HasState V A) (x y z : ℕ) : Has V fun a => (A a).bit x y z :=
  h _ ⟨x, y, z, rfl⟩

/-- A state costs at most 1600 times a bound for each of its bits. -/
theorem cost_of {f : X → ℕ → ℕ → ℕ → Bit} (h : ∀ x y z, C1 n V fun a => f a x y z) :
    Cost (1600 * n) V (stateWires fun a => .of (f a)) := by
  refine ((Cost.all _ fun i : Fin 1600 => h (i.1 / 64 % 5) (i.1 / 320) (i.1 % 64)).le
    (Nat.le_of_eq (by rw [Nat.card_fin]))).out ?_
  rintro _ ⟨x, y, z, rfl⟩
  refine .inl ⟨⟨64 * (5 * (y % 5) + x % 5) + z % 64, by omega⟩, ?_⟩
  simp only [State.bit, State.of, Vector.getElem_ofFn]

/-- The step θ computes the 320 parities once, and adds two of them to each bit. -/
theorem cost_θ (h : HasState V A) : Cost 4480 V (stateWires fun a => θ (A a)) := by
  have column (p : Fin 5 × Fin 64) : C1 4 V fun a => parity (A a) p.1 p.2 :=
    have wire (y) : C1 0 V _ := (h.bit p.1 y p.2).c1
    ((((wire 0).op (· + ·) (wire 1)).op (· + ·) (wire 2)).op (· + ·) (wire 3)).op (· + ·) (wire 4)
  refine ((Cost.all _ column).bind (m := 1600 * 2) fun V' up columns => cost_of fun x y z => ?_).le
    (by simp)
  have total (x z : ℕ) : C1 0 V' fun a => parity (A a) x z := Has.c1 <| columns _
    ⟨(⟨x % 5, by omega⟩, ⟨z % 64, by omega⟩), by simp only [parity, State.bit, Nat.mod_mod]⟩
  exact (((up (h.bit x y z)).c1 (n := 0)).op (· + ·) (total (x + 4) z)).op (· + ·)
    (total (x + 1) (z + 63))

attribute [local irreducible] State.of State.bit

/-- A round of Keccak-f takes 7680 gates. -/
theorem cost_round (c : ℕ) (h : HasState V A) :
    Cost 7680 V (stateWires fun a => χι c (ρπ (θ (A a)))) := by
  have moved {V : Wires X} {A : X → State} (h : HasState V A) :
      Cost 0 V (stateWires fun a => ρπ (A a)) := cost_of (n := 0) fun _ _ _ => (h.bit ..).c1
  have mixed {V : Wires X} {A : X → State} (h : HasState V A) :
      Cost 3200 V (stateWires fun a => χι c (A a)) := cost_of (n := 2) fun x y z =>
    ((h.bit x y z).c1 (n := 0)).op (fun u v => u + v + if x = 0 ∧ y = 0 ∧ c.testBit z then 1 else 0)
    ((h.bit (x + 1) y z).op (fun u v => (u + 1) * v) (h.bit (x + 2) y z))
  refine Cost.le (n := 4480 + (0 + 3200)) ?_ (by omega)
  exact (cost_θ h).bind fun _ _ h => (moved (A := fun a => θ (A a)) h).bind fun _ _ h =>
    mixed (A := fun a => ρπ (θ (A a))) h

theorem cost_rounds (constants : List ℕ) (h : HasState V A) : Cost (7680 * constants.length) V
    (stateWires fun a => constants.foldl (fun A c => χι c (ρπ (θ A))) (A a)) := by
  induction constants generalizing V A with
  | nil => exact .done h
  | cons c rest ih =>
    simp only [List.foldl_cons]
    exact ((cost_round c h).bind fun _ _ h => ih h).le (by rw [List.length_cons]; omega)

theorem has_ite (p : Prop) [Decidable p] {f g : X → Bit} (hf : Has V f) (hg : Has V g) :
    Has V fun a => if p then f a else g a := by
  split <;> assumption

theorem has_concat {x y : X → ℕ → Bit} (hx : HasV V x) (hy : HasV V y) :
    HasV V fun a => concat n (x a) (y a) := fun p => has_ite _ (hx p) (hy _)

/-- The gates for one block. -/
abbrev blockGates : ℕ := 1600 * 1 + 7680 * 24

/-- Absorbing a block takes one addition for each bit of the state, and 24 rounds. -/
theorem cost_absorb {s : X → ℕ → Bit} (hs : HasV V s) :
    ∀ j, Cost (blockGates * j) V (stateWires fun a => absorb (s a) j)
  | 0 => cost_of (n := 0) (f := fun _ _ _ _ => 0) fun _ _ _ => (Has.const 0).c1
  | j + 1 => by
    simp only [absorb, permute]
    rw [Nat.mul_succ]
    refine (cost_absorb hs j).bind fun _ up h => Cost.bind (cost_of fun x y z => ?_) fun _ _ h =>
      cost_rounds roundConstants (A := fun a => .of fun x y z => (absorb (s a) j).bit x y z +
      if 5 * y + x < 17 then s a (1088 * j + 64 * (5 * y + x) + z) else 0) h
    exact (HasState.bit h x y z).op (· + ·) (has_ite _ (up (hs _)) (.const 0))

/-- The gates for `n` bits of input. -/
abbrev shakeGates (n : ℕ) : ℕ := blockGates * ((n + 5) / 1088 + 1)

/-- The padding consists of constants, so SHAKE256 costs just its blocks. -/
theorem cost_shake256 (n : ℕ) {s : X → ℕ → Bit} (hs : HasV V s) :
    Cost (shakeGates n) V (vec fun a => (shake256 n (s a)).output) := by
  have padded (padding : ℕ → Bit) (j : ℕ) :
      Cost (blockGates * j) V (vec fun a => (absorb (concat n (s a) padding) j).output) :=
    (cost_absorb (has_concat (n := n) (y := fun _ => padding) hs fun _ => .const _) j).out
      fun _ ⟨p, e⟩ => .inl ⟨p / 64, p / 320, p, e⟩
  simp only [shake256]
  exact padded _ _

attribute [local irreducible] shake256

/-- The gates of eight leaves and the root. -/
abbrev treeGates (m n : ℕ) : ℕ :=
  8 * shakeGates (64 + 64 * ((n + 511) / 512)) + shakeGates (64 + m + 8 * 512)

/-- The tree hashes its eight leaves, and then its root. -/
theorem cost_tree (domain id m n : ℕ) {p s : X → ℕ → Bit} (hp : HasV V p) (hs : HasV V s) :
    Cost (treeGates m n) V (vec fun a => tree domain id m (p a) n (s a)) := by
  let header (node i : ℕ) : Bit :=
    if (domain + 2 ^ 8 * id + 2 ^ 16 * node).testBit i then 1 else 0
  have leaves := Cost.all _ fun l : Fin 8 => cost_shake256
    (64 + 64 * ((n + 511) / 512)) (has_concat (n := 64) (x := fun _ => header (l.1 + 1))
    (y := fun a i => s a (512 * (i / 64) + 64 * l.1 + i % 64)) (fun _ => .const _) fun _ => hs _)
  rw [Nat.card_fin] at leaves
  simp only [tree]
  refine leaves.bind fun V' up hashed => cost_shake256 _ ?_
  refine has_concat (x := fun _ => header 0) (fun _ => .const _)
    (has_concat (fun i => up (hp i)) fun i => ?_)
  exact hashed _ ⟨⟨i / 512 % 8, by omega⟩, i % 512, rfl⟩

/-- A circuit for the first bits of a tree whose strings consist of input bits and constants. -/
theorem tree_circuit {ι : Type} (i : ι) (k domain id m n : ℕ) {p s : (ι → Bit) → ℕ → Bit}
    (hp : HasV (vec fun x => x) p) (hs : HasV (vec fun x => x) s) :
    ∃ M : Program Empty Empty (Fin k) ι, Transform.IsCircuit M ∧ M.cost 1 ≤ treeGates m n + 2 ∧
      ∀ x memory, M.run _root_.id x memory = fun j : Fin k => tree domain id m (p x) n (s x) j :=
  Gates.Comp.top (H := fun _ => _root_.id) (w := fun x => x) i <| Gates.Comp.le
    (.gates (cost_tree domain id m n hp hs) fun _ _ h => .out fun j => h _ ⟨j.1, rfl⟩)
    (Nat.le_of_eq (Nat.zero_add _))

end ShannonKEM.Keccak
