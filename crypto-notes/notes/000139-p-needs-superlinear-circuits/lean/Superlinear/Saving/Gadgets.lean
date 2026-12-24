import Superlinear.Saving.Identity

/-! # Gadgets (Section 11.2 and Figure 4)

    near 0    near 1
           ╲ ╱
           ╱ ╲
     far 1    far 0

The nodes at the four ends of a pair of wires can be merged in two ways. The *inward* merge puts the two near ends
together, and leaves the far ends apart. The *outward* merge puts the two left ends together, and also the two right
ends. (Figure 4 draws the near ends at the bottom.)

After either merge, a *gadget* can take the place of the pair. It consists of two new wires and a factor at each end.
A function that sends few bits from left to right is the value of an outward gadget with thin wires. A function that
sends few bits from top to bottom is the value of an inward gadget with one thin wire. -/

noncomputable section
namespace Superlinear
open Finset

/-- The two ways to merge. -/
inductive Merging | inward | outward
  deriving DecidableEq, Inhabited

instance : Fintype Merging := ⟨{.inward, .outward}, by rintro (_ | _) <;> simp⟩

/-- An end of a pair: which of the two wires it belongs to, and whether it is the far end. -/
abbrev Terminal : Type := Bool × Bool

/-- The near end of the wire `k` of a pair. -/
abbrev nearEnd (k : Bool) : Terminal := (k, false)

/-- The far end of the wire `k` of a pair. -/
abbrev farEnd (k : Bool) : Terminal := (k, true)

/-- After this merge, the two ends have the same host. -/
def Merging.Together (o : Merging) (i j : Terminal) : Prop :=
  i = j ∨ if o = .outward then i = (!j.1, !j.2) else i.2 = false ∧ j.2 = false

instance (o : Merging) (i j : Terminal) : Decidable (o.Together i j) := by unfold Merging.Together; infer_instance

/-- The old end at whose host an end of a new wire is attached. The new wires lie where the old ones did, except that
after the inward merge the second wire joins the two far ends. -/
def Merging.attached (o : Merging) (i : Terminal) : Terminal :=
  if o = .inward ∧ i = nearEnd true then farEnd false else i

/-- The numbers at the four ends fit on wires with the loads `p`. -/
abbrev FitsPair (p : Bool → ℕ) (x : Terminal → ℕ) : Prop := ∀ i, x i < 2 ^ p i.1

/-- Two new wires, and a factor at each of the four old ends. -/
structure Gadget (o : Merging) where
  /-- The loads of the new wires. -/
  load : Bool → ℕ
  /-- The factor at an end, given the numbers at the old ends and at the ends of the new wires. -/
  factor : Terminal → (Terminal → ℕ) → (Terminal → ℕ) → ℝ
  /-- A factor sees only the numbers in its own host. -/
  factor_local : ∀ t x x' z z', (∀ i, o.Together i t → x i = x' i) → (∀ i, o.Together (o.attached i) t → z i = z' i) →
    factor t x z = factor t x' z'

namespace Gadget
variable {o : Merging} (g : Gadget o)

/-- The value of a gadget, given the numbers `x` at the four old ends. -/
def value (x : Terminal → ℕ) : ℝ :=
  ∑ z ∈ range (2 ^ g.load false) ×ˢ range (2 ^ g.load true), ∏ t, g.factor t x fun i => if i.1 then z.2 else z.1

/-- The sum of the squares of its two loads. -/
def energy : ℕ := ∑ k, g.load k ^ 2

/-- For old wires with the loads `p` the gadget has the value `Ψ`, and its factors have the height `h`. -/
structure Computes (p : Bool → ℕ) (h : ℕ) (Ψ : (Terminal → ℕ) → ℝ) : Prop where
  height : ∀ t x z, HasHeight h (g.factor t x z)
  value_eq : ∀ x, FitsPair p x → g.value x = Ψ x

end Gadget

/-- A function of the top and the bottom, as a function of the four ends. -/
abbrev ofTopAndBottom (Φ : ℕ × ℕ → ℕ × ℕ → ℝ) (x : Terminal → ℕ) : ℝ :=
  Φ (x (nearEnd false), x (nearEnd true)) (x (farEnd false), x (farEnd true))

/-- A function of the left and the right, as a function of the four ends. -/
abbrev ofLeftAndRight (Φ : ℕ × ℕ → ℕ × ℕ → ℝ) (x : Terminal → ℕ) : ℝ :=
  Φ (x (nearEnd false), x (farEnd true)) (x (nearEnd true), x (farEnd false))

/-- A number below `n * m` is a quotient and a remainder. -/
theorem sum_range_product (m n : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ range m ×ˢ range n, f (n * z.1 + z.2) = ∑ z ∈ range (n * m), f z := by
  rw [sum_product]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

namespace Sends
variable {r h : ℕ} {Φ : ℕ × ℕ → ℕ × ℕ → ℝ} {Ψ : (Terminal → ℕ) → ℝ} {p : Bool → ℕ}

/-- A power of two goes into the first factor. -/
theorem scale (sends : Sends r h Φ) (e : ℕ) {h' : ℕ} (le : e + h ≤ h') : Sends r h' fun x y => 2 ^ e * Φ x y := by
  obtain ⟨f, g, f_height, g_height, value⟩ := sends
  exact ⟨fun x z => 2 ^ e * f x z, g, fun x z => ((HasHeight.two_pow e).mul (f_height x z)).mono le,
    fun y z => (g_height y z).mono (by omega), fun x y => by simp only [value, mul_sum, mul_assoc]⟩

theorem height (sends : Sends r h Φ) (x y : ℕ × ℕ) : HasHeight (r + (h + h)) (Φ x y) := by
  obtain ⟨f, g, f_height, g_height, value⟩ := sends
  exact value x y ▸ .sum (fun z _ => (f_height x z).mul (g_height y z)) (by simp)

/-- One side can always send all its bits, if its two numbers have `m` and `n` bits. -/
theorem everything (height : ∀ x y, HasHeight h (Φ x y)) (m n : ℕ) :
    ∃ Φ', Sends (m + n) h Φ' ∧ ∀ x y, x.1 < 2 ^ m → x.2 < 2 ^ n → Φ' x y = Φ x y := by
  let encode (x : ℕ × ℕ) (z : ℕ) := 𝟙[z = 2 ^ n * x.1 + x.2]
  let decode (y : ℕ × ℕ) (z : ℕ) := Φ (z / 2 ^ n, z % 2 ^ n) y
  refine ⟨_, ⟨encode, decode, fun _ _ => .ind _, fun _ _ => height _ _, fun _ _ => rfl⟩, fun x y first second => ?_⟩
  have fits : 2 ^ n * x.1 + x.2 < 2 ^ (m + n) := by
    rw [pow_add]
    linarith [Nat.mul_le_mul_left (2 ^ n) (Nat.add_one_le_of_lt first)]
  simp [encode, decode, ind_eq_ite, fits, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt second,
    Nat.mod_eq_of_lt second]

/-- **The outward gadget** for a function that sends `r` bits from left to right. Each wire carries half of them. -/
theorem outward_gadget (sends : Sends r h Φ) (same : ∀ x, FitsPair p x → ofLeftAndRight Φ x = Ψ x) :
    ∃ g : Gadget .outward, g.Computes p h Ψ ∧ g.load = fun _ => (r + 1) / 2 := by
  obtain ⟨f, g, f_height, g_height, value⟩ := sends
  have enough : 2 ^ r ≤ 2 ^ ((r + 1) / 2) * 2 ^ ((r + 1) / 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize (r + 1) / 2 = half at enough
  -- The two near ends do the work. Each reads the two new wires as one number.
  let left (x : Terminal → ℕ) (z : ℕ) := 𝟙[z < 2 ^ r] * f (x (nearEnd false), x (farEnd true)) z
  let right (x : Terminal → ℕ) (z : ℕ) := g (x (nearEnd true), x (farEnd false)) z
  let factor (t : Terminal) (x z : Terminal → ℕ) : ℝ := match t with
    | (false, false) => left x (2 ^ half * z (nearEnd false) + z (farEnd true))
    | (true, false) => right x (2 ^ half * z (farEnd false) + z (nearEnd true))
    | (_, true) => 1
  refine ⟨⟨fun _ => half, factor, ?_⟩, ⟨?_, fun x fits => ?_⟩, rfl⟩
  · rintro ⟨_ | _, _ | _⟩ x x' z z' old new <;> simp (disch := decide) [factor, left, right, old, new]
  · rintro ⟨_ | _, _ | _⟩ x z
    exacts [((HasHeight.ind (h := 0) _).mul (f_height _ _)).mono (by omega), .one, g_height _ _, .one]
  calc _ = ∑ z ∈ range (2 ^ half * 2 ^ half), left x z * right x z := by
        rw [← sum_range_product]
        exact sum_congr rfl fun z _ => by simp [factor, Fintype.prod_prod_type, mul_comm (right _ _)]
    _ = ∑ z ∈ range (2 ^ r), left x z * right x z :=
        (sum_subset (range_mono enough) fun z _ high => by simp [left, mt mem_range.2 high]).symm
    _ = Ψ x := by
        rw [← same x fits, ofLeftAndRight, value]
        exact sum_congr rfl fun z low => by simp [left, right, mem_range.1 low]

/-- **The inward gadget** for a function that sends `r` bits from top to bottom. The first wire carries them to the
first far end, and the second wire brings it the number at the other far end. -/
theorem inward_gadget (sends : Sends r h Φ) (same : ∀ x, FitsPair p x → ofTopAndBottom Φ x = Ψ x) :
    ∃ g : Gadget .inward, g.Computes p h Ψ ∧ g.load = fun second => if second then p true else r := by
  obtain ⟨f, g, f_height, g_height, value⟩ := sends
  let factor (t : Terminal) (x z : Terminal → ℕ) : ℝ := match t with
    | (false, false) => f (x (nearEnd false), x (nearEnd true)) (z (nearEnd false))
    | (false, true) => g (x (farEnd false), z (nearEnd true)) (z (farEnd false))
    | (true, false) => 1
    | (true, true) => 𝟙[z (farEnd true) = x (farEnd true)]
  refine ⟨⟨fun second => if second then p true else r, factor, ?_⟩, ⟨?_, fun x fits => ?_⟩, rfl⟩
  · rintro ⟨_ | _, _ | _⟩ x x' z z' old new <;> simp (disch := decide) [factor, old, new]
  · rintro ⟨_ | _, _ | _⟩ x z
    exacts [f_height _ _, g_height _ _, .one, .ind _]
  rw [← same x fits, ofTopAndBottom, value, Gadget.value, sum_product]
  simp [factor, Fintype.prod_prod_type, ind_eq_ite, fits (farEnd true), mul_comm (g _ _)]

end Sends

/-! ## Any function can be cut either way, with all the bits of the old wires -/

section
variable {h : ℕ} {Φ : ℕ → ℕ → ℕ → ℕ → ℝ} (p : Bool → ℕ) (height : ∀ a a' b b', HasHeight h (Φ a a' b b'))
include height

theorem plain_outward_gadget : ∃ g : Gadget .outward,
    g.Computes p h (fun x => Φ (x (nearEnd false)) (x (nearEnd true)) (x (farEnd false)) (x (farEnd true))) ∧
    g.load = fun _ => (p false + p true + 1) / 2 := by
  obtain ⟨Φ', sends, same⟩ := Sends.everything (fun l r => height l.1 r.1 r.2 l.2) (p false) (p true)
  exact sends.outward_gadget fun x fits => same _ _ (fits (nearEnd false)) (fits (farEnd true))

theorem plain_inward_gadget : ∃ g : Gadget .inward,
    g.Computes p h (fun x => Φ (x (nearEnd false)) (x (nearEnd true)) (x (farEnd false)) (x (farEnd true))) ∧
    g.load = fun second => if second then p true else p false + p true := by
  obtain ⟨Φ', sends, same⟩ := Sends.everything (fun t b => height t.1 t.2 b.1 b.2) (p false) (p true)
  exact sends.inward_gadget fun x fits => same _ _ (fits (nearEnd false)) (fits (nearEnd true))

end
end Superlinear
