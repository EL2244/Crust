import Superlinear.Routing.Delivery
import Superlinear.Routing.RadixSort

/-! # Longer arrays, at a polynomial cost (Lemma 17.3(a) and (c), by Steps 5 and 6)

If there are few cells, every cell can be a direction and every offset a sample. Three hops then leave nothing behind,
so they permute an array whose addresses are a fifth longer. Radix sort gives the multiprefix sums of that array. Each
such step multiplies the cost for each bit by a constant, so the cost is polynomial in the growth of the addresses.

The paper's Step 5 is a procedure of its own, with two hops. Here it is a special case of the routing of Lemma 17.7. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {N b B κ w : ℕ}

/-- **The start.** For arrays of a fixed length, gates compare all pairs of items. -/
theorem multiprefix_by_gates (b : ℕ) : ∃ κ, ∀ O N w, 2 * b < w → Multiprefix O N b κ w := by
  refine ⟨16 * 2 ^ b, fun O N w wide => ⟨by positivity, wide, fun v words => ?_⟩⟩
  have circuit :
      HasCirc (prefixSums (ι := Word b) (K := Word (2 * b)) (v := v) num) (2 ^ b * (2 ^ b * (10 * v))) := by
    unfold prefixSums
    gates
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  refine (ComputesOn.of_gates _ circuit).le ?_
  lengths
  linarith [Nat.le_mul_of_pos_left (2 ^ b * v) (Nat.two_pow_pos b), Nat.mul_pos (Nat.two_pow_pos b) (by omega : 0 < v)]

/-- All cells as directions, and all offsets as samples. This sampler makes no error. -/
def Directions.all (Γ : Type) [AddCommGroup Γ] [Fintype Γ] : Directions Γ Γ Γ 0 where
  step ξ := ξ
  twist _ := AddEquiv.refl Γ
  sample υ := υ
  cocycle _ _ := rfl
  sampler f _ := by simp [ex_unif_comp (law_add_left _) f]

/-- **Step 5.** A constant number of passes permutes `2 ^ g` cells of `2 ^ n` words, if `g` is at most a third of
`n`. -/
theorem Multiprefix.permutes {n g : ℕ} (M : Multiprefix O N (n + 2) κ w) (few : 3 * g ≤ n) :
    Permutes O N (g + n) (2 ^ 15 * κ) w := by
  refine .of_addresses (Word g × Word n) (by simp) fun ω _ v wide fits => ?_
  have short : 2 * n + 5 ≤ v := by have := M.wide; omega
  obtain ⟨route, routing, delivers⟩ :=
    exists_partial_routing (v := 2 * v) M (Directions.all (Word g)) (by lengths; omega) (by omega) (by lengths; omega)
  -- No item is exceptional, and its direction is the difference between its two cells.
  have promise (label : Word g × Word n → Word g × Word n) (word : Word g × Word n → Word (2 * v)) :
      OneStepAway (Directions.all (Word g)).step (fun _ => false, fun i => i.1 + (label i).1, label, word) :=
    fun i _ => (LinearBits.add_add_cancel_left _ _).symm
  have routed := routing.on (fun _ : (Word g × Word n → Word g × Word n) × (Word g × Word n → ω) => True)
    (fun (label, X) => (fun _ => false, fun i => i.1 + (label i).1, label, fun i => envelope (2 * v) (X i)))
    fun _ _ => promise _ _
  obtain ⟨F, program, value⟩ := (routed.map fun (_, received, _) => received).moves_of_delivery Prod.fst Prod.snd
    (by omega) fun (label, X) _ => by
      obtain ⟨delivery, noneLeft⟩ := delivers _ _ _ _ (promise label fun i => envelope (2 * v) (X i))
      exact delivery.full (by simpa using noneLeft)
  refine program.finish (fun x Y => (value x trivial Y).symm) ?_
  lengths
  rw [Nat.pow_add 2 g n]
  linarith [M.units wide (2 ^ g * 2 ^ n), Nat.mul_le_mul_left (2 ^ g * 2 ^ n) (show g + 1 ≤ v by omega),
    Nat.mul_pos (Nat.two_pow_pos g) (Nat.two_pow_pos n)]

/-- Both tools, for addresses that are up to a fifth longer. Permuting costs a factor `2 ^ 15`, and going from there to
the multiprefix sums less than `2 ^ 9`. -/
theorem Multiprefix.slightly_longer (M : Multiprefix O N b κ w) (large : 20 ≤ b) (longer : b ≤ B)
    (slightly : 5 * B ≤ 6 * b) (wide : 2 * B < w) :
    Permutes O N B (2 ^ 24 * κ) w ∧ Multiprefix O N B (2 ^ 24 * κ) w := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 2 := ⟨b - 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, B = g + n := ⟨B - n, by omega⟩
  have permuting := M.permutes (g := g) (by omega)
  have sums := (M.mono (by omega) le_rfl).of_permutes (d := n + 1) (D := 1) permuting (by omega) wide (by omega) one_pos
  exact ⟨permuting.mono (by omega) le_rfl, sums.mono (by omega) (by omega)⟩

/-- **Step 6.** After rounding, each such step still makes the addresses a seventh longer. This is the result of `i`
steps. -/
theorem Multiprefix.after_steps (M : Multiprefix O N b κ w) (large : 20 ≤ b) (i : ℕ) (longer : b ≤ B)
    (bounded : 7 ^ i * B ≤ 8 ^ i * b) (wide : 2 * B < w) : Multiprefix O N B (2 ^ (24 * i) * κ) w := by
  induction i generalizing B with
  | zero => rwa [show B = b by omega, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
  | succ i ih =>
    -- The address length before the last step.
    obtain ⟨B', low, high, slightly, shorter⟩ : ∃ B', b ≤ B' ∧ B' ≤ B ∧ 5 * B ≤ 6 * B' ∧ (B' = b ∨ 8 * B' ≤ 7 * B) :=
      ⟨max b ((5 * B + 5) / 6), by omega⟩
    have before : 7 ^ i * B' ≤ 8 ^ i * b := by
      rcases shorter with rfl | shorter
      · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) i)
      · rw [Nat.pow_succ, Nat.pow_succ] at bounded
        linarith [Nat.mul_le_mul_left (7 ^ i) shorter]
    exact ((ih low before (by omega)).slightly_longer (by omega) high slightly wide).2.mono (le_of_eq (by ring)) le_rfl

/-- **Lemma 17.3(c).** Both tools, for addresses that are up to `2 ^ l` times as long, at a fixed power of `2 ^ l` times
the cost for each bit. Six steps double the length, and one more gives the permuting: the exponent is
`24 * (6 * l + 1)`. -/
theorem Multiprefix.longer (M : Multiprefix O N b κ w) (l : ℕ) (large : 20 ≤ b) (longer : b ≤ B)
    (bounded : B ≤ 2 ^ l * b) (wide : 2 * B < w) :
    Permutes O N B (2 ^ (144 * l + 24) * κ) w ∧ Multiprefix O N B (2 ^ (144 * l + 24) * κ) w := by
  have enough : 7 ^ (6 * l) * B ≤ 8 ^ (6 * l) * b :=
    calc 7 ^ (6 * l) * B ≤ (7 ^ 6 * 2) ^ l * b := by rw [Nat.mul_pow, Nat.mul_assoc, Nat.pow_mul]; gcongr
      _ ≤ 8 ^ (6 * l) * b := by rw [Nat.pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) l)
  rw [Nat.add_comm, Nat.pow_add, Nat.mul_assoc, show 144 * l = 24 * (6 * l) by omega]
  exact (M.after_steps large _ longer enough wide).slightly_longer (by omega) le_rfl (by omega) wide

end Superlinear.Recursion
