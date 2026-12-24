import ShannonKEM.Quantum.Simulation.Network.Pipeline
import ShannonKEM.Quantum.Simulation.Network.Sorting
/-!
# A network as a circuit

The keys pass through the network from their highest bit on, and set the comparators as they go. This
takes four gates for each bit. Other registers then move through the switches, forwards or backwards,
with one gate for each bit. (All costs are twice these, since they include undoing the circuit.)
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Sum Function
variable {Ω C Pos Y : Type} {κ S : ℕ}

/-- Bit `i` of a number. -/
def digit (x i : ℕ) : Bit := truth (x / 2 ^ i % 2 = 1)

/-- The `κ` bits of the key at each position. -/
def digits (κ : ℕ) (x : Pos → ℕ) : Bits (Pos × Fin κ) := fun p => digit (x p.1) p.2

/-- The settings of the comparators in the first `S` stages. -/
def Network.settings (N : Network C Pos) (S : ℕ) (x : Pos → ℕ) : Bits (Fin S × C) :=
  fun p => truth (N.exchanges x p.1 p.2)

namespace Turns

/-! ## Comparing -/

/-- One of the four gates of a comparator. -/
private theorem gateOn {u v : Bit → Bit → Bit → Bit → Bits (Fin 6)} (e : Fin 3 → Fin 6)
    (π : Bit → Bit → Bit → Bits (Fin 3))
    (h : (∀ i j, e i = e j → i = j) ∧
      (∀ a b c i, π (π a b c 0) (π a b c 1) (π a b c 2) i = ![a, b, c] i) ∧
      ∀ a b c d, (∀ i, π (u a b c d (e 0)) (u a b c d (e 1)) (u a b c d (e 2)) i = v a b c d (e i)) ∧
        ∀ q, (∀ i, e i ≠ q) → u a b c d q = v a b c d q := by decide +kernel) :
    Turns 2 2 (fun p : Bit × Bit × Bit × Bit => u p.1 p.2.1 p.2.2.1 p.2.2.2)
      fun p => v p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (gate (u := fun (p : Bit × Bit × Bit × Bit) i => u p.1 p.2.1 p.2.2.1 p.2.2.2 (e i)) (by simp)
    (fun z => π (z 0) (z 1) (z 2)) (fun z => funext fun i =>
      (h.2.1 _ _ _ i).trans (by fin_cases i <;> rfl))
    fun p => (h.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2).1).inside e h.1 (fun _ _ => ⟨rfl, rfl⟩) fun _ =>
      (h.2.2 ..).2

/-- A comparator reads the bits `x` and `y`. It remembers whether the higher bits were `out` of order, and
whether they `differ` at all. -/
private theorem comparator_bits : Turns 8 8 (fun p : Bit × Bit × Bit × Bit =>
  ![p.1, p.2.1, p.2.2.1, p.2.2.2])
    fun (out, differ, x, y) =>
      let first := (x + y) * (1 + differ)
      let out' := out + first * x
      ![out', differ + first, if out' = 1 then y else x, if out' = 1 then x else y] := by
  have start : Turns 0 0 (fun p : Bit × Bit × Bit × Bit => ![p.1, p.2.1, p.2.2.1, p.2.2.2])
      fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2, 0, 0] :=
    pad (Fin.castAdd 2) (fun ⟨a, b, c, d⟩ => by revert a b c d; decide +kernel)
      fun ⟨a, b, c, d⟩ => by revert a b c d; decide +kernel
  have one := gateOn (u := fun γ δ x y => ![γ, δ, x, y, 0, 0])
    (v := fun γ δ x y => ![γ, δ, x, y, x + y, 0])
    ![2, 3, 4] fun x y t => ![x, y, t + x + y]
  have two := gateOn (u := fun γ δ x y => ![γ, δ, x, y, x + y, 0])
    (v := fun γ δ x y => ![γ, δ + (x + y) * (1 + δ), x, y, x + y, (x + y) * (1 + δ)])
    ![4, 1, 5] fun η δ t => ![η, δ + η * (1 + δ + t), t + η * (1 + δ + t)]
  have three := gateOn (u := fun γ δ x y => ![γ, δ + (x + y) * (1 + δ), x, y, x + y, (x + y) * (1 + δ)])
    (v := fun γ δ x y => let t := (x + y) * (1 + δ); ![γ + t * x, δ + t, x, y, x + y, t])
    ![5, 2, 0] fun t x γ => ![t, x, γ + t * x]
  have four := gateOn (u := fun γ δ x y => let t :=
    (x + y) * (1 + δ); ![γ + t * x, δ + t, x, y, x + y, t])
    (v := fun γ δ x y => let t := (x + y) * (1 + δ)
      ![γ + t * x, δ + t, if γ + t * x = 1 then y else x, if γ + t * x = 1 then x else y, x + y, t])
    ![0, 2, 3] fun γ x y => ![γ, if γ = 1 then y else x, if γ = 1 then x else y]
  exact mono (((((start.trans one).trans two).trans three).trans four).rewire id (Fin.castAdd 2)
    (fun _ _ => rfl) (fun ⟨a, b, c, d⟩ => by revert a b c d; decide +kernel) injective_id
    (by decide +kernel : ∀ i j : Fin 4, _)) (by norm_num) (by norm_num)

/-- What a comparator remembers, when the bits that it has read form the numbers `x` and `y`. -/
private def memory (x y : ℕ) : Bits Bool := fun b => cond b (truth (y < x)) (truth (x ≠ y))

private theorem comparator : Turns 8 8
    (fun ((x, y, i) : ℕ × ℕ × ℕ) => memory (x / 2 ^ (i + 1)) (y / 2 ^ (i + 1)) ⧺
      fun b => digit (cond b y x) i)
    fun (x, y, i) => memory (x / 2 ^ i) (y / 2 ^ i) ⧺ fun b => digit (cond b (max x y) (min x y)) i := by
  refine (comparator_bits.comap fun ((x, y, i) : ℕ × ℕ × ℕ) =>
    (memory (x / 2 ^ (i + 1)) (y / 2 ^ (i + 1)) true, memory (x / 2 ^ (i + 1)) (y / 2 ^ (i + 1)) false,
      digit x i, digit y i)).rewire ![inl true, inl false, inr false, inr true]
    ((cond · 0 1) ⧺ (cond · 3 2)) (fun _ i => by fin_cases i <;> rfl) ?_
      (by decide +kernel : ∀ i j : Fin 4, _)
  rintro ⟨x, y, i⟩ k
  have less : x / 2 ^ i < y / 2 ^ i → x < y := Nat.lt_of_div_lt_div
  have more : y / 2 ^ i < x / 2 ^ i → y < x := Nat.lt_of_div_lt_div
  have low : min x y / 2 ^ i = min (x / 2 ^ i) (y / 2 ^ i) := by rw [min_def x]; split_ifs <;> omega
  have high : max x y / 2 ^ i = max (x / 2 ^ i) (y / 2 ^ i) := by rw [max_def x]; split_ifs <;> omega
  have cases (X Y : ℕ) : let first :=
    (truth (X % 2 = 1) + truth (Y % 2 = 1)) * (1 + truth (X / 2 ≠ Y / 2))
      truth (Y / 2 < X / 2) + first * truth (X % 2 = 1) = truth (Y < X) ∧
        truth (X / 2 ≠ Y / 2) + first = truth (X ≠ Y) := by
    unfold truth
    constructor <;> split_ifs <;> first | rfl | (exfalso; omega)
  simp only [memory, digit, cond, pow_succ, ← Nat.div_div_eq_div_mul,
    (cases ..).1, (cases ..).2, truth_eq_one]
  rcases k with (_ | _) | (_ | _)
  · rfl
  · rfl
  all_goals
    refine (apply_ite truth ..).symm.trans (truth_congr ?_)
    simp only [low, high]
    split_ifs <;> omega

variable [Fintype C] (N : Network C Pos)

/-- **The keys pass through the network**, and leave the settings of its comparators behind. -/
theorem compare (S : ℕ) (x : Ω → Pos → ℕ) (small : ∀ ω p, x ω p < 2 ^ κ) :
    Turns (S * Fintype.card C * (8 * κ)) (8 * (S + κ)) (fun ω => digits κ (x ω))
      fun ω => N.settings S (x ω) ⧺ digits κ fun p => x ω (N.order (x ω) S p) := by
  let key (ω s c b) := x ω (N.order (x ω) s (N s (c, b)))
  let stage (ω) (s : Fin S) (i) (p : C × Bool) :=
    memory (key ω s p.1 false / 2 ^ (κ - i)) (key ω s p.1 true / 2 ^ (κ - i)) p.2
  let column (ω s) (i : Fin κ) (p) := digit (x ω (N.order (x ω) s p)) i.rev
  have : Fintype Pos := .ofEquiv _ (N 0)
  have start : Turns 0 0 (fun ω => digits κ (x ω)) fun ω => uncurry (stage ω · 0) ⧺
      uncurry (column ω 0) := by
    refine pad (fun p => inr (p.2.rev, p.1))
      (fun ω p => congrArg (fun i : Fin κ => digit (x ω p.1) i) p.2.rev_rev.symm) ?_
    rintro ω (⟨s, c, b⟩ | ⟨i, p⟩) unused
    · cases b <;> simp [stage, key, memory, truth, Nat.div_eq_of_lt (small ..)]
    · exact (unused (p, i.rev) (by simp)).elim
  have run := pipeline N stage column <| (comparator.parallel fun (p : Ω × Fin S × Fin κ) c =>
    (key p.1 p.2.1 c false, key p.1 p.2.1 c true, p.2.2.rev)).rewire
      (fun p => p.2.map (Prod.mk p.1) (Prod.mk p.1)) (Prod.map id inl ⧺ Prod.map id inr)
      (by
        rintro ⟨ω, s, i⟩ ⟨c, b | _ | _⟩
        · exact congrArg (fun n => memory (key ω s c false / 2 ^ n) (key ω s c true / 2 ^ n) b)
            (show κ - i = κ - (i + 1) + 1 by omega)
        all_goals rfl)
      (by
        rintro ⟨ω, s, i⟩ (_ | ⟨c, b⟩)
        exacts [rfl, congrArg (digit · i.rev) (N.key_succ (x ω) s c b).symm])
  refine mono ((start.trans run).rewire id (Sum.map (fun p => (p.1, p.2, true)) fun p => (p.2.rev, p.1))
    (fun _ _ => rfl) ?_) (by linarith) (by linarith)
  rintro ω (⟨s, c⟩ | ⟨p, i⟩)
  · simp [stage, key, memory, Network.settings, Network.exchanges]
  · exact congrArg (digit _ ·.1) i.rev_rev

/-! ## Moving -/

section
variable (set : Ω → Fin S → C → Bool)

private theorem route_lane {B : ℕ} (v : Ω → ℕ → Pos → Bits (Fin B))
    (moves : ∀ ω (s : Fin S) c b, v ω (s + 1) (N s (c, b)) = v ω s (N s (c, set ω s c ^^ b))) :
    Turns (S * B * (Fintype.card C * 2)) ((S + B) * 2)
      (fun ω => uncurry (fun s c => truth (set ω s c)) ⧺ uncurry fun i p => v ω 0 p i)
      fun ω => uncurry (fun s c => truth (set ω s c)) ⧺ uncurry fun i p => v ω S p i := by
  have swap : Turns 2 2 (fun p : Bool × Bits Bool => (fun _ : Unit => truth p.1) ⧺ p.2)
      fun p => (fun _ : Unit => truth p.1) ⧺ fun b => p.2 (p.1 ^^ b) :=
    gate (by simp) (fun z => z ∘ inl ⧺ fun b => z (inr (decide (z (inl ()) = 1) ^^ b)))
      (fun z => funext fun
        | inl _ => rfl
        | inr b => congrArg (z ∘ inr) ((by decide : ∀ s b : Bool, (s ^^ (s ^^ b)) = b) _ b))
      (by rintro _ (_ | _) <;> simp)
  exact pipeline N (fun ω s _ c => truth (set ω s c)) (fun ω s i p => v ω s p i) <|
    (swap.parallel fun (p : Ω × Fin S × Fin B) c =>
      (set p.1 p.2.1 c, fun b => v p.1 p.2.1 (N p.2.1 (c, b)) p.2.2)).rewire
    (fun p => p.2.map (fun _ => p.1) (Prod.mk p.1)) ((·, inl ()) ⧺ Prod.map id inr)
    (by rintro _ ⟨c, _ | _⟩ <;> rfl)
    (by rintro ⟨ω, s, i⟩ (_ | ⟨c, b⟩); exacts [rfl, congrFun (moves ω s c b).symm i])

/-- A register moves through switches that are already set. It is cut into four lanes, each with its own
copy of the settings. -/
theorem route [Fintype Y] (v : Ω → ℕ → Pos → Bits Y)
    (moves : ∀ ω (s : Fin S) c b, v ω (s + 1) (N s (c, b)) = v ω s (N s (c, set ω s c ^^ b))) :
    Turns (S * Fintype.card C * (2 * Fintype.card Y + 14)) (2 * S + Fintype.card Y / 2 + 8)
      (fun ω => uncurry (fun s c => truth (set ω s c)) ⧺ uncurry (v ω 0))
      fun ω => uncurry (fun s c => truth (set ω s c)) ⧺ uncurry (v ω S) := by
  obtain ⟨B, enough, tight⟩ : ∃ B, Fintype.card Y ≤ 4 * B ∧ 4 * B ≤ Fintype.card Y + 3 :=
    ⟨(Fintype.card Y + 3) / 4, by omega⟩
  obtain ⟨e⟩ : Nonempty (Y ↪ Fin 4 × Fin B) := Embedding.nonempty_of_card_le (by simpa using enough)
  have : Fintype Pos := .ofEquiv _ (N 0)
  let lane (p : Ω × Fin 4) (s q i) : Bit := extend e (v p.1 s q) 0 (p.2, i)
  let settings ω := uncurry fun s c => truth (set ω s c)
  let cut ω (p : (Fin 4 × Fin B) × Pos) := lane (ω, p.1.1) 0 p.2 p.1.2
  have start : Turns 0 0 (fun ω => uncurry (v ω 0)) cut :=
    pad (fun p => (e p.2, p.1)) (fun ω p => (e.injective.extend_apply (v ω 0 p.1) 0 p.2).symm)
      fun ω p unused => extend_apply' _ (0 : Bits _) p.1 fun ⟨o, h⟩ => unused (p.2, o) (Prod.ext h rfl)
  have copies : Turns _ _ (fun ω => settings ω ⧺ cut ω) fun ω => settings ω ⧺
      fun p : Fin 4 × _ => (settings ω ⧺ uncurry fun i q => lane (ω, p.1) 0 q i) p.2 :=
    ((fanOut settings (Fin 4) (n := 2) (by simp)).beside cut).rewire Sum.swap
      (inr ∘ inl ⧺ fun p => ((fun s => inr (inr (p.1, s))) ⧺ fun q => inl ((p.1, q.1), q.2)) p.2)
      (by rintro _ (_ | _) <;> rfl) (by rintro _ (_ | ⟨_, _ | _⟩) <;> rfl)
  have lanes := (route_lane N (fun p => set p.1) lane fun p s c b =>
    by simp only [lane, moves]).parallel Prod.mk
  have tight : (4 * B : ℝ) ≤ Fintype.card Y + 3 := by exact_mod_cast tight
  refine mono ((((start.beside settings).trans copies).trans (lanes.beside settings)).rewire id
    (Sum.map id fun p => ((e p.2).1, inr ((e p.2).2, p.1))) (fun _ _ => rfl) ?_ injective_id
    (injective_id.sumMap fun p q h => ?_)) ?_ (by push_cast; linarith)
  · rintro ω (_ | ⟨p, o⟩)
    exacts [rfl, e.injective.extend_apply (v ω S p) 0 o]
  · simp only [Prod.mk.injEq, inr.injEq] at h
    exact Prod.ext h.2.2 (e.injective (Prod.ext h.1 h.2.1))
  · simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith [mul_le_mul_of_nonneg_left tight
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) S) (Nat.cast_nonneg (Fintype.card C)))]

end

variable [Fintype Y] (S : ℕ) (x : Ω → Pos → ℕ) (v : Ω → Pos → Bits Y)

/-- **Registers follow their keys.** -/
theorem forward : Turns (S * Fintype.card C * (2 * Fintype.card Y + 14)) (2 * S + Fintype.card Y / 2 + 8)
    (fun ω => N.settings S (x ω) ⧺ uncurry (v ω))
    fun ω => N.settings S (x ω) ⧺ uncurry fun p => v ω (N.order (x ω) S p) :=
  route N (fun ω (s : Fin S) => N.exchanges (x ω) s) (fun ω s p => v ω (N.order (x ω) s p))
    fun ω _ _ _ => congrArg (v ω) (N.order_succ ..)

/-- **Registers go back to where their keys came from.** -/
theorem backward : Turns (S * Fintype.card C * (2 * Fintype.card Y + 14)) (2 * S + Fintype.card Y / 2 + 8)
    (fun ω => N.settings S (x ω) ⧺ uncurry fun p => v ω (N.order (x ω) S p)) fun ω => uncurry (v ω) := by
  refine (route (fun s => N (S - (s + 1))) (fun ω (s : Fin S) => N.exchanges (x ω) (S - (s + 1)))
    (fun ω s p => v ω (N.order (x ω) (S - s) p)) fun ω s c b => ?_).rewire
    (Sum.map (Prod.map Fin.rev id) id) inr (by rintro _ (_ | _) <;> rfl) fun ω p => ?_
  · simp only [show S - s = S - (s + 1) + 1 by omega, N.order_succ, ← Bool.xor_assoc, Bool.xor_self,
      Bool.false_xor]
  · rw [Nat.sub_self]
    rfl

end Turns
end ShannonKEM.KEM.Simulation
