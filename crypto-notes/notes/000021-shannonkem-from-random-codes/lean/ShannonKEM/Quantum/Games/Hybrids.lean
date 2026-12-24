import ShannonKEM.Hashing.Resampling
import ShannonKEM.Quantum.Games.ChainWork
import ShannonKEM.Quantum.Programs.Basic
/-!
# The two tests play the games

A test writes its input into the rows of the generator. Uniform rows leave the hash function uniform.
So on uniform input both tests play the game with a uniform key. On syndromes, the test of the key
plays the game before that one, and the test of the slots plays the game after it.
-/
noncomputable section
namespace ShannonKEM.KEM.Params
open Classical Sum
variable {P : Params} {S : ℕ} (H : P.Hash) (seed : Seed) (Δ : ℕ → Bits (Fin P.k ⊕ Fin P.ℓA))

theorem agree_addToRows (use : ℕ) (h : use ≠ 1 := by decide) : Agree use (addToRows H seed Δ) H :=
  fun q hq => by simp [addToRows, hq, h]

theorem addToRows_addToRows : addToRows (addToRows H seed Δ) seed Δ = H :=
  funext fun q => by simp only [addToRows, add_assoc, ZModModule.add_self, add_zero]

theorem row_addToRows (size : P.k + P.ℓA ≤ 2 ^ 24) {i : ℕ} (hi : i < 2 ^ 32) :
    row (addToRows H seed Δ) seed i = row H seed i + Δ i := by
  have bit (p : ℕ) (hp : p < 2 ^ 24) :
      bitAt (addToRows H seed Δ (hashInput 1 (i + 2 ^ 32 * (p / 1088)) seed 0 0)) (p % 1088) =
        bitAt (H (hashInput 1 (i + 2 ^ 32 * (p / 1088)) seed 0 0)) (p % 1088) +
          if p < P.k then bitAt (Δ i ∘ inl) p else bitAt (Δ i ∘ inr) (p - P.k) := by
    rw [addToRows, ite_eq_left ⟨useOf_hashInput, rfl, rfl, rfl⟩, blockOf_hashInput (by decide) (by omega),
      show (i + 2 ^ 32 * (p / 1088)) % 2 ^ 32 = i by omega,
      show (i + 2 ^ 32 * (p / 1088)) / 2 ^ 32 = p / 1088 by omega]
    simp only [bitAt_of_lt _ (Nat.mod_lt p (by decide : 0 < 1088)), Pi.add_apply, slice, Nat.div_add_mod]
  funext r
  rcases r with r | r <;> have := r.2 <;> refine (bit _ (by omega)).trans (congrArg (_ + ·) ?_) <;> simp

theorem matrix_withMatrix (size : P.k + P.ℓA ≤ 2 ^ 24) (A : Table (Fin P.k) (Fin P.k)) :
    matrix (withMatrix H seed A) seed = .of A := by
  ext i c
  have := i.2
  rw [matrix, Matrix.of_apply, withMatrix, row_addToRows _ _ _ size (by omega), dite_eq_left i.2]
  show matrix H seed i c + (matrix H seed i c + A i c) = _
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, Matrix.of_apply]

/-- Adding to the rows is a bijection, if what is added does not depend on them. -/
private theorem ex_addToRows (Δ : P.Hash → ℕ → Bits (Fin P.k ⊕ Fin P.ℓA))
    (blind : ∀ H Δ', Δ (addToRows H seed Δ') = Δ H) (g : P.Hash → ℝ) :
    ((unif P.Hash).ex fun H => g (addToRows H seed (Δ H))) = (unif P.Hash).ex g :=
  have twice (H) : addToRows (addToRows H seed (Δ H)) seed (Δ (addToRows H seed (Δ H))) = H := by
    rw [blind, addToRows_addToRows]
  ex_unif_equiv ⟨fun H => addToRows H seed (Δ H), fun H => addToRows H seed (Δ H), twice, twice⟩ g

/-- Writing a uniform value into the rows is the same as adding one. -/
private theorem ex_overwrite {V : Type} [AddCommGroup V] [Finite V] (old : P.Hash → V)
    (Δ : V → P.Hash → ℕ → Bits (Fin P.k ⊕ Fin P.ℓA))
    (blind : ∀ v H Δ', Δ v (addToRows H seed Δ') = Δ v H) (g : P.Hash → ℝ) :
    ((unif V).ex fun v => (unif P.Hash).ex fun H => g (addToRows H seed (Δ (old H + v) H))) =
      (unif P.Hash).ex g := by
  rw [Law.ex_comm, Law.ex_congr _ fun H =>
    ex_unif_comp (law_add_left (old H)) fun v => g (addToRows H seed (Δ v H)), Law.ex_comm,
    Law.ex_congr _ fun v => ex_addToRows seed (Δ v) (blind v) g, Law.ex_const]

theorem ex_withMatrix (g : P.Hash → ℝ) :
    ((unif _).ex fun A => (unif P.Hash).ex fun H => g (withMatrix H seed A)) = (unif P.Hash).ex g :=
  ex_overwrite seed (fun H i c => matrix H seed i c) (fun A _ i => if h : i < P.k then A ⟨i, h⟩ ⧺ 0 else 0)
    (fun _ _ _ => rfl) g

theorem ex_plant (pk : P.PublicKey) (x : P.Point) (g : P.Hash → ℝ) :
    ((unif _).ex fun v => (unif P.Hash).ex fun H => g (plant H pk x v)) = (unif P.Hash).ex g :=
  ex_overwrite (pk ∘ inl) (fun H => remainder H (pk ∘ inl) (encrypt H pk x))
    (fun v H i => if h : P.k ≤ i ∧ i - P.k < P.slots ∧ i - P.k ≠ P.code.selectedSlot
      (masks H (slice (coins H (pk ∘ inl) x) 320)) (x ∘ inr) ((i - P.k) / 2 ^ P.code.b)
      then v ⟨i - P.k, h.2.1⟩ else 0)
    (fun _ H Δ => by rw [masks_congr (agree_addToRows H _ Δ 2),
      coins_congr (agree_addToRows H _ Δ 5) (agree_addToRows H _ Δ 6)]) g

private theorem ex_parts {A B Ω : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite Ω]
    [Nonempty Ω] (join : A → B → Ω) (split : Ω → A × B) (left : ∀ p : A × B, split (join p.1 p.2) = p)
    (right : ∀ ω, join (split ω).1 (split ω).2 = ω) (φ : Ω → ℝ) :
    (unif Ω).ex φ = (unif A).ex fun a => (unif B).ex fun b => φ (join a b) :=
  (ex_unif_equiv ⟨fun p : A × B => join p.1 p.2, split, left, right⟩ φ).symm.trans (ex_unif_pair _)

variable (φ : P.Stage S → ℝ) (ζ : Seed) (x : Fin S → P.Point)

/-! ## The key -/

theorem keyTest_uniform : (unif _).ex (keyTest φ seed ζ x) = uniformKeyAt seed ζ x φ := by
  rw [ex_parts (fun y (A : Table (Fin P.k) (Fin P.k)) => (fun p => A p.1 p.2) ⧺ y)
    (fun data : Bits P.KeyData => (data ∘ inr, fun c r => data (inl (c, r)))) (fun _ => rfl)
    fun _ => funext fun i => by cases i <;> rfl]
  exact Law.ex_congr _ fun y => ex_withMatrix seed fun H => φ (simulatedStage H (seed ⧺ y) ζ x)

theorem keyTest_syndromes (size : P.k + P.ℓA ≤ 2 ^ 24) (μ : Law (Fin P.ℓA → P.SecretVector)) :
    ((unif (Table (Fin P.k) (Fin P.k))).ex fun A => μ.ex fun e => keyTest φ seed ζ x
      ((fun (c, r) => A c r) ⧺ fun (i, c) => e i (inl c) + A c ⬝ᵥ (e i ∘ inr))) =
    μ.ex fun e => (unif P.Hash).ex fun H => φ (simulatedStage H (publicKey H ⟨seed, e, ζ⟩) ζ x) := by
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun e => ?_)
  rw [← ex_withMatrix seed]
  simp only [publicKey, matrix_withMatrix _ _ size]
  rfl

/-! ## The slots -/

/-- `Â` from its two parts. -/
private def extended (y : Bits (Fin P.ℓA × Fin P.k)) (A : Table (Fin P.k) (Fin P.k)) :
    Table (Fin P.k ⊕ Fin P.ℓA) (Fin P.k) := (fun r c => A c r) ⧺ fun i c => y (i, c)

private theorem ex_extended (g : Table (Fin P.k ⊕ Fin P.ℓA) (Fin P.k) → ℝ) :
    (unif _).ex g = (unif _).ex fun y => (unif _).ex fun A => g (extended y A) :=
  ex_parts extended (fun C => (fun p => C (inr p.1) p.2, fun c r => C (inl r) c)) (fun _ => rfl)
    (fun _ => funext fun i => by cases i <;> rfl) g

theorem slotTest_uniform (n : Fin S) :
    (unif _).ex (slotTest φ n seed ζ x) = uniformKeyAt seed ζ x φ := by
  rw [ex_parts (fun (C : Table _ _) (v : Table _ _) => (fun p => C p.1 p.2) ⧺ fun p => v p.1 p.2)
    (fun data : Bits P.SlotData => (fun r c => data (inl (r, c)), fun s r => data (inr (s, r))))
    (fun _ => rfl) fun _ => funext fun i => by cases i <;> rfl, ex_extended]
  refine Law.ex_congr _ fun y => ?_
  let g H := φ (simulatedStage H (seed ⧺ y) ζ x)
  exact (Law.ex_comm _ _ _).trans <| (Law.ex_congr _ fun v =>
    ex_withMatrix seed fun H => g (plant H (seed ⧺ y) (x n) v)).trans (ex_plant _ _ g)

theorem slotTest_syndromes (size : P.k + P.ℓA ≤ 2 ^ 24) (n : Fin S) :
    ((unif (Table (Fin P.k ⊕ Fin P.ℓA) (Fin P.k))).ex fun C => P.slotVectors.ex fun e =>
      slotTest φ n seed ζ x ((fun (r, c) => C r c) ⧺ fun (s, r) => syndrome (.of C) (e s) r)) =
    plantedAt seed ζ x n φ := by
  refine (ex_extended _).trans (Law.ex_congr _ fun y => ?_)
  have same (H A) : extendedMatrix (withMatrix H seed A) (seed ⧺ y) = .of (extended y A) :=
    congrArg (extended y) (matrix_withMatrix H seed size A)
  rw [← ex_withMatrix seed]
  simp only [same]
  exact Law.ex_congr _ fun A => Law.ex_comm _ _ _

end ShannonKEM.KEM.Params
