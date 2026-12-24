import PlantedXor.Factoring.Shorter
import PlantedXor.FreshNoise.TopUp.Frames
import PlantedXor.FreshNoise.TopUp.Linearize
import Shared.Complexity.PolyTime.Calculus.Blocks
import Shared.LinearAlgebra.GrowthTactic

/-!
# Noise whose inner dimension is secret (Steps 1 to 3 of Lemma 15.1)

The binary digits of a number select blocks of ranks 1, 2, 4, …, and a uniform frame turns these blocks into noise. All
members together have too many digits for a coefficient vector. So we mask the digits, by Lemma 12.2, and make the
resulting product linear in its small secrets.
-/

noncomputable section
namespace PlantedXor.TopUp
open Complexity Cryptography Factoring Filter
open scoped Kronecker

set_option synthInstance.maxSize 2048

section
variable {J : Type} [Fintype J] [DecidableEq J] {n b W : ℕ}

/-- The blocks in the frame `O`, as a product with one factor. Its secret is linear in the digits of member `j`. -/
def framedBlocks (O : Frame n (Fin b × Fin W)) (j : J) :
    Word (Fin n) (Fin n) (Fin b × Fin W) 1 × (Fin 1 → J × Fin b → Matrix (Fin b) (Fin b) F2) :=
  ((O.1 * doubling b W, fun _ => 0, O.2), fun _ k => Matrix.diagonal fun i => if k = (j, i) then 1 else 0)

theorem wordValue_framedBlocks (O : Frame n (Fin b × Fin W)) (j : J) (r : J → ℕ) :
    (wordValue (framedBlocks O j).1 fun i => ∑ k : J × Fin b, bin b (r k.1) k.2 • (framedBlocks O j).2 i k) =
      O.1 * (doubling b W * (Matrix.diagonal (bin b (r j)) ⊗ₖ (1 : Matrix (Fin W) (Fin W) F2))) * O.2 := by
  have secret (i : Fin 1) :
      ∑ k : J × Fin b, bin b (r k.1) k.2 • (framedBlocks O j).2 i k = Matrix.diagonal (bin b (r j)) := by
    ext x y
    by_cases h : x = y <;> simp [framedBlocks, Matrix.sum_apply, h]
  simp only [secret]
  simp [wordValue, framedBlocks, Matrix.mul_assoc]

variable {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] {Λ : ℕ}
  (shorten : (J → Word (Fin n) (Fin n) (Fin b × Fin W) 1 × (Fin 1 → J × Fin b → Matrix (Fin b) (Fin b) F2)) →
    (J × Fin b → F2) → Law ((J → Word (Fin n) (Fin n) (R × I) Λ) × (Fin Λ → Matrix R R F2)))

/-- Frame the blocks, mask the digits of the numbers `r j` with the procedure `shorten`, and make the products linear. -/
def drawNoise (further : ℕ) (r : J → ℕ) : Law ((J → Option (Fin Λ × R × R) → Square n) × (Option (Fin Λ × R × R) → F2)) :=
  (unif (J → Frame n (Fin b × Fin W))).bind fun O =>
    (shorten (fun j => framedBlocks (O j) j) fun k => binDigit (r k.1) k.2.val).bind fun y =>
      (Law.pi fun j => drawGenerators further (y.1 j)).map fun Γ => (Γ, fun k => entries y.2 k)

/-- The combination is noise, whose inner dimension is `r j` plus a fixed number. -/
theorem drawNoise_map (further : ℕ) {r : J → ℕ} (le : ∀ j, r j ≤ W) (digits : W < 2 ^ b)
    (correct : ∀ p key, ∀ y ∈ (shorten p key).support, ∀ j,
      (wordValue (p j).1 fun i => ∑ k, key k • (p j).2 i k) = wordValue (y.1 j) y.2) :
    ((drawNoise shorten further r).map fun x j => ∑ k, x.2 k • x.1 j k) =
      Law.pi fun j => noise n (r j + (Λ * Fintype.card (R × I) + further)) := by
  have sum := framed_add_noise (n := n)
    (fun j => doubling b W * (Matrix.diagonal (bin b (r j)) ⊗ₖ (1 : Matrix (Fin W) (Fin W) F2)))
    fun _ => Λ * Fintype.card (R × I) + further
  simp only [fun j => rank_doubling ((le j).trans_lt digits) (le j)] at sum
  simp only [← sum, drawNoise, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun O => (Law.bind_congr_support _ fun y mem => ?_).trans (Law.bind_const _ _)
  have value (j) := (correct _ _ y mem j).symm.trans (wordValue_framedBlocks (O j) j r)
  rw [← Law.pi_map (fun j => drawGenerators further (y.1 j)) fun _ Γ => ∑ k, entries y.2 k • Γ k]
  simp only [drawGenerators_map, value, Law.pi_map]

end

section
universe v
variable {β : Type v} {e : β → Tree} {n b W r : β → ℕ} {Λ : ℕ}

@[ptime] theorem ptime_doubling (hb : PTime e b) (hW : PTime e W) : PTime e fun a => doubling (b a) (W a) := by
  have divided : PTime e fun a => Matrix.diagonal fun x : Fin (b a) × Fin (W a) =>
      if x.2.val / 2 ^ x.1.val = 0 then (1 : F2) else 0 := by ptime [PTime.div_pow]
  exact divided.congr fun a => by simp only [doubling, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

@[ptime] theorem ptime_framedBlocks {O : ∀ a, Frame (n a) (Fin (b a) × Fin (W a))} {j : ∀ a, Fin (r a)} (hb : PTime e b)
    (hW : PTime e W) (hr : PTime e r) (hO : PTime e O) (hj : PTime e j) : PTime e fun a => framedBlocks (O a) (j a) := by
  unfold framedBlocks
  polytime

@[ptime] theorem ptime_leftEnd {A : ∀ a, Matrix (Fin (n a)) (Fin (b a) × Fin (W a)) F2}
    {ρ : ∀ a, Masks (n a) (Fin (b a) × Fin (W a)) Λ} {i : β → Fin (Λ + 1)} (hA : PTime e A) (hρ : PTime e ρ)
    (hi : PTime e i) : PTime e fun a => leftEnd (A a) (ρ a) (i a) :=
  PTime.app (fun a => leftEnd (A a) (ρ a)) i (PTime.finCons (f := fun a i => (ρ a i).1) hA (by ptime)) hi

@[ptime] theorem ptime_linearized {w : ∀ a, Word (Fin (n a)) (Fin (n a)) (Fin (b a) × Fin (W a)) Λ}
    {ρ : ∀ a, Masks (n a) (Fin (b a) × Fin (W a)) Λ} (hn : PTime e n) (hb : PTime e b) (hW : PTime e W) (hw : PTime e w)
    (hρ : PTime e ρ) : PTime e fun a => linearized (w a) (ρ a) := by
  unfold linearized
  polytime

@[ptime] theorem ptime_generators {w : ∀ a, Word (Fin (n a)) (Fin (n a)) (Fin (b a) × Fin (W a)) Λ}
    {ρ : ∀ a, Masks (n a) (Fin (b a) × Fin (W a)) Λ} {N : ∀ a, Square (n a)}
    {k : ∀ a, Option (Fin Λ × Fin (b a) × Fin (b a))}
    (hn : PTime e n) (hb : PTime e b) (hW : PTime e W) (hw : PTime e w) (hρ : PTime e ρ) (hN : PTime e N) (hk : PTime e k) :
    PTime e fun a => generators (w a) (ρ a) (N a) (k a) := by
  unfold generators
  polytime

@[ptime] theorem papprox_drawGenerators {w : ∀ a, Word (Fin (n a)) (Fin (n a)) (Fin (b a) × Fin (W a)) Λ} (hn : PTime e n)
    (hb : PTime e b) (hW : PTime e W) (hr : PTime e r) (hw : PTime e w) : PApprox e fun a => drawGenerators (r a) (w a) := by
  unfold drawGenerators
  polytime

end

variable {D : ℕ} {α : Type} [Setting D α]

/-- The binary digits of a number up to `q ^ c` can be counted with one digit. -/
theorem sized_binaryDigits (c : ℕ) : Sized (fun a : α => Fin (u a * c + 1)) 1 := by
  have few : ∀ᶠ u : ℕ in atTop, u * c + 1 ≤ 2 ^ u := by growth
  exact .fin (by fast) ((few.comap u).mono fun a le => by rwa [pow_one])

/-- The positions of the coefficient vector: a constant, and the entries of `Λ` secrets with four digits. -/
abbrev Entry (Λ : ℕ) (a : α) : Type := Option (Fin Λ × Fin (q a ^ 4) × Fin (q a ^ 4))

/-- Given a secret rank `r j` for each member, one can draw public matrices and one short coefficient vector. The public
matrices do not reveal the ranks, and their combination is noise of the inner dimension `q ^ (e + 16) - r j`. -/
theorem secret_noise (α : Type) [Setting D α] (d l e : ℕ) (spare : 2 * D * (d + 1) ≤ e) (admissible : d < longest α) :
    ∃ (Λ : ℕ) (draw : ∀ a : α, (Fin (q a ^ d) → ℕ) → Law ((Fin (q a ^ d) → Entry Λ a → Square (q a ^ l)) × (Entry Λ a → F2)))
      (simulate : ∀ a : α, Law (Fin (q a ^ d) → Entry Λ a → Square (q a ^ l))), Sampled draw ∧ PApprox code simulate ∧
      Hybrid (fun a r => (draw a r).map Prod.fst) (fun a _ => simulate a) ∧
      ∀ᶠ a in large α, ∀ r, (∀ j, r j ≤ q a ^ (e + 1)) →
        ((draw a r).map fun x j => ∑ k, x.2 k • x.1 j k) = Law.pi fun j => noise (q a ^ l) (q a ^ (e + 16) - r j) := by
  obtain ⟨Λ, long⟩ : ∃ Λ, 4 * (D * (d + 1)) * 1 ≤ Λ := ⟨_, le_rfl⟩
  have members := Sized.digits (α := α) d
  obtain ⟨run, simulate, hrun, hsimulate, correct, hides⟩ := exact_shortening (A := fun a => Fin (q a ^ l)) members.listed
    (Sized.digits l).listed (members.prod (sized_binaryDigits (e + 1))) (sized_binaryDigits (e + 1)) (.digits (e + 1))
    ⟨d.succ_pos, admissible⟩ (by rw [← Nat.mul_assoc]; omega) long
  -- Further noise brings the inner dimension up to a power of `q`.
  obtain ⟨further, hfurther, total⟩ : ∃ further : α → ℕ, PTime code further ∧ ∀ᶠ a in large α,
      q a ^ (e + 1) + (Λ * (q a ^ 4 * q a ^ (1 + (e + 1))) + further a) = q a ^ (e + 16) := by
    refine ⟨fun a => q a ^ (e + 16) - (q a ^ (e + 1) + Λ * (q a ^ 4 * q a ^ (1 + (e + 1)))), by fast,
      (eventually_le_q (1 + Λ)).mono fun a le => ?_⟩
    dsimp only
    rw [← Nat.add_assoc (q a ^ _), ← pow_add, Nat.add_sub_cancel']
    calc _ ≤ q a ^ (e + 15) + Λ * q a ^ (e + 15) := by gcongr q a ^ ?_ + Λ * q a ^ ?_ <;> omega
      _ = (1 + Λ) * q a ^ (e + 15) := by ring
      _ ≤ q a ^ (e + 16) := by grw [le, ← pow_succ']
  refine ⟨Λ, fun a r => drawNoise (run a) (further a) fun j => q a ^ (e + 1) - r j,
    fun a => (unif (Fin (q a ^ d) → Frame _ _)).bind fun O => (simulate a fun j => framedBlocks (O j) j).bind fun words =>
      Law.pi fun j => drawGenerators (further a) (words j), by fast, by fast, ?_, ?_⟩
  · exact hides.reduce (fun a _ => unif (Fin (q a ^ d) → Frame (q a ^ l) (Fin (u a * (e + 1) + 1) × Fin (q a ^ (e + 1)))))
      (fun a r O => (fun j => framedBlocks (O j) j, fun k => binDigit (q a ^ (e + 1) - r k.1) k.2.val))
      (fun a _ _ words => Law.pi fun j => drawGenerators (further a) (words j)) (.of_forall fun _ _ => rfl)
      (.of_forall fun _ _ => rfl)
  filter_upwards [correct, total] with a correct total r le
  rw [drawNoise_map (run a) _ (fun _ => Nat.sub_le _ _) ((pow_mul 2 _ _).symm.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
    correct]
  simp only [Fintype.card_prod, Fintype.card_fin, ← total, Nat.sub_add_comm (le _)]

end PlantedXor.TopUp
