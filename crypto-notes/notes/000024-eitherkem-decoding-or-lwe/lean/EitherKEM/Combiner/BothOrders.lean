import EitherKEM.Circuits.LWE
import EitherKEM.Combiner.Cost
import EitherKEM.Combiner.LWEHeads
import EitherKEM.Combiner.ShannonHeads
/-!
# EitherKEM as a hybrid, with either component first

To apply the general theorem, we check that EitherKEM is small enough, and that Eve's hint says nothing about the
secrets of the hard component beyond its ζ.
-/
noncomputable section
namespace EitherKEM.Combiner
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (IsProj)
variable {L : Level} (X : L.Implementation) {J h d : ℕ}

/-- ShannonKEM's own game differs from ours only in the answer to a challenge. -/
theorem shannon_game_eq {accepts} (ignores : IgnoresChallenges (J := J) (h := h) (d := d) accepts) (real) :
    X.shannonKEM.game (fun H σ _ => X.shannonKEM.ζ H σ) accepts real =
      X.shannon.game (h := h) (d := d) accepts real := by
  refine Law.ex_congr _ fun H => Law.ex_congr _ fun σ => ?_
  simp only [KEM.oracles_eq, Level.Implementation.shannonKEM]
  cases Params.keyGen H σ
  · rfl
  exact Law.ex_congr _ fun x => Law.ex_congr _ fun random => ignores _ _ _ rfl fun q new =>
    (ite_eq_right (not_exists.2 new)).trans (ite_eq_right (not_exists.2 new)).symm

/-- Eve's hint, given both secrets ζ and the secrets of both components. -/
def told (exposed : Set Part) (ω₁ : Secrets L.code.Point J) (ω₂ : Secrets L.Point J) (ζ : Seed × Seed) :
    Bits (L.Hint J) :=
  (ζ.1 ⧺ ζ.2) ⧺ (if .shannon ∈ exposed then ω₁.1 ⧺ fun (c, i) => ω₁.2 c i else 0) ⧺
    (if .lwe ∈ exposed then ω₂.1 ⧺ fun (c, i) => ω₂.2 c i else 0)

theorem isProj_told (exposed ω₁ ω₂) : IsProj (told (L := L) (J := J) exposed ω₁ ω₂) :=
  (IsProj.id.fst.sumElim IsProj.id.snd).sumElim (.const _)

/-! ## Sizes and gates -/

variable [L.Listed]

theorem lengths : Fintype.card L.code.KeyPosition + Fintype.card L.KeyPosition₂ ≤ 2 ^ 25 ∧
    Fintype.card L.code.CiphertextPosition + Fintype.card L.CiphertextPosition₂ ≤ 2 ^ 25 ∧ L.κ ≤ 2 ^ 10 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rcases L.cases with rfl | rfl | rfl <;> decide

theorem input_length (few : J ≤ 2 ^ 20) : Fintype.card (L.Input J) ≤ 2 ^ 50 := by
  refine le_trans (b := Fintype.card (L.Input (2 ^ 20))) ?_ ?_ <;>
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  · gcongr
  · rcases L.cases with rfl | rfl | rfl <;> decide

theorem circuit_for_final : HashCircuit
    (fun H (p : Key L.code × Key L.code × Bits L.KeyPosition × Bits L.CiphertextPosition) =>
      L.finalRegion.read H (p.1, p.2.1, X.aux.eval (p.2.2.1 ⧺ p.2.2.2))) (2 ^ 32) 1 := by
  have given := IsProj.id (α := Key L.code × Key L.code × Bits L.KeyPosition × Bits L.CiphertextPosition)
  have aux := hasCirc_eval X.aux (isProj_at (given.snd.snd.fst.sumElim given.snd.snd.snd))
  have hash := hashCircuit_slice L.code 27 (((given.fst.append given.snd.fst).comp IsProj.id.fst).append
    (IsProj.id (α := _ × Bits (Fin (1024 - 2 * L.κ)))).snd) 0 L.κ 1 (by have := lengths (L := L); omega)
  exact (((HashCircuit.circuit aux).share hash).mono (by have := X.small.2; omega) le_rfl).congr
    fun H _ => (X.combine_eq H ..).symm

/-! ## The two orders -/

/-- EitherKEM, with ShannonKEM as the hard component. -/
def shannonFirst : Hybrid L.code L.code.Point L.code.KeyPosition L.code.CiphertextPosition
    L.Point L.KeyPosition₂ L.CiphertextPosition₂ (Fin (1024 - 2 * L.κ)) where
  hard := X.shannonKEM
  other := X.lweKEM
  final := L.finalRegion
  aux pk ct := X.aux.eval (pk ⧺ ct)
  hard_uses := Shannon.uses X
  other_uses := LWE.uses X
  heads := LWE.heads X
  separate := by rw [L.finalRegion_domain]; decide

/-- EitherKEM with its two parts exchanged, so that the LWE component is the hard one. -/
def lweFirst : Hybrid L.code L.Point L.KeyPosition₂ L.CiphertextPosition₂
    L.code.Point L.code.KeyPosition L.code.CiphertextPosition (Fin (1024 - 2 * L.κ)) where
  hard := X.lweKEM
  other := X.shannonKEM
  final := exchangeKeys L.finalRegion
  aux pk ct := X.aux.eval (exchanged pk ⧺ exchanged ct)
  hard_uses := LWE.uses X
  other_uses := Shannon.uses X
  heads := Shannon.heads X
  separate := by simp only [exchangeKeys, Region.comap, L.finalRegion_domain]; decide

theorem shannonFirst_small : (shannonFirst X).IsSmall := ⟨lengths, circuit_for_final X⟩

theorem lweFirst_small : (lweFirst X).IsSmall := by
  have exchange {A B : Type} [Finite A] [Finite B] : IsProj (exchanged : Bits (A ⊕ B) → _) :=
    (isProj_comp .id inr).sumElim (isProj_comp .id inl)
  have final := (circuit_for_final X).comp_proj <| IsProj.id.snd.fst.prodMk <|
    IsProj.id.fst.prodMk ((exchange.comp IsProj.id.snd.snd.fst).prodMk (exchange.comp IsProj.id.snd.snd.snd))
  obtain ⟨key, ciphertext, length⟩ := lengths (L := L)
  exact ⟨⟨(Nat.add_comm ..).trans_le key, (Nat.add_comm ..).trans_le ciphertext, length⟩,
    final.congr fun _ _ => read_exchangeKeys L.finalRegion ..⟩

variable {exposed : Set Part} (accepts : L.queries.Oracles → Bits (L.Input J) → ℝ)

/-- If ShannonKEM is not exposed, Eve's hint does not depend on its secrets. -/
theorem advantage_shannonFirst (hidden : Part.shannon ∉ exposed) : X.advantage exposed accepts =
    (shannonFirst X).kem.advantage ((shannonFirst X).hint (told exposed 0)) (rewired accepts id id id) := by
  have hint : X.hint (J := J) exposed = (shannonFirst X).hint (told exposed 0) := by
    funext H σ x
    simp only [Level.Implementation.hint, Hybrid.hint, told, ite_eq_right hidden]
    rfl
  rw [rewired_id, ← hint]
  simp only [Hybrid.kem, shannonFirst, ← X.combine_eq]
  rfl

/-- The same for the LWE component, after exchanging the two. -/
theorem advantage_lweFirst (hidden : Part.lwe ∉ exposed) : X.advantage exposed accepts =
    (lweFirst X).kem.advantage ((lweFirst X).hint fun ω ζ => told exposed ω 0 (ζ.2, ζ.1))
      (rewired accepts exchangeInput swap swap) := by
  refine (advantage_exchange ..).trans <|
    congrArg₂ (fun combine hint => (hybrid X.lweKEM X.shannonKEM combine).advantage hint _) ?_ ?_
  · simp only [X.combine_eq, lweFirst, read_exchangeKeys]
  · funext H σ x
    simp only [Level.Implementation.hint, Hybrid.hint, told, ite_eq_right hidden]
    rfl

end EitherKEM.Combiner
