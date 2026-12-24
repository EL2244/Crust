import ManyRounds.Cipher.AnotherRound
import ManyRounds.Cipher.Linearization
import ManyRounds.Encryption.Levels

/-! # Four rounds can be broken (Section 4.1)

Look at one bit of the input to the third round. Computed from the start, it is a sum of functions of two columns of the
plaintext. Computed backward from the end, it is a function of one cross of the ciphertext. -/

noncomputable section
namespace ManyRounds
open Pke Finset Filter Function Classical

variable {D u : ℕ} (C : Design D u)

/-- The two columns of the plaintext that feed the cell γ. -/
def Design.twoColumns (γ : Cell D) (p : State D C.K) : Fin 2 × Fin D → Word C.K := fun k => p (C.cell 0 (γ k.1) 0 k.2)

/-- The words that the column c feeds. -/
def Design.cross (c : Fin D) : State D C.K →+ (Fin 2 × Fin D → Word C.K) :=
  AddMonoidHom.mk' (fun y k => y (Cell.fedBy k.1 c k.2)) fun _ _ => rfl

private theorem exists_function {α β : Type} {part : α → β} {f : α → F2} (h : ∀ x x', part x = part x' → f x = f x') :
    ∃ g : β → F2, ∀ x, g (part x) = f x :=
  ⟨_, FactorsThrough.extend_apply (f := part) (g := f) (fun x x' => h x x') 0⟩

theorem Design.four_round_relation (β : Cell D) (key : Fin 4 → Cell D → Equiv.Perm (Word C.K)) :
    ∃ (f : Cell D → _ → F2) (g : _ → F2),
      (∀ p, ∑ γ, f γ (C.twoColumns γ p) = g (C.cross (C.column 2 β) (C.cipher 4 key p))) ∧
        ∃ y, g (C.cross (C.column 2 β) y) ≠ g 0 := by
  obtain ⟨i, one⟩ := C.K.exists_bit_one
  let boxes (j : Fin 4) (x : State D C.K) : State D C.K := fun γ => key j γ (x γ)
  let first (p : State D C.K) := boxes 1 (C.mix 0 (boxes 0 p))
  let last (x : State D C.K) := boxes 3 (C.mix 2 (boxes 2 x))
  have halves (p) : C.cipher 4 key p = last (C.mix 1 (first p)) := by
    simp only [C.cipher_succ]
    simp only [Design.cipher, network, Fin.foldl_zero]
    rfl
  have forward (γ : Cell D) := exists_function (part := C.twoColumns γ)
    (f := fun p => if C.column 1 γ = β 0 then bit i (C.matrix 1 (β 0) 0 (β 1) (γ 0) * first p γ 0) else 0)
    fun p p' same => by
      have : C.mix 0 (boxes 0 p) γ = C.mix 0 (boxes 0 p') γ := funext fun s => C.mix_congr fun δ here => by
        have := congrFun same (s, δ 0)
        simp only [twoColumns, ← here, cell_column] at this
        simp only [boxes, this]
      rw [show first p γ = first p' γ from congrArg (key 1 γ) this]
  choose f hf using forward
  obtain ⟨g, hg⟩ := exists_function (part := fun x => C.cross (C.column 2 β) (last x)) (f := fun x => bit i (x β 0))
    fun x x' same => congrArg (fun σ : Word C.K => bit i (σ 0)) <| (key 2 β).injective <| funext fun s =>
      C.mix_column_injective (y := boxes 2 x) (y' := boxes 2 x') β s fun k =>
        congrFun ((key 3 _).injective (congrFun same (s, k))) s
  refine ⟨f, g, fun p => ?_, ?_⟩
  · simp only [halves, hf, hg]
    rw [← sum_filter, ← bit_sum]
    rfl
  · by_contra! constant
    exact zero_ne_one ((bit_zero i).symm.trans ((hg 0).symm.trans ((constant _).trans
      ((constant _).symm.trans ((hg 1).trans one)))))

theorem Design.four_rounds_not_secure (wide : 9 ≤ D) (long : D ^ 2 + 200 ≤ 4 ^ u) {Seed : Type} [Finite Seed]
    [Nonempty Seed] (key : Seed → Fin 4 → Cell D → Equiv.Perm (Word C.K)) :
    ¬KPA (fun s => C.cipher 4 (key s)) ((4 ^ u) ^ (4 * D + 1)) ((4 ^ u) ^ (D ^ 2 * 14)) := by
  rw [pow_mul, ← C.card_state]
  refine mt KPA.lookUniform
    (Linearization.not_secure _ _ (fun s => C.four_round_relation (fun _ => ⟨0, by omega⟩) (key s)) ?_ ?_)
  · rw [Design.card_cell, Fintype.card_fun, C.card_word, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    generalize 4 ^ u = N at *
    have pos : 1 ≤ N ^ (2 * D) := Nat.pow_pos (by omega)
    calc _ ≤ ((D ^ 2 + 1) * N ^ (2 * D) + N ^ (2 * D)) * N ^ (2 * D) := Nat.mul_le_mul_right _ (by omega)
      _ = (D ^ 2 + 2) * N ^ (4 * D) := by ring
      _ ≤ _ := by rw [pow_succ' N]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [C.card_state]
    generalize 4 ^ u = N at *
    calc _ ≤ N * (N ^ (4 * D + 1)) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ (8 * D + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith only [wide])

theorem four_rounds_are_broken : Statements.FourRoundsAreBroken := by
  intro r few θ pos
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / θ)
  filter_upwards [eventually_ge_atTop 9, eventually_ge_atTop (5 * b)] with D wide wider
  -- To break fewer rounds, append some.
  have broken (k r : ℕ) (total : r + k = 4) : ∃ J, ∀ u, D ^ 2 + 200 ≤ 4 ^ u → ∀ (C : Design D u) (Seed : Type)
      [Finite Seed] [Nonempty Seed] (key : Seed → Fin r → Cell D → Equiv.Perm (Word C.K)),
      ¬KPA (fun s => C.cipher r (key s)) ((4 ^ u) ^ (4 * D + 1)) ((4 ^ u) ^ J) := by
    induction k generalizing r with
    | zero => obtain rfl : r = 4 := total; exact ⟨_, fun u long C _ _ _ => C.four_rounds_not_secure wide long⟩
    | succ k ih =>
      obtain ⟨J, broken⟩ := ih (r + 1) (by omega)
      refine ⟨J + (4 * D + 1 + D ^ 2 * 3) + 1, fun u long C _ _ _ _ secure =>
        broken u long C _ _ (C.append_round (secure.mono le_rfl ?_))⟩
      rw [← pow_add]
      exact Pke.pow_add_pow_le (by omega) _ _
  obtain ⟨J, broken⟩ := broken (4 - r) r (by omega)
  refine ⟨J, eventually_atTop.2 ⟨D ^ 2 + 200, fun u long C _ _ _ key secure =>
    broken u (long.trans (Nat.lt_pow_self (by decide)).le) C _ key
      (secure.mono (pow_le_plaintexts (b := b) ?_ (by nlinarith only [wide, wider]) pos u) le_rfl)⟩⟩
  rw [mul_comm, ← div_le_iff₀ pos]
  exact hb.le

end ManyRounds
