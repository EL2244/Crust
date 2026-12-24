import WalkingOut.DiffieHellman.Circuits
import WalkingOut.DiffieHellman.PermutationCircuits

/-!
# How Bob brings the offset to 1, in each row of the table

In a nilpotent group he corrects by the offset, as if the group were abelian. In a symmetric or alternating group he
removes one transposition or one 3-cycle at a time. The paper has him keep a factorization of the offset. Here he keeps
only the offset, and takes a move that leaves it with more fixed points. This gives the same number of steps.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Equiv Finset
variable {G : Type} [Group G] {L n k : ℕ}

/-- Enough gates for Bob's rule in every row, where `s` is the number of moves plus the number of steps. -/
def descentSize (s : ℕ) : ℕ := 6 * (s + 2) ^ 4

variable (G) in
/-- A row of the table: `G` has an efficient descent with `D` moves that takes `L` steps. -/
def HasDescent [Bits G] (D L : ℕ) : Prop := ∃ R : Descent G D, R.Descends L ∧ R.Sized (descentSize (D + L))

/-! ## Corrections -/

variable (G) in
/-- Bob makes no move, and his correction is the offset. -/
def correctByOffset : Descent G 1 := { move := fun _ => 1, index := fun _ => 0, correction := id }

open scoped commutatorElement in
/-- The new offset `o⁻¹ h⁻¹ o h` is a commutator. -/
theorem next_correctByOffset (o h : G) : (correctByOffset G).next o h = ⁅o⁻¹, h⁻¹⁆ := by
  simp [correctByOffset, Descent.next, commutatorElement_def]

variable [Bits G]

/-- **Nilpotent groups.** Each step takes the offset one term down the lower central series. -/
theorem descent_nilpotent [Group.IsNilpotent G] (short : Group.nilpotencyClass G ≤ L) : HasDescent G 1 L := by
  refine ⟨correctByOffset G, ?_, (IsProj.const _).hasCirc, IsProj.id.hasCirc⟩
  apply Descent.descends_of_progress _ fun j o => o ∈ (⊤ : Subgroup G).lowerCentralSeries (L - j)
  case start => simp
  case arrived => simp [Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 short]
  case progress =>
    intro j lt o h deep
    rw [next_correctByOffset, show L - j = L - (j + 1) + 1 by omega]
    exact Subgroup.commutator_mem_commutator (inv_mem deep) (Subgroup.mem_top _)

/-- **Abelian groups** are the case of one step. -/
theorem descent_abelian {G : Type} [CommGroup G] [Bits G] : HasDescent G 1 1 :=
  descent_nilpotent CommGroup.nilpotencyClass_le_one

/-! ## Moves -/

/-- Let `G` be a group of permutations of `n` points, in which only the identity moves `k` points or fewer. Suppose that
every other element is shortened by one of the `moves`. Bob tries them all, and arrives in `n - k` steps, since a mask
only relabels the points that the offset moves. That `k` is small matters only for the size of his circuit. -/
theorem descent_of_permutations (ι : G →* Perm (Fin n)) (written : IsProj ι) (moves : Finset G) (small : k ≤ 2)
    (arrived : ∀ o, #(ι o).support ≤ k → o = 1) (shortens : ∀ o ≠ 1, ∃ m ∈ moves, Shortens (ι m) (ι o)) :
    HasDescent G (#moves + 1) (n - k) := by
  classical
  let move : Fin (#moves + 1) → G := Fin.cons 1 fun u => moves.equivFin.symm u
  have some_move (o : G) : ∃ u, Shortens (ι (move u)) (ι o) := by
    obtain rfl | ne := eq_or_ne o 1
    · exact ⟨0, by simpa [move] using shortens_one⟩
    · obtain ⟨m, listed, helps⟩ := shortens o ne
      exact ⟨(moves.equivFin ⟨m, listed⟩).succ, by simpa [move] using helps⟩
  obtain ⟨index, size, helps⟩ :=
    exists_hasCirc_choice (fun u => (hasCirc_shortens (ι (move u))).comp_proj written) some_move
  refine ⟨⟨move, index, fun _ => 1⟩, ?descends, size.mono ?size, (IsProj.const _).hasCirc⟩
  case descends =>
    refine Descent.descends_of_progress _ (fun j o => #(ι o).support ≤ k + j)
      (fun o => (card_finset_fin_le _).trans le_add_tsub) arrived fun j _ o h near => ?_
    calc #(ι (1⁻¹ * h⁻¹ * ((move (index o))⁻¹ * o) * h)).support
      _ = #((ι (move (index o)))⁻¹ * ι o).support := by
        simpa only [inv_one, one_mul, map_mul, map_inv, inv_inv] using Perm.card_support_conj (σ := (ι h)⁻¹)
      _ ≤ #(ι o).support - 1 := (helps o).card_support_le
      _ ≤ k + j := by omega
  case size =>
    rw [descentSize]
    set M := #moves + 1 + (n - k) + 2
    have few_moves : #moves + 1 ≤ M := by omega
    have few_points : n + 1 ≤ M := by omega
    grw [few_moves, few_points]
    nlinarith [Nat.le_self_pow three_ne_zero M]

/-- **Symmetric groups.** The moves are the identity and the transpositions. -/
theorem descent_symmetric (two : 2 ≤ n) : HasDescent (Perm (Fin n)) (1 + n.choose 2) (n - 1) := by
  have count : #{g : Perm (Fin n) | g.cycleType = {2}} = n.choose 2 := by
    simpa using Perm.card_of_cycleType_singleton (α := Fin n) le_rfl (by simpa)
  rw [add_comm, ← count]
  refine descent_of_permutations (.id _) IsProj.id _ one_le_two (fun _ => Perm.card_support_le_one.1) fun o ne => ?_
  simpa [Perm.isSwap_iff_cycleType] using exists_swap_shortens ne

/-- **Alternating groups.** The moves are the identity and the 3-cycles. -/
theorem descent_alternating (three : 3 ≤ n) : HasDescent (alternatingGroup (Fin n)) (1 + 2 * n.choose 3) (n - 2) := by
  have count : #{g : alternatingGroup (Fin n) | g.val.cycleType = {3}} = 2 * n.choose 3 := by
    simpa [Nat.odd_iff] using AlternatingGroup.card_of_cycleType_singleton (α := Fin n) (n := 3) (by simp) (by simpa)
  rw [add_comm, ← count]
  refine descent_of_permutations (alternatingGroup _).subtype (fun j => .inl ⟨j, rfl⟩) _ le_rfl
    (fun o few => Subtype.ext (eq_one_of_even_of_card_support_le o.property few)) fun o ne => ?_
  obtain ⟨m, cycle, helps⟩ := exists_threeCycle_shortens o.property (mod_cast ne)
  exact ⟨⟨m, cycle.mem_alternatingGroup⟩, (mem_filter_univ _).2 cycle, helps⟩

end WalkingOut
