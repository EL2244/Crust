import Superlinear.Compaction.Round

/-! # Products of many approximate factors (Section 9.2)

Cheap look-ups and translations have an error that is exponentially small in the data of one call, and we need an error
that is exponentially small in the data of all calls. One round of compaction replaces `2n` exact calls by `2n`
approximate calls and `n` exact ones. The next round has half as many calls, so at the same cost it can afford twice as
many digits of accuracy. After `T` rounds, so few calls remain that they can be done exactly. `Compaction/Error` bounds
the error of one round, `Compaction/Round` counts its gates, and `SignedSelection` has the graph.

The paper repeats the rounds where it needs them, once for restoring the degree (Section 13) and once for going back to
gates (Section 14). Here the one theorem `productWithin_of_overhead` serves both. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Compaction
variable {G J β : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Bits β]
  [AddCommGroup β] [LinearBits β] {n : ℕ}

/-- Every site in `G` has an item for each `j` in `J`. The product of `I` over all these items is within `ε` of an array
sum of size `s`. -/
def ProductWithin (G J : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] (I : β → ℝ) (s : ℕ) (ε : ℝ) :
    Prop :=
  ∃ Φ, IsArraySum (arrays G (J → β)) Φ s ∧ ∀ D, |Φ D - ∏ a, ∏ j, I (D a j)| ≤ ε

theorem ProductWithin.mono {I : β → ℝ} {s s' : ℕ} {ε ε' : ℝ} (h : ProductWithin G J I s ε) (hs : s ≤ s')
    (hε : ε ≤ ε') : ProductWithin G J I s' ε' := h.imp fun _ h => ⟨h.1.mono hs, fun D => (h.2 D).trans hε⟩

/-- Without compaction, every item takes an exact call. -/
theorem ProductWithin.exact {I : β → ℝ} {s : ℕ} (h : IsSignedSum I s) :
    ProductWithin G J I (Fintype.card J * (s + 2)) 0 :=
  ⟨_, .product _ (IsSignedSum.prod univ fun j _ => h.comp (g := fun D : G → J → β => D 0 j) (t := 0) (by gates)),
    by simp⟩

namespace Compaction

/-- What compaction needs to know about the function `I`, of which one call handles about `data` bits. -/
structure CheapCall (I : β → ℝ) (data κ : ℕ) : Prop where
  /-- Some item has the value 1, to fill the places that receive nothing. -/
  idle : ∃ x, I x = 1
  bounded : ∀ x, |I x| ≤ 1
  /-- With an *effort* of `θ`, a call takes `θ * κ * data` gates and has an error of `2 ^ (-θ * data)`. -/
  cheap : HasOverhead I data κ
  overhead_pos : 0 < κ
  short : len β < 4 * data

/-- A round with `N` right vertices and twice as many left ones loses at most `22N` bits of accuracy. -/
theorem round_loss {V N E : ℕ} {ε ε' : ℝ} (N0 : 0 < N) (vertices : V ≤ 2 * N) (hε : ε ≤ 1 / 2 ^ (E + 22 * N))
    (hε' : ε' ≤ 1 / 2 ^ (E + 22 * N)) : (1024 : ℝ) ^ V * (ε + 2 * ε') ≤ 1 / 2 ^ E := by
  have positive : (0 : ℝ) < 1 / 2 ^ (E + 22 * N) := by positivity
  calc _ ≤ (1024 : ℝ) ^ V * (2 ^ 2 * (1 / 2 ^ (E + 22 * N))) :=
        mul_le_mul_of_nonneg_left (by generalize (1 : ℝ) / 2 ^ (E + 22 * N) = x at *; linarith) (by positivity)
    _ = 2 ^ (10 * V + 2) / 2 ^ (E + 22 * N) := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_mul, ← mul_assoc, ← pow_add, mul_one_div]
    _ ≤ 1 / 2 ^ E := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

variable [Fintype β] {I : β → ℝ} {data κ T θ E q s : ℕ}

/-- **One round** doubles the number of calls. A site has `sparsity * q` right vertices, so the round corrects up to
`q * card G` calls in all, and this raises the error of one call to that power. The effort `θ` must make the result
small enough for the accuracy `E` and the loss of the round. -/
theorem CheapCall.double (call : CheapCall I data κ) (effort : 4 ≤ θ) (calls : Fintype.card J ≤ 2 * (sparsity * q))
    (sites : Fintype.card G ≤ q)
    (enough : E + 22 * (sparsity * q * Fintype.card G) ≤ θ * data * (q * Fintype.card G))
    (half : ProductWithin G (Fin (sparsity * q)) I s (1 / 2 ^ (E + 22 * (sparsity * q * Fintype.card G)))) :
    ProductWithin G J I (s + roundCost * (sparsity * q * (θ * κ * data))) (1 / 2 ^ E) := by
  obtain ⟨Ψ, restIsSum, restClose⟩ := half
  obtain ⟨idle, neutral⟩ := call.idle
  obtain ⟨R, isSum, close⟩ := call.cheap θ (by omega)
  obtain ⟨target, offset, degree, graph⟩ := exists_concentrator J G calls (Nat.mul_le_mul (by decide) sites)
  have short : len β < θ * κ * data :=
    call.short.trans_le (Nat.mul_le_mul_right _ (effort.trans (Nat.le_mul_of_pos_right _ call.overhead_pos)))
  have someSite : 0 < Fintype.card G := Fintype.card_pos
  have someVertex : 0 < sparsity * q := Nat.mul_pos sparsity_pos (by omega)
  refine ⟨_, isArraySum_oneRound offset degree idle isSum restIsSum short calls someVertex, fun D => ?_⟩
  rw [Nat.mul_assoc] at graph
  have error := oneRound_error graph neutral call.bounded close
    (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) restClose D
  have vertices : Fintype.card (J × G) ≤ 2 * (sparsity * q * Fintype.card G) := by
    rw [Fintype.card_prod, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ calls
  refine error.trans (round_loss (Nat.mul_pos someVertex someSite) vertices le_rfl ?_)
  rw [div_pow, one_pow, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) enough)

/-- **Many rounds.** After `i` rounds, `sparsity * q` exact calls are left at each site. The effort doubles from round
to round, so all rounds cost the same. Their losses of accuracy halve, and add up to at most 22 bits for each call. -/
theorem CheapCall.rounds (call : CheapCall I data κ) (exact : IsSignedSum I s) (sites : Fintype.card G ≤ q) (i : ℕ)
    (effort : 4 ≤ θ) (calls : Fintype.card J ≤ sparsity * (2 ^ i * q))
    (enough : 2 * (E + 22 * (sparsity * (2 ^ i * q) * Fintype.card G)) ≤ θ * data * (2 ^ i * q * Fintype.card G)) :
    ProductWithin G J I (sparsity * q * (s + 2) + i * roundCost * (sparsity * (2 ^ i * q) * (θ * κ * data)))
      (1 / 2 ^ E) := by
  induction i generalizing θ E J with
  | zero =>
    rw [pow_zero, Nat.one_mul] at calls
    exact (ProductWithin.exact exact).mono (Nat.le_add_right_of_le (Nat.mul_le_mul_right _ calls)) (by positivity)
  | succ i ih =>
    replace sites : Fintype.card G ≤ 2 ^ i * q := sites.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i))
    rw [Nat.pow_succ', Nat.mul_assoc 2] at calls enough ⊢
    generalize 2 ^ i * q = q' at *
    have later := ih (J := Fin (sparsity * q')) (θ := 2 * θ) (E := E + 22 * (sparsity * q' * Fintype.card G))
      (effort := by omega) (calls := by simp) (enough := by linarith)
    have all := call.double (J := J) effort (calls := by linarith) sites
      (enough := by linarith [Nat.zero_le (sparsity * q' * Fintype.card G)]) later
    exact all.mono (by linarith [Nat.zero_le (roundCost * (sparsity * q' * (θ * κ * data)))]) le_rfl

end Compaction

/-- The constant of the next theorem. One factor `sparsity` comes from rounding up the number of calls, and one from the
effort of the first round. -/
def compactionCost : ℕ := 2 ^ 30 * sparsity ^ 2

/-- An effort of `46 * sparsity` is enough for an error that is exponentially small in the data of all calls. -/
theorem Compaction.effort_suffices {data n n' sites : ℕ} (data0 : 0 < data) (le : n ≤ n') :
    2 * (data * n * sites + 22 * (sparsity * n' * sites)) ≤ 46 * sparsity * data * (n' * sites) := by
  have positive := sparsity_pos
  calc _ = 2 * (1 * data * (n * sites) + 22 * (sparsity * 1 * (n' * sites))) := by ring
    _ ≤ 2 * (sparsity * data * (n' * sites) + 22 * (sparsity * data * (n' * sites))) := by gcongr <;> omega
    _ = _ := by ring

/-- The cost of the exact calls and of `T` rounds with this effort. -/
theorem Compaction.total_cost {data κ T q n : ℕ} (data0 : 0 < data) (κ0 : 0 < κ) (tight : 2 ^ T * q ≤ 2 * n) :
    sparsity * q * (2 ^ T * data + 2) + T * roundCost * (sparsity * (2 ^ T * q) * (46 * sparsity * κ * data)) ≤
      compactionCost * κ * (T + 1) * (data * n) := by
  have positive := sparsity_pos
  have two : 2 ≤ 2 * (2 ^ T * data) := Nat.le_mul_of_pos_right _ (by positivity)
  calc _ ≤ sparsity * q * (2 ^ T * data + 2 * (2 ^ T * data)) +
        T * roundCost * (sparsity * (2 ^ T * q) * (46 * sparsity * κ * data)) := by gcongr
    _ = (3 * 1 * 1 + T * (46 * roundCost) * sparsity * κ) * sparsity * data * (2 ^ T * q) := by ring
    _ ≤ (2 ^ 29 * sparsity * κ + T * 2 ^ 29 * sparsity * κ) * sparsity * data * (2 * n) := by
        unfold roundCost
        gcongr <;> omega
    _ = _ := by unfold compactionCost; ring

/-- **Many calls at once.** Suppose that `I` has overhead `κ`, and overhead `2 ^ T` without error. Then `n` calls at
each site have an overhead of about `κ * T`, with an error that is exponentially small in the data of all calls at all
sites. This needs `n` to be at least `2 ^ T` times the number of sites. -/
theorem productWithin_of_overhead [Fintype β] {I : β → ℝ} {idle : β} {data κ T : ℕ} (neutral : I idle = 1)
    (bounded : ∀ x, |I x| ≤ 1) (cheap : HasOverhead I data κ) (κ0 : 0 < κ) (short : len β < 4 * data)
    (exact : IsSignedSum I (2 ^ T * data)) (hJ : Fintype.card J ≤ n) (large : 2 ^ T * Fintype.card G ≤ n) :
    ProductWithin G J I (compactionCost * κ * (T + 1) * (data * n)) (1 / 2 ^ (data * n * Fintype.card G)) := by
  have call : CheapCall I data κ := ⟨⟨idle, neutral⟩, bounded, cheap, κ0, short⟩
  have data0 : 0 < data := by omega
  -- Round `n` up to a number that can be halved `T` times.
  obtain ⟨q, sites, enough, tight⟩ : ∃ q, Fintype.card G ≤ q ∧ n ≤ 2 ^ T * q ∧ 2 ^ T * q ≤ 2 * n := by
    refine ⟨n / 2 ^ T + 1, ?_, (Nat.lt_mul_div_succ _ (Nat.two_pow_pos T)).le, ?_⟩
    · exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (Nat.two_pow_pos T)).2 (by rwa [Nat.mul_comm]))
    · linarith [Nat.mul_div_le n (2 ^ T), Nat.le_mul_of_pos_right (2 ^ T) (Fintype.card_pos (α := G))]
  have rounds := call.rounds (J := J) exact sites T (effort := by decide)
    (calls := (hJ.trans enough).trans (Nat.le_mul_of_pos_left _ sparsity_pos)) (effort_suffices data0 enough)
  exact rounds.mono (total_cost data0 κ0 tight) le_rfl

end Superlinear
