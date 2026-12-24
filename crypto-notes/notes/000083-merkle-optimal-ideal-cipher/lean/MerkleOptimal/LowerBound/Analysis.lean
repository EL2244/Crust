import Shared.Probability.Part
import MerkleOptimal.Background.Sums
import MerkleOptimal.LowerBound.Protocol

/-!
# Eve has to search for the meeting point

The parties meet with probability about `1 / j = 5 γ`. An eavesdropper who queries a quarter of the space usually misses
their common point, and she is then wrong half of the time (Section 10).
-/

noncomputable section
namespace MerkleOptimal
open Finset Function Cryptography

/-- A uniform function stays uniform if one value is drawn afresh. -/
theorem ex_unif_update {ι α : Type} [Finite ι] [DecidableEq ι] [Finite α] [Nonempty α] (i : ι) (φ : (ι → α) → ℝ) :
    (unif (ι → α)).ex φ = (unif (ι → α)).ex fun f => (unif α).ex fun a => φ (update f i a) :=
  (ex_unif_comp (law_update i) φ).symm.trans (ex_unif_pair _)

/-- Hide a uniform bit at a uniform point. An algorithm that does not query that point is wrong half of the time. -/
theorem hidden_bit {Point Tag : Type} [Fintype Point] [DecidableEq Point] [Nonempty Point]
    {A : QueryAlg Point (Tag × Bool) Bool} {N : ℕ} (few : A.AtMost N) (H : Point → Tag × Bool) (tag : Tag)
    (good : Point → Prop) : ((unif Point).pr good - N / Fintype.card Point) / 2 ≤
      (unif Point).ex fun y => (unif Bool).ex fun bit => 𝟙[good y ∧ A.run (update H y (tag, bit)) ≠ bit] := by
  have asked : (unif Point).pr (· ∈ (A.asked H).toFinset) ≤ N / Fintype.card Point :=
    (pr_unif_mem _).trans_le (by grw [few.card_le H])
  grw [← asked, pr_eq_ex_ind, pr_eq_ex_ind, ← Law.ex_sub, ← Law.ex_div_const]
  refine Law.ex_mono _ fun y => ?_
  by_cases found : y ∈ A.asked H
  · exact le_trans (by rw [ind_of (List.mem_toFinset.2 found)]; linarith [ind_le_one (good y)])
      (Law.ex_nonneg _ _ fun _ => ind_nonneg _)
  · have blind r : A.run (update H y r) = A.run H :=
      QueryAlg.run_congr fun q asked => update_of_ne (ne_of_mem_of_not_mem asked found) _ _
    cases guess : A.run H <;> simp [ex_unif_bool, blind, guess, found]

namespace RareMeetings
variable {Row Tag : Type} [Fintype Row] [Nonempty Row] [Fintype Tag] [Nonempty Tag] {QA QB N : ℕ} [NeZero QB]

/-- The law of a session, relative to a uniformly random function. -/
local notation "𝐏" => sessions (protocol Row Tag QA QB) (randomOracle (Row × Fin QB) (Tag × Bool))

/-! ## Correctness -/

theorem pr_falseMatch_le : (𝐏).pr FalseMatch ≤ QA * QB / Fintype.card Tag := by
  classical
  have pair (y z : Row × Fin QB) :
      ((randomOracle (Row × Fin QB) (Tag × Bool)).pr fun H => y ≠ z ∧ (H y).1 = (H z).1) ≤ 1 / Fintype.card Tag := by
    refine (isPart_update y).pr_le fun H => ?_
    rw [← pr_unif_eq (H z).1, ← pr_unif_fst (Ξ := Bool) (· = (H z).1)]
    exact Law.pr_mono _ fun r ⟨ne, same⟩ => by simpa [ne.symm] using same
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / Fintype.card Tag) fun p => ?_).trans_eq (by simp [div_eq_mul_inv])
  exact (Law.ex_comm _ (unif _) _).trans_le <| Law.ex_le_const _ fun x =>
    (Law.ex_comm _ (unif Row) _).trans_le (Law.ex_le_const _ fun B => pair (x p.1) (B, p.2))

theorem error_le : (protocol Row Tag QA QB).error (randomOracle _ _) ≤ QA * QB / Fintype.card Tag := by
  rw [error_eq]
  refine le_trans (Law.pr_mono _ fun s differ => by_contra fun honest => differ ?_) pr_falseMatch_le
  obtain ⟨-, alice, bob⟩ | ⟨_, -, -, alice, bob⟩ := outcomes s honest <;> rw [alice, bob]

/-! ## Eve's loss -/

/-- No other point of Alice lies in the row of her point `i`, and Eve gets its bit wrong when she is told the tags and
`i`. -/
def GetsWrong (eve : List (Message Tag QA) → QueryAlg (Row × Fin QB) (Tag × Bool) Bool) (i : Fin QA)
    (H : Row × Fin QB → Tag × Bool) (x : Fin QA → Row × Fin QB) : Prop :=
  (∀ i' ≠ i, (x i).1 ≠ (x i').1) ∧ (eve [tags H x, .found (some i)]).run H ≠ (H (x i)).2

omit [Fintype Tag] [Nonempty Tag] in
/-- Bob's row is the row of at most one such point. If it is, and there is no false match, then Eve is wrong. -/
theorem sum_getsWrong_le (eve) (s : Session (protocol Row Tag QA QB)) :
    ∑ i, 𝟙[s.coinsB = (s.coinsA i).1 ∧ GetsWrong eve i s.oracle s.coinsA] ≤
      𝟙[(eve s.transcript).run s.oracle ≠ s.keyB ∨ FalseMatch s] := by
  obtain never | ⟨i, meet, alone, wrong⟩ := em' (∃ i, s.coinsB = (s.coinsA i).1 ∧ GetsWrong eve i s.oracle s.coinsA)
  · exact (sum_eq_zero fun i _ => ind_of_not (not_exists.1 never i)).trans_le (ind_nonneg _)
  rw [Fintype.sum_eq_single i fun i' ne => ind_of_not fun h => alone i' ne (meet.symm.trans h.1)]
  refine ind_mono fun _ => or_iff_not_imp_right.2 fun honest => ?_
  obtain ⟨i', meet', transcript, -, secret⟩ := (outcomes s honest).resolve_left fun h => h.1 i meet.symm
  obtain rfl : i' = i := by_contra fun ne => alone i' ne (meet'.trans meet).symm
  rwa [transcript, secret]

variable {eve : List (Message Tag QA) → QueryAlg (Row × Fin QB) (Tag × Bool) Bool} (few : ∀ t, (eve t).AtMost N)
include few

/-- Alice's point `i` is often alone in its row and not queried by Eve, who then gets its bit wrong half of the time. -/
theorem le_pr_getsWrong (i : Fin QA) : (1 - (QA - 1) / Fintype.card Row - N / (Fintype.card Row * QB) : ℝ) / 2 ≤
    (unif _).ex fun H => (unif _).ex fun x => 𝟙[GetsWrong eve i H x] := by
  classical
  -- Draw the point `x i` and its bit last. Eve's input is then fixed before them.
  have last : ((unif _).ex fun H => (unif _).ex fun x => 𝟙[GetsWrong eve i H x]) =
      (unif _).ex fun x => (unif _).ex fun H => (unif Tag).ex fun tag => (unif _).ex fun y => (unif Bool).ex fun bit =>
        𝟙[GetsWrong eve i (update H y (tag, bit)) (update x i y)] := by
    rw [Law.ex_comm, ex_unif_update i]
    refine Law.ex_congr _ fun x => ((Law.ex_congr _ fun y => ex_unif_update y _).trans (Law.ex_comm _ _ _)).trans ?_
    exact Law.ex_congr _ fun H => (Law.ex_congr _ fun y => ex_unif_pair _).trans (Law.ex_comm _ _ _)
  rw [last]
  refine Law.const_le_ex _ fun x => Law.const_le_ex _ fun H => Law.const_le_ex _ fun tag => ?_
  have crowded :
      ((unif (Row × Fin QB)).pr fun y => ∃ i' ∈ univ.erase i, y.1 = (x i').1) ≤ (QA - 1) / Fintype.card Row :=
    (Law.pr_exists_mem_le_card_mul _ _ fun i' _ => ((pr_unif_fst (· = (x i').1)).trans (pr_unif_eq _)).le).trans_eq
      (by simp [Nat.cast_sub i.pos, div_eq_mul_inv])
  have bound := hidden_bit (few [.tags (update (fun i' => (H (x i')).1) i tag), .found (some i)]) H tag
    fun y => ¬∃ i' ∈ univ.erase i, y.1 = (x i').1
  rw [Law.pr_not, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at bound
  refine le_trans (by linarith) (bound.trans (Law.ex_mono _ fun y => Law.ex_mono _ fun bit => ind_mono ?_))
  rintro ⟨alone, wrong⟩
  have alone i' (ne : i' ≠ i) : y.1 ≠ (x i').1 := fun same => alone ⟨i', by simpa, same⟩
  have input : tags (update H y (tag, bit)) (update x i y) = .tags (update (fun i' => (H (x i')).1) i tag) := by
    refine congrArg Message.tags (funext fun i' => ?_)
    obtain rfl | ne := eq_or_ne i' i
    · simp
    · simp [ne, (ne_of_apply_ne _ (alone i' ne)).symm]
  exact ⟨fun i' ne => by simpa [ne] using alone i' ne, by rw [input]; simpa using wrong⟩

/-- Eve's loss is at least half the chance of a meeting that she misses, less twice the chance of a false match. -/
theorem le_loss : QA / Fintype.card Row * ((1 - (QA - 1) / Fintype.card Row - N / (Fintype.card Row * QB) : ℝ) / 2) -
    2 * (QA * QB / Fintype.card Tag) ≤ loss (protocol Row Tag QA QB) (randomOracle _ _) fun t H => (eve t).run H := by
  have each i : 1 / Fintype.card Row * ((1 - (QA - 1) / Fintype.card Row - N / (Fintype.card Row * QB) : ℝ) / 2) ≤
      (𝐏).ex fun s => 𝟙[s.coinsB = (s.coinsA i).1 ∧ GetsWrong eve i s.oracle s.coinsA] := by
    refine (mul_le_mul_of_nonneg_left (le_pr_getsWrong few i) (by positivity)).trans_eq ?_
    show _ = (unif _).ex fun H => (unif _).ex fun x : Fin QA → Row × Fin QB => (unif Row).ex fun B =>
      𝟙[B = (x i).1 ∧ GetsWrong eve i H x]
    simp only [ind_and, Law.ex_mul_const, ← pr_eq_ex_ind (unif Row), pr_unif_eq, Law.ex_const_mul]
  have often := ((sum_le_sum fun i (_ : i ∈ univ) => each i).trans_eq (Law.ex_sum _ _ _).symm).trans
    (((𝐏).ex_mono (sum_getsWrong_le eve)).trans (Law.pr_or_le _ _ _))
  have error := error_le (Row := Row) (Tag := Tag) (QA := QA) (QB := QB)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_one_div, Law.pr_not] at often
  rw [error_eq, Law.pr_not] at error
  rw [loss_eq]
  linarith [pr_falseMatch_le (Row := Row) (Tag := Tag) (QA := QA) (QB := QB)]

end RareMeetings

/-- **Section 10.** With `j QA` rows and at least `40 j QA QB` tags, a quarter of the space is not enough for loss
`1 / (5 j)`. -/
theorem rare_meetings {QA QB j tags : ℕ} [NeZero QA] [NeZero QB] [NeZero j] [NeZero tags] (hj : 4 ≤ j)
    (many : 40 * j * QA * QB ≤ tags) :
    SomeUnbroken (randomOracle (Fin (j * QA) × Fin QB) (Fin tags × Bool)) QA QB
      (γ := 1 / (5 * j)) (queries := j * QA * QB / 4) := by
  have pos (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_neZero n)
  have := pos QA
  have := pos QB
  have jpos := pos j
  have small : (j : ℝ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (mod_cast hj)
  have falseMatch : (QA * QB / Fintype.card (Fin tags) : ℝ) ≤ (j : ℝ)⁻¹ / 40 := by
    rw [Fintype.card_fin]
    exact (div_le_div_of_nonneg_left (c := (40 * j * QA * QB : ℝ)) (by positivity) (by positivity)
      (mod_cast many)).trans_eq (by field_simp)
  refine ⟨_, _, _, RareMeetings.protocol _ _ QA QB, RareMeetings.budget _, rfl,
    RareMeetings.error_le.trans (by linarith), fun ⟨eve, few, wins⟩ => ?_⟩
  have bound := (RareMeetings.le_loss few).trans wins
  have crowded : ((QA - 1) / (j * QA) : ℝ) < (j : ℝ)⁻¹ :=
    (div_lt_div_of_pos_right (sub_one_lt _) (by positivity)).trans_eq (by field_simp)
  have asked : (⌊(j * QA * QB / 4 : ℝ)⌋₊ / (j * QA * QB) : ℝ) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq (by field_simp)
  rw [Fintype.card_fin (j * QA), Nat.cast_mul, show (QA / (j * QA) : ℝ) = (j : ℝ)⁻¹ by field_simp,
    show (1 / (5 * j) : ℝ) = (j : ℝ)⁻¹ / 5 by ring] at bound
  linarith [mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (crowded.trans_le small) asked) (inv_pos.2 jpos)]

end MerkleOptimal
