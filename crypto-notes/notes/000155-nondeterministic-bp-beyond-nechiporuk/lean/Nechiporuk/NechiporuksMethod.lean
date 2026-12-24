import Nechiporuk.Models
import Nechiporuk.Basic.Blocks
import Nechiporuk.Basic.Rates

/-!
# Nechiporuk's bound (4.2), and its ceiling

If `h` edges or vectors read a block, then a subfunction is determined by a Boolean matrix of order `h + 1`. This needs no
order on the edges, so it holds with cycles too.
-/

noncomputable section

namespace Nechiporuk

open Finset Real Relation

variable {ι : Type} {f : BooleanFunction ι} (Y : Set ι)

/-- A matrix of bits of order `h + 1` holds only `(h + 1)²` bits. -/
theorem nechiporuk_of_matrix {E Bit : Type} [Fintype E] [Fintype Bit] (two : Fintype.card Bit = 2) (B : Set E)
    (matrix : (ι → Bool) → Option B → Option B → Bit)
    (determines : ∀ ρ ρ', matrix ρ = matrix ρ' → ∀ y, f (combine Y ρ y) → f (combine Y ρ' y)) :
    √(logb 2 (subfunctionCount f Y)) - 1 ≤ B.ncard := by
  classical
  have count : subfunctionCount f Y ≤ 2 ^ (B.ncard + 1) ^ 2 :=
    (ncard_range_le_of_code matrix fun ρ ρ' h => funext fun y => propext ⟨determines _ _ h y, determines _ _ h.symm y⟩).trans
      (by simp [two, sq, pow_mul, ← Nat.card_coe_set_eq])
  exact sub_le_iff_le_add.2 (sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast logb_le_of_le_two_pow count⟩)

/-- For a network, the matrix says which steps are present. -/
theorem Network.nechiporuk (G : Network ι) (computes : ∀ x, G.Accepts x ↔ f x) :
    √(logb 2 (subfunctionCount f Y)) - 1 ≤ G.reads Y := by
  let B := {e | Reads Y (G.label e)}
  let Reach x := ReflTransGen fun u v => ∃ e, Consistent x (G.label e) ∧ G.tail e = u ∧ G.head e = v
  let Step ρ := ReflTransGen fun u v => ∃ e, (¬ Reads Y (G.label e) ∧ Consistent ρ (G.label e)) ∧ G.tail e = u ∧ G.head e = v
  let start (i : Option B) := i.elim G.source (G.head ·)
  let stop (j : Option B) := j.elim G.sink (G.tail ·)
  refine nechiporuk_of_matrix Y Fintype.card_prop B (fun ρ i j => Step ρ (start i) (stop j)) fun ρ ρ' same y => ?_
  simp only [← computes, accepts_iff_reachable]
  have transfer (i j) (h : Step ρ (start i) (stop j)) : Reach (combine Y ρ' y) (start i) (stop j) :=
    ReflTransGen.mono (fun u v ⟨e, he, ends⟩ => ⟨e, by simp [consistent_combine, he], ends⟩) _ _ ((congrFun₂ same i j).mp h)
  -- Follow the path for ρ, and replace each finished step by one for ρ'.
  have follow {v} (h : Reach (combine Y ρ y) G.source v) :
      ∃ i, Reach (combine Y ρ' y) G.source (start i) ∧ Step ρ (start i) v := by
    induction h with
    | refl => exact ⟨none, .refl, .refl⟩
    | tail _ last ih =>
      obtain ⟨e, consistent, rfl, rfl⟩ := last
      obtain ⟨i, reach, step⟩ := ih
      by_cases he : Reads Y (G.label e)
      · exact ⟨some ⟨e, he⟩, (reach.trans (transfer i (some ⟨e, he⟩) step)).tail
          ⟨e, by simpa [consistent_combine, he] using consistent, rfl, rfl⟩, .refl⟩
      · exact ⟨i, reach, step.tail ⟨e, ⟨he, by simpa [consistent_combine, he] using consistent⟩, rfl, rfl⟩⟩
  exact fun h => have ⟨i, reach, step⟩ := follow h; reach.trans (transfer i none step)

/-- For a parity program, it has the number of ways to make each step, modulo 2. -/
theorem ArithmeticProgram.nechiporuk (P : ArithmeticProgram (ZMod 2) ι) (computes : ∀ x, P.value x ≠ 0 ↔ f x) :
    √(logb 2 (subfunctionCount f Y)) - 1 ≤ P.reads Y := by
  classical
  let B := {e | Reads Y (P.label e)}
  let w ρ e := if ¬ Reads Y (P.label e) ∧ Consistent ρ (P.label e) then P.weight e else 0
  let χ y e := if Reads Y (P.label e) ∧ Consistent y (P.label e) then P.weight e else 0
  let start (i : Option B) := i.elim P.source (P.head ·)
  let stop (j : Option B) := j.elim P.sink (P.tail ·)
  have value (ρ y) : P.value (combine Y ρ y) = P.walkSum (w ρ + χ y) (start none) P.sink := by
    refine (P.value_eq_pathSum _).trans (congrArg P.pathSum (funext fun e => ?_))
    by_cases he : Reads Y (P.label e) <;> simp [consistent_combine, w, χ, he]
  refine nechiporuk_of_matrix Y (ZMod.card 2) B (fun ρ i j => P.walkSum (w ρ) (start i) (stop j)) fun ρ ρ' same y => ?_
  suffices ∀ i, P.walkSum (w ρ + χ y) (start i) P.sink = P.walkSum (w ρ' + χ y) (start i) P.sink by
    simp only [← computes, value, this, imp_self]
  obtain ⟨rank, increases⟩ := P.acyclic.exists_rank
  intro i
  induction hn : univ.sup rank - rank (start i) using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [P.acyclic.walkSum_add, P.acyclic.walkSum_add (w ρ')]
    refine congrArg₂ _ (congrFun₂ same i none) (sum_congr rfl fun e _ => ?_)
    by_cases he : Reads Y (P.label e)
    swap
    · simp [χ, he]
    rw [← show P.walkSum (w ρ) (start i) (P.tail e) = P.walkSum (w ρ') (start i) (P.tail e) from
      congrFun₂ same i (some ⟨e, he⟩)]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun possible => congrArg _ (ih _ ?_ (some ⟨e, he⟩) rfl))
    obtain ⟨p⟩ := Graph.nonempty_walk_of_walkSum_ne_zero possible
    have later := (Graph.rank_le_of_walk increases p).trans_lt (increases e)
    exact hn ▸ Nat.sub_lt_sub_left (later.trans_le (le_sup (mem_univ _))) later

/-- For a span program, its rows span the relations that the target and the vectors that read the block satisfy modulo the
other available vectors. -/
theorem SpanProgram.nechiporuk (P : SpanProgram (ZMod 2) ι) (computes : ∀ x, P.Accepts x ↔ f x) :
    √(logb 2 (subfunctionCount f Y)) - 1 ≤ {r | Reads Y (P.label r)}.ncard := by
  classical
  let B := {r | Reads Y (P.label r)}
  let inside y := Submodule.span (ZMod 2) (P.vector '' {r | Reads Y (P.label r) ∧ Consistent y (P.label r)})
  let outside ρ := Submodule.span (ZMod 2) (P.vector '' {r | ¬ Reads Y (P.label r) ∧ Consistent ρ (P.label r)})
  have accepts (ρ y) : f (combine Y ρ y) ↔ P.target ∈ inside y ⊔ outside ρ := by
    rw [← computes, Accepts, ← Submodule.span_union, ← Set.image_union]
    refine iff_of_eq (congrArg (fun s => P.target ∈ Submodule.span _ (P.vector '' s)) (Set.ext fun r => ?_))
    by_cases hr : Reads Y (P.label r) <;> simp [consistent_combine, hr]
  let combination := Fintype.linearCombination (ZMod 2) fun i : Option B => i.elim P.target (P.vector ·)
  have attains (i : Option B) : i.elim P.target (P.vector ·) ∈ LinearMap.range combination :=
    ⟨Pi.single i 1, by simp [combination]⟩
  have generated (V : Submodule (ZMod 2) (Option B → ZMod 2)) :
      ∃ M : Matrix (Option B) (Option B) (ZMod 2), LinearMap.range (Matrix.toLin' M) = V := by
    obtain ⟨W, complement⟩ := V.exists_isCompl
    exact ⟨(V.projection W complement).toMatrix', by rw [Matrix.toLin'_toMatrix', Submodule.range_projection]⟩
  choose matrix generates using generated
  refine nechiporuk_of_matrix Y (ZMod.card 2) B (fun ρ => matrix ((outside ρ).comap combination)) fun ρ ρ' same y => ?_
  have relations : (outside ρ).comap combination = (outside ρ').comap combination :=
    Function.LeftInverse.injective (g := fun M => LinearMap.range (Matrix.toLin' M)) generates same
  simp only [accepts, Submodule.mem_sup]
  rintro ⟨a, ha, u, hu, sum⟩
  have sub : inside y ≤ LinearMap.range combination :=
    Submodule.span_le.2 (Set.image_subset_iff.2 fun r hr => attains (some ⟨r, hr.1⟩))
  obtain ⟨c, rfl⟩ : u ∈ LinearMap.range combination := eq_sub_of_add_eq' sum ▸ sub_mem (attains none) (sub ha)
  exact ⟨a, ha, _, relations.le hu, sum⟩

theorem nechiporukSum_le {E : Type} [Fintype E] (label : E → Label ι) {l : ℕ} {Y : Fin l → Set ι}
    (blocks : DisjointBlocks Y) (each : ∀ Y, √(logb 2 (subfunctionCount f Y)) - 1 ≤ {e | Reads Y (label e)}.ncard) :
    nechiporukSum f Y ≤ {e | label e ≠ none}.ncard :=
  (sum_le_sum fun i _ => each (Y i)).trans (by exact_mod_cast sum_ncard_reads_le label Y blocks.eq_of_mem)

/-- **(4.2).** -/
theorem nechiporuks_bound : NechiporuksBound := by
  intro ι _ f l Y blocks
  obtain ⟨G, hG, sizeG⟩ := exists_size_eq_RS f
  obtain ⟨P, hP, sizeP⟩ := exists_size_eq_AP (ZMod 2) f
  obtain ⟨S, hS, sizeS⟩ := exists_size_eq_SP (ZMod 2) f
  have network : nechiporukSum f Y ≤ RS f := sizeG ▸ nechiporukSum_le G.label blocks (G.nechiporuk · hG)
  simp only [List.forall_mem_cons, ← AP_two_eq_ParityBP, ← sizeP, ← sizeS]
  exact ⟨network, network.trans (Nat.cast_le.2 (RS_le_NBP f)), nechiporukSum_le P.label blocks (P.nechiporuk · hP),
    nechiporukSum_le S.label blocks (S.nechiporuk · hS), nofun⟩

theorem nechiporukSum_compl {ι : Type} {l : ℕ} (f : BooleanFunction ι) (Y : Fin l → Set ι) :
    nechiporukSum fᶜ Y = nechiporukSum f Y := by
  simp only [nechiporukSum, subfunctionCount_compl]

/-- A long block contributes at most √n, and a short one at most n^(1/4). -/
theorem nechiporuks_ceiling : NechiporuksCeiling := by
  refine ⟨4, fun ι _ f l Y two blocks => ⟨nechiporukSum_compl f Y, ?_⟩⟩
  replace two : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have n0 : (0 : ℝ) < Fintype.card ι := by linarith
  have log0 : 0 < logb 2 (Fintype.card ι) := logb_pos one_lt_two (by linarith)
  refine (blocks.sum_le (c := 4 * √(Fintype.card ι) / logb 2 (Fintype.card ι)) (by positivity) fun i => ?_).trans_eq
    (by rw [nechiporukRate, numVariables, rpow_three_halves n0.le]; ring)
  have one := blocks.one_le_ncard i
  have outside := sqrt_le_sqrt (logb_subfunctionCount_le_card f (Y i))
  have inside := sqrt_le_sqrt (logb_subfunctionCount_le_two_pow f (Y i))
  generalize (Fintype.card ι : ℝ) = n at *
  have root0 := sqrt_nonneg n
  rw [← mul_div_assoc]
  refine (sub_le_self _ zero_le_one).trans ((le_div_iff₀ log0).2 ?_)
  obtain long | short := long_or_short n0 (Y i).ncard
  · exact (mul_le_mul outside long log0.le root0).trans (by nlinarith only [root0, one])
  · exact (mul_le_mul (inside.trans short) (logb_le_fourthRoot n0) log0.le (by positivity)).trans
      (by nlinarith only [root0, one, fourthRoot_sq n0.le])

/-- With `k` blocks in a `k × k` matrix, such as its diagonals, Nechiporuk's bound is at most k(k - 1). On the same blocks,
Theorem 1.2 gains a factor of order √k. -/
theorem nechiporukSum_matrix_le {k : ℕ} (f : BooleanFunction (Fin k × Fin k)) (Y : Fin k → Set (Fin k × Fin k)) :
    nechiporukSum f Y ≤ k * (k - 1) := by
  have each (i : Fin k) : √(logb 2 (subfunctionCount f (Y i))) ≤ k :=
    sqrt_le_iff.2 ⟨k.cast_nonneg, by simpa [sq] using logb_subfunctionCount_le_card f (Y i)⟩
  exact (sum_le_sum fun i _ => sub_le_sub_right (each i) 1).trans_eq (by simp [mul_sub])

end Nechiporuk
