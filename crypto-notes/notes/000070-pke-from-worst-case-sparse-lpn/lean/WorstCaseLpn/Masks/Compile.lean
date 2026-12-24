import WorstCaseLpn.Masks.Circuit
import WorstCaseLpn.Masks.Shuffle
import WorstCaseLpn.Masks.Sums

/-! # The circuit for the masks (Section 8.2)

Lemma 6.2 compiles the programs for the bits of the last seed, and the output for a mask is the sum that its recipe names.
The shuffle deals the masks out to their places. The paper's reduction gives up if some coordinate still has too many
errors. We instead condition on there being no such coordinate, so that the labels need not know about it. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

variable {Ω I J K Slot : Type} {B N n₀ n r size cost S S' T : ℕ} {β δ ε η : ℝ}

/-- The places form a table with one column for each coordinate. -/
def tableCell (ι : Place I N Slot) : (I × Slot) × Fin N := ((ι.1.1, ι.2), ι.1.2)

theorem tableCell_injective : Function.Injective (tableCell : Place I N Slot → _) :=
  Function.LeftInverse.injective (g := fun p => ((p.1.1, p.2), p.1.2)) fun _ => rfl

/-- The sum of wires whose share is the paper's `Φ[ι]`. Here `out o s` carries the input `o` times the bit `s` of the last
seed. -/
def maskOutputs (out : I → Fin n → Wire I B → F2) (recipe : Place I N Slot → Str n) (ι : Place I N Slot) : Wire I B → F2 :=
  ∑ s, recipe ι s • out ι.1.1 s

variable [Fintype I] [Fintype J] [Fintype K] [Fintype Slot]

theorem hasCirc_maskOutputs (out : I → Fin n → Wire I B → F2) :
    HasCirc (maskOutputs (N := N) (Slot := Slot) out) (Fintype.card (I × Slot) * N * (2 * n * (Fintype.card I + B))) := by
  have term (ι : Place I N Slot) (s : Fin n) : IsProj fun recipe : Place I N Slot → Str n => recipe ι s := by fun_prop
  refine (HasCirc.pi_const fun ι => HasCirc.sum univ fun s _ =>
    ((term ι s).hasCirc (s := 0)).smul ((IsProj.const (out ι.1.1 s)).hasCirc (s := 0))).mono (le_of_eq ?_)
  simp only [card_univ, len_fun, len_F2, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- An output can be wrong only where the recipe errs. -/
theorem computesMasks_of_few_errors {C : VoteCircuit I K B} {out : I → Fin n → Wire I B → F2} {input : I → F2} {gates : Str B}
    (Z : Str n) (recipe : (I × Slot) × Fin N → Str n) (θ : (I × Slot) × Fin N → F2) (acyclic : Acyclic C)
    (unanimous : Unanimous r C (Sum.elim input gates)) (nonzero : ∃ o, input o = 1)
    (right : ∀ o s, out o s ⬝ᵥ Sum.elim input gates = input o * Z s) (few : ¬∃ i, r < #{a | recipe (a, i) ⬝ᵥ Z ≠ θ (a, i)}) :
    ComputesMasks r (C, maskOutputs out fun ι => recipe (tableCell ι)) fun ι => θ (tableCell ι) := by
  have value (recipe : Place I N Slot → Str n) (ι : Place I N Slot) :
      maskOutputs out recipe ι ⬝ᵥ Sum.elim input gates = input ι.1.1 * (recipe ι ⬝ᵥ Z) := by
    simp only [maskOutputs, sum_dotProduct, smul_dotProduct, right, smul_eq_mul]
    rw [dotProduct, mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm ..
  refine ⟨acyclic, Sum.elim input gates, unanimous, nonzero, fun i => le_trans ?_ (not_lt.1 (not_exists.1 few i))⟩
  refine card_le_card fun ⟨o, s⟩ => ?_
  simp only [mem_filter, mem_univ, true_and, value, tableCell, Sum.elim_inl]
  exact fun wrong same => wrong (by rw [same])

/-- A rare event can be conditioned away. -/
private theorem exists_close_without {draw : Law Ω} {bad : Ω → Prop} (rare : draw.pr bad ≤ η) (small : η < 1) :
    ∃ draw', Close η draw' draw ∧ ∀ ω ∈ draw'.support, ¬bad ω :=
  have possible : 0 < draw.pr fun ω => ¬bad ω := by linarith [draw.pr_not bad]
  ⟨draw.cond fun ω => ¬bad ω, ((close_cond draw _).mono ((Law.pr_congr draw fun _ => not_not).trans_le rare)).symm,
    fun _ drawn => ((Law.mem_support_cond possible).1 drawn).2⟩

/-- The masks still look uniform if only some of them are kept, if the attacker sees something that is computed from the
public data, and if the experiment changes slightly. -/
theorem pseudorandomGiven_of_masks {X Y J' : Type} [Bits X] [Bits Y] [Fintype J'] {draw draw' : Law Ω} {ideal : Law X}
    (χ : Ω → X) (θ : Ω → J → F2)
    (uniform : (draw.bind fun ω => (noise J β).map fun e => (χ ω, θ ω + e)) ≈[S', ε] ideal.prod (unif (J → F2)))
    (keep : J' → J) (distinct : Function.Injective keep) {f : X → Y} (small : HasCirc f cost) (paid : S + cost ≤ S')
    (near : Close η draw' draw) :
    PseudorandomGiven (draw'.bind fun ω => (noise J' β).map fun e => (f (χ ω), (fun j => θ ω (keep j)) + e)) S (2 * (η + ε)) := by
  have seen := uniform.map (s' := S) (f := fun p => (f p.1, fun j => p.2 (keep j)))
    ((small.comp_proj IsProj.id.fst).prodMk (IsProj.hasCirc (s := 0) (by fun_prop))) paid
  have kept : (draw.bind fun ω => (noise J' β).map fun e => (f (χ ω), (fun j => θ ω (keep j)) + e))
      ≈[S, ε] (ideal.map f).prod (unif (J' → F2)) := by
    rw [← noise_comp distinct, ← law_restrict (Ω := F2) distinct]
    exact seen
  rw [two_mul]
  exact ((near.bind_left _).indist.trans kept).pseudorandomGiven

/-- Masks and a code give a circuit for the masks, if there are enough gates and enough masks, and if the errors are rare. -/
theorem HasMasks.circuit [NeZero N] (masks : HasMasks n₀ n size J β S' (1 / 16) δ) (code : Compiles I K r n₀ cost)
    (votes : n * size * cost ≤ B) (room : Fintype.card (I × Slot) * N ≤ Fintype.card J) (large : 32 ≤ T)
    (sparse : Fintype.card (I × Slot) * δ ≤ (1 / T) ^ 2) (few : N ≤ T ^ r)
    (paid : S + Fintype.card J * (2 * n * (Fintype.card I + B)) ≤ S') : HasMaskCircuit I K r B N Slot β S (1 / 4) := by
  obtain ⟨D, _, decrypt, program, Ω, draw, w, χ, recipe, θ, ideal, rare, uniform⟩ := masks
  obtain ⟨encode, nonzero, compile⟩ := code
  obtain ⟨C, out, wiring, computes⟩ :=
    compile (Fin n → D) n size B (fun s p => decrypt (p.1 s, p.2)) (fun s => program.comp_proj (by fun_prop)) votes
  obtain ⟨position, crowded⟩ :=
    exists_shuffle draw (fun ω j => (recipe ω j ⬝ᵥ fun s => decrypt (χ ω s, w ω)) ≠ θ ω j) rare room (by omega) sparse few
  have seldom : (2 / T : ℝ) ≤ 2 / 32 := by gcongr; exact_mod_cast large
  obtain ⟨draw', near, spread⟩ := exists_close_without (crowded.trans seldom) (by norm_num)
  refine ⟨draw'.map fun ω => ((C (χ ω), maskOutputs out fun ι => recipe ω (position (tableCell ι))),
    fun ι => θ ω (position (tableCell ι))), fun p occurs => ?_, ?_⟩
  · obtain ⟨ω, drawn, rfl⟩ := Law.mem_support_map.1 occurs
    obtain ⟨gates, unanimous, right⟩ := (computes (χ ω)).2 (w ω)
    exact computesMasks_of_few_errors (fun s => decrypt (χ ω s, w ω)) (fun a => recipe ω (position a)) (fun a => θ ω (position a))
      (computes (χ ω)).1 unanimous (nonzero (w ω)) right (spread ω drawn)
  · have dealt : IsProj fun (p : (Fin n → D) × (J → Str n)) ι => p.2 (position (tableCell ι)) := by fun_prop
    have circuit := ((wiring.comp IsProj.id.fst).hasCirc (s := 0)).prodMk
      (((hasCirc_maskOutputs out).mono (Nat.mul_le_mul_right _ room)).comp_proj dealt)
    have hidden := pseudorandomGiven_of_masks (S := S) (fun ω => (χ ω, recipe ω)) θ uniform (fun ι => position (tableCell ι))
      (position.injective.comp tableCell_injective) circuit (by omega) near
    rw [Law.map_bind]
    exact hidden.mono le_rfl (by norm_num)

end WorstCaseLpn
