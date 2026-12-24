import EarlyWarning.Hybrid.Hybrids
import EarlyWarning.Programs.Scheme

/-!
# The running time of the distinguishers

Besides running the finder, a distinguisher samples at most 30 error vectors and multiplies each by a matrix.
-/

noncomputable section
namespace EarlyWarning.Hybrid
open Matrix

variable {ops : Set (ℕ → ℕ → ℕ)} {B : Finder} {v : ℕ} {T : ℝ}

theorem card_topRow : Fintype.card TopRow = 32783 := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, k_eq, J_eq]

theorem samples_mixed {α β : Type} [Words α] [Words β] [Residues β] [Finite β] [Nonempty β] {μ : α → Law β} (h : Samples ops μ T)
    (small : 2 * size β ≤ T) (ℓ : ℕ) : Samples ops (fun x => mixed (μ x) ℓ) (15 * T) := by
  refine (Samples.pi (T := T) fun i : Fin J => ?_).mono (by rw [Fintype.card_fin, J_eq]; norm_num)
  split_ifs
  exacts [(Samples.unif β).mono small, h]

theorem samples_recipientVectors (hv : v ≤ t) (ℓ : ℕ) : Samples ops (fun A => mixed (recipientVector v A) ℓ) (41.44 * 2 ^ 30) := by
  refine (samples_mixed (μ := recipientVector v) ((samples_χ hv).map computes_syndrome) ?_ ℓ).mono (by norm_num)
  rw [size_fun, size_zmod, Fintype.card_fin, k_eq]
  norm_num

theorem samples_senderVectors (hv : v ≤ t) (ℓ : ℕ) : Samples ops (fun X => mixed (senderVector v X) ℓ) (41.44 * 2 ^ 30) := by
  have input : IsWiring fun x : Matrix TopRow (Fin k) 𝔽 × ErrorVector => x := .id
  have product := input.fst.computes.mulVec (IsWiring.pi fun i => input.snd.eval (.inl i)).computes
  have noise := (IsWiring.pi fun i => input.snd.eval (.inr i)).sumElim (.const (0 : Fin J → 𝔽))
  have syndrome : Computes (fun x : Matrix TopRow (Fin k) 𝔽 × ErrorVector => topSyndrome x.1 x.2) (2 ^ 31 + 2 ^ 21) :=
    (product.vectorAdd noise.computes).mono (by rw [card_topRow, Fintype.card_fin, k_eq]; norm_num)
  refine (samples_mixed (μ := senderVector v) ((samples_χ hv).map syndrome) ?_ ℓ).mono (by norm_num)
  rw [size_fun, size_zmod, card_topRow]
  norm_num

theorem samples_finish (time : Samples ops B T) :
    Samples ops (fun x : (Square × Vectors) × (Fin J → TopRow → 𝔽) => finish B x.1 x.2) (T + 2 ^ 21) := by
  have padded : Computes (fun x : Secret × (Fin J → TopRow → 𝔽) => pad x.1 x.2) (2 ^ 20 + 450) :=
    ((computes_encode.comp_wiring fun x : Secret × (Fin J → TopRow → 𝔽) => x.1).share
      (g := fun x codeword => ((fun j l => x.2 j (.inl l), fun i j => x.2 j (.inr i) + codeword i j) : Body))
      (.pair (.wiring _) (.pi fun i => .pi fun j => .add (.wiring _) (.wiring _)))).mono (by rw [Fintype.card_fin, J_eq]; norm_num)
  have input : IsWiring fun x : ((Square × Vectors) × (Fin J → TopRow → 𝔽)) × Secret => x := .id
  have call := time.comp (input.fst.fst.fst.computes.pair (input.fst.fst.snd.computes.pair
    ((padded.comp_wiring _ (input.snd.prodMk input.fst.snd)).pair input.snd.computes)))
  exact ((Samples.unif Secret).bind call).mono (by rw [size_secret]; norm_num; linarith)

theorem isWiring_stack : IsWiring stack := .matrix fun
  | .inl i, j => IsWiring.id.fst.entry j i
  | .inr i, j => (IsWiring.id.snd.eval i).eval j

theorem isWiring_stack_symm : IsWiring stack.symm :=
  have input : IsWiring fun X : Matrix TopRow (Fin k) 𝔽 => X := .id
  input.toRows₁.transpose.prodMk (.pi fun i : Fin J => .pi (input.entry (.inr i)))

theorem samples_onRecipient (time : Samples ops B T) (hv : v ≤ t) (i : Fin J) :
    Samples ops (onRecipient B v i) (T + 82.9 * 2 ^ 30) := by
  have top : IsWiring fun x : TopRows => x.1.toRows₁ := IsWiring.id.fst.toRows₁
  have sends : Samples ops (sender B v 0) _ := ((samples_senderVectors hv 0).comp_wiring stack isWiring_stack).bind (samples_finish time)
  exact (((samples_recipientVectors hv i).comp_wiring _ top).bind (sends.comp_wiring
    (fun x : TopRows × Vectors => (x.1.1.toRows₁, Function.update x.2 i fun l => x.1.2 (.inl l)))
    (.prodMk (top.comp IsWiring.id.fst) (by fun_prop)))).mono (by norm_num; linarith)

theorem samples_onSender (time : Samples ops B T) (hv : v ≤ t) (j : Fin J) : Samples ops (onSender B v j) (T + 82.9 * 2 ^ 30) :=
  (((samples_senderVectors hv j).comp_wiring fun x : TopRows => x.1).bind ((samples_finish time).comp_wiring
    (fun x : TopRows × (Fin J → TopRow → 𝔽) => (stack.symm x.1.1, Function.update x.2 j x.1.2))
    (.prodMk (isWiring_stack_symm.comp IsWiring.id.fst.fst) (by fun_prop)))).mono (by norm_num; linarith)

end EarlyWarning.Hybrid
