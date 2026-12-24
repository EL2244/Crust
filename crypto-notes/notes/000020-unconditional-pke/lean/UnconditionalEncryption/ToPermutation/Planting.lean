import UnconditionalEncryption.ToPermutation.Shuffle
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Fourier.Cube
import Superlinear.Definitions

/-!
# Planting the input of a predictor (Lemma 14.6, Step 4)

A predictor is given permuted labels and two arrays `Y` and `Z`. It uses the labels as the addresses of the selected classes,
writes `Y` into the databases, and changes one look-up in each selected class so that the words of the class add up to `Z`.
Everything else is fixed. The sum of the answers to the active look-ups is then `⟨πY, Z⟩`, up to a constant.
-/

noncomputable section
namespace UnconditionalEncryption.ToPermutation
open Complexity Finset Function Matrix
open Superlinear (Lists permute meanCorrelation)
set_option synthInstance.maxSize 2048

/-- What a `(t, w)`-permutation predictor reads: the permuted labels, `Y` and `Z`. -/
abbrev _root_.UnconditionalEncryption.PredictorInput (t w : ℕ) : Type := Lists t w (2 * w) × Lists t w w × Lists t w w

/-- The databases and the look-ups. -/
abbrev Data (Γ Q : Type) (v w : ℕ) : Type := (Γ → Str v → Str w) × (Q → Str v × Str w)

/-- All the data but the addresses: the words of the databases and the words of the look-ups. -/
abbrev Words (Γ Q : Type) (v w : ℕ) : Type := (Γ × Str v → Str w) × (Q → Str w)

/-- Two words for each selected class. -/
abbrev Arrays (t w : ℕ) : Type := Lists t w w × Lists t w w

variable {Γ Q : Type} (group : Q → Γ) (active : Finset Q) {t v w : ℕ}

/-- The data consist of the addresses and the words. -/
def assemble : (Q → Str v) × Words Γ Q v w ≃ Data Γ Q v w where
  toFun x := (fun γ b => x.2.1 (γ, b), fun q => (x.1 q, x.2.2 q))
  invFun x := (fun q => (x.2 q).1, fun l => x.1 l.1 l.2, fun q => (x.2 q).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum of the answers to the active look-ups. -/
def parity (x : Data Γ Q v w) : F2 := ∑ q ∈ active, x.1 (group q) (x.2 q).1 ⬝ᵥ (x.2 q).2

variable [DecidableEq Γ] (select : Fin t × Str w → Q) (a : Q → Str v)

/-- The sum of the words of the active look-ups that read the location `l`. -/
def classSum (Z : Q → Str w) (l : Γ × Str v) : Str w := ∑ q ∈ active.filter fun q => location group a q = l, Z q

/-- The arrays that the words `x` hold in the selected classes. -/
def arraysOf (x : Words Γ Q v w) : Arrays t w :=
  (fun ι j => x.1 (location group a (select (ι, j))), fun ι j => classSum group active a x.2 (location group a (select (ι, j))))

/-- The arrays at the selected locations and look-ups, and zeros elsewhere. -/
def scatter (YZ : Arrays t w) : Words Γ Q v w :=
  (extend (location group a ∘ select) (fun i => YZ.1 i.1 i.2) 0, extend select (fun i => YZ.2 i.1 i.2) 0)

/-- The words `x`, changed so that the selected classes hold the arrays `YZ`. -/
def plant (x : Words Γ Q v w) (YZ : Arrays t w) : Words Γ Q v w :=
  x + scatter group select a (YZ - arraysOf group active select a x)

variable [Fintype Γ] [Fintype Q]

/-- Planting uniform arrays in uniform words gives uniform words. -/
theorem ex_plant (f : Words Γ Q v w → ℝ) :
    ((unif (Words Γ Q v w)).ex fun x => (unif (Arrays t w)).ex fun YZ => f (plant group active select a x YZ)) = (unif _).ex f :=
  calc _ = (unif (Words Γ Q v w)).ex fun x => (unif (Arrays t w)).ex fun YZ => f (x + scatter group select a YZ) :=
        Law.ex_congr _ fun x => by
          simp only [plant, sub_eq_add_neg]
          exact ex_unif_comp (law_add_right _) fun YZ => f (x + scatter group select a YZ)
    _ = (unif _).ex f := by rw [Law.ex_comm, Law.ex_congr _ fun YZ => ex_unif_comp (law_add_right _) f, Law.ex_const]

/-- The labels are the addresses of the selected classes, padded with zeros. -/
def labels : Lists t w (2 * w) := fun ι j b => if h : b < v then a (select (ι, j)) ⟨b, h⟩ else 0

/-- The data that the predictor makes from its input. -/
def embed (short : v ≤ 2 * w) (x : Words Γ Q v w) (z : PredictorInput t w) : Data Γ Q v w :=
  assemble (readdress group select a fun i b => z.1 i.1 i.2 (b.castLE short), plant group active select a x z.2)

omit [Fintype Γ] [Fintype Q] in
theorem embed_permute (short : v ≤ 2 * w) (x : Words Γ Q v w) (π : Fin t → Equiv.Perm (Str w)) (YZ : Arrays t w) :
    embed group active select a short x (permute π (labels select a), YZ) =
      assemble (shuffle group select π a, plant group active select a x YZ) := by
  refine congrArg (fun new => assemble (readdress group select a new, plant group active select a x YZ)) ?_
  exact funext fun i => funext fun b => dite_eq_left b.2

/-- Every bit of the data is a constant, or a possibly negated bit of the predictor's input. -/
theorem hasCirc_embed (short : v ≤ 2 * w) (x : Words Γ Q v w) :
    HasCirc (embed group active select a short x) (len (Data Γ Q v w)) := by
  let wires (z : PredictorInput t w) : Data Γ Q v w :=
    assemble (readdress group select a fun i b => z.1 i.1 i.2 (b.castLE short), scatter group select a z.2)
  have addresses : IsProj fun z : PredictorInput t w =>
      extend (location group a ∘ select) (fun i (b : Fin v) => z.1 i.1 i.2 (b.castLE short)) Prod.snd :=
    .extend _ (by fun_prop) (.const _)
  have databases : IsProj fun z : PredictorInput t w => (scatter group select a z.2).1 :=
    .extend (location group a ∘ select) (g := fun (z : PredictorInput t w) i => z.2.1 i.1 i.2) (by fun_prop) (.const 0)
  have words : IsProj fun z : PredictorInput t w => (scatter group select a z.2).2 :=
    .extend select (g := fun (z : PredictorInput t w) i => z.2.2 i.1 i.2) (by fun_prop) (.const 0)
  have free : IsProj wires :=
    .prodMk (.pi fun γ => .pi fun b => (IsProj.apply (γ, b)).comp databases)
      (.pi fun q => .prodMk ((IsProj.apply (location group a q)).comp addresses) ((IsProj.apply q).comp words))
  have linear (YZ : Arrays t w) :
      plant group active select a x YZ = scatter group select a YZ + plant group active select a x 0 := by
    rw [plant, plant, add_left_comm]
    simp only [scatter, Prod.mk_add_mk, ← extend_add, add_zero, zero_sub, sub_eq_add_neg YZ]
    rfl
  refine (((free.hasCirc (s := 0)).add ((IsProj.const (assemble (0, plant group active select a x 0))).hasCirc (s := 0))).mono
    (by simp)).congr fun z => ?_
  rw [embed, linear]
  exact Prod.ext rfl (funext fun q => Prod.ext (add_zero _).symm rfl)

namespace IsSelection
variable {group active select a} (h : IsSelection group active (Collide group a) select)
include h

omit [Fintype Γ] [Fintype Q] in
theorem classSum_extend (Z : Fin t × Str w → Str w) :
    classSum group active a (extend select Z 0) = extend (location group a ∘ select) Z 0 := by
  funext l
  by_cases selected : ∃ i, location group a (select i) = l
  · obtain ⟨i, rfl⟩ := selected
    rw [classSum, sum_eq_single_of_mem (select i)]
    · exact (h.injective.of_comp.extend_apply Z 0 i).trans (h.injective.extend_apply Z 0 i).symm
    · exact mem_filter.2 ⟨h.mem i, rfl⟩
    · refine fun q mem ne => extend_apply' (f := select) Z (0 : Q → Str w) q ?_
      rintro ⟨i', rfl⟩
      exact ne (congrArg select (h.distinct i' i (mem_filter.1 mem).2))
  · rw [extend_apply' (f := location group a ∘ select) _ _ _ selected]
    exact sum_eq_zero fun q mem => extend_apply' _ _ _ fun ⟨i, eq⟩ => selected ⟨i, eq ▸ (mem_filter.1 mem).2⟩

omit [Fintype Q] in
/-- The sum of the answers is `⟨πY, Z⟩`, up to a constant that does not depend on `Y` and `Z`. -/
theorem parity_plant (x : Words Γ Q v w) (π : Fin t → Equiv.Perm (Str w)) : ∃ c, ∀ YZ : Arrays t w,
    parity group active (assemble (shuffle group select π a, plant group active select a x YZ)) =
      ∑ ι, ∑ j, permute π YZ.1 ι j ⬝ᵥ YZ.2 ι j + c := by
  set selected := univ.image (location group a ∘ select)
  refine ⟨∑ l ∈ selectedᶜ, x.1 l ⬝ᵥ classSum group active a x.2 l, fun YZ => ?_⟩
  set x' := plant group active select a x YZ
  set Δ := YZ - arraysOf group active select a x
  have database (l) : x'.1 l = x.1 l + extend (location group a ∘ select) (fun i => Δ.1 i.1 i.2) 0 l := rfl
  have sums (l) : classSum group active a x'.2 l =
      classSum group active a x.2 l + extend (location group a ∘ select) (fun i => Δ.2 i.1 i.2) 0 l := by
    rw [← h.classSum_extend]
    exact sum_add_distrib
  -- Collect the look-ups by the location that they read before the shuffle.
  have byLocation : parity group active (assemble (shuffle group select π a, x')) =
      ∑ l, x'.1 (relocate group select π a l) ⬝ᵥ classSum group active a x'.2 l := by
    rw [parity, ← sum_fiberwise active (location group a)]
    refine sum_congr rfl fun l _ => ?_
    rw [classSum, dotProduct_sum]
    refine sum_congr rfl fun q mem => ?_
    rw [← (mem_filter.1 mem).2, ← h.location_shuffle]
    rfl
  rw [byLocation, ← sum_add_sum_compl selected, sum_image fun _ _ _ _ eq => h.injective eq, Fintype.sum_prod_type]
  refine congrArg₂ _ (sum_congr rfl fun ι _ => sum_congr rfl fun j _ => ?_) (sum_congr rfl fun l mem => ?_)
  · rw [sums, h.injective.extend_apply, Function.comp_apply, h.relocate_selected, database,
      ← Function.comp_apply (f := location group a), h.injective.extend_apply]
    exact congrArg₂ _ (add_sub_cancel _ _) (add_sub_cancel _ _)
  · have other : ¬∃ i, (location group a ∘ select) i = l := fun ⟨i, eq⟩ => mem_compl.1 mem (mem_image.2 ⟨i, mem_univ _, eq⟩)
    rw [sums, relocate_other π other, database, extend_apply' _ _ _ other, extend_apply' _ _ _ other]
    exact congrArg₂ _ (add_zero _) (add_zero _)

/-- **Step 4.** Over the shuffles of `a`, the correlation of `e` with the parity is an average of correlations of predictors. -/
theorem abs_ex_shuffle_le (short : v ≤ 2 * w) {e : Data Γ Q v w → ℝ} {ε : ℝ}
    (small : ∀ x, meanCorrelation (labels select a) (fun z => e (embed group active select a short x z)) ≤ ε) :
    |(unif (Fin t → Equiv.Perm (Str w))).ex fun π => (unif (Words Γ Q v w)).ex fun x =>
      e (assemble (shuffle group select π a, x)) * bitSign (parity group active (assemble (shuffle group select π a, x)))| ≤ ε := by
  rw [Law.ex_congr _ fun π => (ex_plant group active select a _).symm, Law.ex_comm]
  refine Law.abs_ex_le_const _ fun x => (Law.abs_ex_le _ _).trans (le_trans (Law.ex_congr _ fun π => ?_).le (small x))
  obtain ⟨c, parity_eq⟩ := h.parity_plant x π
  simp only [parity_eq, embed_permute, bitSign_add, ← mul_assoc]
  rw [Law.ex_mul_const, abs_mul, abs_bitSign, mul_one]

end IsSelection
end UnconditionalEncryption.ToPermutation
