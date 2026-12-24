import CipherToDecoding.RandomMatrices
import CipherToDecoding.Scale.Hidden

/-!
# Leakage, conditioning and compression

Lemma 10.1 and Corollary 10.2, with side information. If *two* samples drawn from a hidden state look uniform, then one
sample looks uniform for almost every state. So it still does after a few bits about the state are revealed, or after
conditioning on an event that is not too rare. This is how the reduction removes every error of constant probability.
-/

namespace CipherToDecoding
open Complexity Cryptography Filter Matrix

variable {Ω P R R' C X Y Z : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)] [∀ s, Bits (Z s)] [∀ s, Finite (Y s)]
  [∀ s, Nonempty (Y s)] {μ ν : ∀ s, Law (Ω s)} {x : ∀ s, Ω s → X s} {f : ∀ s, Ω s → Law (Y s)}

/-- If two samples are pseudorandom, the advantage on one sample is negligible for almost every state `ω`. -/
theorem Hidden.ex_abs_advantage
    (h : Hidden fun s => (μ s).bind fun ω => ((f s ω).prod (f s ω)).map fun y => (x s ω, y))
    {D : ∀ s, X s × Y s → F2} (hD : Easy D) :
    Negl fun s => (μ s).ex fun ω =>
      |((f s ω).pr fun y => D s (x s ω, y) = 1) - (unif _).pr fun y => D s (x s ω, y) = 1| := by
  let a (s ω) : ℝ := (f s ω).pr fun y => D s (x s ω, y) = 1
  let c (s ω) : ℝ := (unif _).pr fun y => D s (x s ω, y) = 1
  -- run `D` on both samples
  have both : Negl fun s => |((μ s).ex fun ω => a s ω * a s ω) - (μ s).ex fun ω => c s ω * c s ω| := by
    refine (h _ ((hD.comp (Easy.id.fst.prodMk Easy.id.snd.fst)).mul
      (hD.comp (Easy.id.fst.prodMk Easy.id.snd.snd)))).mono fun s => le_of_eq ?_
    rw [Law.pr_prod, ← unif_prod_unif]
    simp only [a, c, ← Law.pr_prod_and, Law.pr_bind, Law.pr_map, Law.ex_map, Law.ex_bind, Law.ex_const,
      F2.mul_eq_one_iff]
  -- run `D` on one sample and on a uniform string
  have one : Negl fun s => |((μ s).ex fun ω => a s ω * c s ω) - (μ s).ex fun ω => c s ω * c s ω| := by
    have first : Hidden fun s => (μ s).bind fun ω => (f s ω).map fun y => (x s ω, y) :=
      (h.map .id Easy.id.snd.fst (.of_forall fun _ _ => (law_fst id).trans law_id)).congr fun s => Law.ext' fun φ => by
        simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_const]
    have beside := Alike.bind (fun s => unif (Y s))
      (f := fun s u => ((μ s).bind fun ω => (f s ω).map fun y => (x s ω, y)).map fun p => (p, u))
      (g := fun s u => ((((μ s).bind fun ω => (f s ω).map fun y => (x s ω, y)).map Prod.fst).prod (unif (Y s))).map
        fun p => (p, u)) fun u _ => Alike.map first (Easy.id.prodMk (.const u))
    refine (beside _ ((hD.comp Easy.id.fst).mul (hD.comp (Easy.id.fst.fst.prodMk Easy.id.snd)))).mono
      fun s => le_of_eq ?_
    simp only [Law.pr_bind, Law.pr_map, Law.pr_prod, Law.ex_map, Law.ex_bind, Law.ex_const, F2.mul_eq_one_iff]
    rw [Law.ex_comm (unif (Y s)), Law.ex_comm (unif (Y s))]
    simp only [a, c, ← Law.pr_prod_and, Law.pr_prod']
  refine .of_sq ((both.add (one.add one)).mono fun s => (Law.ex_sq_le _ _).trans ?_)
  have expand (ω) : |a s ω - c s ω| ^ 2 = a s ω * a s ω - 2 * (a s ω * c s ω) + c s ω * c s ω := by rw [sq_abs]; ring
  rw [Law.ex_congr _ expand, Law.ex_add, Law.ex_sub, Law.ex_const_mul]
  linarith [le_abs_self (((μ s).ex fun ω => a s ω * a s ω) - (μ s).ex fun ω => c s ω * c s ω),
    neg_abs_le (((μ s).ex fun ω => a s ω * c s ω) - (μ s).ex fun ω => c s ω * c s ω)]

variable [∀ s, Fintype (P s)] [hP : Few P]

/-- **Lemma 10.1.** If two samples are pseudorandom, then one is pseudorandom even when the state is drawn from a dense
law and a value `leak (p ω)`, one of feasibly many, is revealed. -/
theorem Hidden.of_two_samples
    (h : Hidden fun s => (μ s).bind fun ω => ((f s ω).prod (f s ω)).map fun y => (x s ω, y))
    (dense : DenseIn ν μ) (p : ∀ s, Ω s → P s) (leak : ∀ s, P s → Z s) :
    Hidden fun s => (ν s).bind fun ω => (f s ω).map fun y => ((x s ω, leak s (p s ω)), y) := fun D hD => by
  have := hP.nonempty
  let adv (s) (v : P s) (ω : Ω s) : ℝ :=
    |((f s ω).pr fun y => D s ((x s ω, leak s v), y) = 1) - (unif _).pr fun y => D s ((x s ω, leak s v), y) = 1|
  have mean : Negl fun s => (unif (P s)).ex fun v => (ν s).ex (adv s v) :=
    .ex _ fun v _ => dense.negl_ex (fun _ _ => abs_nonneg _)
      (h.ex_abs_advantage (hD.comp ((Easy.id.fst.prodMk (.const fun s => leak s (v s))).prodMk Easy.id.snd)))
  refine (mean.feasible_mul (Few.card P)).mono fun s => ?_
  simp only [Law.pr_bind, Law.pr_map, Law.pr_prod, Law.ex_map, Law.ex_bind, Law.ex_const]
  rw [← sum_eq_card_mul_ex_unif, ← Law.ex_sum, ← Law.ex_sub]
  exact (Law.abs_ex_le _ _).trans <| Law.ex_mono _ fun ω =>
    Finset.single_le_sum (f := fun v => adv s v ω) (fun _ _ => abs_nonneg _) (Finset.mem_univ (p s ω))

/-- **Corollary 10.2.** A pseudorandom matrix withstands such leakage and conditioning after it is compressed by a
secret uniform matrix. -/
theorem Hidden.compress [∀ s, Fintype (R s)] [∀ s, Fintype (R' s)] [∀ s, Fintype (C s)] [Few R] [Few R'] [Few C]
    {M : ∀ s, Ω s → Matrix (R' s) (C s) F2} (h : Hidden fun s => (μ s).map fun ω => (x s ω, M s ω))
    (rows : ∀ c : ℕ, ∀ᶠ s in atTop, 2 * Fintype.card (R s) + c * s ≤ Fintype.card (R' s))
    (dense : DenseIn ν μ) (p : ∀ s, Ω s → P s) (leak : ∀ s, P s → Z s) :
    Hidden fun s => (ν s).bind fun ω => law fun A : Matrix (R s) (R' s) F2 => ((x s ω, leak s (p s ω)), A * M s ω) := by
  refine Hidden.of_two_samples (f := fun s ω => law fun A : Matrix (R s) (R' s) F2 => A * M s ω) ?_ dense p leak
  -- two compressions are one compression with twice as many rows
  let halves (s) (B : Type) : Matrix (R s ⊕ R s) B F2 ≃ Matrix (R s) B F2 × Matrix (R s) B F2 :=
    Equiv.sumArrowEquivProdArrow (R s) (R s) (B → F2)
  refine (Hidden.bind_of_good (fun s => unif (Matrix (R s ⊕ R s) (R' s) F2))
    (f := fun s A => (μ s).map fun ω => (x s ω, halves s _ (A * M s ω))) (fun _ A => Function.Surjective A.mulVec)
    ((Negl.two_pow_div rows).mono fun s => pr_not_surjective.trans (by rw [Fintype.card_sum, two_mul]))
    fun A _ onto => ?_).congr fun s => Law.ext' fun φ => ?_
  · have split : Easy fun s => halves s (C s) :=
      (Easy.matrix fun r c => Easy.id.entry (fun s => Sum.inl (r s)) c).prodMk
        (Easy.matrix fun r c => Easy.id.entry (fun s => Sum.inr (r s)) c)
    have product : Easy fun s (q : X s × Matrix (R' s) (C s) F2) => A s * q.2 := (Easy.const A).matMul Easy.id.snd
    refine (h.map Easy.id (split.comp product) (onto.mono fun s onto _ => ?_)).congr fun s => by rw [Law.map_map]
    rw [← law_bijective (halves s (C s)).bijective, ← law_comp (law_mul_of_surjective (C := C s) onto)]
  · simp only [Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm (unif _)]
    refine Law.ex_congr _ fun ω => ?_
    rw [← law_pair, ex_law, ← ex_unif_equiv (halves s (R' s))]
    rfl

end CipherToDecoding
