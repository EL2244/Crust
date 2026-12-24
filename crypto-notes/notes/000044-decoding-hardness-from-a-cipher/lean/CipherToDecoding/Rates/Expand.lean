import CipherToDecoding.Rates.Shapes

/-!
# Expanding a few exact equations into many noisy ones

Write the given checks as the columns of `H`, and take the columns of `H Λ + N` as new equations. We know their values
on the secret `e` up to the noise `e N`. If `N` makes `H Λ + N` look uniform, the new problem is hard.

It is enough that the rows outside the support of `e` look uniform, because a second block of checks, combined at
random, makes the few other rows truly uniform. This argument is used three times, for Lemmas 14.1, 14.2 and 14.6.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix
open Fintype (card)

variable {A X C Q R R' : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Fintype (C s)] [∀ s, Fintype (Q s)] [∀ s, Fintype (R s)]
  [∀ s, Fintype (R' s)]

/-- The rows outside the support of `e` are pseudorandom, given the other rows and the side information. -/
def HiddenOff (e : ∀ s, C s → F2) (μ : ∀ s, Law (X s × Matrix (C s) (Q s) F2)) : Prop :=
  ∃ π : ∀ s, Law (X s × Matrix (C s) (Q s) F2),
    μ ≋ fun s => (π s).bind fun p => law fun U : Matrix (C s) (Q s) F2 => (p.1, p.2 + keep (e s · = 0) * U)

variable [Few C] [Few Q] {e : ∀ s, C s → F2}

omit [Few C] [Few Q] in
theorem HiddenOff.congr {μ ν : ∀ s, Law (X s × Matrix (C s) (Q s) F2)} (h : HiddenOff e ν) (same : ∀ s, μ s = ν s) :
    HiddenOff e μ := by
  rwa [funext same]

omit [Few C] [Few Q] in
theorem HiddenOff.map_side {X' : ℕ → Type} [∀ s, Bits (X' s)] {μ : ∀ s, Law (X s × Matrix (C s) (Q s) F2)}
    (h : HiddenOff e μ) {f : ∀ s, X s → X' s} (easy : Easy f) :
    HiddenOff e fun s => (μ s).map fun p => (f s p.1, p.2) :=
  let ⟨π, h⟩ := h
  ⟨fun s => (π s).map fun p => (f s p.1, p.2), h.map ((easy.comp Easy.id.fst).prodMk Easy.id.snd)⟩

/-- The rows on the support may be replaced by anything that is known. -/
theorem HiddenOff.of_hidden {μ : ∀ s, Law (X s × Matrix (C s) (Q s) F2)} (h : Hidden μ) (e : ∀ s, C s → F2)
    {T : ∀ s, X s → Matrix (C s) (Q s) F2} (easy : Easy T) :
    HiddenOff e fun s => (μ s).map fun p => (p.1, of fun j i => if e s j = 0 then p.2 j i else T s p.1 j i) := by
  refine HiddenOff.congr (ν := fun s => (μ s).map fun p => (p.1, keep (e s · ≠ 0) * T s p.1 + keep (e s · = 0) * p.2))
    ⟨fun s => (μ s).map fun p => (p.1, keep (e s · ≠ 0) * T s p.1), Alike.map h (Easy.id.fst.prodMk
      (((Easy.const fun s => keep (e s · ≠ 0)).matMul (easy.comp Easy.id.fst)).add
        ((Easy.const fun s => keep (e s · = 0)).matMul Easy.id.snd)))⟩
    fun s => Law.map_congr _ fun p => congrArg (Prod.mk _) (Matrix.ext fun j i => ?_)
  by_cases zero : e s j = 0 <;> simp [keep_mul, zero]

/-- A product of uniform matrices fills the rows on the support, if its inner dimension is well above the weight. -/
theorem HiddenOff.fill {μ : ∀ s, Law (X s × Matrix (C s) (Q s) F2)} (h : HiddenOff e μ)
    (room : Negl fun s => 2 ^ hammingNorm (e s) / 2 ^ card (R s)) :
    Hidden fun s => (unif (Matrix (C s) (R s) F2)).bind fun H => (unif (Matrix (R s) (Q s) F2)).bind fun Λ =>
      (μ s).map fun p => (p.1, p.2 + H * Λ) := by
  obtain ⟨π, h⟩ := h
  let ideal (s) (H : Matrix (C s) (R s) F2) (Λ : Matrix (R s) (Q s) F2) :=
    (π s).bind fun p => law fun U : Matrix (C s) (Q s) F2 => (p.1, p.2 + keep (e s · = 0) * U + H * Λ)
  refine Hidden.of_alike (ν := fun s => (unif _).bind fun H => (unif _).bind (ideal s H)) ?_
    (.bind _ fun H _ => .bind _ fun Λ _ => h.map (Easy.id.fst.prodMk (Easy.id.snd.add (.const fun s => H s * Λ s))))
  refine Hidden.bind_of_good _ (fun s H => Surjective (H.submatrix (Subtype.val : {j // e s j ≠ 0} → _) id).mulVec)
    (room.mono fun s => ?_) fun H _ onto => .of_alike_prod (π := fun s => (π s).map Prod.fst)
      (.of_eventually_eq (onto.mono fun s onto => ?_))
  · refine (pr_unif_comp (Noise.law_submatrix (R := F2) Subtype.val_injective injective_id)
      fun M => ¬Surjective M.mulVec).trans_le (pr_not_surjective.trans_eq ?_)
    rw [Fintype.card_subtype]
    rfl
  · unfold ideal
    same_law φ
    draw p from π s
    rw [ex_shift p.2 fun U => φ (p.1, U), ex_of_onto (fun (Λ : Matrix (R s) (Q s) F2) (U : Matrix (C s) (Q s) F2) =>
      keep (e s · = 0) * U + H s * Λ) ?_ ?_ fun U => φ (p.1, U + p.2)]
    · exact Law.ex_congr _ fun Λ => Law.ex_congr _ fun U => by rw [add_assoc, add_comm p.2]
    · intro Λ Λ' U U'
      simp only [Matrix.mul_add]
      abel
    · intro Y
      choose v hv using fun i => onto fun j => Y j i
      refine ⟨of fun r i => v i r, Y - H s * of fun r i => v i r, Matrix.ext fun j i => ?_⟩
      rw [Matrix.add_apply, keep_mul]
      split_ifs with zero
      · exact sub_add_cancel _ _
      · exact (zero_add _).trans (congrFun (hv i) ⟨j, zero⟩)

variable [Few R] [Few R']

/-- The reduction. Its coins `a` give the matrices `Λ` and `N` and the side information `z`. -/
theorem hard_expand (ρ : ∀ s, Law (A s)) (μ : ∀ s, A s → Law (C s → F2)) (z : ∀ s, A s → X s)
    (Λ : ∀ s, A s → Matrix (R s) (Q s) F2) (N : ∀ s, A s → Matrix (C s) (Q s) F2)
    (hard : ∀ a : ∀ s, A s, Hard fun s => syndrome (R s) (μ s (a s)))
    (hidden : Hidden fun s => (ρ s).bind fun a => (μ s a).bind fun e =>
      law fun H : Matrix (C s) (R s) F2 => ((z s a, e, e ᵥ* N s a), H * Λ s a + N s a)) :
    Hard fun s => (ρ s).bind fun a => (μ s a).bind fun e =>
      law fun T : Matrix (Q s) (C s) F2 => ((z s a, T, T *ᵥ e + e ᵥ* N s a), e) := by
  let problem (s) (p : (X s × (C s → F2) × (Q s → F2)) × Matrix (C s) (Q s) F2) :=
    ((p.1.1, p.2ᵀ, p.2ᵀ *ᵥ p.1.2.1 + p.1.2.2), p.1.2.1)
  have easy : Easy problem := (Easy.id.fst.fst.prodMk ((easy_transpose Easy.id.snd).prodMk
    (((easy_transpose Easy.id.snd).mulVec Easy.id.fst.snd.fst).add Easy.id.fst.snd.snd))).prodMk Easy.id.fst.snd.fst
  have posed : Hard fun s => (ρ s).bind fun a => (μ s a).bind fun e =>
      law fun H : Matrix (C s) (R s) F2 => problem s ((z s a, e, e ᵥ* N s a), H * Λ s a + N s a) := by
    refine hard_bind ρ fun a _ => (hard_map (hard a) ((Easy.const fun s => z s (a s)).prodMk ((easy_transpose
      (((easy_transpose Easy.id.fst).matMul (.const fun s => Λ s (a s))).add (.const fun s => N s (a s)))).prodMk
      (easy_vecMul Easy.id.snd (.const fun s => Λ s (a s)))))).congr fun s => ?_
    unfold syndrome
    same_law φ
    refine Law.ex_congr _ fun e => (ex_transpose _).trans (Law.ex_congr _ fun H => ?_)
    simp only [problem, mulVec_transpose, vecMul_add, ← vecMul_vecMul, vecMul_transpose,
      LinearBits.add_add_cancel_right]
  refine (posed.of_alike (Alike.map hidden easy)).congr fun s => ?_
  same_law φ
  simp only [Law.ex_const]
  exact Law.ex_congr _ fun a => Law.ex_congr _ fun e => ex_transpose _

/-- The reduction with two blocks of checks. The first is multiplied by the given `Λ`, and the second fills the rows on
the support. -/
theorem hard_expand_off {μ : ∀ s, Law (C s → F2)} (hard : Hard fun s => syndrome (R s ⊕ R' s) (μ s))
    (γ : ∀ s, Law (Matrix (R s) (Q s) F2 × Matrix (C s) (Q s) F2))
    (off : ∀ e : ∀ s, C s → F2, (∀ s, e s ∈ (μ s).support) → (Negl fun s => 2 ^ hammingNorm (e s) / 2 ^ card (R' s)) ∧
      HiddenOff e fun s => (γ s).bind fun c => law fun H : Matrix (C s) (R s) F2 => (e s ᵥ* c.2, H * c.1 + c.2)) :
    Hard fun s => noisy ((μ s).bind fun e => (γ s).map fun c => (e, e ᵥ* c.2)) := by
  have hidden : Hidden fun s => (μ s).bind fun e => (unif (Matrix (C s) (R' s) F2)).bind fun H' =>
      (unif (Matrix (R' s) (Q s) F2)).bind fun Λ => (γ s).bind fun c =>
        law fun H : Matrix (C s) (R s) F2 => (((), e, e ᵥ* c.2), H * c.1 + c.2 + H' * Λ) := by
    refine .bind μ fun e he => ?_
    have filled := ((off e he).2.fill (off e he).1).map_side
      ((Easy.const fun _ => ()).prodMk ((Easy.const e).prodMk .id))
    exact filled.congr (by same_draws)
  refine (hard_map (hard_expand (R := fun s => R s ⊕ R' s) (fun s => (γ s).prod (unif (Matrix (R' s) (Q s) F2)))
    (fun s _ => μ s) (fun _ _ => ()) (fun _ a => fromRows a.1.1 a.2) (fun _ a => a.1.2) (fun _ => hard)
    (hidden.congr fun s => ?_)) Easy.id.snd).congr fun s => ?_
  · same_law φ
    draw e from μ s
    draw c from γ s
    draw Λ from unif (Matrix (R' s) (Q s) F2)
    refine (ex_fromCols _).trans (Law.ex_congr _ fun H' => Law.ex_congr _ fun H => ?_)
    rw [fromCols_mul_fromRows, add_right_comm]
  · unfold noisy
    same_law φ
    simp only [Law.ex_const]
    exact Law.ex_comm _ _ _

end CipherToDecoding.Rates
