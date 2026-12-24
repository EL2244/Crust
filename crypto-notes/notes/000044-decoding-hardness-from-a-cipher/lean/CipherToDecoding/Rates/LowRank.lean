import CipherToDecoding.Rates.Elimination
import CipherToDecoding.Rates.Packing

/-!
# Removing a term of low rank

Lemma 14.5. We know `∑ e_j T_j + E`, where `E` has low rank. Eliminating `E` leaves an exact system, whose secrets are
the columns of `X ⊗ e` for some injective `X`.

We condition on the choice of pivot columns while the problem is still a search problem, so no compression is needed.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix Packing
open Fintype (card)

section Tensor
variable {C X Y J K : Type} [Fintype C] [Fintype X] [Fintype Y] [Fintype J] [Fintype K]

/-- The matrix `X ⊗ e`. -/
def tensor (X : Matrix Y J F2) (e : C → F2) : Matrix (Y × C) J F2 := of fun c j => X c.1 j * e c.2

/-- The matrix that selects the columns `f j`. -/
def select [DecidableEq Y] (f : J → Y) : Matrix Y J F2 := (1 : Matrix Y Y F2).submatrix id f

omit [Fintype X] [Fintype J] in
theorem mul_tensor_select [DecidableEq Y] (H : Matrix X (Y × C) F2) (f : J → Y) (e : C → F2) :
    H * tensor (select f) e = of fun x j => ∑ c, H x (f j, c) * e c := by
  ext x j
  simp [Matrix.mul_apply, tensor, select, Matrix.one_apply, Fintype.sum_prod_type_right]

omit [Fintype C] [Fintype Y] [Fintype J] in
theorem tensor_sub_mul (X : Matrix Y J F2) (X' : Matrix Y K F2) (Θ : Matrix K J F2) (e : C → F2) :
    tensor X e - tensor X' e * Θ = tensor (X - X' * Θ) e := by
  ext c j
  simp only [tensor, Matrix.sub_apply, of_apply, Matrix.mul_apply, sub_mul, Finset.sum_mul, mul_right_comm _ (e c.2)]

/-- The map from `E` to `A E G`. -/
def sandwich (A : Matrix K X F2) (G : Matrix Y J F2) : (X × Y → F2) →+ K × J → F2 :=
  .mk' (fun E i => (A * asMatrix E * G) i.1 i.2) fun E E' => by
    simp only [show asMatrix (E + E') = asMatrix E + asMatrix E' from rfl, Matrix.mul_add, Matrix.add_mul]
    rfl

omit [Fintype J] [Fintype K] in
theorem asMatrix_sandwich (A : Matrix K X F2) (G : Matrix Y J F2) (E : X × Y → F2) :
    asMatrix (sandwich A G E) = A * asMatrix E * G := rfl

theorem sandwich_surjective {A : Matrix K X F2} {G : Matrix Y J F2} (onto : Surjective A.mulVec)
    (inj : Injective G.mulVec) : Surjective (sandwich A G) := by
  intro E
  classical
  obtain ⟨A', hA⟩ := mulVec_surjective_iff_exists_right_inverse.1 onto
  obtain ⟨G', hG⟩ := exists_left_inverse inj
  have back : asMatrix (sandwich A G (sandwich A' G' E)) = asMatrix E := by
    rw [asMatrix_sandwich, asMatrix_sandwich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hG,
      Matrix.one_mul, Matrix.mul_one]
  exact ⟨sandwich A' G' E, funext fun i => congrFun₂ back i.1 i.2⟩

/-- Equations that are indexed by the entries of an `X × Y` matrix, with those of one row `x` placed side by side. -/
def sideBySide : Matrix (X × Y) C F2 ≃ Matrix X (Y × C) F2 :=
  ⟨fun T => of fun x c => T (x, c.1) c.2, fun H => of fun i c => H i.1 (i.2, c), fun _ => rfl, fun _ => rfl⟩

/-- The values of the equations in the columns `K`, all their coefficients, and their values in the columns `J`. -/
def regroup (p : Matrix (X × (J ⊕ K)) C F2 × (X × (J ⊕ K) → F2)) :
    Matrix X K F2 × Matrix X ((J ⊕ K) × C) F2 × Matrix X J F2 :=
  ((asMatrix p.2).toCols₂, sideBySide p.1, (asMatrix p.2).toCols₁)

/-- If `G` has pivots for `E`, then the error `A E G` is uniform on the columns `K`, which determine the others. -/
theorem ex_regroup {R : Type} [Fintype R] [DecidableEq J] [DecidableEq K] {G : Matrix Y (J ⊕ K) F2} {E : X × Y → F2}
    {Θ : Matrix K J F2} (independent : Injective (asMatrix E * G.toCols₂).mulVec)
    (combination : asMatrix E * G.toCols₁ = asMatrix E * G.toCols₂ * Θ) (e : C → F2)
    (φ : Matrix R K F2 × Matrix R ((J ⊕ K) × C) F2 × Matrix R J F2 → ℝ) :
    ((unif (Matrix R X F2)).ex fun A => (unif _).ex fun T => φ (regroup (T, T *ᵥ e + sandwich A G E))) =
      (unif (Matrix R K F2)).ex fun A => (unif (Matrix R ((J ⊕ K) × C) F2)).ex fun H =>
        φ (H * tensor (select (Sum.inr (α := J))) e + A, H, H * tensor (select (Sum.inl (β := K))) e + A * Θ) := by
  rw [← law_mul_of_injective (I := R) independent, ex_law]
  refine Law.ex_congr _ fun A => Eq.trans (Law.ex_congr _ fun T => ?_) (ex_unif_equiv sideBySide _)
  rw [Matrix.mul_assoc A _ Θ, ← combination, mul_tensor_select, mul_tensor_select, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact congrArg φ (Prod.ext (Matrix.ext fun _ _ => rfl) (Prod.ext rfl (Matrix.ext fun _ _ => rfl)))

end Tensor

variable {C X Y J K R R' : ℕ → Type} [∀ s, Fintype (C s)] [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)] [∀ s, Fintype (J s)]
  [∀ s, Fintype (K s)] [∀ s, Fintype (R s)] [∀ s, Fintype (R' s)]

theorem alike_regroup {μ : ∀ s, Law (Matrix (X s × (J s ⊕ K s)) (C s) F2 × (X s × (J s ⊕ K s) → F2))}
    (h : μ ≋ fun _ => unif _) : (fun s => (μ s).map regroup) ≋ fun _ => unif _ := by
  refine (h.map (f := fun _ => regroup) (.proj fun s => ?_)).trans (.of_eq fun s => ?_)
  · exact (Noise.isProj_matrix fun x i => (IsProj.apply (x, Sum.inr i)).comp IsProj.id.snd).prodMk
      ((Noise.isProj_matrix fun x (c : (J s ⊕ K s) × C s) => Noise.isProj_entry IsProj.id.fst (x, c.1) c.2).prodMk
        (Noise.isProj_matrix fun x i => (IsProj.apply (x, Sum.inl i)).comp IsProj.id.snd))
  · rw [unif_map]
    exact Noise.law_additive (fun _ _ => rfl) fun q =>
      ⟨(sideBySide.symm q.2.1, fun i => Sum.elim (q.2.2 i.1) (q.1 i.1) i.2), rfl⟩

variable [Few C] [Few X] [Few Y] [hJ : Few J] [Few R] [Few R']

/-- We may multiply all the matrices by a uniform `A` on the left and by an injective `G` on the right. -/
theorem hard_sandwich {μ : ∀ s, Law ((C s → F2) × (X s × Y s → F2))} (hard : Hard fun s => noisy (μ s))
    {G : ∀ s, Matrix (Y s) (J s) F2} (inj : ∀ᶠ s in atTop, Injective (G s).mulVec)
    (room : Negl fun s => 2 ^ card (R s) / 2 ^ card (X s)) :
    Hard fun s => noisy ((unif (Matrix (R s) (X s) F2)).bind fun A =>
      (μ s).map fun p => (p.1, sandwich A (G s) p.2)) := by
  simp only [noisy_bind]
  refine hard_bind_of_good _ (fun _ A => Surjective A.mulVec) (room.mono fun _ => pr_not_surjective) fun A onto => ?_
  simpa only [AddMonoidHom.id_apply, add_zero] using hard_transport hard (fun _ => .id _)
    (fun s => sandwich (A s) (G s)) (fun _ => 0) (fun _ => 0) (.of_forall fun _ => injective_id)
    ((onto.and inj).mono fun _ h => sandwich_surjective h.1 h.2)

omit [Few X] [Few Y] in
/-- If `G` has pivots for the error, then after this multiplication the error can be eliminated. -/
theorem hidden_of_pivots [∀ s, DecidableEq (J s)] [∀ s, DecidableEq (K s)] [Few fun s => J s ⊕ K s]
    {μ : ∀ s, Law ((C s → F2) × (X s × Y s → F2))} {G : ∀ s, Matrix (Y s) (J s ⊕ K s) F2}
    (pivots : ∀ᶠ s in atTop, ∀ p ∈ (μ s).support, Pivots (G s) (asMatrix p.2))
    (h : (fun s => (noisy ((unif (Matrix (R s ⊕ R' s) (X s) F2)).bind fun A =>
      (μ s).map fun p => (p.1, sandwich A (G s) p.2))).map Prod.fst) ≋ fun _ => unif _)
    (hK : Feasible fun s => card (K s)) (room : Negl fun s => 2 ^ card (K s) / 2 ^ card (R' s)) :
    ∃ Θ : ∀ s, (X s × Y s → F2) → Matrix (K s) (J s) F2, Hidden fun s => (μ s).bind fun p =>
      law fun H : Matrix (R s) ((J s ⊕ K s) × C s) F2 =>
        (H, H * tensor (select (Sum.inl (β := K s)) - select (Sum.inr (α := J s)) * Θ s p.2) p.1) := by
  have combination (s : ℕ) (E : X s × Y s → F2) : ∃ Θ : Matrix (K s) (J s) F2, Pivots (G s) (asMatrix E) →
      asMatrix E * (G s).toCols₁ = asMatrix E * (G s).toCols₂ * Θ := by
    by_cases good : Pivots (G s) (asMatrix E)
    exacts [good.2.imp fun _ h _ => h, ⟨0, fun h => (good h).elim⟩]
  choose Θ hΘ using combination
  refine ⟨Θ, ?_⟩
  simp only [← tensor_sub_mul]
  refine hidden_eliminate (R' := R') (ρ := μ) (fun s p => tensor (select (Sum.inl (β := K s))) p.1)
    (fun s p => tensor (select (Sum.inr (α := J s))) p.1) (fun s p => Θ s p.2) hK room ?_
  refine .trans (.of_eventually_eq (pivots.mono fun s pivots => ?_)) (alike_regroup h)
  unfold noisy
  same_law φ
  simp only [Law.ex_comm _ (μ s)]
  exact Law.ex_congr_support _ fun p hp => (ex_regroup (pivots p hp).1 (hΘ s p.2 (pivots p hp)) p.1 φ).symm

/-- **Lemma 14.5.** From matrices of shape `X × Y` with an error of rank `λ ^ k` we get a pseudorandom exact system with
nearly as many rows, and with `λ ^ k` secrets on the support of `e`. -/
theorem remove_lowRank {μ : ∀ s, Law ((C s → F2) × (X s × Y s → F2))} (hard : Hard fun s => noisy (μ s))
    {ok : ∀ s, (C s → F2) → Prop} {k r : ℕ}
    (low : ∀ᶠ s in atTop, ∀ p ∈ (μ s).support, ok s p.1 ∧ (asMatrix p.2).rank ≤ 2 ^ (k * s))
    (secrets : UpTo k fun s => card (J s)) (checks : UpTo r fun s => card (R s)) (lt : k < r)
    (tall : ∀ s, 2 ^ ((r + 2) * s) ≤ card (X s)) (wide : ∀ s, 2 ^ ((k + 2) * s) ≤ card (Y s)) :
    ∃ (Y' : ℕ → Type) (_ : ∀ s, Fintype (Y' s)) (_ : Few Y') (π : ∀ s, Law (Matrix (Y' s) (J s) F2 × (C s → F2))),
      (UpTo (k + 1) fun s => card (Y' s)) ∧ (∀ᶠ s in atTop, ∀ p ∈ (π s).support, Injective p.1.mulVec ∧ ok s p.2) ∧
      Hidden fun s => (π s).bind fun p => law fun H : Matrix (R s) (Y' s × C s) F2 => (H, H * tensor p.1 p.2) := by
  classical
  -- fix the pivot columns, and condition on their being right
  choose j le G good using fun s => exists_pivots (J s) (μ s) (asMatrix ·.2) (2 ^ (k * s))
  have columns : UpTo (k + 1) fun s => card (J s) + 2 ^ (k * s) := (secrets.add (.self k)).weaken
  replace good := (low.and ((columns.negl_of_le wide).le_const (c := 1 / 8) (by norm_num))).mono
    fun s h => good s ⟨fun p hp => (h.1 p hp).2, h.2⟩
  obtain ⟨ν, pivots, hard⟩ := exists_hard_of_likely μ hard (good := fun s p => ok s p.1 ∧ Pivots (G s) (asMatrix p.2))
    (c := fun s => 8 * (2 ^ (k * s) + 1)) (by feasible) ((good.and low).mono fun s h => h.1.2.trans
      (mul_le_mul_of_nonneg_left (Law.pr_mono_support _ fun p hp piv => ⟨(h.2 p hp).1, piv⟩) (Nat.cast_nonneg _)))
  have rank : UpTo k fun s => card (Fin (j s)) := .of_forall fun s => (Fintype.card_fin _).trans_le (le s)
  have size : UpTo (k + 1) fun s => card (J s ⊕ Fin (j s)) := by
    simp only [Fintype.card_sum]; exact (secrets.add rank).weaken
  have nonempty (s : ℕ) : Nonempty (J s ⊕ Fin (j s)) := (hJ.nonempty s).map Sum.inl
  have few : Few fun s => J s ⊕ Fin (j s) := .of_card size.feasible
  have rows : UpTo (r + 1) fun s => card (R s ⊕ Fin (2 ^ ((k + 1) * s))) := by
    simp only [Fintype.card_sum]; exact (checks.add (.fin _)).weaken
  -- pass to the decision problem, and eliminate the error
  obtain ⟨Θ, hidden⟩ := hidden_of_pivots (pivots.mono fun s h p hp => (h p hp).2)
    (alike_of_hard (hard_sandwich hard (good.mono fun _ h => h.1) (rows.negl_of_le tall))) rank.feasible rank.negl
  refine ⟨_, inferInstance, few,
    fun s => (ν s).map fun p => (select Sum.inl - select (Sum.inr (α := J s)) * Θ s p.2, p.1), size,
    pivots.mono fun s pivots _ hp => ?_, by simpa only [Law.map_bind] using hidden⟩
  obtain ⟨p, mem, rfl⟩ := Law.mem_support_map.1 hp
  refine ⟨fun v v' same => funext fun i => ?_, (pivots p mem).1⟩
  simpa [mulVec, dotProduct, select, Matrix.one_apply, Matrix.mul_apply] using congrFun same (.inl i)

end CipherToDecoding.Rates
