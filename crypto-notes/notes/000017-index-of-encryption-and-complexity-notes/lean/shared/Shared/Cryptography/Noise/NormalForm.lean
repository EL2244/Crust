import Shared.Cryptography.Noise.Blocks
import Shared.Cryptography.Noise.Elimination
import Shared.Cryptography.Noise.Reductions

/-!
# The normal form and the syndrome form

Over a finite field, the errors of a first block of equations can take the place of the secret (Applebaum, Cash, Peikert
and Sahai). We use all errors of that block, so the new secret is slightly longer than the old one, and the errors may
have any joint law. Random combinations of the resulting equations then give a syndrome of the whole error.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix Function
open Fintype (card)

variable {F ι ι' κ κ' Ω : Type} [Field F] [Fintype F] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S T a n : ℕ} {ε : ℝ} {ρ : Law Ω}

namespace Noise

section
variable [DecidableEq κ] [DecidableEq κ']

/-- A solution `X` of `X A₁ + A₂ = 0`, made random by `B`. -/
def cancelling (B : Matrix ι κ' F) (A₁ : Matrix κ' κ F) (A₂ : Matrix ι κ F) : Matrix ι κ' F :=
  B - (B * A₁ + A₂) * generalizedInverse A₁

theorem ex_cancelling (A₁ : Matrix κ' κ F) (φ : Matrix ι κ' F → ℝ) :
    ((unif _).ex fun B => (unif _).ex fun A₂ => φ (cancelling B A₁ A₂)) = (unif _).ex φ := by
  refine (ex_unif_pair _).symm.trans (ex_unif_comp (e := fun p : _ × _ => cancelling p.1 A₁ p.2)
    (law_additive (fun p q => ?_) fun B => ⟨(B, -(B * A₁)), by simp [cancelling]⟩) φ)
  simp only [cancelling, Prod.fst_add, Prod.snd_add, Matrix.add_mul]
  abel

omit [Fintype F] [Fintype ι] in
theorem cancelling_mulVec (B : Matrix ι κ' F) {A₁ : Matrix κ' κ F} (h : ∀ s, A₁ *ᵥ s = 0 → s = 0) (A₂ : Matrix ι κ F)
    (s : κ → F) (e₁ : κ' → F) (e₂ : ι → F) :
    cancelling B A₁ A₂ *ᵥ (A₁ *ᵥ s + e₁) + (A₂ *ᵥ s + e₂) = cancelling B A₁ A₂ *ᵥ e₁ + e₂ := by
  have cancel : cancelling B A₁ A₂ *ᵥ A₁ *ᵥ s = -(A₂ *ᵥ s) := by
    rw [cancelling, sub_mulVec, ← mulVec_mulVec, generalizedInverse_mulVec h, add_mulVec, ← mulVec_mulVec]
    abel
  rw [mulVec_add, cancel]
  abel

end

variable [Bits F]

/-- **The normal form,** for any joint law of the secret and the errors. -/
theorem indist_normalForm {s : Ω → κ → F} {e : Ω → κ' ⊕ ι → F} (h : noisySample ρ s e ≈[T, ε] unif _)
    (ring : RingCirc F a) (inv : HasCirc (fun x : F => x⁻¹) a) (hι : card ι ≤ n) (hκ : card κ ≤ n) (hκ' : card κ' ≤ n)
    (size : S + 32 * a * n ^ 5 ≤ T) :
    noisySample ρ (fun ω => e ω ∘ .inl) (fun ω => e ω ∘ .inr) ≈[S, (card F : ℝ) ^ card κ / (card F : ℝ) ^ card κ' + ε]
      unif _ := by
  classical
  let Blocks := (Matrix κ' κ F × (κ' → F)) × Matrix ι κ F × (ι → F)
  let f (B : Matrix ι κ' F) (p : Blocks) := (cancelling B p.1.1 p.2.1, cancelling B p.1.1 p.2.1 *ᵥ p.1.2 + p.2.2)
  have circ (B) : HasCirc (f B) (32 * a * n ^ 5) := by
    have p := IsProj.id (α := Blocks)
    have q := IsProj.id (α := Blocks × Matrix ι κ' F)
    have hB := (IsProj.const (α := Blocks) B).hasCirc (s := 0)
    refine ((ring.matrixSub hι hκ' hB (ring.matrixMul hι hκ hκ'
      (ring.matrixAdd hι hκ (ring.matrixMul hι hκ' hκ hB (p.fst.fst.hasCirc (s := 0))) (p.snd.fst.hasCirc (s := 0)))
      ((hasCirc_generalizedInverse ring inv hκ' hκ).comp_proj p.fst.fst))).share ((q.snd.hasCirc (s := 0)).prodMk
      (ring.addVec (ring.mulVec (q.snd.hasCirc (s := 0)) (q.fst.fst.snd.hasCirc (s := 0)))
        (q.fst.snd.snd.hasCirc (s := 0))))).mono ?_
    have power (i : ℕ) (hi : i ≠ 0 ∧ i ≤ 5) : a * n ^ i ≤ a * n ^ 5 := by
      rcases n.eq_zero_or_pos with rfl | pos
      exacts [by simp [hi.1], Nat.mul_le_mul_left a (Nat.pow_le_pow_right pos hi.2)]
    linarith [power 1 (by omega), power 2 (by omega), power 3 (by omega), Nat.mul_le_mul_left a hι,
      Nat.mul_le_mul_left a (Nat.mul_le_mul hι hκ')]
  have key := Indist.bind (unif _) fun B => (indist_twoBlocks h).map (circ B) size
  have ideal : ((unif _).bind fun B => (unif Blocks).map (f B)) = unif _ := Law.ext' fun φ => by
    simp only [Blocks, f, Law.ex_bind, Law.ex_map, ex_unif_pair, Law.ex_const,
      fun X (c : ι → F) => ex_unif_comp (law_add_left c) fun b => φ (X, b)]
    rw [Law.ex_comm, Law.ex_congr _ fun A₁ : Matrix κ' κ F => ex_cancelling A₁ fun X => (unif _).ex fun b => φ (X, b),
      Law.ex_const]
  have real := Close.of_bad (unif (Matrix κ' κ F)) (bad := fun A => ¬∀ s, A *ᵥ s = 0 → s = 0)
    (f := fun _ => noisySample ρ (fun ω => e ω ∘ .inl) (fun ω => e ω ∘ .inr))
    (g := fun A₁ => ρ.bind fun ω => (unif _).bind fun B => law fun A₂ =>
      f B ((A₁, A₁ *ᵥ s ω + e ω ∘ .inl), A₂, A₂ *ᵥ s ω + e ω ∘ .inr)) fun A₁ good =>
    ρ.bind_congr fun ω => Law.ext' fun φ => by
      simp only [f, cancelling_mulVec _ (not_not.1 good)]
      exact (ex_cancelling A₁ fun X => φ (X, X *ᵥ (e ω ∘ .inl) + e ω ∘ .inr)).symm
  rw [Law.bind_const] at real
  refine (real.mono pr_dependent_columns).indist.trans ((congrArg₂ (Indist S ε) (Law.ext' fun φ => ?_) ideal).mp key)
  simp only [twoBlocks, Law.ex_bind, Law.ex_map, ex_law, Law.ex_comm _ ρ]
  exact ρ.ex_congr fun ω => Law.ex_comm _ _ _

/-- **From the normal form to a syndrome.** The combinations `B` of the equations `(A, A e₁ + e₂)` are a syndrome of
`(e₁, e₂)` under the matrix `(B A | B)`. -/
theorem indist_syndrome_of_normalForm {e : Ω → κ ⊕ ι → F}
    (h : noisySample ρ (fun ω => e ω ∘ .inl) (fun ω => e ω ∘ .inr) ≈[T, ε] unif _) (ring : RingCirc F a)
    (hι : card ι ≤ n) (hι' : card ι' ≤ n) (hκ : card κ ≤ n) (size : S + 4 * a * n ^ 3 ≤ T) :
    noisySample ρ e (fun _ => (0 : ι' → F)) ≈[S, ε + 2 * ((card F : ℝ) ^ card ι' / (card F : ℝ) ^ card ι)] unif _ := by
  classical
  let beside (A : Matrix ι' κ F) (B : Matrix ι' ι F) : Matrix ι' (κ ⊕ ι) F := of fun i => Sum.elim (A i) (B i)
  have both (φ : _ → ℝ) : ((unif _).ex fun B => (unif _).ex fun A => φ (beside A B)) = (unif _).ex φ :=
    (ex_unif_pair _).symm.trans (ex_unif_comp (e := fun p : _ × _ => beside p.2 p.1) (law_additive
      (fun _ _ => by ext i (j | j) <;> rfl)
      fun H => ⟨(H.submatrix id .inr, H.submatrix id .inl), by ext i (j | j) <;> rfl⟩) φ)
  let f (B : Matrix ι' ι F) (p : Matrix ι κ F × (ι → F)) := (beside (B * p.1) B, B *ᵥ p.2)
  have circ (B) : HasCirc (f B) (4 * a * n ^ 3) := by
    have p := IsProj.id (α := Matrix ι κ F × (ι → F))
    have join : IsProj (beside · B) := isProj_matrix fun i j => by
      cases j
      exacts [isProj_entry IsProj.id _ _, IsProj.const (B _ _)]
    refine ((join.comp_circ (ring.matrixMul hι' hι hκ ((IsProj.const B).hasCirc (s := 0)) (p.fst.hasCirc (s := 0)))).prodMk
      (ring.mulVec ((IsProj.const B).hasCirc (s := 0)) (p.snd.hasCirc (s := 0)))).mono ?_
    linarith [Nat.mul_le_mul_left a (Nat.mul_le_mul hι' (hι.trans (Nat.le_mul_self n)))]
  have onto (B : Matrix ι' ι F) (good : ¬¬∀ s, Bᵀ *ᵥ s = 0 → s = 0) :
      (law fun A : Matrix ι κ F => B * A) = unif _ ∧ (law fun b => B *ᵥ b) = unif _ := by
    obtain ⟨G, right⟩ := exists_rightInverse (not_not.1 good)
    exact ⟨law_additive (Matrix.mul_add B) fun A => ⟨G * A, by simp [← Matrix.mul_assoc, right]⟩,
      law_additive (mulVec_add B) fun b => ⟨G *ᵥ b, by simp [right]⟩⟩
  have real := Close.of_bad (unif _) (f := fun B => ρ.bind fun ω => law fun A => (beside A B, beside A B *ᵥ e ω + 0))
    (g := fun B => (noisySample ρ (fun ω => e ω ∘ .inl) (fun ω => e ω ∘ .inr)).map (f B)) fun B good => by
    have syndrome (A ω) : beside A B *ᵥ e ω = A *ᵥ (e ω ∘ .inl) + B *ᵥ (e ω ∘ .inr) :=
      funext fun i => Fintype.sum_sum_type _
    simp only [noisySample, Law.bind_map, law_map, f, syndrome, add_zero, mulVec_add, mulVec_mulVec]
    exact ρ.bind_congr fun ω =>
      (law_comp (onto B good).1 fun A => (beside A B, A *ᵥ (e ω ∘ .inl) + B *ᵥ (e ω ∘ .inr))).symm
  have ideal := Close.of_bad (unif _) (f := fun B => (unif _).map (f B))
    (g := fun B => law fun p : _ × (ι' → F) => (beside p.1 B, p.2)) fun B good =>
    law_comp (e := fun p : Matrix ι κ F × (ι → F) => (B * p.1, B *ᵥ p.2))
      (by rw [law_pair (fun A : Matrix ι κ F => B * A) fun b => B *ᵥ b, (onto B good).1, (onto B good).2, unif_prod_unif])
      fun p => (beside p.1 B, p.2)
  refine ((congrArg₂ (Indist S _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp (((real.mono pr_dependent_rows).indist.trans
    (Indist.bind _ fun B => h.map (circ B) size)).trans (ideal.mono pr_dependent_rows).indist)).mono le_rfl (by linarith)
  · exact (Law.ex_comm _ ρ _).trans (ρ.ex_congr fun ω => both fun H => φ (H, H *ᵥ e ω + 0))
  · simp only [Law.ex_bind, ex_law, ex_unif_pair]
    exact both fun H => (unif _).ex fun b => φ (H, b)

end Noise

namespace NoisyEquations
open Noise
variable [Bits F] {g : ℕ}

private theorem pow_div_pow_le {k m : ℕ} (h : k + g ≤ m) : (card F : ℝ) ^ k / (card F : ℝ) ^ m ≤ 1 / (card F : ℝ) ^ g := by
  have one : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one h

/-- **The secret may be drawn like the errors.** It gets `g` more entries, and uses up one equation for each entry. -/
theorem DecisionHard.normalForm {χ : Law F} (h : (iidEquations ι κ χ).DecisionHard T ε) (ring : RingCirc F a)
    (inv : HasCirc (fun x : F => x⁻¹) a) (longer : card κ + g ≤ card κ') (enough : card κ' + card ι' ≤ card ι)
    (size : S + 32 * a * card ι ^ 5 ≤ T) :
    DecisionHard ⟨unif _, χ.iid κ', χ.iid ι'⟩ S (ε + 1 / (card F : ℝ) ^ g) := by
  have key := indist_normalForm (decisionHard_iff_noisySample.1 (h.fewer (ι' := κ' ⊕ ι') (by simpa using enough)))
    ring inv (by omega) (by omega) (by omega) size
  refine decisionHard_iff_noisySample.2 (((congrArg₂ (Indist S _) ?_ rfl).mp key).mono le_rfl ?_)
  · simp only [noisySample, Law.prod_bind, Law.bind_const, Law.iid, Law.pi_sumElim]
    rfl
  · linarith [pow_div_pow_le (F := F) longer]

/-- **Syndromes look uniform** if noisy codewords do, for any law of the error. `2 g` parity checks are given up. -/
theorem DecisionHard.syndrome {σ : Law (κ → F)} {χ : Law (ι → F)} (h : DecisionHard ⟨unif _, σ, χ⟩ T ε)
    (ring : RingCirc F a) (inv : HasCirc (fun x : F => x⁻¹) a) (enough : card κ + card ι' + 2 * g ≤ card ι)
    (size : S + 4 * a * card ι ^ 3 + 32 * a * card ι ^ 5 ≤ T) :
    noisySample χ id (fun _ => (0 : ι' → F)) ≈[S, ε + 3 / (card F : ℝ) ^ g] unif _ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show card κ + g ≤ card ι by omega)
  have f : Fin (card κ + g) ⊕ Fin m ≃ ι := Fintype.equivOfCardEq (by simp [hm])
  have first : card (Fin (card κ + g)) ≤ card ι := by simp [hm]
  have second : card (Fin m) ≤ card ι := by simp [hm]
  have normal := indist_normalForm (indist_reindex (decisionHard_iff_noisySample.1 h) f.injective (.refl κ)) ring inv
    second (by omega) first size
  have key := indist_reindex (indist_syndrome_of_normalForm (ι' := ι') normal ring second (by omega) first le_rfl)
    injective_id f.symm
  refine ((congrArg₂ (Indist S _) ?_ rfl).mp key).mono le_rfl ?_
  · simp [noisySample, Law.prod_bind, Function.comp_assoc]
  · rw [Fintype.card_fin, Fintype.card_fin, ← mul_one_div 3]
    linarith [pow_div_pow_le (F := F) (le_refl (card κ + g)), pow_div_pow_le (F := F) (show card ι' + g ≤ m by omega)]

end NoisyEquations
end Cryptography
