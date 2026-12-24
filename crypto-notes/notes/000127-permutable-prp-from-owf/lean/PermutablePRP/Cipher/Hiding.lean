import PermutablePRP.Cipher.Algorithms
import PermutablePRP.Cipher.Close
import PermutablePRP.Puncturing

/-!
# The patch cannot be checked (Proposition 8.5)

The coins that are used to make the patch are the punctured coins and no others. By Lemma 8.1 they look fresh to the holder of
the punctured key, so the patch seems to be part of a truly random permutation, with no connection to the key underneath. And a
random permutation is just as random after `Γ` is applied.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

variable {lam N : ℕ} (side : Side) (Γ : Perm (Fin N)) (c : Bool)

/-! ## Permute uses only the coins that it punctures -/

/-- The choices for the affected rectangles determine which rectangles are affected, and the patch. -/
theorem Rule.patch_congr {rule rule' : Rule} (same : ∀ r ∈ affected side Γ (rule.perm N), rule' r = rule r) :
    affected side Γ (rule'.perm N) = affected side Γ (rule.perm N) ∧
      patch (permuted side Γ c (rule'.perm N)) (affected side Γ (rule.perm N)) =
        patch (permuted side Γ c (rule.perm N)) (affected side Γ (rule.perm N)) := by
  -- Every rectangle that contains one of the moved dots is affected, so these dots are the same.
  have dots : ∀ x ∈ movedRows side Γ (rule.perm N), rule'.perm N x = rule.perm N x := fun x hx =>
    Rule.perm_apply_congr fun r hr =>
      same r (mem_touched.2 ⟨⟨x, hx, (mem_around.1 hr).1⟩, _, mem_image_of_mem _ hx, (mem_around.1 hr).2⟩)
  -- The parents of an affected rectangle are affected, so its table is the same.
  have counts : ∀ r ∈ affected side Γ (rule.perm N),
      count (rule'.perm N) (false :: r.1) (false :: r.2) = count (rule.perm N) (false :: r.1) (false :: r.2) := fun r hr => by
    have ⟨hu, hv⟩ := mem_rects.1 (touched_subset hr)
    exact (rule'.count_perm (u := _ :: r.1) (v := _ :: r.2) hu hv).trans
      ((Rule.counts_congr fun r' hr' => same r' (mem_touched_of_mem_around hr hr')).trans
        (rule.count_perm (u := _ :: r.1) (v := _ :: r.2) hu hv).symm)
  generalize rule.perm N = π, rule'.perm N = σ at dots counts
  have rows : movedRows side Γ σ = movedRows side Γ π := by
    cases side
    · rfl
    · exact image_congr fun y hy => σ.symm_apply_eq.2 (by rw [dots _ (mem_image_of_mem _ hy), apply_symm_apply])
  have dots' : ∀ x ∈ movedRows side Γ π, permuted side Γ c σ x = permuted side Γ c π x := fun x hx =>
    match c, side with
    | false, _ => dots x hx
    | true, .inputs => dots (Γ x) (Perm.apply_mem_support.2 hx)
    | true, .outputs => congrArg Γ (dots x hx)
  refine ⟨by rw [affected, rows, image_congr dots, affected], List.map_congr_left fun r hr => congrArg (r, Binary.mk ·) ?_⟩
  have moved {σ π : Perm (Fin N)} {A} (h : ∀ x ∈ A, σ x = π x) : countIn A σ = countIn A π :=
    funext₂ fun u v => congrArg card (filter_congr fun x hx => by rw [h x hx])
  have update := count_update (permuted_agrees side Γ σ c) (false :: r.1) (false :: r.2)
  rw [rows, moved dots, moved dots', counts r (mem_sorted.1 hr), ← count_update (permuted_agrees side Γ π c)] at update
  exact Nat.add_right_cancel update

/-- Permute, as an experiment in the sense of Lemma 8.1. -/
def Sampler.experiment (sampler : Sampler) (lam m : ℕ) (side : Side) (Γ : Perm (Fin N)) (c : Bool) :
    Experiment lam (width N + width N) (sampler.leaves lam N) (Str m) where
  points ρ := (affected side Γ (sampler.perm N ρ)).image (name N)
  out ρ punctured :=
    PermutedKey.write m (patch (permuted side Γ c (sampler.perm N ρ)) (affected side Γ (sampler.perm N ρ)), punctured)
  adaptive ρ ρ' same := by
    obtain ⟨affected, patch⟩ := Rule.patch_congr side Γ c (rule := sampler.rule N ρ) (rule' := sampler.rule N ρ')
      fun r hr => funext fun m => by simp only [Sampler.rule, same _ (mem_image_of_mem _ hr)]
    simp only [Sampler.perm, affected, patch, and_self]

/-! ## With fresh coins, the patch says nothing about `c` -/

/-- The affected rectangles are the same before and after the rearrangement. -/
theorem affected_permuted (π : Perm (Fin N)) : affected side Γ (permuted side Γ c π) = affected side Γ π := by
  have rows : movedRows side Γ (permuted side Γ c π) = movedRows side Γ π := by
    ext x
    cases c <;> cases side <;> simp [permuted, movedRows, Equiv.symm_apply_eq]
  rw [affected, rows, image_eq_of_agree (permuted_agrees side Γ π c), affected]

theorem law_permuted : law (permuted side Γ c) = unif _ :=
  match c, side with
  | false, _ => law_id
  | true, .inputs => law_bijective (Equiv.mulRight Γ).bijective
  | true, .outputs => law_bijective (Equiv.mulLeft Γ).bijective

theorem Sampler.close_ideal (sampler : Sampler) (lam m : ℕ) :
    Close (2 / 2 ^ lam) (sampler.experiment lam m side Γ false).ideal (sampler.experiment lam m side Γ true).ideal := by
  -- The ideal key is made from the rearranged permutation and from random seeds, in a way that does not depend on `c`.
  let key (π' : Perm (Fin N)) : Law (Str m) :=
    (randomSeeds lam (Experiment.levels (width N + width N) (sampler.leaves lam N))).map fun U =>
      PermutedKey.write m (patch π' (affected side Γ π'), puncture U ((affected side Γ π').image (name N)))
  have close (c : Bool) : Close (1 / 2 ^ lam) (sampler.experiment lam m side Γ c).ideal ((unif _).bind key) := by
    have ideal : (sampler.experiment lam m side Γ c).ideal =
        (law (sampler.perm (lam := lam) N)).bind fun π => key (permuted side Γ c π) := by
      simp only [Experiment.ideal, experiment, law_bind, key, affected_permuted]
    rw [ideal, ← law_permuted side Γ c, law_bind (permuted side Γ c)]
    exact (sampler.close_perm lam N).bind_left _
  exact ((close false).trans (close true).symm).mono (le_of_eq (by ring))

/-! ## Security -/

open Request in
/-- **Proposition 8.5,** for any class of tests. -/
theorem Sampler.hides (sampler : Sampler) (C : Tests) {G : ∀ lam, Str lam → Str lam × Str lam} (hG : Efficient G) (e : ℕ) :
    ∃ d : ℕ, ∀ (lam N : ℕ) (side : Side) (Γ : Perm (Fin N)) (S s : ℕ) (ε : ℝ), 0 ≤ ε →
      (lam + width N + #Γ.support + 2) ^ d ≤ s → C.FooledBy (G lam) (S + s) ε →
      C.Indist S (s * ε + 2 / 2 ^ lam) ((sampler.cipher (G lam) e N).permutedKey side Γ false)
        ((sampler.cipher (G lam) e N).permutedKey side Γ true) := by
  have hn := (BTime.const 2).clog read_N
  have hm := ptime_scale.powConst e
  choose loss polynomial ideal using fun side =>
    puncturing C hG (fun p : Request => sampler.experiment p.lam (p.scale ^ e) side p.Γ p.c) read_lam (hn.addNat hn)
      (sampler.ptime_leaves read_lam read_N) hm <|
      (sampler.otime_permute (tree := fun p : Σ p : Request, Seeds p.lam => p.2) (read_lam.pull Sigma.fst .self)
        (PTime.pull read_N Sigma.fst .self) side (read_Γ.pull Sigma.fst .self) (read_c.pull Sigma.fst .self)).apply
          (fun p key => key.write (p.1.scale ^ e)) (ptime_write (hm.pull Sigma.fst .self).weaken .var)
  obtain ⟨d, le⟩ := exists_le_scale_pow ((PBound.const 2).mul ((polynomial .inputs).add (polynomial .outputs)))
  refine ⟨d, fun lam N side Γ S s ε nonneg large fooled => ?_⟩
  have half (c : Bool) : C.Indist S (s / 2 * ε) ((sampler.cipher (G lam) e N).permutedKey side Γ c)
      (sampler.experiment lam _ side Γ c).ideal := by
    let p : Request := ⟨lam, ⟨N⟩, 0, ⟨Γ⟩, c⟩
    have small : 2 * loss side p ≤ s := by have := (le p).trans large; cases side <;> omega
    refine (ideal side p S ε nonneg (fooled.mono (by omega) le_rfl)).mono le_rfl (mul_le_mul_of_nonneg_right ?_ nonneg)
    exact (le_div_iff₀' two_pos).2 (by exact_mod_cast small)
  exact (((half false).trans (.of_close (sampler.close_ideal side Γ lam _))).trans (half true).symm).mono le_rfl (by linarith)

end PermutablePRP
