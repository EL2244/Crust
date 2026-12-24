import KRW.Encryption.Security

/-!
# Opening a puzzle costs one inversion (Proposition 9.11)

One inversion gives the plaintext. A cheaper formula cannot tell puzzles for `1` from puzzles for `0`, so it is wrong on nearly
half of them.
-/

noncomputable section

namespace KRW

open Complexity Matrix Measure

variable {l t : ℕ}

/-- A uniform valid puzzle is a random puzzle for a random bit. -/
theorem cond_valid (ht : 0 < t) :
    (unif _).cond (· ∈ (recover l t).Dom) = (unif Bool).bind fun b => (masked l (toF2 b • 1)).map Puzzle.toBits := by
  classical
  let make (ω : Bool × UT l × MatrixPair l t) := (mask (toF2 ω.1 • 1) ω.2.1 ω.2.2).toBits
  have opens (ω) : ω.1 ∈ recover l t (make ω) := (holds_mask ..).mem_recover ht
  have injective : make.Injective := fun ω ω' e => by
    have same := Function.LeftInverse.injective Puzzle.ofBits_toBits e
    exact Prod.ext (Part.mem_unique (opens ω) (e ▸ opens ω')) (congrArg (fun χ : Puzzle l t => (χ.1.1, χ.1.2, χ.2.1)) same)
  have onto (x) (hx : x ∈ (recover l t).Dom) : ∃ ω, make ω = x := by
    obtain ⟨b, h : (Puzzle.ofBits x).Holds b⟩ := hx
    rw [← Puzzle.toBits_ofBits x]
    generalize Puzzle.ofBits x = χ at h
    exact ⟨(b, χ.1.1, χ.1.2, χ.2.1), congrArg Puzzle.toBits (Prod.ext rfl (Prod.ext rfl (Eq.symm h)))⟩
  have some : (Finset.univ.filter (· ∈ (recover l t).Dom)).Nonempty :=
    ⟨make (Classical.arbitrary _), Finset.mem_filter.2 ⟨Finset.mem_univ _, (opens _).fst⟩⟩
  rw [unif_cond _ some, ← law_eq_unifOn_of_injective injective, law_prod]
  · exact Law.bind_congr _ fun _ => law_prod _
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using fun x => ⟨onto x, fun ⟨ω, e⟩ => e ▸ (opens ω).fst⟩

theorem every_attack_inverts : EveryAttackInverts := by
  refine masked_indist.imp fun C secure M u t s attack ht hs succeeds => le_of_not_gt fun cheap => ?_
  have right (b : Bool) : ((masked (2 ^ u) (toF2 b • 1)).map Puzzle.toBits).pr (fun x => attack x ∈ recover (2 ^ u) t x) =
      (masked (2 ^ u) (toF2 b • 1)).pr fun χ => attack χ.toBits = b :=
    Law.ex_congr (unif _) fun U => Law.pr_congr (unif _) fun ω => by
      simp only [Part.eq_some_iff.2 ((holds_mask b U ω).mem_recover ht), Part.mem_some_iff]
  rw [cond_valid ht, Law.pr_bind, ex_unif_bool, right, right, toF2_true, toF2_false, one_smul, zero_smul] at succeeds
  have advantage := secure M u t s ht hs _ ((of_le_iff.1 cheap.le).comp_proj _ Puzzle.isProj_toBits)
  have total := (masked (2 ^ u) 0).pr_not fun χ => attack χ.toBits = true
  simp only [Bool.not_eq_true] at total
  linarith only [succeeds, advantage, total, show 0 < 1 / (s : ℝ) by positivity]

/-- The plaintext is `Z₁₁` plus one inversion. -/
theorem ofPartial_recover_le (M : Measure) (u : ℕ) (ht : 0 < t) : M.ofPartial (recover (2 ^ u) t) ≤ Δ M u + 2 := by
  let o : Fin t := ⟨0, ht⟩
  have χ := IsProj.id (α := Puzzle (2 ^ u) t)
  have inversion := (computes_invert M u).comp_proj _
    (χ.fst.fst.prodMk ((IsProj.pi (isProj_entry χ.fst.snd o)).prodMk (.pi (isProj_entry χ.snd.fst · o))))
  have plaintext := (inversion.add ((Computes.proj (isProj_entry χ.snd.snd o o)).mono inversion.nonneg)).eq_one
  refine ofPartial_le_iff.2 ⟨_, plaintext.comp_proj _ Puzzle.isProj_ofBits, fun x b hb => ?_⟩
  have h := (Puzzle.mem_recover ht).1 hb
  generalize Puzzle.ofBits x = χ at h
  have entry : invert (χ.1.1, fun k => χ.1.2 o k, fun k => χ.2.1 k o) = (χ.key * χ.2.1) o o := dotProduct_mulVec _ _ _
  rw [entry, show χ.2.2 = _ from h]
  simp [← add_assoc, CharTwo.add_self_eq_zero]

/-- **Proposition 9.11.** A formula that opens all valid puzzles is an attack. -/
theorem opening_is_one_inversion : OpeningIsOneInversion := by
  refine every_attack_inverts.imp fun C costly M u t ht => ⟨?_, ofPartial_recover_le M u ht⟩
  obtain ⟨G, right, cost⟩ := M.exists_extension (recover (2 ^ u) t)
  refine cost ▸ costly M u t 2 G ht le_rfl (le_trans (by norm_num) (Law.pr_eq_one_iff.2 fun x hx => ?_).ge)
  simp only [cond_valid ht, masked, Law.mem_support_bind, Law.mem_support_map, mem_support_law] at hx
  obtain ⟨b, -, _, ⟨U, -, ω, rfl⟩, rfl⟩ := hx
  have opens := (holds_mask b U ω).mem_recover ht
  rwa [right _ b opens]

end KRW
