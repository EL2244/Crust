import Vrf.Vole.Rounds.Proof.Poly
/-! # Slopes from rows -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Finset
variable {S : Shape}

theorem bit_of_sq {K : Type} [Field K] [Algebra F2 K] {x : K} (h : x ^ 2 = x) : ∃ b : F2, algebraMap F2 K b = x := by
  rcases (show x = 0 ∨ x - 1 = 0 from mul_eq_zero.1 (by linear_combination h)) with h | h
  exacts [⟨0, by simp [h]⟩, ⟨1, by simp [sub_eq_zero.1 h]⟩]
theorem F2.ne_cases : ∀ {a b : F2}, a ≠ b → a + b = 1 ∧ ∀ x, (x ≠ a ↔ ¬ x ≠ b) := by decide
theorem corrected_lead (e : S.Leaves S.Seed) (t : S.Tapes) (fix : S.Fix) (c : S.Chal) (p : {p : S.Pos // S.lead p.1}) :
    (corrected (rows e t c) fix c p.1).1 = ∑ j with j p.1.2 ≠ c p, (Shape.share e t p.1.1 j).1 +
      c p • Sum.elim (0 : Bits S.Head) (fix.1 ⟨p.1.1, p.2⟩) := by
  simp only [corrected, dif_pos p.2, rows, Vrf.Vole.spot_of_lead, Prod.fst_sum]
/-- Two rows differ by the string of their group, or not at all. -/
theorem rows_add (e : S.Leaves S.Seed) (t : S.Tapes) (fix : S.Fix) (c c' : S.Chal) (p : {p : S.Pos // S.lead p.1}) :
    (corrected (rows e t c) fix c p.1).1 + (corrected (rows e t c') fix c' p.1).1 = (c p + c' p) • groupString e t fix ⟨p.1.1, p.2⟩ := by
  rw [corrected_lead, corrected_lead]
  by_cases h : c p = c' p
  · rw [h, CharTwo.add_self_eq_zero (c' p), zero_smul]; funext k; rw [Pi.add_apply]; exact CharTwo.add_self_eq_zero _
  · obtain ⟨one, flip⟩ := F2.ne_cases h
    rw [add_add_add_comm, ← add_smul, one, one_smul, one_smul, groupString, filter_congr fun j _ => flip (j p.1.2), add_comm (Finset.sum _ _),
      sum_filter_add_sum_filter_not]
theorem slope_string (inj : Function.Injective S.lift) {e : S.Leaves S.Seed} {t : S.Tapes} {fix : S.Fix} {c c' : S.Chal} {z z' u v}
    (line : OnLine {(c, tags (corrected (rows e t c) fix c) z), (c', tags (corrected (rows e t c') fix c') z')} u v)
    (bit : ∀ k, u.1 (.inl k) ^ 2 = u.1 (.inl k)) (p) (ne : c p ≠ c' p) :
    u.1 = up (groupString e t fix ⟨p.1.1, p.2⟩) fun a => u.1 (.inr a) := by
  funext k
  rcases k with k | a
  swap; · rfl
  obtain ⟨b, hb⟩ := bit_of_sq (bit k)
  have l := congrFun (line _ (.inl rfl)).1 (.inl k)
  have l' := congrFun (line _ (.inr rfl)).1 (.inl k)
  simp only [tags, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at l l'
  have : S.lift (fun p => (c p + c' p) * groupString e t fix ⟨p.1.1, p.2⟩ k) = S.lift (b • (c + c')) := by
    rw [map_smul, map_add, Algebra.smul_def, hb]
    have t2 : (2 : S.K) = 0 := CharTwo.two_eq_zero
    have := (map_add S.lift _ _).trans (congrArg₂ (· + ·) l l')
    refine Eq.trans (congrArg _ (funext fun p => (congrFun (rows_add e t fix c c' p) k).symm)) (this.trans ?_)
    linear_combination v.1 (.inl k) * t2
  have := congrFun (inj this) p
  simp only [(F2.ne_cases ne).1, one_mul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one] at this
  simp [up, this, hb]
end Vrf.Vole
