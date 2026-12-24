import AnyHardCode.Exponential.Columns

/-! # Minors (Section 15.1)

A code can be compared with another piece by piece, because each minor is determined, up to a constant number of
possibilities, by two smaller ones. -/

noncomputable section
namespace AnyHardCode
open Finset
open scoped Pointwise

variable {F : Type} [Field F] {n : ℕ} (x : Code F n) {U V : Finset (Fin n)}

/-- The code `x`, punctured at `V` and shortened outside `U`. We keep the length `n`: a punctured column holds anything,
and a shortened one holds zero. -/
def minor (U V : Finset (Fin n)) : Code F n := (wordsOn V ⊔ x) ⊓ wordsOn U

theorem smul_minor (g : Mask F n) : g • minor x U V = minor (g • x) (g.perm • U) (g.perm • V) := by
  simp only [minor, Mask.smul_inf_code, Submodule.smul_sup', Mask.smul_wordsOn]

theorem minor_self : minor x U U = wordsOn U := inf_eq_right.2 le_sup_left

theorem minor_univ_empty : minor x univ ∅ = x := by simp [minor]

theorem minor_mono {U' V' : Finset (Fin n)} (hU : U ⊆ U') (hV : V ⊆ V') : minor x U V ≤ minor x U' V' :=
  inf_le_inf (sup_le_sup_right (wordsOn_mono hV) x) (wordsOn_mono hU)

/-- **Lemma 15.2(a).** A minor determines those that are punctured further. -/
theorem minor_eq_sup (h : V ⊆ U) : minor x U V = wordsOn V ⊔ minor x U ∅ := by
  rw [minor, sup_inf_assoc_of_le _ (wordsOn_mono h), minor, wordsOn_empty, bot_sup_eq]

/-- **Lemma 15.3.** Few codes lie between two minors that differ by one column on each side. -/
theorem few_between [Fintype F] (U V : Finset (Fin n)) (c d : Fin n) :
    (Set.Icc (minor x U V) (minor x (insert c U) (insert d V))).ncard ≤ 2 ^ Fintype.card F ^ 2 := by
  -- Modulo the smaller minor, a word of the larger one is determined by two entries.
  let Has (s : F × F) (v : Fin n → F) : Prop :=
    v ∈ wordsOn (insert c U) ∧ v c = s.1 ∧ ∃ z ∈ wordsOn (insert d V), z d = s.2 ∧ v - z ∈ x
  have differ {s v v'} : Has s v → Has s v' → v - v' ∈ minor x U V := by
    rintro ⟨hv, vc, z, hz, zd, hx⟩ ⟨hv', vc', z', hz', zd', hx'⟩
    refine Submodule.mem_inf.2 ⟨Submodule.mem_sup.2 ⟨z - z', ?_, _, x.sub_mem hx hx', by abel⟩, ?_⟩ <;>
      simp only [mem_wordsOn, Pi.sub_apply] at * <;> grind
  -- So a code between them is determined by the pairs of entries that occur in it.
  let entries (W : Code F n) : Set (F × F) := {s | ∃ v ∈ W, Has s v}
  have determined {W W' : Code F n} (upper : W ≤ minor x (insert c U) (insert d V)) (lower : minor x U V ≤ W')
      (same : entries W = entries W') : W ≤ W' := fun v hv => by
    obtain ⟨z, hz, w, hw, sum⟩ := Submodule.mem_sup.1 (upper hv).1
    have has : Has (v c, z d) v := ⟨(upper hv).2, rfl, z, hz, rfl, by simpa [← sum] using hw⟩
    obtain ⟨v', hv', has'⟩ := same.subset ⟨v, hv, has⟩
    exact (W'.sub_mem_iff_left hv').1 (lower (differ has has'))
  calc _ ≤ (Set.univ : Set (Set (F × F))).ncard := Set.ncard_le_ncard_of_injOn entries (by simp)
        fun W h W' h' same => (determined h.2 h'.1 same).antisymm (determined h'.2 h.1 same.symm)
    _ = _ := by simp [sq]

end AnyHardCode
