import QuantumSponge.Definitions.Constructions

/-! # The rules 10* and 10*1 are sponge-compliant

Blocks of zeros do not move the last 1 of a padded message, and that 1 shows where the message ends. -/

noncomputable section
namespace QuantumSponge
variable {r : ℕ}

theorem getD_append_replicate {α : Type} (l : List α) (k n : ℕ) (d : α) : (l ++ List.replicate k d).getD n d = l.getD n d := by
  grind

/-- Two strings that end in 1, and are equal when continued by zeros, are equal. -/
theorem eq_of_getD_eq {s s' : List Bit} (h : ∀ n, (s ++ [1]).getD n 0 = (s' ++ [1]).getD n 0) : s = s' := by
  have half {s s' : List Bit} (h : ∀ n, (s ++ [1]).getD n 0 = (s' ++ [1]).getD n 0) : s.length ≤ s'.length := by
    by_contra longer
    simpa using (h s.length).trans (List.getD_eq_default _ _ (by simpa using longer))
  refine List.ext_getElem (le_antisymm (half h) (half fun n => (h n).symm)) fun n hn hn' => ?_
  simpa [List.getElem?_append_left, hn, hn'] using h n

/-- Bit `i` of block `j` of a path that is continued by zeros. -/
def pathBit (p : List (Word r)) (j i : ℕ) : Bit := (p.getD j 0).bit i

theorem pathBit_append_zeros (p : List (Word r)) (k : ℕ) : pathBit (p ++ List.replicate k 0) = pathBit p := by
  funext j i; rw [pathBit, getD_append_replicate, pathBit]

theorem length_blocks (r : ℕ) (s : List Bit) : (blocks r s).length = (s.length + r - 1) / r := by simp [blocks]

theorem getD_blocks (s : List Bit) (j : ℕ) (i : Fin r) : (blocks r s).getD j 0 i = s.getD (j * r + i) 0 := by
  by_cases inside : j < (s.length + r - 1) / r
  · simp [blocks, inside]
  · have := (Nat.div_lt_iff_lt_mul i.pos).1 (Nat.lt_succ_of_le (not_lt.1 inside))
    rw [Nat.succ_mul] at this
    rw [List.getD_eq_default _ _ (by rw [length_blocks]; omega), List.getD_eq_default _ _ (by omega), Pi.zero_apply]

theorem pathBit_blocks (s : List Bit) (j i : ℕ) : pathBit (blocks r s) j i = if i < r then s.getD (j * r + i) 0 else 0 := by
  by_cases h : i < r
  exacts [(dite_eq_left h).trans ((getD_blocks s j ⟨i, h⟩).trans (ite_eq_left h).symm), (dite_eq_right h).trans (ite_eq_right h).symm]

theorem pathBit_blocks_div_mod (pos : 0 < r) (s : List Bit) (n : ℕ) : pathBit (blocks r s) (n / r) (n % r) = s.getD n 0 := by
  rw [pathBit_blocks, ite_eq_left (Nat.mod_lt n pos), Nat.div_add_mod']

theorem pathBit_pad10_last (pos : 0 < r) (s : List Bit) : pathBit (pad10 r s) (s.length / r) (s.length % r) ≠ 0 := by
  simp [pad10, pathBit_blocks_div_mod pos]

theorem eq_of_pathBit_pad10 (pos : 0 < r) {s s' : List Bit} (h : pathBit (pad10 r s) = pathBit (pad10 r s')) : s = s' :=
  eq_of_getD_eq fun n => by simpa only [pad10, pathBit_blocks_div_mod pos] using congrFun₂ h (n / r) (n % r)

theorem spongeCompliant_pad10 (pos : 0 < r) : SpongeCompliant (pad10 r) where
  ne_nil M e := pathBit_pad10_last pos M (by simp [e, pathBit, Word.bit])
  eq_of_append _ _ _ e := eq_of_pathBit_pad10 pos (by rw [e, pathBit_append_zeros])

/-- With 10*1 the last 1 is at the end of a block, so it also shows the rate. -/
theorem eq_of_pathBit_pad101 {r r' : ℕ} (pos : 0 < r) (pos' : 0 < r') {M M' : List Bit}
    (h : pathBit (pad101 r M) = pathBit (pad101 r' M')) : r = r' ∧ M = M' := by
  have half {r r' : ℕ} (pos : 0 < r) {M M' : List Bit} (h : pathBit (pad101 r M) = pathBit (pad101 r' M')) : r ≤ r' := by
    obtain ⟨s, padded, full⟩ : ∃ s : List Bit, pad101 r M = pad10 r s ∧ (s.length + 1) % r = 0 := ⟨_, rfl, by
      rw [List.length_append, List.length_append, List.length_replicate, Nat.add_right_comm, Nat.add_mod_mod, ← Nat.mod_add_mod]
      exact (congrArg (· % r) (Nat.add_sub_cancel' (Nat.mod_lt (M.length + 2) pos).le)).trans (Nat.mod_self r)⟩
    have last := pathBit_pad10_last pos s
    rw [← padded, h, pad101, pathBit_blocks] at last
    have inside : s.length % r < r' := by_contra fun no => last (ite_eq_right no)
    rw [← Nat.mod_add_mod] at full
    exact (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero full)).trans inside
  obtain rfl := le_antisymm (half pos h) (half pos' h.symm)
  exact ⟨rfl, eq_of_getD_eq fun n => by simpa only [getD_append_replicate] using congrArg (·.getD n 0) (eq_of_pathBit_pad10 pos h)⟩

theorem spongeCompliant_pad101 (pos : 0 < r) : SpongeCompliant (pad101 r) where
  ne_nil _ := (spongeCompliant_pad10 pos).ne_nil _
  eq_of_append _ _ _ e := (eq_of_pathBit_pad101 pos pos (by rw [e, pathBit_append_zeros])).2

end QuantumSponge
