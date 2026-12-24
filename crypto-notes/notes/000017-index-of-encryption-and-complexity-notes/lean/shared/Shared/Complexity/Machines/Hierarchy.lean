import Shared.Complexity.Machines.PSPACE

/-! Hierarchy theorems with polynomial gaps, by diagonalization. -/

noncomputable section

namespace Complexity

open TuringMachine

/-- Every machine has descriptions of all large lengths. -/
theorem TuringMachine.exists_description_of_length (M : TuringMachine) :
    ∃ N, ∀ n ≥ N, ∃ x : List Bool, x.length = n ∧ ofString x = M :=
  let ⟨d, hd⟩ := M.exists_description
  ⟨d.length, fun n hn => ⟨d ++ List.replicate (n - d.length) false, by simp; omega, hd _⟩⟩

/-- The descriptions of machines that reject their own description within `T` steps. -/
def selfRejecting (T : ℕ → ℕ) : Lang := {x | (ofString x).result x (T x.length) = some [false]}

theorem selfRejecting_notMem_DTIME {T T' : ℕ → ℕ} (gap : ∀ c N, ∃ n ≥ N, c * T n + c ≤ T' n) :
    selfRejecting T' ∉ DTIME T := by
  rintro ⟨M, c, h⟩
  obtain ⟨N, hN⟩ := M.exists_description_of_length
  obtain ⟨n, large, le⟩ := gap c N
  obtain ⟨x, rfl, rfl⟩ := hN n large
  have iff : x ∈ selfRejecting T' ↔ (ofString x).result x (T' x.length) = some [false] := .rfl
  rw [result_eq_some.2 ((h x).mono le)] at iff
  simp at iff

theorem mul_pow_add_le_pow_succ {c n : ℕ} (k : ℕ) (h : 2 * c < n) : c * n ^ k + c ≤ n ^ (k + 1) := by
  have : c ≤ c * n ^ k := Nat.le_mul_of_pos_right c (Nat.pow_pos (by omega))
  have := Nat.mul_le_mul_right (n ^ k) h.le
  rw [Nat.mul_assoc] at this
  rw [pow_succ']
  omega

/-- No one exponent serves for all of P. -/
theorem exists_mem_P_notMem_DTIME (k : ℕ) : ∃ L ∈ P, L ∉ DTIME fun n => n ^ k :=
  ⟨selfRejecting fun n => n ^ (k + 1),
    mem_P_iff.2 (PDec.polyDecidable (.eq (ptime_ofString_result .self .self (PTime.self.length.powConst _)) (.const _))),
    selfRejecting_notMem_DTIME fun c N => ⟨N + 2 * c + 1, by omega, mul_pow_add_le_pow_succ k (by omega)⟩⟩

theorem exists_mem_E_notMem_P : ∃ L ∈ E, L ∉ P := by
  refine ⟨selfRejecting fun n => 2 ^ n, mem_E_iff.2 (.eq (ptime_ofString_result .paddedBy_self .paddedBy_self
    (.paddedBy_bound fun x : List Bool => 2 ^ x.length)) (.const _)), fun ⟨k, h⟩ => selfRejecting_notMem_DTIME (fun c N => ?_) h⟩
  obtain ⟨m, hm⟩ : ∃ m, N + 2 * (c * (k + 1) ^ k) < m := ⟨_, Nat.lt_succ_self _⟩
  refine ⟨(k + 1) * m, le_trans (by omega) (Nat.le_mul_of_pos_left m k.succ_pos), ?_⟩
  calc c * ((k + 1) * m) ^ k + c ≤ c * (k + 1) ^ k * m ^ k + c * (k + 1) ^ k :=
        Nat.add_le_add (by rw [Nat.mul_pow, Nat.mul_assoc]) (Nat.le_mul_of_pos_right c (Nat.pow_pos k.succ_pos))
    _ ≤ m ^ (k + 1) := mul_pow_add_le_pow_succ k (by omega)
    _ ≤ 2 ^ ((k + 1) * m) := pow_mul' 2 (k + 1) m ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem E_subset_EXP : E ⊆ EXP := fun _ h => mem_EXP_iff.2 ⟨1, by simpa only [pow_one] using mem_E_iff.1 h⟩

theorem P_subset_E : P ⊆ E := fun _ h => mem_E_iff.2 ((mem_P_iff.1 h).pdec.pull id PTime.paddedBy_self)

theorem P_ne_EXP : P ≠ EXP := fun eq =>
  let ⟨_, hE, hP⟩ := exists_mem_E_notMem_P
  hP (eq ▸ E_subset_EXP hE)

/-- No one exponent serves for all of PSPACE. -/
theorem exists_mem_PSPACE_notMem_DSPACE (k : ℕ) : ∃ L ∈ PSPACE, L ∉ DSPACE fun n => n ^ k := by
  have len : PTime (enc : List Bool → Tree) fun x => x.length := PTime.self.length
  let out (x : List Bool) := ((ofString x).boundedRun x (x.length ^ (k + 1)) 1
    (2 ^ (x.length + 1 + x.length * (x.length ^ (k + 1) + 1)))).2.1
  have space : SpaceFun enc out := (uMachine_ofString .self).boundedRun .self (len.powConst _) (.const 1)
    (len.succ.addNat (len.mulNat (len.powConst _).succ))
  refine ⟨{x | out x = [false]}, mem_PSPACE_iff.2 (space.test (fun _ y => y = [false]) (.eq .var (.const _))), ?_⟩
  rintro ⟨M, c, h⟩
  obtain ⟨N, hN⟩ := M.exists_description_of_length
  obtain ⟨r, clock⟩ := M.exists_clock
  obtain ⟨x, long, rfl⟩ := hN (N + r + 2 * c + 1) (by omega)
  obtain ⟨⟨t, halts⟩, fits⟩ := h x
  replace fits := fits.mono (mul_pow_add_le_pow_succ k (by omega))
  have eq : out x = _ := (clock _ _ _ _ _ halts fits
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show r ≤ x.length by omega)) _)).boundedRun fits le_rfl
  by_cases mem : out x = [false]
  · simp [mem] at eq
  · exact mem (eq.trans (by simpa using mem))

theorem LOGSPACE_ne_PSPACE : LOGSPACE ≠ PSPACE := fun eq => by
  obtain ⟨L, mem, hard⟩ := exists_mem_PSPACE_notMem_DSPACE 1
  obtain ⟨M, c, h⟩ := eq ▸ mem
  exact hard ⟨M, c, fun x => (h x).imp_right
    (·.mono (Nat.add_le_add_right (Nat.mul_le_mul_left c ((Nat.log2_le_self _).trans_eq (pow_one _).symm)) c))⟩

end Complexity
