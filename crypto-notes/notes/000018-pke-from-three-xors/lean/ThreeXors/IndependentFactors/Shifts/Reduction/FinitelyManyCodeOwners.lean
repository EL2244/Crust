import ThreeXors.IndependentFactors.Shifts.Reduction.SettingAndColors

/-! # Finitely many holders have a color

Every holder that occurs needs codes of its own (Construction 27.16), so there must be finitely many. Only finitely many
root classes occur (`RC.finite_valid`), and a class of vertices has a color only if its depth is less than 2R, as in
Lemma 26.6(a). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Noise

variable {R : ℕ} {Ty : Type}

theorem RC.finite_valid (R s n : ℕ) : {r : RC R | r.Valid s n}.Finite := by
  let N := R + s + n + 2
  let f : (Noise.Sym × Bool × Fam R × Fam R × DrawRole) × Fin N × Fin N × Fin 11 → RC R :=
    fun ((V, a, h, h', ρ), i, j, t) => ![.cell V a h, .real, .copy h, .shift, .lane, .rek h i a h', .item i a,
      .ren h i j a, .nrm h i, .shr i (j, ρ), .cp i] t
  let z : Fin N := ⟨0, by omega⟩
  refine (Set.finite_range f).subset ?_
  rintro (⟨V, a, h⟩ | _ | h | _ | _ | ⟨h, i, a, h'⟩ | ⟨i, a⟩ | ⟨h, i, j, a⟩ | ⟨h, i⟩ | ⟨i, j, ρ⟩ | i) v <;>
    simp only [Set.mem_ofPred_eq, Valid] at v
  exacts [⟨((V, a, h, h, .mask), z, z, 0), rfl⟩, ⟨((.B, true, .inp, .inp, .mask), z, z, 1), rfl⟩,
    ⟨((.B, true, h, h, .mask), z, z, 2), rfl⟩, ⟨((.B, true, .inp, .inp, .mask), z, z, 3), rfl⟩,
    ⟨((.B, true, .inp, .inp, .mask), z, z, 4), rfl⟩, ⟨((.B, a, h, h', .mask), ⟨i, by omega⟩, z, 5), rfl⟩,
    ⟨((.B, a, .inp, .inp, .mask), ⟨i, by omega⟩, z, 6), rfl⟩,
    ⟨((.B, a, h, h, .mask), ⟨i, by omega⟩, ⟨j, by omega⟩, 7), rfl⟩,
    ⟨((.B, true, h, h, .mask), ⟨i, by omega⟩, z, 8), rfl⟩,
    ⟨((.B, true, .inp, .inp, ρ), ⟨i, by omega⟩, ⟨j, by omega⟩, 9), rfl⟩,
    ⟨((.B, true, .inp, .inp, .mask), ⟨i, by omega⟩, z, 10), rfl⟩]

/-- A color sequence has at most 2R entries. -/
theorem RC.length_run_le (r : RC R) : r.run.length ≤ 2 * R := by
  cases r <;> simp [run, colorsFrom] <;> omega

instance [Finite Ty] (s n : ℕ) : Finite {c : NodeClass (RC R) Ty // (Owner.cls c).holderColor s n ≠ none} := by
  refine ((RC.finite_valid R s n).prod (List.finite_length_lt (Role Ty) (2 * R))).subset (s := {c | _}) fun c h => ?_
  obtain ⟨valid, short⟩ : c.1.Valid s n ∧ c.2.length < c.1.run.length := by
    simpa [Owner.holderColor, classColor] using show (Owner.cls c).holderColor s n ≠ none from h
  exact ⟨valid, short.trans_le c.1.length_run_le⟩

instance [Finite Ty] (s n : ℕ) : Finite {o : Owner R Ty // o.holderColor s n ≠ none} := by
  let N := R + s + 1
  let f : {c : NodeClass (RC R) Ty // (Owner.cls c).holderColor s n ≠ none} ⊕ (Fam R × Bool) × Fin N × Fin N × Fin 4 →
    Owner R Ty := Sum.elim (.cls ·) fun ((h, a), i, j, t) => ![.ren h i j a, .sh i, .stair i, .pl h i] t
  let z : Fin N := ⟨0, by omega⟩
  refine (Set.finite_range f).subset (s := {o | _}) ?_
  rintro (c | ⟨h, i, j, a⟩ | i | i | ⟨h, i⟩) (v : _ ≠ none)
  · exact ⟨.inl ⟨c, v⟩, rfl⟩
  all_goals simp only [Owner.holderColor, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not] at v
  exacts [⟨.inr ((h, a), ⟨i, by omega⟩, ⟨j, by omega⟩, 0), rfl⟩, ⟨.inr ((.inp, true), ⟨i, by omega⟩, z, 1), rfl⟩,
    ⟨.inr ((.inp, true), ⟨i, by omega⟩, z, 2), rfl⟩, ⟨.inr ((h, true), ⟨i, by omega⟩, z, 3), rfl⟩]

end Pke.IndependentFactors.Shift
