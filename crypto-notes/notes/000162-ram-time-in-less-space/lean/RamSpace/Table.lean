import RamSpace.Background.Numerals
import RamSpace.Space
import RamSpace.Statements

/-! # Theorem 3.2: the machine is given by its table

A position in the table has `O(w)` bits, so a query is answered by looking it up. -/

namespace RamSpace

open Context

theorem length_flatMap_of_length {α β : Type} {f : α → List β} {n : ℕ} (h : ∀ a, (f a).length = n) (l : List α) :
    (l.flatMap f).length = l.length * n := by simp [h]

theorem drop_flatMap {α β : Type} {f : α → List β} {n : ℕ} (h : ∀ a, (f a).length = n) (l : List α) (z : List β) (i : ℕ)
    (hi : i < l.length) : (l.flatMap f ++ z).drop (i * n) = f l[i] ++ ((l.drop (i + 1)).flatMap f ++ z) := by
  conv_lhs => rw [← l.take_append_drop i, List.drop_eq_getElem_cons hi]
  rw [List.flatMap_append, List.append_assoc, List.drop_left', List.flatMap_cons, List.append_assoc]
  rw [length_flatMap_of_length h, List.length_take_of_le hi.le]

theorem Machine.length_table {w : ℕ} (M : Machine w) : M.table.length = 6 * (2 ^ w * (2 ^ w * w)) := by
  simp [Machine.table]
  omega

theorem Machine.answer_eq {w : ℕ} (M : Machine w) (k : Fin 6) (u v : Word w) : M.answer k u v =
    readWord w (((M.table.drop (k * (2 ^ w * (2 ^ w * w)))).drop (u.toNat * (2 ^ w * w))).drop (v.toNat * w)) := by
  rw [← M.table.append_nil, Machine.table, drop_flatMap, drop_flatMap, drop_flatMap, readWord_append] <;> simp [BitVec.isLt]

theorem Context.Reads.oracle {ι : Type} {Γ : Context ι} {w : ι → ℕ} {M : ∀ x, Machine (w x)}
    (h : Γ.Reads fun x => (M x).table) (hw : Γ.Computes w) (fits : Γ.Fits w) : Γ.Oracle M := by
  simp only [Oracle, Machine.answer_eq]
  space

/-- An input of the simulator. -/
private structure Task where
  (t w : ℕ)
  M : Machine w
  pos : 1 ≤ t
  two_le : 2 ≤ w

/-- **Theorem 3.2.** -/
theorem oracle_simulation : OracleSimulation := by
  let Γ := initial (fun x : Task => binary x.t ++ (binary x.w ++ x.M.table)) fun x => spaceBound x.t x.w
  have fits : Γ.Fits fun x => x.w := Fits.space.of_le fun x => le_spaceBound x.pos x.two_le
  have time : Γ.Fits fun x => Nat.size x.t := Fits.space.of_le fun x => natSize_le_spaceBound x.pos x.two_le
  have input : Γ.Reads fun x => binary x.t ++ (binary x.w ++ x.M.table) :=
    .input <| ((time.add fits).room 13).of_le fun x => by
      have table : Nat.size x.M.table.length ≤ 3 + (x.w + (x.w + x.w)) + 1 := natSize_le_succ <| by
        rw [x.M.length_table, pow_add, pow_add, pow_add]
        gcongr
        exacts [by decide, Nat.lt_two_pow_self.le]
      simp only [Γ, ← List.append_assoc, List.length_append, binary, length_unary, Nat.size_eq_bits_len]
      refine (natSize_add_le ..).trans ((Nat.add_le_add (natSize_le_self _) table).trans ?_)
      have := natSize_le_self x.w
      omega
  obtain ⟨ht, rest⟩ := input.of_binary time
  obtain ⟨hw, table⟩ := rest.of_binary (fits.of_le fun _ => natSize_le_self _)
  have state := (table.oracle hw fits).state hw ht (·.two_le) (·.pos) .space
  obtain ⟨T, c, run⟩ := ((Reads.wordBits hw state).computes (by simpa only [length_wordBits])).exists_machine
  refine ⟨T, c + c, fun t w M pos two_le => ?_⟩
  have : c ≤ c * spaceBound t w := Nat.le_mul_of_pos_right c (by have := le_spaceBound pos two_le; omega)
  rw [List.append_assoc, Nat.add_mul]
  exact (run ⟨t, w, M, pos, two_le⟩).mono (Nat.add_le_add_left this _)

end RamSpace
