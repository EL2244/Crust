import WorstCaseLpn.Votes.Program

/-! # Branching programs for sums and majorities

Both are computed by a counter. A sum needs two states, and the majority of `Λ` bits needs `Λ + 1`. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

variable {X Y : Type} [Bits X] [Bits Y] {n size Λ : ℕ} {f g : X → F2} {read : Fin Λ → X → F2}

theorem HasProgram.congr (h : HasProgram f n) (same : ∀ x, f x = g x) : HasProgram g n := (funext same : f = g) ▸ h

private theorem val_foldl_add (Ω : ℕ) [NeZero Ω] (a : Fin Λ → ℕ) :
    (Fin.foldl Λ (fun (state : Fin Ω) j => Fin.ofNat Ω (state.val + a j)) 0).val = (∑ j, a j) % Ω := by
  induction Λ with
  | zero => simp
  | succ Λ ih => rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, Fin.val_ofNat, ih fun j => a j.castSucc, Nat.mod_add_mod]

/-- A program with `Ω` states counts the ones that it reads, modulo `Ω`. -/
theorem HasProgram.counter (h : ∀ j, HasProgram (read j) n) (Ω : ℕ) [NeZero Ω] (accept : ℕ → F2) (le : Λ * Ω * n ≤ size) :
    HasProgram (fun x => accept (#{j | read j x = 1} % Ω)) size :=
  (HasProgram.run 0 (fun _ state b => Fin.ofNat Ω (state.val + if b = 1 then 1 else 0)) (accept ·.val) h le).congr fun x =>
    congrArg accept ((val_foldl_add Ω fun j => if read j x = 1 then 1 else 0).trans (by rw [card_filter]))

protected theorem HasProgram.sum (h : ∀ j, HasProgram (read j) n) (le : Λ * 2 * n ≤ size) :
    HasProgram (fun x => ∑ j, read j x) size :=
  (HasProgram.counter h 2 Nat.cast le).congr fun x => by rw [ZMod.natCast_mod, F2.sum_eq_card]

theorem HasProgram.add_sum (hf : HasProgram f n) (h : ∀ j, HasProgram (read j) n) :
    HasProgram (fun x => f x + ∑ j, read j x) ((Λ + 1) * 2 * n) :=
  (HasProgram.sum (read := Fin.cons f read) (fun j => by induction j using Fin.cases <;> simp [hf, h]) le_rfl).congr fun x => by
    simp [Fin.sum_univ_succ]

protected theorem HasProgram.majority (h : ∀ j, HasProgram (read j) n) :
    HasProgram (fun x => Complexity.majority fun j => read j x) (Λ * (Λ + 1) * n) :=
  (HasProgram.counter h (Λ + 1) (fun ones => if Λ < 2 * ones then 1 else 0) le_rfl).congr fun x => by
    have few : #{j | read j x = 1} < Λ + 1 := Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp))
    simp only [Complexity.majority, Nat.mod_eq_of_lt few, Fintype.card_fin]

theorem HasProgram.mono (h : HasProgram f n) (le : n ≤ size) : HasProgram f size := by
  cases h with
  | bit i =>
    rcases le.eq_or_lt with rfl | larger
    · exact .bit i
    · exact (HasProgram.sum (Λ := 1) (fun _ => .bit i) (by omega)).congr fun x => by simp
  | run start step accept reads small => exact .run start step accept reads (small.trans le)

/-- Inputs may be renamed or fixed. -/
theorem HasProgram.comp_proj (h : HasProgram f n) {wires : Y → X} (proj : IsProj wires) :
    HasProgram (fun y => f (wires y)) n := by
  induction h with
  | bit i =>
    rcases proj i with ⟨j, same⟩ | ⟨b, same⟩
    · exact (HasProgram.bit j).congr (congrFun same)
    · exact (HasProgram.counter (X := Y) (n := 0) (read := Fin.elim0) (fun j => j.elim0) 1 (fun _ => b) (by omega)).congr
        (congrFun same)
  | run start step accept _ small reads => exact .run start step accept reads small

theorem HasProgram.of_proj (proj : IsProj f) (pos : 0 < size) : HasProgram f size :=
  ((HasProgram.bit (X := F2) ()).mono pos).comp_proj proj

/-- A product of two bits is their majority. -/
theorem hasProgram_dotProduct : HasProgram (fun p : Str n × Str n => p.1 ⬝ᵥ p.2) (12 * n) := by
  have product : ∀ b : Fin 2 → F2, majority b = b 0 * b 1 := by decide
  have factors (i : Fin n) (j : Fin 2) : HasProgram (fun p : Str n × Str n => if j = 0 then p.1 i else p.2 i) 1 :=
    .of_proj (by fun_prop) one_pos
  exact HasProgram.sum (read := fun i (p : Str n × Str n) => p.1 i * p.2 i)
    (fun i => (HasProgram.majority (factors i)).congr fun p => product _) (by omega)

end WorstCaseLpn
