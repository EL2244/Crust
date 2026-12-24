import RamLinearTime.Automata.Equations
import RamLinearTime.Background.Digits

/-! # A fixed list of equations, repeated for each index

For each index `i < D` there is a copy of the list, with its own unknowns and its own functions, except that some atoms have given values
and some functions are common to all the copies. All this file does is to number the copies. -/

namespace RamLinearTime

/-- Equations `f(u) = v`, written `(f, u, v)`, with functions from `Λ` and atoms from `A`. -/
structure Scheme (Λ A : Type) where
  equations : List (Λ × A × A)
  nonempty : equations ≠ []
  known : A → Bool
  common : Λ → Bool

/-- The equation holds between numbers less than `D`. -/
def Holds {Λ A : Type} (D : ℕ) (F : Λ → ℕ → ℕ) (val : A → ℕ) (e : Λ × A × A) : Prop :=
  F e.1 (val e.2.1) = val e.2.2 ∧ val e.2.1 < D ∧ val e.2.2 < D

namespace Scheme

variable {Λ A : Type} (S : Scheme Λ A) (D : ℕ) (given : ℕ → A → ℕ)

def Solvable : Prop :=
  ∃ (val : ℕ → A → ℕ) (F : ℕ → Λ → ℕ → ℕ), (∀ i < D, ∀ u, S.known u → val i u = given i u) ∧ (∀ i f, S.common f → F i f = F 0 f) ∧
    ∀ i < D, ∀ e ∈ S.equations, Holds D (F i) (val i) e

def atoms : List A := S.equations.map (·.2.1) ++ S.equations.map (·.2.2)
def functions : List Λ := S.equations.map (·.1)

/-- The equation with the number `j`, or the first if there is none. -/
def equation (j : ℕ) : Λ × A × A := S.equations.getD j (S.equations.head S.nonempty)

theorem equation_mem (j : ℕ) : S.equation j ∈ S.equations := by
  by_cases lt : j < S.equations.length <;> simp [equation, lt]

variable [DecidableEq Λ] [DecidableEq A]

def atomName (i : ℕ) (u : A) : ℕ := if S.known u then given i u else i + D * (S.atoms.idxOf u + 1)
def functionName (i : ℕ) (f : Λ) : ℕ := (if S.common f then 0 else i) + D * S.functions.idxOf f

variable {D given} (pos : 0 < D) (small : ∀ i < D, ∀ u, given i u < D)

/-- The equation with the number `i + D j` is the copy of equation `j` for the index `i`. -/
def repeated : Equations where
  size := D * (2 * S.equations.length + 2)
  constants := D
  function ℓ := S.functionName D (ℓ % D) (S.equation (ℓ / D)).1
  argument ℓ := S.atomName D given (ℓ % D) (S.equation (ℓ / D)).2.1
  value ℓ := S.atomName D given (ℓ % D) (S.equation (ℓ / D)).2.2
  constants_pos := pos
  constants_le := Nat.le_mul_of_pos_right _ (by omega)
  names_lt ℓ := by
    have index := Nat.mod_lt ℓ pos
    have atom (u : A) : S.atomName D given (ℓ % D) u < D * (2 * S.equations.length + 2) := by
      have : S.atoms.idxOf u ≤ 2 * S.equations.length := List.idxOf_le_length.trans (by simp +arith [atoms])
      unfold atomName
      split
      exacts [(small _ index u).trans_le (Nat.le_mul_of_pos_right _ (by omega)), Nat.add_mul_lt_mul_of_lt_of_lt index (by omega)]
    exact ⟨Nat.add_mul_lt_mul_of_lt_of_lt (by split <;> omega) (List.idxOf_le_length.trans_lt (by simp +arith [functions])), atom _, atom _⟩

theorem solvable_repeated_iff : (S.repeated pos small).Solvable ↔ S.Solvable D given := by
  constructor
  · rintro ⟨val, F, val_lt, fixed, solves⟩
    refine ⟨fun i u => val (S.atomName D given i u), fun i f => F (S.functionName D i f), fun i lt u known => ?_,
      fun i f common => by simp only [functionName, common, ite_true], fun i lt e mem => ⟨?_, val_lt _, val_lt _⟩⟩
    · simpa only [atomName, known, ite_true] using fixed _ (small i lt u)
    · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
      simpa [repeated, two_digits_div lt, Nat.mod_eq_of_lt lt, equation, inside]
        using solves (i + D * j) (Nat.add_mul_lt_mul_of_lt_of_lt lt (by omega))
  · rintro ⟨val, F, known, common, solves⟩
    let val' (n : ℕ) := if n < D then n else val (n % D) (S.atoms.getD (n / D - 1) (S.equation 0).2.1) % D
    let F' (n : ℕ) := F (n % D) (S.functions.getD (n / D) (S.equation 0).1)
    have atom {i u} (lt : i < D) (mem : u ∈ S.atoms) (fits : val i u < D) : val' (S.atomName D given i u) = val i u := by
      unfold atomName
      split_ifs with h
      · rw [known i lt u h]
        exact ite_eq_left (small i lt u)
      · refine (ite_eq_right (by rw [Nat.mul_add_one]; omega)).trans ?_
        simp [two_digits_div lt, Nat.mod_eq_of_lt, lt, List.idxOf_lt_length_of_mem mem, fits]
    have function {i f} (lt : i < D) (mem : f ∈ S.functions) : F' (S.functionName D i f) = F i f := by
      have digit : (if S.common f then 0 else i) < D := by split <;> omega
      simp only [F', functionName, two_digits_div digit, two_digits_mod digit]
      split_ifs with h <;> simp [List.idxOf_lt_length_of_mem mem, common i f, h]
    refine ⟨val', F', fun n => show val' n < D by simp only [val']; split_ifs with lt; exacts [lt, Nat.mod_lt _ pos],
      fun c lt => ite_eq_left lt, fun ℓ _ => ?_⟩
    have lt := Nat.mod_lt ℓ pos
    have mem := S.equation_mem (ℓ / D)
    obtain ⟨holds, argument, value⟩ := solves _ lt _ mem
    dsimp only [repeated]
    rwa [function lt (List.mem_map_of_mem mem), atom lt (List.mem_append_left _ (List.mem_map.2 ⟨_, mem, rfl⟩)) argument,
      atom lt (List.mem_append_right _ (List.mem_map.2 ⟨_, mem, rfl⟩)) value]

theorem list_repeated {α : Type} {C : ConstTime α} {D : α → ℕ} {given : α → ℕ → A → ℕ} (pos : ∀ a, 0 < D a)
    (small : ∀ a, ∀ i < D a, ∀ u, given a i u < D a) (hD : C.Num D)
    (hgiven : ∀ u ⦃i : α → ℕ⦄, C.Num i → C.Num fun a => given a (i a) u) :
    C.List fun a => (S.repeated (pos a) (small a)).input.entries := by
  have select (G : α → ℕ → Λ × A × A → ℕ) (h : ∀ e ⦃i : α → ℕ⦄, C.Num i → C.Num fun a => G a (i a) e) :
      C.Array fun a ℓ => G a (ℓ % D a) (S.equation (ℓ / D a)) := fun ℓ hℓ =>
    ((hℓ.div hD).cases (F := fun a j => G a (ℓ a % D a) (S.equation j)) S.equations.length (fun _ _ => h _ (hℓ.mod hD))
      (h (S.equations.head S.nonempty) (hℓ.mod hD))).congr fun a => by split_ifs with lt <;> simp [equation, lt]
  have atom (u : A) ⦃i : α → ℕ⦄ (hi : C.Num i) : C.Num fun a => S.atomName (D a) (given a) (i a) u := by
    clear select
    unfold atomName
    const_time
  exact ConstTime.list_input (hD.mul (C.const _)) hD
    (select (fun a i e => S.functionName (D a) i e.1) (by clear select; unfold functionName; const_time))
    (select (fun a i e => S.atomName (D a) (given a) i e.2.1) fun _ => atom _)
    (select (fun a i e => S.atomName (D a) (given a) i e.2.2) fun _ => atom _)

end Scheme

end RamLinearTime
