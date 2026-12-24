import RamSpace.Background.Universal.Description

/-!
# Turing machines inside the calculus

`universal d z s` runs the machine with the description `d` on the input `z`, with a budget of `s` bits. It is computed
in space `O(s)`, with one constant for all descriptions, and for each machine a budget proportional to its space is enough.
It follows that the calculus computes whatever a Turing machine computes in the same space.
-/

namespace RamSpace

open Complexity Universal

/-- A step is taken only if its result stays within the budget. -/
def Universal.boundedStep (d : ℕ) (z : List Bool) (s : ℕ) (c : Snapshot) : Snapshot :=
  if size (step d z c) ≤ s then step d z c else c

/-- The output of the machine with the description `d` on `z`, if it halts within `2 ^ s` steps and `s` bits. -/
def universal (d : ℕ) (z : List Bool) (s : ℕ) : Option (List Bool) :=
  let c := (boundedStep d z s)^[2 ^ s] (start d)
  if c.1 = 0 then some c.2.2.2 else none

/-- By the pigeonhole principle, an iteration on `s` bits that comes to rest does so within `2 ^ s` rounds. -/
theorem Universal.iterate_two_pow {β : Type} [Numbered β] {f : β → β} {b : β} {s t : ℕ} (small : ∀ i, size (f^[i] b) ≤ s)
    (rest : f (f^[t] b) = f^[t] b) : f^[2 ^ s] b = f^[t] b := by
  have later (i) : f^[i + t] b = f^[t] b := by rw [Function.iterate_add_apply, Function.iterate_fixed rest]
  obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (2 ^ s + 1) => (⟨num (f^[i] b), Nat.size_le.1 (small i)⟩ : Fin (2 ^ s))) (by simp)
  replace same : f^[i] b = f^[j] b := num_injective (congrArg Fin.val same)
  wlog lt : i.val < j.val generalizing i j
  · exact this j i ne.symm same.symm (by omega)
  have cycle : f^[j.val - i.val] (f^[i] b) = f^[i] b := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, same]
  have long : t ≤ (j.val - i.val) * t + i := Nat.le_add_right_of_le (Nat.le_mul_of_pos_left t (by omega))
  have early : f^[i] b = f^[t] b := by
    rw [← Function.iterate_fixed cycle t, ← Function.iterate_mul, ← Function.iterate_add_apply,
      ← Nat.sub_add_cancel long, later]
  rw [← Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), Function.iterate_add_apply, early, Function.iterate_fixed rest]

variable {T : TuringMachine}

/-- Too small a budget never gives a wrong answer. -/
theorem Universal.eq_of_universal {z y y' : List Bool} {t n : ℕ} (out : T.Outputs z y t)
    (h : universal (description T) z n = some y') : y = y' := by
  have shows (i) : ∃ j, Shows ((boundedStep (description T) z n)^[i] (start (description T))) (T.run z j) := by
    induction i with
    | zero => exact ⟨0, shows_run T z 0⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      rw [Function.iterate_succ_apply', boundedStep]
      split
      exacts [⟨j + 1, hj.step⟩, ⟨j, hj⟩]
  obtain ⟨j, hj⟩ := shows (2 ^ n)
  obtain ⟨halted, output⟩ := Option.ite_some_none_eq_some.1 h
  exact out.unique ⟨hj.halted.1 halted, hj.output.symm.trans output⟩

theorem Universal.exists_budget (T : TuringMachine) : ∃ c : ℕ, ∀ z y s n, OutputsInSpace T z y s →
    c * (s + y.length + Nat.size z.length + 1) ≤ n → universal (description T) z n = some y := by
  refine ⟨2 * T.states + 16 * T.tapes + 6, fun z y s n run le => ?_⟩
  have small (i) := ((shows_run T z i).size_le run).trans le
  have exact (i) : (boundedStep (description T) z n)^[i] (start (description T)) =
      (step (description T) z)^[i] (start (description T)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, boundedStep, ← Function.iterate_succ_apply' (step _ z), ite_eq_left (small _)]
  obtain ⟨t, halted, output⟩ := run.1
  replace halted := (shows_run T z t).halted.2 halted
  rw [universal, exact, iterate_two_pow small (ite_eq_left halted), ite_eq_left halted, (shows_run T z t).output, output]

/-- **Every Turing machine is simulated**, with a loss of space by a factor that depends only on the machine. -/
theorem exists_description (T : TuringMachine) : ∃ d c : ℕ, ∀ z y s n, OutputsInSpace T z y s →
    c * (s + y.length + Nat.size z.length + 1) ≤ n → universal d z n = some y := ⟨_, exists_budget T⟩

namespace Context

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {z y : α → List Bool}

@[space_rule] protected theorem Computes.universal (hd : Γ.Computes d) (hz : Γ.Reads z) (hs : Γ.Computes s)
    (fits : Γ.Fits s) : Γ.Computes fun a => universal (d a) (z a) (s a) := by
  have first : Γ.Computes fun a => start (d a) := by unfold start; space
  have last : Γ.Computes fun a => (boundedStep (d a) (z a) (s a))^[2 ^ s a] (start (d a)) := by
    refine .recurrence (fun a i => (boundedStep (d a) (z a) (s a))^[i] (start (d a)))
      (fun a _ c => boundedStep (d a) (z a) (s a) c) (fun _ _ => Function.iterate_succ_apply' ..) (first.fits.add fits)
      (fun a i le => ?_) (hs.two_pow fits) first (by unfold boundedStep size; space)
    induction i with
    | zero => exact Nat.le_add_right ..
    | succ i ih =>
      rw [Function.iterate_succ_apply', boundedStep]
      split <;> omega
  unfold universal
  space

/-- **The calculus is complete.** The space bound need not be computable, since the budgets are tried in turn. -/
theorem Computes.of_machine (h : ∀ a, OutputsInSpace T (z a) (y a) (s a)) (hz : Γ.Reads z) (hs : Γ.Fits s)
    (hy : Γ.Fits fun a => (y a).length) : Γ.Computes y := by
  obtain ⟨c, enough⟩ := exists_budget T
  replace enough (a) := ne_of_eq_of_ne (enough _ _ _ _ (h a) le_rfl) (Option.some_ne_none _)
  have answers (a) : ∃ n, universal (description T) (z a) n ≠ none := ⟨_, enough a⟩
  have fits : Γ.Fits fun a => Nat.find (answers a) :=
    (((hs.add hy).add hz.length.fits_natSize).room c).of_le fun a => Nat.find_le (enough a)
  have budget : Γ.Computes fun a => Nat.find (answers a) :=
    .least (fun a n => universal (description T) (z a) n ≠ none)
      (fun a i le => ⟨fun hi => le.antisymm (Nat.find_le hi), fun eq => eq ▸ Nat.find_spec (answers a)⟩)
      (fits.of_le fun _ => natSize_le_self _) (by space; exact fits.weaken.of_le fun p => Nat.le_of_lt_succ p.2.2)
  refine (((Computes.const (description T)).universal hz budget fits).getD (.const [])).congr fun a => ?_
  obtain ⟨y', eq⟩ := Option.ne_none_iff_exists'.1 (Nat.find_spec (answers a))
  rw [eq, eq_of_universal (h a).1.choose_spec eq, Option.getD_some]

end Context

end RamSpace
