import Toolkit.ModelTests.WordRAM.Machine
/-! # Oracle programs on the word RAM -/
namespace Toolkit.RAM
open Complexity.WordRAM
variable {q w c : ℕ} [NeZero q] {X Y : Type} [Layout X] [Layout Y]

/-- The words at the addresses below `top`. -/
def contents (M : Memory w) (top : ℕ) : List ℕ := (List.range top).map fun a => (M (.ofNat w a)).toNat

/-- A machine hands over its state by printing the memory. -/
theorem print_memory (input : List ℕ) (addresses : List ℕ) (c : Config w) :
    Ends input (addresses.flatMap fun a => [.const 0 a, .load 0 0, .print 0]) c
      (·.output = c.output ++ addresses.map fun a => (c.mem (.ofNat w a)).toNat) := by
  induction addresses generalizing c with
  | nil => exact (List.append_nil _).symm
  | cons a addresses ih =>
    exact ⟨rfl, rfl, rfl, (ih _).mono fun _ printed => by simp [printed, Instr.exec, Config.assign]⟩

/-- The next machine reads it back. -/
theorem read_memory (top : ℕ) (room : top ≤ 2 ^ w) : ∃ code : Code, code.length ≤ 4 * top ∧
    ∀ (M₀ M : Memory w) (after : List ℕ), Runs (contents M₀ top ++ after) code [] 0 M fun _ M' => Agree top M₀ M' := by
  refine ⟨fill (fun a : Fin top => [.const 0 a, .input 0 0]) 0 (·.val),
    (length_fill (L := 2) (fun _ => le_rfl) _ _).trans (by simp [mul_comm]), fun M₀ M after => ?_⟩
  refine (Runs.fill_pure (fun a : Fin top => (M₀ (.ofNat w a)).toNat) Fin.val_injective Fin.isLt (by omega)
    fun a M' _ => ?_).mono le_rfl fun _ M' _ stored a below => by simpa using stored ⟨a, below⟩
  have inside : a.val % 2 ^ w = a.val := Nat.mod_eq_of_lt (by omega)
  execute [inside, contents, List.getElem?_append_left]

/-- Each machine loads the state `s` from words that stand for it, runs a compiled program, and prints the query and its
memory, which never grows beyond `size`. -/
theorem calls_on_ram {S Y' : Type} [Layout S] [Layout Y'] {query : X → List ℕ} {answer : Y → List ℕ} {output : Y' → List ℕ}
    (writtenX : Written q X query) (writtenY : Written q Y answer) (writtenY' : Written q Y' output)
    {size k : ℕ} (room : 2 * q ^ 2 + size < 2 ^ w) {W : (X → Law Y) → S → Law Y'} (calls : Calls (ordinary q) W k c)
    (standsFor : List ℕ → S → Prop) (load : Code) (top : ℕ) (place : Cell S → ℕ) (placed : Placed q top place)
    (loads : ∀ words s M, standsFor words s → Runs words load [] 0 M fun _ (M' : Memory w) => Holds q M' place s)
    (fits : top + c + k * cells Y ≤ size) (time : ℕ)
    (enough : load.length + 15 * c + k * (5 * cells X + 7 * size + 6 * cells Y) + 5 * cells Y' ≤ time) :
    ∃ M, CallsOnRAM w (cells X) M k time ∧
      ∀ (D : X → Law Y) (solver : List ℕ → Law (List ℕ)), (∀ x, solver (query x) = (D x).map answer) →
        ∀ words s, standsFor words s → M solver words = (W D s).map output := by
  have simulate {U V : Type} [Layout U] [Layout V] {f : U → Law V} {c} (program : Toolkit.Program (ordinary q) f c) :
      Simulated q w f c := simulated_of_program (fun _ _ _ _ _ _ => simulated_ordinary (by omega)) program
  induction calls generalizing top load time with
  | @done S _ f k c program =>
    rcases isEmpty_or_nonempty S with _ | inhabited
    · exact ⟨_, .done [] (pure []) (Nat.zero_le _), fun _ _ _ _ => isEmptyElim⟩
    obtain ⟨draws, law, compile⟩ := simulate program
    obtain ⟨main, result, shortMain, -, runs⟩ := compile top place inhabited placed (by omega)
    obtain ⟨print, shortPrint, prints⟩ := print_output (w := w) writtenY' (by omega) result
    have short : (load ++ main ++ print).length ≤ time := by simp only [List.length_append]; omega
    refine ⟨_, .done (load ++ main ++ print) (draws.map (·.1)) short, fun _ _ _ words s stands => ?_⟩
    simp only [law]
    refine draws.bind_congr_support fun ω drawn => congrArg Law.pure ?_
    have stores := (loads words s (fun _ => 0) stands).append (Nat.zero_le _) (fun _ M _ => runs ω drawn _ s M)
      0 (fun _ => 0) [] []
    rw [List.nil_append, List.append_nil] at stores
    exact (Ends.halts (Q := (·.output = output (ω.2 s))) (stores.append fun c ⟨_, nothing, _, holds⟩ =>
      (prints _ _ c holds).mono fun _ h => by simpa [nothing] using h.1) short).2
  | @call S S' _ _ ask rest k c d program _ ih =>
    rcases isEmpty_or_nonempty S with _ | inhabited
    · exact ⟨_, .done [] (pure []) (Nat.zero_le _), fun _ _ _ _ => isEmptyElim⟩
    rw [add_mul k 1, one_mul] at fits enough
    obtain ⟨draws, law, compile⟩ := simulate program
    obtain ⟨main, result, shortMain, placedResult, runs⟩ := compile top place inhabited placed (by omega)
    obtain ⟨print, shortPrint, prints⟩ := print_output (w := w) writtenX (by omega) (result ∘ .inr)
    obtain ⟨reload, shortReload, reloads⟩ := read_memory (w := w) (top + c) (by omega)
    obtain ⟨read, shortRead, reads⟩ := read_input (w := w) writtenY (top + c) (by omega)
    let dump : Code := (List.range (top + c)).flatMap fun a => [.const 0 a, .load 0 0, .print 0]
    have shortDump : dump.length ≤ 3 * (top + c) :=
      (length_flatMap_le (L := 3) (fun _ => le_rfl) _).trans (by simp [mul_comm])
    let machine := load ++ main ++ (print ++ dump)
    have short : machine.length ≤ load.length + 15 * c + 5 * cells X + 3 * size := by
      simp only [machine, List.length_append]; omega
    obtain ⟨later, rfl⟩ := Nat.exists_eq_add_of_le (show machine.length ≤ time by omega)
    obtain ⟨next, onRAM, same⟩ := ih
      (fun words s => ∃ M : Memory w, Holds q M (result ∘ .inl) s.1 ∧ words = contents M (top + c) ++ answer s.2)
      (reload ++ read) (top + c + cells Y) (Sum.elim (result ∘ .inl) (top + c + offset q ·))
      ⟨placedResult.1.mono (by omega), .block _ (fun _ => rfl) fun j => Nat.add_lt_add_left (offset_lt q j) _⟩
      (by
        rintro _ s M ⟨M₀, holds, rfl⟩
        refine (reloads M₀ M _).append (words' := []) (Nat.zero_le (top + c)) fun _ M' _ agree => ?_
        exact (reads _ s.2 M' (by simp [contents])).mono le_rfl fun _ M'' agree' holdsAnswer =>
          Sum.rec ((holds.keep placedResult.1 agree).keep placedResult.1 agree') holdsAnswer)
      (by omega) later (by rw [List.length_append]; omega)
    refine ⟨_, .call machine (draws.map (·.1)) le_rfl onRAM, fun D solver answers words s stands => ?_⟩
    simp only [law, printed, Law.bind_eq, Law.map_bind, Law.bind_map, Law.map_map]
    refine draws.bind_congr_support fun ω drawn => ?_
    have stores := (loads words s (fun _ => 0) stands).append (Nat.zero_le _) (fun _ M _ => runs ω drawn _ s M)
      0 (fun _ => 0) [] []
    rw [List.nil_append, List.append_nil] at stores
    obtain ⟨M, holds, whole⟩ : ∃ M : Memory w, Holds q M (result ∘ .inl) (ω.2 s).1 ∧
        (Program.run machine w words ω.1 machine.length).output = query (ω.2 s).2 ++ contents M (top + c) :=
      (Ends.halts (Q := fun c' => ∃ M, Holds q M _ _ ∧ c'.output = _ ++ contents M _)
        (stores.append fun c₁ ⟨_, nothing, _, holds⟩ => (prints _ _ c₁ fun j => holds (.inr j)).append
          fun c₂ ⟨printed, kept⟩ => (print_memory words _ c₂).mono fun _ all =>
            ⟨c₁.mem, fun j => holds (.inl j), by rw [all, printed, nothing, kept]; rfl⟩) le_rfl).2
    have size : (query (ω.2 s).2).length = cells X := by
      obtain ⟨list, length, -, lists⟩ := listing writtenX
      rw [lists, List.length_map, length]
    rw [whole, List.take_left' size, List.drop_left' size, answers, Law.map_bind]
    exact (D _).bind_congr fun y => same D solver answers _ ((ω.2 s).1, y) ⟨M, holds, rfl⟩

end Toolkit.RAM
