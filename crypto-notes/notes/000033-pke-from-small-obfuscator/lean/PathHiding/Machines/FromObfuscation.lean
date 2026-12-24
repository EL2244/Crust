import PathHiding.Machines.ToCircuits
import PathHiding.Obfuscators.LogInputs

/-!
# An obfuscator that runs in polynomial time is SXiO on a machine

The machine parses its tape, turns the description into a circuit, and obfuscates that. Its exponent is 0.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

section Parsing
variable {α : Type} {e : α → Tree} {rest : α → List Bool}

theorem parse_unary {n : α → ℕ} (h : PTime e fun a => unary (n a) ++ rest a) : PTime e n ∧ PTime e rest := by
  have hn : PTime e n := ((PTime.const false).idxOf h).congr fun a => by simp [unary, List.idxOf_append]
  exact ⟨hn, (hn.succ.drop h).congr fun a => (List.drop_left' (by simp [unary])).symm⟩

theorem parse_onTape {ι : α → Type} [∀ a, Finite (ι a)] [∀ a, Coded (ι a)] {x : ∀ a, ι a → F2} (hι : Listed e ι)
    (h : PTime e fun a => onTape (x a) ++ rest a) : PTime e x ∧ PTime e rest := by
  have : ∀ a, DecidableEq (ι a) := fun _ => Classical.decEq _
  refine ⟨PTime.congr (f := fun a i => if (onTape (x a) ++ rest a)[(allOf (ι a)).idxOf i]? = some true then 1 else 0)
    (by ptime) fun a => funext fun i => ?_, ((PTime.natCard hι).drop h).congr fun a => (List.drop_left' (by simp)).symm⟩
  rw [onTape, List.getElem?_append_left (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem (mem_allOf i)),
    List.getElem?_map, List.getElem?_idxOf (mem_allOf i)]
  rcases F2.eq_zero_or_one (x a i) with h | h <;> simp [h]

end Parsing

/-- A map that is computed in polynomial time from the codes of its arguments is computed in polynomial time from the
plain strings. -/
theorem exists_obfuscating_machine {r p : ℕ × ℕ → ℕ} (obf : ∀ a, Description a.1 a.2 → Str (r a) → Str (p a))
    (hr : PTime enc r) (time : PTime (ext enc fun a => Description a.1 a.2 × Str (r a)) fun q => obf q.1 q.2.1 q.2.2) :
    ∃ (M : TuringMachine) (k : ℕ), ∀ l s, r (l, s) ≤ (l + s + 2) ^ k ∧
      ∀ c ρ, M.Outputs (unary l ++ unary s ++ onTape c ++ onTape ρ) (onTape (obf (l, s) c ρ)) ((l + s + 2) ^ k) := by
  let tape (q : Σ a : ℕ × ℕ, Description a.1 a.2 × Str (r a)) := unary q.1.1 ++ unary q.1.2 ++ onTape q.2.1 ++ onTape q.2.2
  have whole : PTime (fun q => enc (tape q)) fun q => unary q.1.1 ++ (unary q.1.2 ++ (onTape q.2.1 ++ (onTape q.2.2 ++ []))) :=
    PTime.congr (f := tape) PTree.self fun q => by simp [tape]
  obtain ⟨hl, rest⟩ := parse_unary whole
  obtain ⟨hs, rest⟩ := parse_unary rest
  obtain ⟨hc, rest⟩ := parse_onTape (by ptime) rest
  obtain ⟨hρ, -⟩ := parse_onTape (.fin (hr.pull Sigma.fst (hl.pair hs))) rest
  obtain ⟨M, d, outputs⟩ := (ptime_onTape (time.pull (fun q => q) (PTree.node (hl.pair hs) (hc.pair hρ)))).exists_machine
  have length : PTime enc fun a : ℕ × ℕ => (tape ⟨a, fun _ => 0, fun _ => 0⟩).length := by
    have : PTime enc fun a : ℕ × ℕ => a := .self
    unfold tape
    ptime
  obtain ⟨k, le⟩ := exists_le_pow_of_pbound (hr.pbound.add ((length.pbound.add (.const 2)).pow d))
  exact ⟨M, k, fun l s => ⟨(Nat.le_add_right ..).trans (le l s), fun c ρ =>
    (outputs ⟨(l, s), c, ρ⟩).mono (le_trans (by simp only [tape, List.length_append, length_onTape, Nat.le_add_left]) (le l s))⟩⟩

theorem LogInputObfuscationExists.machineSXiOExists {L : Level} [L.IsStandard] (h : LogInputObfuscationExists L) :
    MachineSXiOExists L := by
  obtain ⟨r, p, obf, eval, hr, -, time, evaluate, correct, secure⟩ := h.exists_maps
  obtain ⟨M, k, runs⟩ := exists_obfuscating_machine obf hr time
  exact ⟨0, zero_lt_one, k, ⟨fun l s => r (l, s), fun l s => p (l, s), fun l s => obf (l, s), fun l s => eval (l, s), M⟩,
    fun l s => ⟨(l + s + 2) ^ k, by simp, runs l s⟩, ⟨hr.polyTime.polyTimeIn _, (PTime.polyTime evaluate).polyTimeIn _⟩,
    fun l s => correct (l, s), secure⟩

end PathHiding
