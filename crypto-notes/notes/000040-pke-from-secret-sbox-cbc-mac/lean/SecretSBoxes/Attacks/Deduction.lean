import SecretSBoxes.Attacks.Connectivity
import SecretSBoxes.Circuits

/-!
# Deducing a table entry by entry

An *entry* `(v, a)` is the claim that the table has `a` at the position `v`. The samples give rules, each of which derives
one entry from another. If the rules are sound and link all the positions, then one true entry spreads to the whole table
within `N` rounds.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Attacks
open Complexity Finset
variable {w : ℕ}

abbrev Entry (w : ℕ) : Type := Word w × Word w

/-- The entries that follow from `start` in a given number of rounds. -/
def Deduced (rule : Entry w → Entry w → Prop) (start : Entry w) : ℕ → Entry w → Prop
  | 0, e => e = start
  | n + 1, e => Deduced rule start n e ∨ ∃ e', Deduced rule start n e' ∧ rule e' e

/-- The table that is known after `N` rounds. -/
def deduce (rule : Entry w → Entry w → Prop) (start : Entry w) : Table w :=
  tabulate fun v a => Deduced rule start (N w) (v, a)

/-- From true entries of `T` the rules derive only true entries. -/
def Sound (rule : Entry w → Entry w → Prop) (T : Table w) : Prop := ∀ v e, rule (v, T v) e → e.2 = T e.1

section
variable {rule : Entry w → Entry w → Prop} {T : Table w}

theorem Deduced.true_entry (sound : Sound rule T) : ∀ {n v a}, Deduced rule (0, T 0) n (v, a) → a = T v
  | 0, _, _, h => by cases h; rfl
  | _ + 1, _, _, .inl earlier => true_entry sound earlier
  | _ + 1, _, _, .inr ⟨(v, _), earlier, follows⟩ => sound v _ (true_entry sound earlier ▸ follows)

theorem deduce_eq (sound : Sound rule T) (connected : Connected fun v v' => rule (v, T v) (v', T v')) :
    deduce rule (0, T 0) = T := by
  classical
  let known n : Finset (Word w) := univ.filter fun v => Deduced rule (0, T 0) n (v, T v)
  have mem {n v} : v ∈ known n ↔ Deduced rule (0, T 0) n (v, T v) := by simp [known]
  -- Each round finds a new entry, until there is none left.
  have progress n : known n = univ ∨ n < #(known n) := by
    induction n with
    | zero => exact .inr (card_pos.2 ⟨0, mem.2 rfl⟩)
    | succ n ih =>
      have grows : known n ⊆ known (n + 1) := fun v h => mem.2 (.inl (mem.1 h))
      rcases ih with all | many
      · exact .inl (univ_subset_iff.1 (all ▸ grows))
      rcases grows.eq_or_ssubset with stuck | new
      · exact .inl <| stuck ▸ connected (known n) (card_pos.1 (by omega))
          fun v h v' link => stuck ▸ mem.2 (.inr ⟨_, mem.1 h, link⟩)
      · exact .inr (lt_of_le_of_lt many (card_lt_card new))
  have all := (progress (N w)).resolve_right (not_lt.2 ((card_le_univ _).trans (card_word w).le))
  exact tabulate_eq fun v a => ⟨fun h => (Deduced.true_entry sound h).symm, fun h => h ▸ mem.1 (all ▸ mem_univ v)⟩

end

/-! ## The circuits -/

/-- A circuit of polynomial size deduces the table from the list of the rules. -/
theorem deduce_circuit : ∃ s : ℕ → ℕ, (∀ w start,
    HasCirc (fun rules : Entry w → Entry w → F2 => deduce (rules · · = 1) start) (s w)) ∧ PolyInN s := by
  have reads {X : Type} [Bits X] {f : X → F2} (h : HasCirc f 0) := Decides.eq h (wires fun _ => 1)
  obtain ⟨s, round, _⟩ : ∃ s : ℕ → ℕ, (∀ w, HasCirc (fun (p : (Entry w → Entry w → F2) × (Entry w → F2)) e =>
      truth (p.2 e = 1 ∨ ∃ e', p.2 e' = 1 ∧ p.1 e' e = 1)) (s w)) ∧ PolyInN s :=
    ⟨_, fun w => .pi_const fun e => Decides.hasCirc <|
      .connective Or (reads (wires _)) (.any fun e' => .connective And (reads (wires _)) (reads (wires _))), by poly_in_N⟩
  have rounds w start := HasCirc.iterate (n := N w)
    (st := fun n (rules : Entry w → Entry w → F2) e => truth (Deduced (rules · · = 1) start n e))
    (wires fun _ e => truth (e = start)) (fun _ _ => round w) fun n _ rules => by simp only [Deduced, truth_eq_one]
  exact ⟨_, fun w start => tabulate_circuit fun v a => (IsProj.apply (v, a)).comp_circ (rounds w start), by poly_in_N⟩

/-- So deduction has polynomial size whenever each rule is read off from two samples, in any way. -/
theorem deduce_from_pairs (r : ℕ) {M : ℕ → ℕ} (few : PolyInN M) : ∃ s : ℕ → ℕ,
    (∀ w (rule : Mac.Message r w × Word w → Mac.Message r w × Word w → Entry w → Entry w → Prop) start,
      HasCirc (fun data : Mac.Data r w (M w) => deduce (fun e e' => ∃ i j, rule (data i) (data j) e e') start) (s w)) ∧
    PolyInN s := by
  obtain ⟨s, fromRules, _⟩ := deduce_circuit
  have rules w (rule : Mac.Message r w × Word w → Mac.Message r w × Word w → Entry w → Entry w → Prop) :
      HasCirc (fun (data : Mac.Data r w (M w)) e e' => truth (∃ i j, rule (data i) (data j) e e')) _ :=
    .pi_const fun e => .pi_const fun e' => Decides.hasCirc <| .any fun i => .any fun j =>
      (Decides.by_table fun p : _ × _ => rule p.1 p.2 e e').comp (wires fun data : Mac.Data r w (M w) => (data i, data j))
  exact ⟨_, fun w rule start => ((fromRules w start).comp (rules w rule)).congr fun _ => by simp only [truth_eq_one],
    by poly_in_N⟩

/-- The same for rules that are read off from one sample. -/
theorem deduce_from_samples (r : ℕ) {M : ℕ → ℕ} (few : PolyInN M) : ∃ s : ℕ → ℕ,
    (∀ w (rule : Mac.Message r w × Word w → Entry w → Entry w → Prop) start,
      HasCirc (fun data : Mac.Data r w (M w) => deduce (fun e e' => ∃ i, rule (data i) e e') start) (s w)) ∧
    PolyInN s := by
  obtain ⟨s, pairs, poly⟩ := deduce_from_pairs r few
  refine ⟨s, fun w rule start => (pairs w (fun p _ => rule p) start).congr fun data => ?_, poly⟩
  exact congrArg (deduce · start) <| funext₂ fun e e' => propext ⟨fun ⟨i, h⟩ => ⟨i, i, h⟩, fun ⟨i, _, h⟩ => ⟨i, h⟩⟩

end SecretSBoxes.Attacks
