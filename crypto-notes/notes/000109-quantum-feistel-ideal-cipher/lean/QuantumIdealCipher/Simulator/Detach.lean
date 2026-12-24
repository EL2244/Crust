import QuantumIdealCipher.Simulator.Explore
import QuantumIdealCipher.Simulator.ListCycles
import QuantumIdealCipher.Chains.Probes

/-! # Detaching cycles from the cipher

The simulator cannot test a coordinate while the cipher's table holds it too. So it erases one end of the cycle from its
own table, by asking the cipher for that end again. If nobody else knows that end, the cipher then forgets the whole
entry. This plays the part of `Undo` (Procedure 12.15), which copies the coordinates to work words and clears the cells
off an arc. Here the other words of the cycle stay where they are.

`detach` asks for the ends, adds them to the cells in which they occur, and asks again to erase its copies. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Program Complexity Function Closure Submodule
variable {net : Network} {s : ℕ} {V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']
  {F : Oracle net.roundShape V}

/-- The trace that consists of nothing but the answer of a query to the cipher. -/
def farEnd (back : Bool) (answer : Fin net.d → V) : Trace net V :=
  ⟨default, 0, fun c => if h : net.outer (!back) ≤ c ∧ c - net.outer (!back) < net.d then answer ⟨_, h.2⟩ else 0⟩

theorem map_farEnd (f : V →ₗ[F2] V') (back : Bool) (answer : Fin net.d → V) (i : Fin net.r)
    (p : net.roundShape.Part) :
    f (((farEnd back answer).round i).word p) = ((farEnd back fun l => f (answer l)).round i).word p := by
  have : (farEnd back answer).map f = farEnd back fun l => f (answer l) :=
    Trace.ext rfl f.map_zero (funext fun c => by simp [farEnd, apply_dite f])
  rw [← this, ← Trace.map_round]
  rfl

/-- Adding the entries of that trace detaches a cycle. -/
theorem detach_word (Z : Cycle F) (direction : Option Bool) (i : Fin net.r) (p : net.roundShape.Part) :
    (direction.elim 0 fun back => ((farEnd back (Z.cipher.answer back)).round i).word p) =
      (Z.round i).word p + ((Z.detach direction).round i).word p := by
  obtain ⟨b, rfl⟩ := round_part p
  rcases direction with _ | back
  · cases b <;> simp [Trace.side, ZModModule.add_self]
  have x (c : ℕ) : (farEnd back (Z.cipher.answer back)).x c = Z.x c + (Z.detach (some back)).x c := by
    have := Z.x_eq c
    have := ZModModule.add_self (Z.x c)
    cases back <;> simp [farEnd, Network.outer] <;> grind
  have mask : (farEnd back (Z.cipher.answer back)).mask = Z.mask + (Z.detach (some back)).mask :=
    (ZModModule.add_self _).symm
  cases b <;> simp only [Option.elim_some, Trace.round_word, Trace.side, x, mask] <;> split_ifs <;> ac_rfl

omit [Module F2 V] in
/-- Detaching changes only the `d` rounds at the erased end. -/
theorem detach_round (t : Trace net V) {direction : Option Bool} {i : Fin net.r}
    (forward : direction = some false → i + net.d < net.r) (backward : direction = some true → net.d ≤ i) :
    (t.detach direction).round i = t.round i := by
  have := net.bounds
  apply Trace.round_congr <;> exact ⟨rfl, fun _ => rfl, fun c _ _ => ite_eq_right (by grind)⟩

/-- The two rounds from which the cipher is queried. -/
def outerRound (net : Network) (back second : Bool) : Fin net.r :=
  ⟨(if back then net.r - 2 else 0) + if second then 1 else 0, by have := net.bounds; split_ifs <;> omega⟩

/-- The entry in a cell of the new table, as sums of registers. -/
def newRound (c : Control net s) (k : Fin s) : Option (net.Round (Form (Reg net s))) :=
  (c.newTag k).map fun tag => ⟨tag, fun p => .reg (.new (k, p))⟩

/-- Detaches each complete cycle for which a direction is given. -/
def detach : Routine net s (Places net s × (Fin s → Option Bool)) :=
  let ask : Routine net s (Places net s × (Fin s → Option Bool)) :=
    askAll (List.finRange s) (fun e c j => (e.2 j).bind fun back =>
      outerPoint ((e.1 j (outerRound net back false)).bind (newRound c))
        ((e.1 j (outerRound net back true)).bind (newRound c))) Reg.far
  ask ;;
  xorInto Reg.new (fun e _ k => ∑ j, ∑ i, if e.1 j i = some k.1 then
    (e.2 j).elim 0 fun back => ((farEnd back fun l => Form.reg (.far (j, l))).round i).word k.2 else 0) ;;
  ask

/-! ## What detaching does to the entries -/

/-- Detaching the cycles of `R` in the given directions turns each entry `w` into `moved w`, and no cycle disturbs
another. Only entries that are `cut` change. -/
structure Detaches (R : Set (net.Round V)) (direction : Cycle F → Option Bool) (cut : Cycle F → Fin net.r → Prop)
    (moved : net.Round V → net.Round V) : Prop where
  unchanged : ∀ Z ∈ cycles F R, ∀ i, ¬ cut Z i → (Z.detach (direction Z)).round i = Z.round i
  alone : ∀ Z ∈ cycles F R, ∀ Z' ∈ cycles F R, ∀ i, cut Z i → Z'.round i = Z.round i → direction Z' ≠ none → Z' = Z
  of_cut : ∀ Z ∈ cycles F R, ∀ i, cut Z i → moved (Z.round i) = (Z.detach (direction Z)).round i
  of_kept : ∀ w ∈ R, (∀ Z ∈ cycles F R, ∀ i, Z.round i = w → ¬ cut Z i) → moved w = w

variable {K₀ K : Submodule F2 V} {m : Memory net s V} {place : Places net s} {cycle : Fin s → Option (Cycle F)}
  {moved : net.Round V → net.Round V} {direction : Cycle F → Option Bool} {cut : Cycle F → Fin net.r → Prop}
  {given : Fin s → Option Bool}

omit [Module F2 V] in
/-- The two entries from which the cipher is queried stay as they are. -/
theorem Detaches.outer_intact {R : Set (net.Round V)} (h : Detaches R direction cut moved) {Z : Cycle F}
    (complete : Z ∈ cycles F R) {back : Bool} (queried : direction Z = some back) (second : Bool) :
    moved (Z.round (outerRound net back second)) = Z.round (outerRound net back second) := by
  by_cases isCut : cut Z (outerRound net back second)
  · have := net.bounds
    rw [h.of_cut Z complete _ isCut]
    apply detach_round <;> grind [outerRound]
  · refine h.of_kept _ (complete _) fun Z' complete' i same cut' => ?_
    obtain rfl := Cycle.position_eq same
    exact isCut (h.alone Z' complete' Z complete _ cut' same.symm (by simp [queried]) ▸ cut')

/-- A word of a cell changes by the sum of what the cycles through that cell would change, since at most one does. -/
theorem Detaches.word_moved {cell : Fin s → Option (net.Round V)} (h : Detaches (contents cell) direction cut moved)
    (lists : ListsCycles cell place cycle) (k : Fin s) {p : net.roundShape.Part} {change : Fin s → Fin net.r → V}
    (change_eq : ∀ j Z i, cycle j = some Z →
      change j i = (Z.round i).word p + ((Z.detach (direction Z)).round i).word p) :
    wordOf ((cell k).map moved) p = wordOf (cell k) p + ∑ j, ∑ i, if place j i = some k then change j i else 0 := by
  by_cases someCut : ∃ j Z i, cycle j = some Z ∧ cell k = some (Z.round i) ∧ cut Z i
  · obtain ⟨j, Z, i, hj, inCell, isCut⟩ := someCut
    have others : ∀ q ≠ (j, i), (if place q.1 q.2 = some k then change q.1 q.2 else 0) = 0 := by
      refine fun ⟨j', i'⟩ other => ite_eq_right_iff.2 fun there => ?_
      obtain ⟨Z', hj', inCell'⟩ := (lists.place_eq _ _ _).1 there
      have same := Option.some.inj (inCell'.symm.trans inCell)
      obtain rfl : i' = i := Cycle.position_eq same
      have idle : direction Z' = none := by
        by_contra active
        obtain rfl := h.alone Z (lists.complete hj) Z' (lists.complete hj') _ isCut same active
        exact other (by rw [lists.cycle_once j' j _ hj' hj])
      rw [change_eq _ _ _ hj', idle, detach_round (direction := none) _ (by simp) (by simp), ZModModule.add_self]
    rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (j, i) others, ite_eq_left ((lists.place_iff hj).2 inCell),
      change_eq j Z i hj, inCell, Option.map_some, h.of_cut Z (lists.complete hj) i isCut]
    exact (add_add_cancel_left _ _).symm
  · have nothing (j i) : (if place j i = some k then change j i else 0) = 0 := by
      refine ite_eq_right_iff.2 fun there => ?_
      obtain ⟨Z, hj, inCell⟩ := (lists.place_eq _ _ _).1 there
      have kept : ¬ cut Z i := fun isCut => someCut ⟨j, Z, i, hj, inCell, isCut⟩
      rw [change_eq j Z i hj, h.unchanged Z (lists.complete hj) i kept, ZModModule.add_self]
    simp only [nothing, Finset.sum_const_zero, add_zero]
    cases inCell : cell k with
    | none => rfl
    | some w =>
      rw [Option.map_some, h.of_kept w ⟨k, inCell⟩]
      intro Z complete i same isCut
      obtain ⟨j, hj⟩ := lists.exists_number complete
      exact someCut ⟨j, Z, i, hj, same ▸ inCell, isCut⟩

/-! ## The run -/

/-- Only the port and the new table hold words, and with the port the attacker knows `K`. -/
structure Quiet (K₀ K : Submodule F2 V) (m : Memory net s V) : Prop where
  known : K = K₀ ⊔ span F2 (Set.range m.port)
  new : ∀ k, m.new.2 k = wordOf (m.new.cell k.1) k.2
  rest : m.old.2 = 0 ∧ m.reply = 0 ∧ m.logWord = 0 ∧ m.outer = 0 ∧ m.far = 0

/-- The cell of each entry `w` holds the words of `moved w`. -/
def Memory.moving (m : Memory net s V) (moved : net.Round V → net.Round V) : Memory net s V :=
  { m with new := (m.new.1, fun k => wordOf ((m.new.cell k.1).map moved) k.2) }

/-- The query that detaches cycle number `j`, if there is one. -/
def detachPoint (cycle : Fin s → Option (Cycle F)) (direction : Cycle F → Option Bool) (j : Fin s) :
    Option (Point net.cipherShape V) :=
  (cycle j).bind fun Z => (direction Z).map Z.cipher.point

/-- The program asks for that point, in any memory `m'` in which the cells that it reads are intact. -/
theorem reads_detachPoint (lists : ListsCycles m.new.cell place cycle)
    (given_eq : ∀ j Z, cycle j = some Z → given j = direction Z) (m' : Memory net s V) (labels : m'.new.1 = m.new.1)
    (intact : ∀ j Z back second k, cycle j = some Z → direction Z = some back →
      m.new.cell k = some (Z.round (outerRound net back second)) → ∀ p, m'.new.2 (k, p) = m.new.2 (k, p))
    (j : Fin s) :
    ((given j).bind fun back => outerPoint ((place j (outerRound net back false)).bind (newRound m'.state.1))
      ((place j (outerRound net back true)).bind (newRound m'.state.1))).map (Point.map (combine m'.state.2)) =
        detachPoint cycle direction j := by
  unfold detachPoint
  obtain hj | ⟨Z, hj⟩ := (cycle j).eq_none_or_eq_some
  · simp [hj, outerPoint, lists.place_eq_none hj]
  rw [hj, given_eq j Z hj, Option.bind_some]
  obtain idle | ⟨back, queried⟩ := (direction Z).eq_none_or_eq_some
  · simp [idle]
  have read (second) :
      ((place j (outerRound net back second)).bind (newRound m'.state.1)).map (Entry.map (combine m'.state.2)) =
        some (Z.round (outerRound net back second)) := by
    obtain ⟨k, there, inCell⟩ := lists.exists_place hj (outerRound net back second)
    have tags : Control.newTag m'.state.1 = m.new.1.1 := congrArg Prod.fst labels
    rw [there, ← inCell]
    simp [newRound, Table.cell, tags, comp_def, Entry.map, intact j Z back second k hj queried inCell]
  have := net.bounds
  rw [queried, Option.bind_some, map_outerPoint, read, read, outerPoint_round _ rfl (by grind [outerRound])]
  exact congrArg (fun b => some (Z.cipher.point b)) (by grind [outerRound])

theorem detach_runs (quiet : Quiet K₀ K m) (lists : ListsCycles m.new.cell place cycle)
    (h : Detaches (contents m.new.cell) direction cut moved)
    (given_eq : ∀ j Z, cycle j = some Z → given j = direction Z) :
    detach.Runs F.cipher K₀ (place, given) m.state (m.moving moved).state := by
  let answers (k : Fin s × Fin net.d) : V := (detachPoint cycle direction k.1).elim 0 (F.cipher.answer · k.2)
  let change (p : net.roundShape.Part) (j : Fin s) (i : Fin net.r) : V :=
    (given j).elim 0 fun back => ((farEnd back fun l => answers (j, l)).round i).word p
  refine .seq (m := { m with far := answers }.state) ?ask <|
    .seq (m := { m.moving moved with far := answers }.state) ?erase ?askAgain
  case ask =>
    refine askAll_runs m.varies_far (List.nodup_finRange s) (O := F.cipher) (a := m.far) (b := answers)
      (detachPoint cycle direction) (fun far => ?_) (by simp [quiet.rest, answers])
    exact reads_detachPoint lists given_eq { m with far } rfl (by simp)
  case erase =>
    refine xorInto_runs { m with far := answers }.varies_new (a := m.new.2)
      (fun k => ∑ j, ∑ i, if place j i = some k.1 then change k.2 j i else 0) (fun a k => ?_) fun ⟨k, p⟩ => ?_
    · simp only [map_sum, apply_ite (combine _), map_zero, change]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => if_congr .rfl ?_ rfl
      cases given j with
      | none => exact map_zero _
      | some back => exact (map_farEnd (combine _) _ _ _ _).trans (by simp)
    · rw [quiet.new]
      refine h.word_moved lists k fun j Z i hj => ?_
      simp only [← detach_word, change, answers, detachPoint, given_eq j Z hj, hj, Option.bind_some]
      cases direction Z with
      | none => rfl
      | some back => simp only [Option.elim_some, Option.map_some, F.cipher.answer_point Z.cipher_mem]
  case askAgain =>
    refine askAll_runs (m.moving moved).varies_far (List.nodup_finRange s) (O := F.cipher) (a := answers) (b := m.far)
      (detachPoint cycle direction) (fun far => ?_) (by simp [quiet.rest, answers, ZModModule.add_self])
    refine reads_detachPoint lists given_eq { m.moving moved with far } rfl ?_
    intro j Z back second k hj queried inCell p
    simp [Memory.moving, quiet.new, inCell, h.outer_intact (lists.complete hj) queried]

/-! ## Tests on the detached table -/

/-- A uniformity test on words of the new table. -/
def onNew (u : Cells net.roundShape s → F2) : Form (Reg net s) := Sum.elim 0 (Sum.elim 0 (Sum.elim u 0))

/-- The outcome of such a test depends only on the entries, and not on their cells. -/
theorem uniform_onNew_iff (quiet : Quiet K₀ K m) {u : Cells net.roundShape s → F2}
    {u' : net.Round V → net.roundShape.Part → F2} (hu : ∀ k p, u (k, p) = (m.new.cell k).elim 0 (u' · p)) :
    Uniform F.cipher K₀ (m.moving moved).state.2 (onNew u) ↔ Probe F K (contents m.new.cell) moved u' := by
  -- A claim about all the registers is a claim about the port and the entries.
  have words (P : V → F2 → Prop) (zero : P 0 0) : (∀ w, P ((m.moving moved).state.2 w) (onNew u w)) ↔
      (∀ i, P (m.port i) 0) ∧ ∀ w ∈ contents m.new.cell, ∀ p, P ((moved w).word p) (u' w p) := by
    refine ⟨fun h => ⟨fun i => h (.port i), fun w ⟨k, hk⟩ p => ?_⟩, fun ⟨port, cells⟩ => ?_⟩
    · simpa [Memory.moving, Memory.state, onNew, Reg.new, hu, hk, wordOf] using h (.new (k, p))
    rintro (i | _ | ⟨k, p⟩ | _ | _ | _ | _) <;> simp only [Memory.moving, Memory.state, onNew, quiet.rest, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero, port, hu]
    cases hk : m.new.cell k
    exacts [zero, cells _ ⟨k, hk⟩ p]
  have known (U : Submodule F2 V) : K ≤ U ↔ K₀ ≤ U ∧ ∀ i, m.port i ∈ U := by
    simp only [quiet.known, sup_le_iff, span_le, Set.range_subset_iff, SetLike.mem_coe]
  have spans : K₀ ⊔ span F2 (Set.range (m.moving moved).state.2) = K ⊔ spanOf (moved '' contents m.new.cell) := by
    refine eq_of_forall_ge_iff fun U => ?_
    rw [sup_le_iff, sup_le_iff, span_le, Set.range_subset_iff, known, spanOf_le, Set.forall_mem_image, and_assoc]
    exact and_congr_right' (words (fun v _ => v ∈ U) U.zero_mem)
  rw [Uniform, Probe, spans]
  refine exists_congr fun f => ?_
  have vanishes : (∀ v ∈ K, f v = 0) ↔ (∀ v ∈ K₀, f v = 0) ∧ ∀ i, f (m.port i) = 0 := known (LinearMap.ker f)
  rw [words (fun v a => f v = a) f.map_zero, vanishes, and_assoc, and_assoc]

end QuantumIdealCipher.Sim
