import RamLinearTime.Definitions
import RamLinearTime.Replay.Script

/-! # The format of a certificate

As in Section 5.4, a certificate has a header of size polynomial in the number of blocks, the tags of all the steps, packed `ℓ` to a
word, and the XORs. Our header also has the schedule of every replay. -/

noncomputable section

namespace RamLinearTime.Replay

/-- How to read, from the certificate `y`, the script for a replay of the step `goal` of `M`. -/
def Script.read (M : Automaton) (y : List ℕ) (goal : ℕ) : Script :=
  let blockLength := (part 0 y).getD 2 0
  let names := (part 0 y).getD 3 0
  let q := goal / blockLength
  let ℓ := (part 7 y).length
  { machine := M, goal, blockLength, names
    base := (part 0 y).getD 0 0
    blocks := (part 0 y).getD 1 0
    start p := (part 1 y).getD p 0
    rerun p := lookup names (part 2 y) q p 0
    inbox p e := lookup names (part 3 y) p e 0
    terms e := table (lookup names (part 4 y) q e 0) fun z => lookup names (part 5 y) q e z
    coded e f := (part 9 y).getD (f + lookup names (part 6 y) q e 0) 0
    tag i := (part 8 y).getD (i / ℓ) 0 / (part 7 y).getD (i % ℓ) 0 % names }

attribute [local const_time_rule] part_atHand in
theorem Script.read_atHand {α : Type} {C : ConstTime α} {M : α → Automaton} {y : α → List ℕ} {goal : α → ℕ} (hM : C.Steps M)
    (hy : C.List y) (hgoal : C.Num goal) : AtHand C fun a => read (M a) (y a) (goal a) := by
  constructor <;> dsimp only [read, lookup, table] <;> const_time

namespace Computation

variable {M : Automaton} (P : Computation M)

/-- The XORs, one after another. -/
def xorWords : List ℕ := table P.size fun j => P.xorAt (j % P.packetLength) (P.xors.toList.getD (j / P.packetLength) ∅).toList

/-- For each replay `q` and each packet `e` that it needs: where the XOR for `e` begins, and which terms to cancel. -/
structure Schedule where
  offset : (q e : ℕ) → ℕ
  terms : (q e : ℕ) → List ℕ
  small : ∀ q e, offset q e ≤ P.size ∧ (terms q e).length ≤ P.names ∧ ∀ e' ∈ terms q e, e' < P.names
  recovers : ∀ q e, q < P.blocks ∧ e ∈ P.packets ∧ P.reader e ∈ P.rerun q →
    P.Recovers q e (fun f => P.xorWords.getD (f + offset q e) 0) (terms q e)

theorem exists_recovers {q e : ℕ} (block : q < P.blocks) (packet : e ∈ P.packets) (needed : P.reader e ∈ P.rerun q) :
    ∃ offset ≤ P.size, ∃ terms, P.Recovers q e (fun f => P.xorWords.getD (f + offset) 0) terms := by
  rcases (P.replayable q block).2 e packet needed with rerun | ⟨X, xor, term, others⟩
  · -- The packet has been recomputed. It is its own leftover, and the XOR is the zeros beyond the end.
    exact ⟨P.size, le_rfl, [e], by simp [xorWords, xorAt], by simpa using ⟨packet, rerun, P.forward e packet⟩,
      le_min P.terms_pos (Nat.zero_lt_of_lt (P.packet_lt e packet))⟩
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 xor)
  have index : k < P.xors.card := P.xors.length_toList ▸ lt
  have size : P.size = P.packetLength * P.xors.card := Nat.mul_comm ..
  obtain ⟨subset, few⟩ := P.xors_subset _ xor
  refine ⟨P.packetLength * k, size ▸ Nat.mul_le_mul_left _ index.le, P.xors.toList[k].toList.erase e,
    fun f slot => ?_, fun e' mem => ?_, ?_⟩
  · rw [xorWords, getD_table (size ▸ Nat.add_mul_lt_mul_of_lt_of_lt slot index), two_digits_mod slot, two_digits_div slot,
      ← List.getElem_eq_getD (h := lt), xorAt_perm (List.perm_cons_erase (Finset.mem_toList.2 term))]
  · rw [(Finset.nodup_toList _).mem_erase_iff, Finset.mem_toList] at mem
    exact ⟨subset mem.2, others e' mem.2 mem.1⟩
  · refine List.length_erase_le.trans ((Finset.length_toList _).trans_le (le_min few ?_))
    exact (Finset.card_le_card fun e mem => Finset.mem_range.2 (P.packet_lt e (subset mem))).trans_eq (Finset.card_range _)

theorem nonempty_schedule : Nonempty P.Schedule := by
  have each (q e : ℕ) : ∃ (offset : ℕ) (terms : List ℕ), (offset ≤ P.size ∧ terms.length ≤ P.names ∧ ∀ e' ∈ terms, e' < P.names) ∧
      (q < P.blocks ∧ e ∈ P.packets ∧ P.reader e ∈ P.rerun q → P.Recovers q e (fun f => P.xorWords.getD (f + offset) 0) terms) := by
    by_cases needed : q < P.blocks ∧ e ∈ P.packets ∧ P.reader e ∈ P.rerun q
    · obtain ⟨offset, le, terms, h⟩ := P.exists_recovers needed.1 needed.2.1 needed.2.2
      exact ⟨offset, terms, ⟨le, h.length_le.trans (min_le_right ..), fun e' mem => P.packet_lt _ (h.leftover e' mem).1⟩, fun _ => h⟩
    · exact ⟨0, [], by simp, fun h => absurd h needed⟩
  choose offset terms small recovers using each
  exact ⟨offset, terms, small, recovers⟩

/-- The parts of the honest certificate, in the order in which `Script.read` numbers them. -/
def parts (S : P.Schedule) (ℓ : ℕ) : List (List ℕ) :=
  [ -- the header
    [P.base, P.blocks, P.blockLength, P.names],
    table P.names fun p => M.state (p * P.blockLength),
    cube P.names fun q p _ => if p ∈ P.rerun q then 1 else 0,
    cube P.names fun p e _ => (P.inbox p e).length,
    cube P.names fun q e _ => (S.terms q e).length,
    cube P.names fun q e z => (S.terms q e).getD z 0,
    cube P.names fun q e _ => S.offset q e,
    table ℓ fun j => P.names ^ j,
    -- the tags
    table (P.steps / ℓ + 1) fun k => packDigits P.names ℓ fun j => P.tag (j + ℓ * k),
    -- the XORs
    P.xorWords ]

/-- A bound on the number of words in the certificate: the header, the tags and the XORs. -/
def certificateLength (ℓ : ℕ) : ℕ := (6 * P.names ^ 3 + ℓ + 15) + P.steps / ℓ + P.size

variable {P} {ℓ m V : ℕ}

theorem read_honest (S : P.Schedule) (pos : 0 < ℓ) (rest : List ℕ) {i : ℕ} (within : i < P.steps) :
    (Script.read M (bundle (P.parts S ℓ) rest) i).Honest P (i / P.blockLength) := by
  have name {p : ℕ} (lt : p < P.blocks) : p < P.names := lt.trans_le P.blocks_le
  have block := (P.lt_block_iff within).2 within
  have zero := Nat.zero_lt_of_lt (name block)
  simp only [Script.read, bundle, parts, List.foldr_cons, part_succ_join, part_zero_join, List.getD_cons_succ, List.getD_cons_zero,
    length_table]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun p lt => ?rerun, fun p lt => getD_table (name lt), fun j lt => ?tag,
    fun p lt e lt' => lookup_cube (name lt) lt' zero, fun e packet needed => ?recovers⟩ <;> dsimp only
  case rerun => simp [lookup_cube (name block) (name lt) zero]
  case tag =>
    rw [getD_table (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le)), getD_table (Nat.mod_lt _ pos),
      packDigits_digit zero, ite_eq_left (Nat.mod_lt _ pos), Nat.mod_add_div, Nat.mod_eq_of_lt (P.tag_lt j)]
  case recovers =>
    have entry {F z} := lookup_cube (F := F) (c := z) (name block) (P.packet_lt e packet)
    rw [entry zero, entry zero]
    refine (congrArg (P.Recovers _ e _) (List.ext_getElem (length_table ..) fun z _ lt => ?_)).mpr (S.recovers _ e ⟨block, packet, needed⟩)
    simp [table, entry (lt.trans_le (S.small ..).2.1), lt]

theorem lt_of_mem_parts (S : P.Schedule) (pos : 0 < ℓ) (blocks : 0 < P.blocks)
    (large : 2 * (P.base * P.base) + P.steps + P.names ^ ℓ + P.size < V) : ∀ l ∈ P.parts S ℓ, ∀ a ∈ l, a < V := by
  have := P.blocks_le
  have := Nat.le_mul_self P.base
  have : P.names ≤ P.names ^ ℓ := Nat.le_self_pow pos.ne' _
  have : P.blockLength ≤ P.steps := Nat.le_mul_of_pos_left _ blocks
  simp only [parts, List.forall_mem_cons (α := List ℕ)]
  refine ⟨by simp; omega, ?start, ?rerun, ?inbox, ?count, ?terms, ?offset, ?powers, ?tags, ?xors, nofun⟩ <;>
    refine lt_of_mem_table fun j lt => ?_
  case start => exact (P.below.state _).trans (by omega)
  case rerun => dsimp only; split <;> omega
  case inbox => exact (P.length_inbox_le ..).trans_lt (by omega)
  case count => exact (S.small ..).2.1.trans_lt (by omega)
  case terms => exact getD_lt (by omega) (fun e mem => ((S.small ..).2.2 e mem).trans (by omega)) _
  case offset => exact (S.small ..).1.trans_lt (by omega)
  case powers => exact (Nat.pow_le_pow_right (by omega) lt.le).trans_lt (by omega)
  case tags => exact (packDigits_lt (by omega) ℓ _).trans (by omega)
  case xors =>
    obtain ⟨b, fits, tight⟩ := exists_bits (Nat.mul_pos P.below.pos P.below.pos)
    exact (P.xorAt_lt fits ..).trans (by omega)

/-- **The honest certificate**, padded to `m` words. It has an honest script for every step. -/
theorem exists_certificate (pos : 0 < ℓ) (blocks : 0 < P.blocks) (long : P.certificateLength ℓ ≤ m)
    (large : 2 * (P.base * P.base) + P.steps + P.names ^ ℓ + m < V) :
    ∃ y ∈ strings V m, ∀ i < P.steps, (Script.read M y i).Honest P (i / P.blockLength) := by
  obtain ⟨S⟩ := P.nonempty_schedule
  have size : P.size ≤ m := (Nat.le_add_left ..).trans long
  rw [certificateLength] at long
  obtain ⟨padding, length⟩ : ∃ k, (bundle (P.parts S ℓ) (.replicate k 0)).length = m := by
    have : P.names ≤ P.names ^ 3 := Nat.le_self_pow three_ne_zero _
    refine ⟨m - ((P.parts S ℓ).map (·.length + 1)).sum, ?_⟩
    simp [length_bundle, parts, cube, xorWords]
    omega
  exact ⟨_, ⟨length, lt_of_mem_bundle (by omega)
    (List.forall_mem_cons.2 ⟨by simp; omega, lt_of_mem_parts S pos blocks (by omega)⟩)⟩, fun _ => read_honest S pos _⟩

end Computation

end RamLinearTime.Replay
