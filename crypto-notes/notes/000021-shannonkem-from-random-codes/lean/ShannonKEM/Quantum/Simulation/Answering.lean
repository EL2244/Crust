import ShannonKEM.Quantum.Simulation.Copies
import ShannonKEM.Quantum.Simulation.Entries
import ShannonKEM.Quantum.Simulation.RunTerms
/-!
# Three ways to fetch an entry

A classical query reads its entry from a memory. In superposition, the runs of a batch get the common
blocks from one shared network, and add their own terms. A run that is alone has the whole table wired
into a circuit of its own.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.Advice
open Classical Sum Function Params HashQuery
variable {Ω B Block κ : Type} {L : QuantumLevel} {S n c g d : ℕ} {R : Ω → RandomFunction}
  (C : Advice L S)

section
variable {K K₀ : Set (Item Ω)} {reply : Ω → Bits L.params.HashInput → Bits Entry → Bits κ}

/-- **Classical queries.** -/
theorem evaluates_reply (constants : HasConstants K) {E : Ω → Address → Bits Entry} (memory : tableOf E ∈ K)
    (circuit : Evaluates R K 420000 fun ω z => reply ω (z ∘ inl) (z ∘ inr)) :
    Evaluates R K 550000 fun ω q => reply ω q (E ω (C.address q)) := fun _ sub _ hq =>
  ((circuit.more sub).apply (hq.append (((evaluates_table memory).more sub).apply
    ((C.isTable.circuit R constants).circuit sub hq)))).le (by count_positions)

/-- **A run that is alone** first answers as if no block were stored, and then adds the difference. This
saves writing a block on qubits, which would cost several times as much. -/
theorem answers_alone [Fintype κ] [Nonempty κ] (fits : Fits L n) (few : S ≤ 2 ^ 20)
    (short : Fintype.card κ ≤ 1100) (h : Prepares R K₀ c K) (constants : HasConstants K)
    {Δ : Ω → Changes L.params} (memory : tableOf (fun ω => C.entry (Δ ω)) ∈ K)
    (replies : ∀ K', K ⊆ K' → Replies R K' g d 420000 fun ω z => reply ω (z ∘ inl) (z ∘ inr)) :
    ∃ K', K ⊆ K' ∧ Prepares R K₀ (c + 2 ^ 60) K' ∧
      CanAdd R K' (1231400 * (n + 8) + 2130 * S + g + 96000) (d + 23240)
        fun ω q => reply ω q (C.entry (Δ ω) (C.address q)) := by
  have costs := fits.costs
  obtain ⟨groups, room, member⟩ := C.exists_groups fits
  obtain ⟨D, small, outside⟩ := C.exists_support fits
  obtain ⟨dictionary, support⟩ := C.isTable.support
  have circuit := (replies K fun _ => id).circuit
  let difference (ω) :=
    C.override C.Has (fun q => reply ω q 0 + reply ω q (C.entry (Δ ω) (C.address q))) fun _ => 0
  obtain ⟨K', sub, wires, -, h⟩ := h.entries (T := difference)
    (C.known_override (fun q _ => ((circuit.apply (.const (q ⧺ 0))).add
      ((C.evaluates_reply constants memory circuit).apply (.const q))).le (by omega))
      fun _ => (Known.const 0).le (by omega))
    (fun _ a ha => C.override_other (outside a ha).1 ..) (by omega)
  replace constants : HasConstants K' := fun b => sub (constants b)
  have entries := CanWrite.table (R := R) (n := (S + 3) / 4) constants (Finset.univ.image dictionary)
    (Finset.card_image_le.trans (by rw [Finset.card_univ]; count_positions)) (by omega)
    (by count_positions) (C.override C.Has (fun _ => 0) C.table)
  replace entries := entries.congr le_rfl le_rfl (F' := fun _ => C.override C.Has (fun _ => 0) C.table)
    fun _ a k => by
      by_cases listed : a ∈ Finset.univ.image dictionary
      · rw [truth_pos listed, one_mul]
      rw [truth_neg listed, zero_mul, override]
      split_ifs with block
      · rfl
      exact (congrFun (by_contra fun nonzero => (support a nonzero).elim block
        fun ⟨i, same⟩ => listed (Finset.mem_image.2 ⟨i, Finset.mem_univ _, same⟩)) k).symm
  have blocks := (CanAdd.table (R := R) (T := fun ω a => difference ω fun i => a (groupAndPlace.symm i))
    (by simp [short]) (by omega) constants groups room (fun _ => wires _) fun ω a other =>
      C.override_other (fun q has same => other (by
        simpa only [same, Equiv.symm_apply_apply, comp_def] using member q has)) ..).within
    groupAndPlace groupAndPlace.injective
  have first := (entries.within (inr : _ → L.params.HashInput ⊕ _) inr_injective).thenAdd
    (CanAdd.within (replies K' sub).gadget (Sum.map inl id) (inl_injective.sumMap injective_id))
  have address : CanWrite R K' 34000 1350 fun _ => C.address :=
    (C.isTable.circuit R constants).gadget.imp fun _ => And.imp_left (Gadget.mono · (by norm_num) le_rfl)
  refine ⟨K', sub, h, (address.thenAdd (first.add (blocks.within inr inr_injective))).congr (by omega)
    (by omega) fun ω q => ?_⟩
  simp only [comp_def, Sum.map_inl, Sum.map_inr, elim_inl, elim_inr, id, Equiv.apply_symm_apply, difference,
    C.override_address fun _ => id]
  split_ifs with has
  · rw [← add_assoc, ZModModule.add_self, zero_add]
  · rw [add_zero, entry, C.override_address fun _ => Or.inl, ite_eq_right fun row => has (.inl row)]

end

/-- **The runs of a batch.** The table holds the common blocks and the extra bits. -/
theorem answers_together {u width w y g' d' ω μ chunks share : ℕ} {changes : Bits B → Changes L.params}
    {cell : B → Block × Fin width} (T : RunTerm changes cell w y g' d') (fits : Fits L n) (few : S ≤ 2 ^ 20)
    (sizes : 0 < ω ∧ ω ≤ 27 ∧ μ ≤ 30 ∧ chunks ≤ 2 ^ 30 ∧ 1092 + y ≤ 1500)
    (room : (n + 8) * 16384 + 2 * S < chunks * (2 ^ μ - 2 ^ ω))
    (shared : sharedGates 43 (1092 + y) ω μ chunks ≤ 2 ^ ω * share)
    {K K₀ : Set (Item (OneRun (B ⊕ Block × Fin w)))} (h : Prepares Prod.fst K₀ c K)
    (constants : HasConstants K) (given : bitsOf OneRun.input ⊆ K) (confined : ∀ x, Confined (changes x))
    (known : ∀ i r, KnownBit Prod.fst K (2 ^ 20) fun run => changes (OneRun.input run ∘ inl) i r)
    {split : Fin u ⊕ Fin L.params.m ≃ Fin 1088} {hash final : OneRun _ → L.params.Hash}
    {pads : OneRun _ → Pads L.params u} {Θ : OneRun _ → Fin width → Bits (Fin w)}
    (drawn : ∀ χ, bitsOf (Θ · χ) ⊆ K)
    (replies : ∀ K', K ⊆ K' → Replies Prod.fst K' g d 420000 fun run z =>
      C.reply split (hash run) (final run) (pads run) (z ∘ inl) (z ∘ inr)) :
    ∃ K', K ⊆ K' ∧ Prepares Prod.fst K₀ (c + 2 ^ 60) K' ∧
      CanAddTogether (2 ^ ω) K' (share + g + g' + 34000) (d + d' + 9050) fun run q =>
        C.reply split (hash run) (final run) (pads run) q
          (C.entry (changes (recombined cell (Θ run) run.input)) (C.address q)) := by
  have costs := fits.costs
  have length : Fintype.card (Entry ⊕ T.Extra) = 1092 + y := by rw [Fintype.card_sum, T.length]; simp
  obtain ⟨D, small, outside⟩ := C.exists_support fits
  let table (x : Bits (B ⊕ Block × Fin w)) (a : Address) := C.entry (changes (x ∘ inl)) a ⧺
    C.override (IsRowInput C.seed) (fun q => T.extra x (rowNumber q) (blockNumber q)) (fun _ => 0) a
  have support (x a) (ha : a ∉ D) : table x a = 0 := by
    simp only [table, (outside a ha).2, C.override_other fun q row => (outside a ha).1 q (.inl row)]
    exact funext (by rintro (_ | _) <;> rfl)
  obtain ⟨K', sub, wires, -, h⟩ := h.entries (T := fun run => table (OneRun.input run))
    (fun a => ((C.known_entry known a).append (C.known_override (p := IsRowInput C.seed)
      (new := fun run q => T.extra (OneRun.input run) (rowNumber q) (blockNumber q))
      (fun _ _ => T.known _ _ (.given given)) (fun _ => (Known.const 0).le (by omega)) a)).le (by omega))
    (fun _ => support _) (by omega)
  replace constants : HasConstants K' := fun b => sub (constants b)
  have address : CanWrite Prod.fst K' 34000 1350 fun _ => C.address :=
    (C.isTable.circuit _ constants).gadget.imp fun _ => And.imp_left (Gadget.mono · (by norm_num) le_rfl)
  have term := T.gadget Prod.fst constants (fun χ _ hi => sub (drawn χ hi)) fun _ hi => sub (given hi)
  have finish := (CanAdd.within (replies K' sub).gadget (Sum.map id inl)
    (injective_id.sumMap inl_injective)).add
    (term.padded.within (fun i => inr (inr i)) (inr_injective.comp inr_injective))
  refine ⟨K', sub, h, (address.thenShare finish constants table wires length sizes D (by omega) support
    shared).congr (by omega) (by omega) fun run q => ?_⟩
  have sum : addToRows 0 C.seed (changes (recombined cell (Θ run) run.input)) q =
      addToRows 0 C.seed (changes (run.input ∘ inl)) q +
        T.term (Θ run) run.input (table run.input (C.address q) ∘ inr) := by
    simp only [table, Sum.elim_comp_inr, C.override_address fun _ => Or.inl]
    split_ifs with row
    · exact funext fun o => by rw [Pi.add_apply, row.change, row.change, T.correct _ _ _ _ _ row.2.2]
    · rw [(confined _).no_change row, (confined _).no_change row, T.idle, add_zero]
  simp only [table, comp_def, Sum.map_inl, Sum.map_inr, elim_inl, elim_inr, id,
    C.reply_entry _ _ _ _ (confined _), sum]
  funext o
  cases o <;> simp only [Pi.add_apply, elim_inl, elim_inr, Pi.zero_apply, add_zero, add_assoc]

end ShannonKEM.KEM.Simulation.Advice
