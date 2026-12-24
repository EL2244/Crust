import ShannonKEM.Quantum.Simulation.HashQuery.AnswerCircuit
import ShannonKEM.Quantum.Simulation.HashQuery.Entries
/-!
# Answering a hash query with one look-up

A run computes a short address from the query (`Addresses`), looks it up in a table that is the same for
all runs (`Entries`), and computes the answer from the query, the entry and its own random function
(`Answer`, `AnswerCircuit`). The same look-up fetches a frozen block, recognizes the point of any of a
million challenges, and finds a pre-key among theirs.

This file puts the table together, and shows that the answers are those of the game.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {L : QuantumLevel} {S : ℕ} (seed : Seed) (xs : Fin S → L.params.Point) (x₀ : L.params.Point)
  (H₀ : L.params.Hash) (focus : Focus S)

/-- The addresses and the table for the constants of a solver. -/
structure IsTable (address : Bits L.params.HashInput → Bits (Fin 43))
    (table : Bits (Fin 43) → Bits Entry) : Prop where
  circuit {Ω : Type} (R : Ω → RandomFunction) {K : Set (Item Ω)} :
    HasConstants K → Makes R K 17000 1350 fun _ => address
  block {q} : IsBlock seed x₀ H₀ q → address q = digits (blockAddress q)
  unique {q q₀} : IsBlock seed x₀ H₀ q₀ → address q = address q₀ → q = q₀
  stored {q} : IsBlock seed x₀ H₀ q → table (address q) = blockEntry (H₀ q)
  /-- Besides the frozen blocks, there are two entries for each challenge. -/
  support : ∃ dictionary : Fin S ⊕ Fin S → Bits (Fin 43),
    ∀ a, table a ≠ 0 → (∃ q, IsBlock seed x₀ H₀ q ∧ address q = a) ∨ ∃ i, dictionary i = a
  /-- The answer consists of the run's hash value and the flags of the stage. -/
  correct (X : L.params.Implementation) {st : L.params.Stage S}
    (keys : ∀ s, st.preKey s = slice (coins H₀ seed (xs s)) 0)
    (salts : ∀ s, saltOf (st.challenge s) = xs s ∘ inl) {u : ℕ} (split : Fin u ⊕ Fin L.params.m ≃ Fin 1088)
    (hash final pads q) : answer split seed xs focus hash final pads q (table (address q)) =
      (if useOf q = 20 then final q else changeTags split seed (freeze seed xs x₀ H₀ hash) pads q) ⧺
        fun i => truth (st.flags X focus i .hash q)

theorem raises_iff (X : L.params.Implementation) {st : L.params.Stage S}
    (salts : ∀ s, saltOf (st.challenge s) = xs s ∘ inl) {q : Bits L.params.HashInput} {E : Bits Entry}
    (marks : ∀ i ≠ 2, (useOf q = 20 ∧ seedOf q = fun k => E (keyPlace k)) ∧ E (inr i) = 1 ↔
      (useOf q = 20 ∧ ∃ s, seedOf q = st.preKey s) ∧ flagOf st.preKey (seedOf q) focus = some i) (i) :
    Raises xs focus q E i ↔ st.flags X focus i .hash q := by
  have first := marks 0 (by decide)
  have second := marks 1 (by decide)
  clear marks
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · refine first.trans ?_
    cases focus <;> simp [Stage.flags, Stage.usesPreKey, flagOf, -Matrix.cons_val]
    exact fun key _ => ⟨_, key⟩
  · refine second.trans ?_
    cases focus <;> simp +contextual [Stage.flags, Stage.usesPreKey, flagOf, -Matrix.cons_val]
  · cases focus <;>
      simp [Raises, Stage.flags, Stage.usesSalt, salts, Matrix.cons_val_two, -Matrix.cons_val]

/-- **There is such a table**, for any constants. -/
theorem exists_table (sizes : Sizes L.params) (few : S ≤ 2 ^ 20) (seed) (xs : Fin S → L.params.Point)
    (x₀ H₀ focus) : ∃ address table, IsTable seed xs x₀ H₀ focus address table := by
  obtain ⟨keys, hkeys⟩ : ∃ keys : Fin S → Seed, ∀ s, slice (coins H₀ seed (xs s)) 0 = keys s :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨print, apart, circuit⟩ := exists_fingerprint sizes (by count_positions) (Sum.map xs keys)
  let place := addressOf seed x₀ H₀ print
  let dictionary (i) := printAddress (print (Sum.map xs keys i))
  obtain ⟨table, htable⟩ : ∃ table : _ → Bits Entry, ∀ a, table a =
      if h : ∃ q, IsBlock seed x₀ H₀ q ∧ place q = a then blockEntry (H₀ h.choose)
      else if h : ∃ i, dictionary i = a then entryOf seed H₀ keys focus (Sum.map xs keys h.choose)
      else 0 := ⟨_, fun _ => rfl⟩
  have block {q} (h : IsBlock seed x₀ H₀ q) : place q = digits (blockAddress q) :=
    ite_eq_left (h.inStreams sizes)
  have unique {q q₀} (h : IsBlock seed x₀ H₀ q₀) (same : addressOf seed x₀ H₀ print q = place q₀) :
      q = q₀ := by
    rw [block h, addressOf] at same
    split_ifs at same with inside
    · exact inside.eq_of_blockAddress (h.inStreams sizes) same
    · exact ((h.inStreams sizes).ne_printAddress _ same.symm).elim
  have stored {q} (h : IsBlock seed x₀ H₀ q) : table (place q) = blockEntry (H₀ q) := by
    have found : ∃ q', IsBlock seed x₀ H₀ q' ∧ place q' = place q := ⟨q, h, rfl⟩
    rw [htable, dite_eq_left found, unique h found.choose_spec.2]
  have serves {q} (free : ¬ IsBlock seed x₀ H₀ q) : Serves seed xs H₀ keys focus q (table (place q)) := by
    rw [htable, dite_eq_right fun ⟨_, h, same⟩ => free (unique h same.symm ▸ h)]
    refine ⟨by split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl], fun use i subject => ?_⟩
    have here : dictionary i = place q :=
      (congrArg (printAddress ∘ print) subject).trans (ite_eq_right fun h => free (InStreams.isBlock h use)).symm
    have found : ∃ i, dictionary i = place q := ⟨i, here⟩
    rw [dite_eq_left found, apart _ i (printAddress_injective (found.choose_spec.trans here.symm))]
  refine ⟨place, table, fun R K constants => (makes_addressOf sizes constants (circuit R K)).le (by omega),
    block, unique, stored, ⟨dictionary, fun a used => by_contra fun none =>
      used (by rw [htable, dite_eq_right (not_or.1 none).1, dite_eq_right (not_or.1 none).2])⟩, ?_⟩
  intro X st same salts u split hash final pads q
  obtain rfl : st.preKey = keys := funext fun s => (same s).trans (hkeys s)
  rw [answer]
  by_cases frozen : IsBlock seed x₀ H₀ q
  · obtain ⟨use, tag⟩ := frozen.ordinary
    refine congrArg₂ Sum.elim ?_
      (funext fun i => truth_congr (raises_iff xs focus X salts (by simp only [use, false_and]; simp) i))
    rw [stored frozen, value, ite_eq_left (by simp [blockEntry]), ite_eq_right use, changeTags, ite_eq_right tag]
    exact funext fun o => (ite_eq_left (frozen.imp_right .inl)).symm
  · exact congrArg₂ Sum.elim ((serves frozen).value_eq sizes frozen ..)
      (funext fun i => truth_congr (raises_iff xs focus X salts (fun _ => (serves frozen).flag_iff) i))

end ShannonKEM.KEM.Simulation.HashQuery
