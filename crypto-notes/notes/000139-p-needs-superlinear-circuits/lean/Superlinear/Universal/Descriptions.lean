import Superlinear.Universal.Simulation
import Superlinear.Sums.InvariantSums
import Superlinear.Gates.Translate

/-! # Spreading a description over the input (Step 4 of Proposition 8.4, and most of Step 5)

The description of a share is too long for the input word of one site. But `2 ^ k` sites need the same description, so
each of them holds one *chunk* of it and reads the rest from the others. This is where it matters that the simulated sum
is repetitive. The *interpreter* gathers the chunks, brings the words of the input to the sites that need them, and runs
the simulator.

The parameters are these.
* The simulated sum has `2 ^ k` sites, each with `2 ^ r` shares of `2 ^ m` gates.
* Its input is an array of `2 ^ (k + r)` words of `d` bits, and its scale has `w` bits.
* A chunk has `chunk` bits. -/

noncomputable section
namespace Superlinear.Universal
open Complexity Finset Translations
set_option synthInstance.maxSize 1024
variable {r k m d w T chunk s : ℕ}

/-- The form in which an invariant sum is simulated. Each share of a site reads the scale and one word of the input. The
map `source`, which says which word, depends on the sum. It is the paper's `B`, but need not be linear. -/
theorem exists_count_of_shares {S : (Word (k + r) → Word d) → ℝ} (h : IsInvariantSum (arrays _ _) w k (s * 2 ^ k) S) :
    ∃ (source : Site r k ≃ Word (k + r)) (Φ : (Word k → Word r × (Fin d ⊕ Fin w) → F2) → ℝ),
      IsArrayCount (arrays _ _) Φ (s + 2) ∧
      ∀ x, S x = ∑ τ : Word w, Φ (fun b j => Sum.elim (x (source (j.1, b))) τ j.2) / 2 ^ num τ := by
  obtain ⟨β, count, s', injective, size, isCount, value⟩ := h
  replace isCount := isCount.mono (Nat.le_of_mul_le_mul_right size (Nat.two_pow_pos k))
  -- The sites of the sum have `2 ^ r` cosets, one for each share.
  obtain ⟨I, _, _, site, cosets⟩ := exists_cosets injective
  have name : Word r ≃ I := Fintype.equivOfCardEq (card_cosets site (by lengths; ring)).symm
  obtain ⟨Φ, isCount, same⟩ := isCount.of_columns (AddEquiv.refl _)
    (column := fun p (j : Word r × (Fin d ⊕ Fin w)) => Sum.elim (p.1 (site (name j.1, 0))) p.2 j.2)
    (assemble := fun D => (fun g i => D (site.symm g).2 (name.symm (site.symm g).1, .inl i), fun i => D 0 (0, .inr i)))
    (by gates) fun p => by simp [← cosets]
  exact ⟨(name.prodCongr (.refl _)).trans site, Φ, isCount, fun x => by simp [value, same, ← cosets]⟩

/-! ## Gathering the chunks -/

/-- A site sees the other sites only relative to itself. So it is also told its own name among the sites with the same
share, and translates their chunks by this name to put them in order. -/
def gatherChunks (X : Site r k → Word k × Word chunk) (b : Word k) : Word chunk := (X (0, b + (X 0).1)).2

theorem gatherChunks_circ : HasCirc (gatherChunks (r := r) (k := k) (chunk := chunk)) (k * (3 * (2 ^ k * chunk))) :=
  ((Circ.translate k (Word chunk)).comp (t := 0)
    (f := fun X : Site r k → Word k × Word chunk => ((X 0).1, fun b => (X (0, b)).2)) (by gates)).mono (by simp)

theorem gatherChunks_eq (chunks : Word r → Word k → Word chunk) (a : Site r k) :
    gatherChunks (fun b => ((b + a).2, chunks (b + a).1 (b + a).2)) = chunks a.1 := by
  funext b
  simp only [gatherChunks, Prod.fst_add, Prod.snd_add, Prod.snd_zero, zero_add, LinearBits.add_add_cancel_right]

/-! ## Moving the words -/

/-- The words of the input, after a permutation network on the sites. Every site has a single place. -/
def moveWords (direction : Fin T → Site r k × Word 0) (control : Site r k → Word T) (word : Site r k → Word d)
    (a : Site r k) : Word d := fetch direction (fun a _ => control a) (fun a _ => word a) a 0

/-- Beneš's network permutes the words in any way. -/
theorem exists_word_network (r k d : ℕ) : ∃ direction : Fin (2 * (r + k)) → Site r k × Word 0,
    ∀ π : Equiv.Perm (Site r k), ∃ control, ∀ word a, moveWords (d := d) direction control word a = word (π a) := by
  obtain ⟨direction, network⟩ :=
    permutation_network (AddEquiv.refl (Site r k × Word 0)) (T := 2 * (r + k)) (by lengths)
  refine ⟨direction, fun π => ?_⟩
  obtain ⟨control, routes⟩ := network π 0
  exact ⟨control, fun word a => congrArg (word ∘ Prod.fst) (congrFun routes (a, 0))⟩

/-! ## The interpreter -/

/-- What one site holds of one sum: its own name, a chunk of the description of its share, and the control bits that
move the words. -/
abbrev Entry (k r chunk : ℕ) : Type := (Word k × Word chunk) × Word (2 * (r + k))

section
variable (U : (Site r k → (Fin d ⊕ Fin w → F2) × Description m T) → ℝ)
  (direction : Fin (2 * (r + k)) → Site r k × Word 0)

/-- The interpreter runs the simulator `U` on the moved words, the scale and the gathered descriptions. -/
def interpreter (word : Site r k → Word d) (entry : Site r k → Entry k r chunk) (τ : Word w) : ℝ :=
  U fun a => (Sum.elim (moveWords direction (fun a => (entry a).2) word a) τ,
    recode (Description m T) (gatherChunks fun b => (entry (b + a)).1))

/-- The interpreter is an array count. The terms of its size are for simulating, moving, gathering and handing over. -/
theorem isArrayCount_interpreter (isCount : IsArrayCount (arrays _ _) U s) :
    IsArrayCount ((arrays (Site r k) (Word d × Entry k r chunk)).prod (common _ (Word w)))
      (fun x => interpreter U direction (fun a => (x.1 a).1) (fun a => (x.1 a).2) x.2)
      (s + (2 * (r + k) + 1) * (6 * d + 2) + 3 * k * (2 ^ k * chunk) + 4 * (d + w + len (Description m T) + 1)) := by
  let A := (arrays (Site r k) (Word d × Entry k r chunk)).prod (common _ (Word w))
  have moved := isArrayMap_fetch A direction (control := fun x _ => (x.1 0).2.2) (item := fun x _ => (x.1 0).1)
    (by gates) (by gates)
  have prepared := moved.step (t := k * (3 * (2 ^ k * chunk)))
    (g := fun (((X, τ), words) : ((Site r k → Word d × Entry k r chunk) × Word w) × (Site r k → Word 0 → Word d)) =>
      (Sum.elim (words 0 0) τ, recode (Description m T) (gatherChunks fun b => (X b).2.1)))
    (by gates [gatherChunks_circ (r := r) (k := k) (chunk := chunk)])
  refine ((prepared.use (isCount.comp (Circ.snd Circ.id) fun _ _ => rfl)).congr fun x => ?_).mono ?_
  · simp only [interpreter, moveWords, A, prod_act, arrays_act, common_act, zero_add]
  · lengths
    simp only [pow_zero]
    linarith [Nat.zero_le (2 ^ (m + 5) * T), Nat.zero_le (2 ^ (m + 2))]

end

/-- The conditions on the parameters of the interpreter. -/
structure HasRoom (k r m d w chunk : ℕ) : Prop where
  /-- A share has slots for a word and the scale. -/
  input : d + w + 2 < 2 ^ m
  /-- The chunks of `2 ^ k` sites hold a description. -/
  description : 2 ^ m * (32 * depth k r m + 64) ≤ 2 ^ k * chunk

theorem HasRoom.len_description (room : HasRoom k r m d w chunk) :
    len (Description m (depth k r m)) ≤ 2 ^ k * chunk := by
  lengths
  simp only [pow_add]
  linarith [room.description]

/-- Gathering the chunks takes `3 * k` gates for each of their bits, and all the rest takes at most 20. -/
theorem HasRoom.interpreter_size (room : HasRoom k r m d w chunk) :
    (depth k r m + 3) * (200 * 2 ^ m) + (2 * (r + k) + 1) * (6 * d + 2) + 3 * k * (2 ^ k * chunk) +
      4 * (d + w + len (Description m (depth k r m)) + 1) ≤ (3 * k + 20) * (2 ^ k * chunk) := by
  have input := room.input
  have moving : (2 * (r + k) + 1) * (6 * d + 2) ≤ 2 * depth k r m * (6 * 2 ^ m) :=
    Nat.mul_le_mul (by unfold depth; omega) (by omega)
  linarith [room.description, room.len_description, Nat.zero_le (depth k r m * 2 ^ m)]

/-- **Steps 4 and 5, for a single sum.** One array count serves as the partition function of any small invariant sum, if
it is given suitable entries. -/
theorem exists_interpreter (room : HasRoom k r m d w chunk) :
    ∃ count : (Site r k → Word d × Entry k r chunk) × Word w → ℝ,
      IsArrayCount ((arrays _ _).prod (common _ _)) count ((3 * k + 20) * (2 ^ k * chunk)) ∧
      ∀ S, IsInvariantSum (arrays (Word (k + r)) (Word d)) w k (2 ^ (r + m) * 2 ^ k) S →
        ∃ entry : Site r k → Entry k r chunk,
          ∀ x, S x = ∑ τ, count (fun a => (x (joinSites k r a), entry a), τ) / 2 ^ num τ := by
  have input := room.input
  obtain ⟨U, isCount, simulates⟩ := exists_simulator k r m (Fin d ⊕ Fin w) (by lengths; omega)
  obtain ⟨direction, network⟩ := exists_word_network r k d
  refine ⟨_, (isArrayCount_interpreter U direction isCount).mono room.interpreter_size, fun S isSum => ?_⟩
  -- Describe the shares of the sum, and set the switches so that each share gets its word.
  obtain ⟨source, Φ, count, value⟩ := exists_count_of_shares isSum
  obtain ⟨description, simulated⟩ := simulates Φ _ count (by have : 2 ^ m ≤ 2 ^ (r + m) := two_pow_le; omega)
  obtain ⟨control, moves⟩ := network (source.trans (joinSites k r).toEquiv.symm)
  have arrives (a : Site r k) : joinSites k r (source.trans (joinSites k r).toEquiv.symm a) = source a :=
    (joinSites k r).toEquiv.apply_symm_apply _
  -- Cut each description into chunks.
  obtain ⟨chunks, complete⟩ : ∃ chunks : Word r → Word k → Word chunk,
      ∀ share, recode (Description m (depth k r m)) (chunks share) = description share :=
    ⟨fun share => recode _ (description share), fun _ =>
      recode_recode (room.len_description.trans_eq (by lengths)) _⟩
  refine ⟨fun a => ((a.2, chunks a.1 a.2), control a), fun x => ?_⟩
  simp only [value, interpreter, moves, arrives, gatherChunks_eq, complete, simulated]

end Superlinear.Universal
