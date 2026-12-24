import AverageThreeSum.Cost.Lists
import AverageThreeSum.Models.Legible
import MerklePuzzles.Models.Solvable

/-!
# Calling the solver

The solver reads and writes bits. A reduction writes out the solver's input, runs it, and decodes its answer.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

attribute [local instance low] Written.same

/-! ## Lists of unknown length -/

section
variable {J : Type} {l t : ℕ}

/-- Continue a list by empty places. -/
private def padded (t : ℕ) (list : Fin l → Option J) (i : Fin t) : Option J :=
  if h : i.val < l then list ⟨i, h⟩ else none

private theorem entries_padded (le : l ≤ t) (list : Fin l → Option J) : entries (padded t list) = entries list :=
  Set.ext fun _ => ⟨fun ⟨_, entry⟩ => let ⟨_, entry⟩ := Option.dite_none_right_eq_some.1 entry; ⟨_, entry⟩,
    fun ⟨i, entry⟩ => ⟨i.castLE le, (dite_eq_left i.2).trans entry⟩⟩

/-- An empty place is written as zeros, so this does not change the array that holds the list's bits. -/
private theorem ofBits_padded [MerklePuzzles.Written J] (le : l ≤ t) (list : Fin l → Option J) :
    Words.ofBits (MerklePuzzles.wires (padded t list)) = Words.ofBits (MerklePuzzles.wires list) := by
  have bits {m : ℕ} (s : BitString m) (i : ℕ) : Words.ofBits s i = (bitAt s i).toNat := by
    rw [bitAt, apply_dite Bool.toNat]
    rfl
  funext i
  simp only [bits, bitAt_array, padded]
  split_ifs
  exacts [rfl, by rw [bitAt_none], by omega, rfl]

end

variable [Scale] [Model] {J X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)]
  [∀ N, Written (Y N)] [∀ N, Stored (J N)] [∀ N, Written (J N)] {m : ℕ → ℕ} {a s : ℝ}

/-! ## Decoding an answer -/

/-- A short answer can be read back from its bits, by a local map that is defined on all strings. -/
class Decodable (Y : ℕ → Type) [∀ N, Stored (Y N)] [∀ N, Written (Y N)] : Prop where
  legible : Legible Y 0
  decode : ∃ decode : ∀ N, BitString (Written.length (Y N)) → Y N, Local decode ∧ ∀ N y, decode N (wires y) = y

/-- If the answers are numbered, read the number and force it into range. -/
theorem Decodable.of_index [∀ N, Numbered (Y N)] [Index Y] [∀ N, Inhabited (Y N)] (legible : Legible Y 0) :
    Decodable Y := by
  obtain ⟨read, _, right⟩ : ∃ read : ∀ N, BitString (Written.length (Y N)) → ℕ, Local read ∧
      ∀ N (y : Y N), read N (wires y) = (number y).val :=
    let ⟨F, lazy, spec⟩ := legible.readable.read.toNumber.fin_val
    ⟨fun N s => F N (word s) 0, ⟨_, Lazy.index.branch (lazy.read (.const 0)) (.const 0), fun _ _ => rfl⟩,
      fun N y => congrFun (spec N ⟨y⟩) 0⟩
  exact ⟨legible, fun N s => number.symm ⟨read N s % count (Y N), Nat.mod_lt _ (number (default : Y N)).pos⟩,
    by locality, fun N y => by simp [right, Nat.mod_eq_of_lt]⟩

instance : Decodable fun _ => Bool := .of_index .infer

instance Decodable.tuple [param : Param m] (k : ℕ) : Decodable fun N => Option (Fin k → Fin (m N)) :=
  let ⟨_, _⟩ := param.poly
  .of_index .infer

instance [Param m] : Decodable fun N => Option (Triple (m N)) := by
  obtain ⟨decode, _, right⟩ := (Decodable.tuple (m := m) 3).decode
  refine ⟨.infer, fun N (s : BitString (Written.length (Option (Fin 3 → Fin (m N))))) =>
    (decode N s).bind fun I => if h : I 0 < I 1 ∧ I 1 < I 2 then some ⟨I, h⟩ else none, ?_, ?_⟩
  · show Local (X := fun N => BitString (Written.length (Option (Fin 3 → Fin (m N))))) _
    locality
  · rintro N (_ | I)
    · exact congrArg (Option.bind · _) (right N none)
    · exact (congrArg (Option.bind · _) (right N (some I.val))).trans (dite_eq_left I.2)

/-! ## Calls -/

/-- The algorithm `A`, which reads and writes bits, can be called at the cost `N ^ (a + o(1))`, if that suffices to
write its input. -/
structure Callable (a : ℝ) (A : ∀ N, X N → Law (Y N)) : Prop where
  output : ∃ t, KnownLength t a ∧ ∀ᶠ N in atTop, X N → Written.length (Y N) ≤ t N
  realized : KnownLength (fun N => Written.length (X N)) a → Realized a A

private theorem samples_wires {A : ∀ N, X N → Law (Y N)}
    (h : KnownLength (fun N => Written.length (X N)) a → Realized a A) (input : Legible X a) (output : Legible Y a) :
    Samples a fun N x => (A N x).map wires :=
  have writing := input.readable.write.fast input.sized input.readable.known.sized
  (h input.readable.known).samples writing output.readable.known

theorem Callable.samples {A : ∀ N, X N → Law (Y N)} (h : Callable a A) [Legible X s] [output : Decodable Y]
    (le : s ≤ a := by exponents) : Samples a A := by
  obtain ⟨legible, decode, decoding, right⟩ := output
  have input : Legible X a := .infer le
  have output : Legible Y a := .infer input.sized.nonneg
  have bits := samples_wires h.realized input output
  refine (bits.step (hZ := output.sized) (fun N _ => decode N) (decoding.comp Local.id.snd) le_rfl).of_eq fun N x => ?_
  simp only [Law.map_map, right, Law.map_id]

theorem Callable.prints {A : ∀ N, X N → Law (Option (J N))} (h : Callable a A) [Legible X s]
    [output : Decodable fun N => Option (J N)] (le : s ≤ a := by exponents) :
    Prints a fun N x => (A N x).map fun answer => {j | answer = some j} := by
  have := output.legible.sized
  have := (h.samples le).nonneg
  exact ⟨fun _ => 1, _, inferInstance, .infer, (h.samples le).step fun _ _ answer (_ : Fin 1) => answer,
    fun N x => by simp [entries]⟩

/-- The length of the list need not be known, since the cost bounds it. -/
theorem Callable.printsList {length : ℕ → ℕ} {A : ∀ N, X N → Law (Fin (length N) → Option (J N))} (h : Callable a A)
    [Legible X s] [output : Decodable fun N => Option (J N)] (le : s ≤ a := by exponents) :
    Prints a fun N x => (A N x).map entries := by
  obtain ⟨t, param, grows, longer⟩ : ∃ t, Param t ∧ Grows t a ∧ ∀ N, X N → length N ≤ t N := by
    obtain ⟨t, known, bound⟩ := h.output
    obtain ⟨N₀, bound⟩ := eventually_atTop.1 bound
    have := known.param
    have := known.grows
    have := known.grows.nonneg
    refine ⟨fun N => (Finset.range N₀).sup length + t N, inferInstance, .infer, fun N x => ?_⟩
    rcases lt_or_ge N N₀ with early | late
    · exact le_add_right (Finset.le_sup (Finset.mem_range.2 early))
    · exact le_add_left ((Nat.le_mul_of_pos_right _ (Nat.add_pos_left one_pos _)).trans (bound N late x))
  have realized (input : KnownLength (fun N => Written.length (X N)) a) :
      Realized a fun N x => (A N x).map (padded (t N)) := by
    obtain ⟨r, F, coins, runs, same⟩ := h.realized input
    exact ⟨r, F, coins, runs, same.mono fun N same x =>
      (same x).trans ((A N x).map_congr fun list => (ofBits_padded (longer N x) list).symm)⟩
  obtain ⟨legible, decode, _, right⟩ := output
  have := legible.sized
  have : Param fun N => Written.length (Option (J N)) := legible.readable.known.param
  have : Param fun N => Written.length (Fin (t N) → Option (J N)) :=
    .of_eq (fun N => t N * Written.length (Option (J N))) fun _ => rfl
  have decoded := (samples_wires realized (.infer le) .infer).step fun N _ s (i : Fin (t N)) =>
    decode N fun k => bitAt s (Written.length (Option (J N)) * i.val + k.val)
  refine ⟨t, _, param, grows, decoded, fun N x => ?_⟩
  simp only [Law.map_map]
  refine Law.map_congr _ fun list => (congrArg entries (funext fun i => ?_)).trans (entries_padded (longer N x) list)
  exact (congrArg (decode N) (funext (bitAt_entry (padded (t N) list) i))).trans (right N _)

end AverageThreeSum
