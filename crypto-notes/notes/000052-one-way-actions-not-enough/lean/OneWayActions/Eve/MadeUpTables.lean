import OneWayActions.Votes.Arrays

/-!
# The table that Eve's program makes up

The program sees Eve's history, and the hashes of the encodings in it. That is enough to build the array of the history: the
table for the quotient that has the true strings where Eve knows them, and fresh ones elsewhere. An algorithm notices the
entries that Eve lacks only if it *touches* one of them. This is the first half of step (1) in the proof of Lemma 5.5.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

variable {H : Hashing} {α : Type}

/-- The hashes of the positions that the strings stand for. -/
def hashes (F : Table H.Query) (π : H.Position → H.Position) : H.Decoded := fun y => (decode F y).map π

/-- The lookups, which are made in the quotient by `π`, ask for the entry `i` of the real table or invert its encoding. -/
def Touches (lookups : List (Lookup H.Query)) (F : Table H.Query) (π : H.Position → H.Position) (i : H.Query) : Prop :=
  .read (i.map π) ∈ lookups ∨ IsEncoding i ∧ .invert (F i) ∈ lookups

/-- Hashing keeps lengths, so it does not lead into or out of an arena. -/
theorem IsArena.map_mem_iff {V : Finset H.Query} {q : ℕ} (arena : IsArena V q) {π : H.Position → H.Position}
    (length : ∀ z, H.length (π z) = H.length z) (i : H.Query) : i.map π ∈ V ↔ i ∈ V := by
  obtain z | w := i
  · exact ⟨fun mem => arena.encode_mem z ((length z).ge.trans (arena.size_le _ mem)),
      fun mem => arena.encode_mem _ ((length z).trans_le (arena.size_le _ mem))⟩
  · rfl

namespace History
variable (h : H.History) (V : Finset H.Query)

/-- The history, with the hashes `a` of its strings, shows that an entry of the quotient holds the string `y`. -/
def Shows (a : H.Decoded) : H.Query → List Bool → Prop
  | .encode u, y => y ∈ h.strings ∧ a y = some u
  | .vote w, y => ∃ answer, (.vote w, answer) ∈ h ∧ answer.string = y

/-- The table `G`, overwritten with what the history shows. -/
def fill (a : H.Decoded) (G : Table H.Query) : Table H.Query :=
  fun u => if shown : ∃ y, u ∈ V ∧ h.Shows a u y then shown.choose else G u

variable {h V} {h' : H.History} {F F₀ G : Table H.Query} {π : H.Position → H.Position} {q Q B K : ℕ}

/-- Only the hashes of the strings in the history matter. -/
theorem fill_congr {a a' : H.Decoded} (same : ∀ y ∈ h.strings, a y = a' y) : h.fill V a = h.fill V a' := by
  have shows : h.Shows a = h.Shows a' := by
    ext (u | w) y
    · exact and_congr_right fun mem => by rw [same y mem]
    · rfl
  unfold fill
  rw [shows]

/-- With the true hashes, the history shows exactly its known entries, each at its place in the quotient. -/
theorem shows_iff (proper : F.Proper) (agrees : Agrees (oracle F) h) {u : H.Query} {y : List Bool} :
    h.Shows (hashes F π) u y ↔ ∃ i ∈ h.known F, i.map π = u ∧ F i = y := by
  have recorded {w : H.Ballot} {a : Answer} (mem : (.vote w, a) ∈ h) : F (.vote w) = a.string :=
    (string_oracle F _).symm.trans (congrArg Answer.string (agrees (.vote w, a) mem))
  constructor
  · obtain u | w := u
    · rintro ⟨seen, hash⟩
      obtain ⟨z, position, rfl⟩ := Option.map_eq_some_iff.1 hash
      obtain rfl := eq_of_decode_eq_some position
      exact ⟨.encode z, seen, rfl, rfl⟩
    · rintro ⟨a, mem, rfl⟩
      exact ⟨.vote w, ⟨a, mem⟩, rfl, recorded mem⟩
  · rintro ⟨z | w, known, rfl, rfl⟩
    · exact ⟨known, congrArg (Option.map π) ((decode_eq_some proper).2 rfl)⟩
    · obtain ⟨a, mem⟩ := known
      exact ⟨a, mem, (recorded mem).symm⟩

/-- **The program can build the array,** although it sees only hashes. -/
theorem fill_eq_array (proper : F.Proper) (agrees : Agrees (oracle F) h) (arena : IsArena V q)
    (length : ∀ z, H.length (π z) = H.length z) (inj : Set.InjOn (Query.map π) (h.known F)) :
    h.fill V (hashes F π) = h.array V π F := by
  have inside := arena.map_mem_iff length
  funext G u
  simp only [fill]
  split_ifs with shown
  · obtain ⟨mem, shows⟩ := shown.choose_spec
    obtain ⟨i, known, rfl, eq⟩ := (shows_iff proper agrees).1 shows
    exact ((paste_apply (K := {i | i ∈ V ∧ i ∈ h.known F}) (inj.mono fun _ hj => hj.2) F G
      ⟨(inside i).1 mem, known⟩).trans eq).symm
  · refine (paste_of_forall_ne F G ?_).symm
    rintro i ⟨mem, known⟩ rfl
    exact shown ⟨F i, (inside i).2 mem, (shows_iff proper agrees).2 ⟨i, known, rfl, rfl⟩⟩

/-- Tables with the same history have the same array. -/
theorem Same.array_eq (same : h.Same F₀ F) : h.array V π F = h.array V π F₀ := by
  funext G
  rw [array, array, same.known_eq]
  exact congrArg (Function.extend _ · G) (funext fun i => same i (.inl i.2.2))

/-- An algorithm that touches none of the entries that a longer history adds, and has no luck, runs in the same way on the
arrays of both histories. -/
theorem run_array_eq (arena : IsArena V q) (length : ∀ z, H.length (π z) = H.length z) (sub : h.known F ⊆ h'.known F)
    (inj : Set.InjOn (Query.map π) (h'.known F)) (A : TableAlg H.Query α)
    (untouched : ∀ i ∈ V, i ∈ h'.known F → i ∉ h.known F → ¬Touches (A.asked (h.array V π F G).reply) F π i)
    (unlucky : ¬Lucky (h.madeUp V π F) (h.array V π F G) (A.asked (h.array V π F G).reply)) :
    A.run (h'.array V π F G).reply = A.run (h.array V π F G).reply := by
  refine QueryAlg.run_congr fun a asked => reply_eq_iff.2 fun u hits => ?_
  -- The arrays can differ only at the hash of an entry `i` that the longer history adds.
  by_cases pasted : ∃ i ∈ V, i ∈ h'.known F ∧ i.map π = u
  swap
  · exact (paste_of_forall_ne F G fun i hi eq => pasted ⟨i, hi.1, hi.2, eq⟩).trans
      (paste_of_forall_ne F G fun i hi eq => pasted ⟨i, hi.1, sub hi.2, eq⟩).symm
  obtain ⟨i, mem, known, rfl⟩ := pasted
  have real : h'.array V π F G (i.map π) = F i := paste_apply (inj.mono fun _ hj => hj.2) F G ⟨mem, known⟩
  by_cases old : i ∈ h.known F
  · exact real.trans (paste_apply (K := {i | i ∈ V ∧ i ∈ h.known F}) (inj.mono fun _ hj => sub hj.2) F G ⟨mem, old⟩).symm
  -- The algorithm neither reads that entry, nor inverts its true encoding.
  obtain ⟨unread, notInverted⟩ := not_or.1 (untouched i mem known old)
  cases a with
  | read j => exact absurd ((hits.elim id id : i.map π = j) ▸ asked) unread
  | invert y =>
    rcases hits with ⟨encoding, rfl⟩ | ⟨encoding, rfl⟩
    · refine absurd ⟨?_, real ▸ asked⟩ notInverted
      obtain z | w := i
      exacts [⟨z, rfl⟩, encoding]
    · -- The algorithm has inverted the made-up encoding without reading it.
      refine absurd ⟨i.map π, ?_, encoding, guesses_of_notMem asked unread⟩ unlucky
      exact Finset.mem_filter.2 ⟨(arena.map_mem_iff length i).2 mem, fun j _ hj eq => old (inj (sub hj) known eq ▸ hj)⟩

/-- Made-up encodings are rarely guessed. -/
theorem Ready.pr_lucky_array_le (ready : h.Ready F q Q B) (arena : IsArena V q) (length : ∀ z, H.length (π z) = H.length z)
    (inj : Set.InjOn (Query.map π) (h.known F)) {A : TableAlg H.Query α} (few : A.AtMost K) :
    ((redraw V blank).pr fun G => Lucky (h.madeUp V π F) (h.array V π F G) (A.asked (h.array V π F G).reply)) ≤
      K * (1 / (16 * (Q + 1) ^ 2)) := by
  rw [← Law.pr_map _ (h.array V π F) fun Γ => Lucky (h.madeUp V π F) Γ (A.asked Γ.reply), redraw_map_array]
  refine le_trans (Law.pr_mono _ fun Γ lucky => ⟨few.length_le _, lucky⟩) ((pr_lucky_le _ _ A K).trans ?_)
  exact mul_le_mul_of_nonneg_left (density_le (ready.small_notMem_madeUp arena length inj)) K.cast_nonneg

end History
end OneWayActions.Hashing
