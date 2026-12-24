import SmallMemory.Attacks.Fits

/-!
# Reachable rows

Both attacks of Section 5 alternate between two tasks. To *open* some rows of a table, Eve looks up the tokens that they need in
the children's tables and makes one query for each row. To *look up* some names, she searches the table by opening its rows.
This file says what the two tasks return, and that lookups at the tops of the trees give the key.

Eve can read the transcript `τ` for free, so we fix it. What she does not know is the run that produced it.
-/

noncomputable section
namespace SmallMemory.Attacks
open Complexity
variable {n h t v : ℕ} {τ : Transcript n h}

/-- What Eve sees when she tries to open a row of level `t`: a name and its token, or a blank. -/
abbrev Content (n h t : ℕ) := Option (ZMod (size n h (t + 1)) × Word n)

theorem fits_content (ht : t ≤ h) : Fits (Content n h t) (cell n) :=
  ((Fits.of_card_le ((ZMod.card _).trans_le (size_le (by omega)))).prod .str).option

open Classical in
/-- The token named `a`, if it is among the contents that she has seen. -/
def tokenAmong (seen : Set (Content n h t)) (a : ZMod (size n h (t + 1))) : Option (Word n) :=
  if found : ∃ y, some (a, y) ∈ seen then some found.choose else none

theorem tokenAmong_congr {seen seen' : Set (Content n h t)} {a : ZMod (size n h (t + 1))}
    (same : ∀ y, some (a, y) ∈ seen ↔ some (a, y) ∈ seen') : tokenAmong seen a = tokenAmong seen' a := by
  classical
  exact congrArg (fun P : Word n → Prop => if found : ∃ y, P y then some found.choose else none) (funext fun y => propext (same y))

/-- A run of Construction 4.2 that has the transcript `τ`. -/
structure Run (τ : Transcript n h) where
  hash : Hash n
  seed : Word n
  choices : Choices n h
  transcript_eq : (outcome hash (.ofSeed hash seed) choices).transcript = τ

namespace Run

def secrets (r : Run τ) : Secrets n h := .ofSeed r.hash r.seed

def key (r : Run τ) : Output n := (outcome r.hash r.secrets r.choices).aliceKey

theorem exists_of_mem_support {H : Hash n} {o : Outcome (Transcript n h) (Output n)} (ho : o ∈ (construction n h H).support) :
    ∃ r : Run o.transcript, r.hash = H ∧ r.key = o.aliceKey := by
  obtain ⟨z, choices, rfl⟩ := mem_support_construction.1 ho
  exact ⟨⟨H, z, choices, rfl⟩, rfl, rfl⟩

/-- Every row of a leaf is reachable. A higher row is reachable if each name that it needs is in a reachable row. -/
def Reachable (r : Run τ) : (t v : ℕ) → ZMod (size n h t) → Prop
  | 0, _, _ => True
  | t + 1, v, i => ∀ ℓ : Fin 4, ∃ j, Reachable r t (4 * v + ℓ) j ∧
      r.secrets.name t (4 * v + ℓ) j = i + offsets r.hash r.secrets r.choices (t + 1) v ℓ

open Classical in
/-- The result of opening a row. -/
def content (r : Run τ) (t v : ℕ) (i : ZMod (size n h t)) : Content n h t :=
  if r.Reachable t v i then some (r.secrets.name t v i, r.secrets.token t v (r.secrets.name t v i)) else none

/-- The result of looking up a name. -/
def lookup (r : Run τ) (t v : ℕ) : ZMod (size n h (t + 1)) → Option (Word n) := tokenAmong (Set.range (r.content t v))

open Classical in
theorem tokenAmong_image (r : Run τ) (rows : Set (ZMod (size n h t))) (a : ZMod (size n h (t + 1))) :
    tokenAmong (r.content t v '' rows) a =
      if ∃ i ∈ rows, r.Reachable t v i ∧ r.secrets.name t v i = a then some (r.secrets.token t v a) else none := by
  have (y : Word n) : some (a, y) ∈ r.content t v '' rows ↔
      (∃ i ∈ rows, r.Reachable t v i ∧ r.secrets.name t v i = a) ∧ y = r.secrets.token t v a := by
    simp only [Set.mem_image, content]
    grind
  unfold tokenAmong
  split_ifs with found there there
  · exact congrArg some ((this _).1 found.choose_spec).2
  · exact there ((this _).1 found.choose_spec).1
  · exact found ⟨_, (this _).2 ⟨there, rfl⟩⟩
  · rfl

/-- A table can be searched in parts. -/
theorem tokenAmong_union (r : Run τ) (rows rows' : Set (ZMod (size n h t))) (a : ZMod (size n h (t + 1))) :
    tokenAmong (r.content t v '' (rows ∪ rows')) a =
      (tokenAmong (r.content t v '' rows) a).or (tokenAmong (r.content t v '' rows') a) := by
  simp only [tokenAmong_image, Set.mem_union]
  split_ifs <;> grind

open Classical in
theorem lookup_eq (r : Run τ) (a : ZMod (size n h (t + 1))) :
    r.lookup t v a = if ∃ i, r.Reachable t v i ∧ r.secrets.name t v i = a then some (r.secrets.token t v a) else none := by
  rw [lookup, ← Set.image_univ, tokenAmong_image]
  simp

/-- The rows that Alice decrypts are reachable. -/
theorem reachable_aliceRow (r : Run τ) (ht : t ≤ h) (v : ℕ) : r.Reachable t v (aliceRow r.secrets r.choices t v) := by
  induction t generalizing v with
  | zero => trivial
  | succ t ih =>
    refine fun ℓ => ⟨_, ih (by omega) _, ?_⟩
    rw [offsets_succ _ _ _ (by omega)]
    exact (add_sub_cancel _ _).symm

end Run

/-! ## What one query does

In each of these theorems, the functions `needs`, `ask` and `read` depend on the transcript alone. -/

/-- A row of a leaf is opened with one query. -/
theorem content_leaf (τ : Transcript n h) (hv : v < width n h 0) :
    ∃ (ask : ZMod (size n h 0) → Input n) (read : ZMod (size n h 0) → Output n → Content n h 0),
      ∀ (r : Run τ) i, r.content 0 v i = read i (r.hash (ask i)) := by
  refine ⟨fun i => rowInput 0 v i.val [], fun i y => some (decrypt (fun _ => y) 0 v (τ.tables ⟨0, h.succ_pos⟩ ⟨v, hv⟩) i []), ?_⟩
  rintro ⟨H, z, choices, rfl⟩ i
  exact (ite_eq_left trivial).trans (congrArg some (decrypt_table H _ h.zero_le (d := 0) rfl).symm)

/-- A higher row is opened with one lookup in each child and one query. -/
theorem content_parent (τ : Transcript n h) (ht : t < h) (hv : v < width n h (t + 1)) :
    ∃ (needs : Fin 4 → ZMod (size n h (t + 1)) → ZMod (size n h (t + 1)))
      (ask : ZMod (size n h (t + 1)) → (Fin 4 → Option (Word n)) → Input n)
      (read : ZMod (size n h (t + 1)) → (Fin 4 → Option (Word n)) → Output n → Content n h (t + 1)),
      ∀ (r : Run τ) i, r.content (t + 1) v i =
        let tokens (ℓ : Fin 4) := r.lookup t (4 * v + ℓ) (needs ℓ i)
        read i tokens (r.hash (ask i tokens)) := by
  let list (tokens : Fin 4 → Option (Word n)) := List.ofFn fun ℓ => (tokens ℓ).getD 0
  refine ⟨fun ℓ i => i + τ.offsets ⟨t, ht⟩ ⟨v, hv⟩ ℓ, fun i tokens => rowInput (t + 1) v i.val (list tokens),
    fun i tokens y => if ∀ ℓ, (tokens ℓ).isSome then
      some (decrypt (fun _ => y) (t + 1) v (τ.tables ⟨t + 1, by omega⟩ ⟨v, hv⟩) i (list tokens)) else none, fun r i => ?_⟩
  have sent : τ.offsets ⟨t, ht⟩ ⟨v, hv⟩ = offsets r.hash r.secrets r.choices (t + 1) v :=
    (congrArg (·.offsets ⟨t, ht⟩ ⟨v, hv⟩) r.transcript_eq).symm
  have table : τ.tables ⟨t + 1, by omega⟩ ⟨v, hv⟩ =
      r.secrets.table r.hash (t + 1) v (offsets r.hash r.secrets r.choices (t + 1) v) :=
    (congrArg (·.tables ⟨t + 1, by omega⟩ ⟨v, hv⟩) r.transcript_eq).symm
  simp only [sent, table, Run.content]
  by_cases reachable : r.Reachable (t + 1) v i
  · simp only [ite_eq_left reachable, Run.lookup_eq, fun ℓ => eq_true (reachable ℓ), ite_true, Option.isSome_some, implies_true]
    exact congrArg some (decrypt_table r.hash r.secrets ht rfl).symm
  · rw [ite_eq_right reachable, ite_eq_right (by simpa [Run.lookup_eq, Run.Reachable] using reachable)]

/-- The key is found with one lookup at the top of each tree and one query. -/
theorem key_eq_hash (τ : Transcript n h) :
    ∃ ask : (Fin n → Option (Word n)) → Input n, ∀ r : Run τ, r.key = r.hash (ask fun v => r.lookup h v (τ.names v)) := by
  refine ⟨fun tokens => rowInput (h + 1) 0 0 (List.ofFn fun v => (tokens v).getD 0), fun r => ?_⟩
  have (v : Fin n) : r.lookup h v (τ.names v) = some (held r.hash r.secrets r.choices h v).2 := by
    have sent : τ.names v = (held r.hash r.secrets r.choices h v).1 := (congrArg (·.names v) r.transcript_eq).symm
    rw [sent, held_eq _ _ _ le_rfl, Run.lookup_eq, ite_eq_left ⟨_, r.reachable_aliceRow le_rfl v, rfl⟩]
  simp only [this, Option.getD_some]
  rfl

end SmallMemory.Attacks
