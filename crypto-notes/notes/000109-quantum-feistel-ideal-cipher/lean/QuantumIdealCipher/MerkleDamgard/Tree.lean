import QuantumIdealCipher.MerkleDamgard.SparseTables
import QuantumIdealCipher.Equivalence.Words
import QuantumSponge.Search
import QuantumSponge.Hashing.SpongeScheme

/-! # The iteration that extends the domain, and the route of a query

The state has `o` outer bits and `c` inner bits. A message is absorbed one bit at a time, as a binary numeral without
leading zeros, and its hash is the outer part of the last state. Every prefix of a numeral is a numeral, so the paths of
the iteration's tree are exactly the messages. This file computes, from a sparse table, the route that the simulator of
the sponge paper (note 000094) takes. -/

noncomputable section
namespace QuantumIdealCipher.MerkleDamgard
open Complexity
open QuantumSponge (Setting Iteration Primitive)
variable {ℓ o c : ℕ}

/-! ## Numerals -/

/-- The bits of a word without its leading zeros. -/
def numeral (w : Word ℓ) : List F2 :=
  if (List.ofFn w).dropWhile (· = 0) = [] then [0] else (List.ofFn w).dropWhile (· = 0)

def ofNumeral (ℓ : ℕ) (p : List F2) : Word ℓ := fun i => (List.replicate (ℓ - p.length) 0 ++ p).getD i 0

theorem leading_zeros (l : List F2) : ∃ k, l = .replicate k 0 ∨ ∃ p, l = .replicate k 0 ++ 1 :: p := by
  induction l with
  | nil => exact ⟨0, .inl rfl⟩
  | cons b l ih =>
    obtain rfl | rfl := F2.eq_zero_or_one b
    · obtain ⟨k, rfl | ⟨p, rfl⟩⟩ := ih
      exacts [⟨k + 1, .inl rfl⟩, ⟨k + 1, .inr ⟨p, rfl⟩⟩]
    · exact ⟨0, .inr ⟨l, rfl⟩⟩

theorem numeral_eq {w : Word ℓ} {k : ℕ} {p : List F2} (h : List.ofFn w = .replicate k 0 ++ 1 :: p) :
    numeral w = 1 :: p := by
  simp [numeral, h, List.dropWhile_append]

theorem numeral_cases (w : Word ℓ) : numeral w = [0] ∨ ∃ p, numeral w = 1 :: p ∧ p.length < ℓ := by
  obtain ⟨k, h | ⟨p, h⟩⟩ := leading_zeros (List.ofFn w)
  · exact .inl (by simp [numeral, h])
  · have length : ℓ = k + (p.length + 1) := by simpa using congrArg List.length h
    exact .inr ⟨p, numeral_eq h, by omega⟩

@[simp] theorem ofNumeral_numeral (w : Word ℓ) : ofNumeral ℓ (numeral w) = w := by
  funext i
  rw [show w i = (List.ofFn w).getD i 0 by simp]
  obtain ⟨k, h | ⟨p, h⟩⟩ := leading_zeros (List.ofFn w)
  · rw [show numeral w = [0] by simp [numeral, h], ofNumeral, ← List.replicate_succ', h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  · have length : ℓ = k + (1 :: p).length := by simpa using congrArg List.length h
    rw [numeral_eq h, ofNumeral, h, Nat.sub_eq_of_eq_add length]

theorem numeral_ofNumeral {p : List F2} (short : p.length < ℓ) : numeral (ofNumeral ℓ (1 :: p)) = 1 :: p :=
  numeral_eq (k := ℓ - (1 :: p).length) (List.ext_getElem (by simp; omega) fun i _ h => by
    rw [List.getElem_ofFn, ofNumeral, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl)

@[simp] theorem numeral_inj {w w' : Word ℓ} : numeral w = numeral w' ↔ w = w' :=
  (Function.LeftInverse.injective ofNumeral_numeral).eq_iff

@[simp] theorem numeral_ne_nil (w : Word ℓ) : numeral w ≠ [] := by
  obtain h | ⟨_, h, -⟩ := numeral_cases w <;> simp [h]

/-! ## The iteration -/

variable (ℓ o c) in
/-- Chopped Merkle–Damgård, as an instance of the iterations that the sponge paper treats. -/
@[reducible] def setting :
    Setting (Word (o + c + 1) → Word (o + c)) (Word (o + c + 1)) F2 (Word (o + c + 1)) (Word (o + c)) (Word c) where
  iv := Fin.append (0 : Word o) (0 : Word c)
  input s m := Fin.cons m s
  input_injective _ _ _ h := congrFun h 0
  inner := innerPart
  setInner s g := Fin.append (outerPart s) g
  inner_setInner := by simp
  setInner_inner := by simp
  setInner_setInner := by simp
  innerOfInput z := innerPart (Fin.tail z)
  innerOfInput_input _ _ := rfl
  Terminal _ := False
  not_terminal_nil := id
  prim := .function _ _
  paths := Finset.univ.image (numeral (ℓ := ℓ))
  nil_notMem := by simp
  parent_mem {p m} h := by
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
    rcases p with _ | ⟨b, p⟩
    · exact .inl rfl
    obtain h | ⟨p', h, short⟩ := numeral_cases w <;> rw [hw] at h
    · simp at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact .inr (Finset.mem_image.2 ⟨_, Finset.mem_univ _, numeral_ofNumeral (by simp at short; omega)⟩)
  parent_not_terminal _ := id
  of_inverse := nofun

theorem numeral_mem (w : Word ℓ) : numeral w ∈ (setting ℓ o c).paths := Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The simulator's oracle gives a state for each message. The outer parts of these states are the hash function. -/
def hashOf (f : (setting ℓ o c).paths → Word (o + c)) (w : Word ℓ) : Word o :=
  outerPart ((setting ℓ o c).extend (setting ℓ o c).iv f (numeral w))

/-! ## The route -/

/-- The path of a node: a message, or the root. -/
def pathOf (p : Option (Word ℓ)) : List F2 := p.elim [] numeral

theorem pathOf_injective : (pathOf (ℓ := ℓ)).Injective := by
  rintro (_ | _) (_ | _) h <;> simp_all [pathOf, eq_comm (a := ([] : List F2))]

variable (z : Word (o + c + 1)) (g : Finset (Word ℓ × Word c))

/-- The entry `e` has the inner part of the query `z`, and only its children may have it too. -/
abbrev Matches (e : Word ℓ × Word c) : Prop :=
  e.2 = innerPart (Fin.tail z) ∧
    ∀ e' ∈ g, e'.2 = innerPart (Fin.tail z) → e'.1 = e.1 ∨ ∃ m : F2, numeral e'.1 = numeral e.1 ++ [m]

/-- The node that has the inner part of the query, if there is one. -/
def found : Option (Option (Word ℓ)) :=
  if innerPart (Fin.tail z) = 0 then some none else ((sorted g).find? fun e => Matches z g e).map fun e => some e.1

/-- The child of the node `p` along the message bit of the query. -/
def child (p : Option (Word ℓ)) : Word ℓ := ofNumeral ℓ (pathOf p ++ [z 0])

/-- The query continues from the node `p`, whose hash is `hash`, to a child. -/
abbrev Continues (hash : Word o) (p : Option (Word ℓ)) : Prop :=
  outerPart (Fin.tail z) = p.elim 0 (fun _ => hash) ∧ numeral (child z p) = pathOf p ++ [z 0]

/-- The message whose state the query asks for, if there is one. -/
def target (hash : Word o) (node : Option (Option (Word ℓ))) : Option (Word ℓ) :=
  node.bind fun p => if Continues z hash p then some (child z p) else none

variable (o) in
/-- The table as the simulator of the sponge paper holds it, with one cell for each path. -/
def cells (p : (setting ℓ o c).paths) : Option (Word c) := lookup g (ofNumeral ℓ p)

variable {z g}

theorem extend_cells (table : IsTable g) {p : List F2} {a : Word c} :
    (setting ℓ o c).extend none (cells o g) p = some a ↔ ∃ w, numeral w = p ∧ (w, a) ∈ g := by
  unfold Setting.extend
  split_ifs with h
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
    simp [cells, lookup_eq_some table]
  · exact ⟨nofun, fun ⟨w, hw, _⟩ => absurd (Finset.mem_image.2 ⟨w, Finset.mem_univ _, hw⟩) h⟩

theorem target_eq_some {hash : Word o} {node : Option (Option (Word ℓ))} {w : Word ℓ}
    (aim : target z hash node = some w) : ∃ p, node = some p ∧ Continues z hash p ∧ child z p = w := by
  simpa only [target, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] using aim

theorem initial_iff : (setting ℓ o c).Initial (.inl z) ↔ innerPart (Fin.tail z) = 0 := by
  simp [Iteration.Initial, Iteration.sought]

theorem finds_iff (table : IsTable g) (late : innerPart (Fin.tail z) ≠ 0) (p : List F2) :
    (setting ℓ o c).Finds (.inl z) ((setting ℓ o c).extend none (cells o g)) p ↔
      ∃ e ∈ g, numeral e.1 = p ∧ Matches z g e := by
  rw [Iteration.Finds, ite_eq_right (mt initial_iff.1 late)]
  simp only [extend_cells table]
  constructor
  · rintro ⟨⟨w, rfl, mem⟩, only⟩
    refine ⟨_, mem, rfl, rfl, ?_⟩
    rintro ⟨w', _⟩ mem' rfl
    exact (only _ ⟨w', rfl, mem'⟩).imp numeral_inj.1 id
  · rintro ⟨⟨w, _⟩, mem, rfl, rfl, only⟩
    exact ⟨⟨w, rfl, mem⟩, fun _ ⟨w', same, mem'⟩ => same ▸ (only _ mem' rfl).imp (congrArg _) id⟩

/-- Our search is the search of the sponge paper. -/
theorem search_eq (table : IsTable g) :
    (setting ℓ o c).search (.inl z) ((setting ℓ o c).extend none (cells o g)) = (found z g).map pathOf := by
  by_cases root : innerPart (Fin.tail z) = 0
  · rw [found, ite_eq_left root]
    refine Iteration.search_eq_some.2 ?_
    rw [Iteration.Finds, ite_eq_left (initial_iff.2 root)]
    rfl
  rw [found, ite_eq_right root]
  generalize first : List.find? _ (sorted g) = result
  rcases result with _ | e
  · refine Option.eq_none_iff_forall_ne_some.2 fun p finds => ?_
    obtain ⟨e, mem, -, good⟩ := (finds_iff table root p).1 (Iteration.search_eq_some.1 finds)
    exact List.find?_eq_none.1 first e (mem_sorted.2 mem) (decide_eq_true good)
  · have good := List.find?_some first
    have mem := mem_sorted.1 (List.mem_of_find?_eq_some first)
    exact Iteration.search_eq_some.2 ((finds_iff table root _).2 ⟨e, mem, rfl, of_decide_eq_true good⟩)

/-- Answering the query does not change what the search finds. -/
theorem found_setAt (table : IsTable g) (hash : Word o) (cell : Option (Word c)) :
    found z (setAt g (target z hash (found z g)) cell) = found z g := by
  cases aim : target z hash (found z g) with
  | none => rw [setAt_none]
  | some w =>
    obtain ⟨p, node, continues, rfl⟩ := target_eq_some aim
    refine Option.map_injective pathOf_injective ?_
    have finds := Iteration.search_eq_some.1 ((search_eq (z := z) table).trans (congrArg _ node))
    rw [← search_eq (isTable_setAt table), node]
    refine Iteration.search_eq_some.2 (finds.congr fun path far => Option.ext fun a => ?_)
    simp only [extend_cells table, extend_cells (isTable_setAt table)]
    refine exists_congr fun w => and_congr_right ?_
    rintro rfl
    have other : w ≠ child z p := fun same => far ⟨z 0, same ▸ continues.2⟩
    simp [mem_setAt, other]

/-- The route depends on the oracle only through the hash of the node that is found. -/
theorem routeOf_eq (table : IsTable g) {f : (setting ℓ o c).paths → Word (o + c)} {hash : Word o}
    (hhash : ∀ w, found z g = some (some w) → hash = hashOf f w) (D) :
    (setting ℓ o c).routeOf z f (cells o g, D) =
      (found z g).bind fun p => if Continues z hash p then some (pathOf p, z 0) else none := by
  refine (congrArg (Option.bind · _) (search_eq (z := z) table)).trans ?_
  rcases node : found z g with _ | p
  · rfl
  have state : (setting ℓ o c).stateAt (pathOf p) ((setting ℓ o c).extend (setting ℓ o c).iv f (pathOf p))
      (innerPart (Fin.tail z)) = Fin.append (p.elim 0 fun _ => hash) (innerPart (Fin.tail z)) := by
    rcases p with _ | w
    · have root : innerPart (Fin.tail z) = 0 := by_contra fun late => by simp [found, late] at node
      simp [Iteration.stateAt, pathOf, root]
    · simp [Iteration.stateAt, pathOf, hhash w node, hashOf]
  refine Option.ext fun ⟨p', m⟩ => Iteration.edgeAt_eq_some.trans ?_
  change p' = pathOf p ∧ Fin.cons m ((setting ℓ o c).stateAt _ _ (innerPart (Fin.tail z))) = z ∧
    pathOf p ++ [m] ∈ (setting ℓ o c).paths ↔ _
  rw [state, Option.bind_some, Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨rfl, input, mem⟩
    obtain rfl : m = z 0 := congrFun input 0
    obtain ⟨w, -, same⟩ := Finset.mem_image.1 mem
    refine ⟨⟨?_, by rw [child, ← same, ofNumeral_numeral]⟩, rfl⟩
    simpa using (congrArg (fun z => outerPart (Fin.tail z)) input).symm
  · rintro ⟨⟨outer, onTree⟩, ⟨⟩⟩
    exact ⟨rfl, by rw [← outer, append_parts, Fin.cons_self_tail], onTree ▸ numeral_mem _⟩

end QuantumIdealCipher.MerkleDamgard
