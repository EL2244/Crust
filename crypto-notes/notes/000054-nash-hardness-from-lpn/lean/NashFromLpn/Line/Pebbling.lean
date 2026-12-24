import Shared.Complexity.Math.F2

/-!
# The walk (Section 8.2)

A pebble on a node means that the walker holds its combination. The walker follows Bennett's rule: it picks up or puts down a
pebble only while both children have one, so that it can undo any step by repeating it. To pebble the root it pebbles the two
children, moves at the root, and then takes the two pebbles away by walking through the subtrees a second time.
-/

noncomputable section
namespace NashFromLpn.Walk
open Complexity

/-- The address of a box. -/
abbrev Node : Type := List F2

/-- The same moves, made in the subtree of the child `b`. -/
def below (b : F2) (l : List Node) : List Node := l.map (b :: ·)

/-- The moves that pebble the root of a tree of depth `d`, as in (8.4). -/
def seq : ℕ → List Node
  | 0 => [[]]
  | d + 1 => below 0 (seq d) ++ below 1 (seq d) ++ [[]] ++ below 1 (seq d) ++ below 0 (seq d)

/-- The length `t` of the walk. -/
def steps (d : ℕ) : ℕ := (seq d).length

/-- The move that comes after `u` steps. This is the paper's `π_(u+1)`. -/
def move (d u : ℕ) : Node := (seq d).getD u []

/-- The moves `l` leave a pebble on each node that they name an odd number of times. -/
def pebbled (l : List Node) : Finset Node := {p ∈ l.toFinset | l.count p % 2 = 1}

/-- The configuration `A_u`. -/
def config (d u : ℕ) : Finset Node := pebbled ((seq d).take u)

/-- Figure 2 shows the walk for a tree of depth two. This is its length, and its column number 8. -/
example : steps 2 = 21 ∧ config 2 8 = {[0], [1], [1, 0], [1, 1]} := by decide

variable {d u : ℕ} {p q : Node} {b c : F2} {l l' : List Node}

/-! ## The length of the walk -/

theorem steps_succ (d : ℕ) : steps (d + 1) = 4 * steps d + 1 := by
  simp [steps, seq, below]
  omega

theorem three_mul_steps (d : ℕ) : 3 * steps d + 1 = 4 ^ (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [steps_succ, pow_succ]; omega

theorem steps_pos (d : ℕ) : 0 < steps d := by cases d; exacts [Nat.one_pos, steps_succ _ ▸ Nat.succ_pos _]

theorem steps_lt (d : ℕ) : steps d < 2 ^ (2 * d + 1) := by
  have := three_mul_steps d
  rw [pow_succ] at this
  rw [pow_succ, pow_mul]
  show _ < 4 ^ d * 2
  omega

/-! ## The effect of a list of moves -/

theorem mem_pebbled : p ∈ pebbled l ↔ l.count p % 2 = 1 := by
  simp only [pebbled, Finset.mem_filter, List.mem_toFinset, ← List.count_pos_iff]
  omega

@[simp] theorem pebbled_nil : pebbled [] = ∅ := rfl

@[simp] theorem mem_pebbled_cons : p ∈ pebbled (q :: l) ↔ (p = q ↔ p ∉ pebbled l) := by grind [mem_pebbled]

@[simp] theorem mem_pebbled_append : p ∈ pebbled (l ++ l') ↔ (p ∈ pebbled l ↔ p ∉ pebbled l') := by grind [mem_pebbled]

@[simp] theorem root_notMem_pebbled_below : [] ∉ pebbled (below b l) := by
  induction l <;> simp_all [below]

@[simp] theorem cons_mem_pebbled_below : c :: p ∈ pebbled (below b l) ↔ c = b ∧ p ∈ pebbled l := by
  induction l with
  | nil => simp [below]
  | cons q l ih => grind [below, mem_pebbled_cons]

/-- Everything below the root is done twice. -/
@[simp] theorem pebbled_seq (d : ℕ) : pebbled (seq d) = {[]} := by
  ext p
  cases d <;> cases p <;> simp [seq]
  grind

/-- **Lemma 8.2(a).** The walk starts without pebbles, -/
@[simp] theorem config_zero (d : ℕ) : config d 0 = ∅ := rfl

/-- and it ends with one pebble, on the root. -/
theorem config_steps (d : ℕ) : config d (steps d) = {[]} := by rw [config, steps, List.take_length, pebbled_seq]

/-- A step places one pebble or removes one. -/
theorem mem_config_succ (lt : u < steps d) : p ∈ config d (u + 1) ↔ (p ∈ config d u ↔ p ≠ move d u) := by
  rw [config, List.take_succ_eq_append_getElem lt, mem_pebbled_append, move, ← List.getElem_eq_getD (h := lt)]
  simp [config]

theorem length_le_of_mem_seq (h : p ∈ seq d) : p.length ≤ d := by
  induction d generalizing p <;> grind [seq, below]

theorem length_le_of_mem_config (h : p ∈ config d u) : p.length ≤ d :=
  length_le_of_mem_seq (List.mem_of_mem_take (List.mem_toFinset.1 (Finset.mem_filter.1 h).1))

/-! ## Finding a step among the five parts

After `u` steps in a tree of depth `d + 1`, the walker has finished some of the five parts of `seq`, and is on a walk through one
of the two subtrees. -/

/-- Each finished part has the effect of a single move. -/
def finished (d u : ℕ) : List Node :=
  if u < steps d then [] else if u ≤ 2 * steps d then [[0]] else if u ≤ 3 * steps d then [[0], [1], []] else [[0], [1], [], [1]]

/-- The child whose subtree the walker is in. -/
def side (d u : ℕ) : F2 := if u < steps d then 0 else if u ≤ 3 * steps d then 1 else 0

/-- The number of steps that it has made there. -/
def within (d u : ℕ) : ℕ :=
  u - if u < steps d then 0 else if u ≤ 2 * steps d then steps d else if u ≤ 3 * steps d then 2 * steps d + 1 else 3 * steps d + 1

/-- Each move but the middle one is a move of that walk. After the last step there is none, and `move` then names the root. -/
theorem move_descend (d u : ℕ) :
    move (d + 1) u = if u = 2 * steps d ∨ 4 * steps d < u then [] else side d u :: move d (within d u) := by
  have length : (seq d).length = steps d := rfl
  simp only [move, seq, below, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_map, List.length_append,
    List.length_map, List.length_singleton, length, side, within]
  grind (splits := 40)

/-- The pebbles are those that the finished parts have left, together with those of the present walk. -/
theorem config_descend (d u : ℕ) :
    config (d + 1) u = pebbled (finished d u ++ below (side d u) ((seq d).take (within d u))) := by
  have parts : (seq (d + 1)).take u = below 0 ((seq d).take u) ++ below 1 ((seq d).take (u - steps d)) ++
      [[]].take (u - 2 * steps d) ++ below 1 ((seq d).take (u - (2 * steps d + 1))) ++
        below 0 ((seq d).take (u - (3 * steps d + 1))) := by
    simp only [seq, below, steps, List.take_append, List.map_take, List.length_append, List.length_map, List.length_singleton]
    grind
  have before (l : List Node) (v : ℕ) (h : v = 0) : l.take v = [] := h ▸ rfl
  have after (v : ℕ) (h : steps d ≤ v) : (seq d).take v = seq d := List.take_of_length_le h
  have after_root (v : ℕ) (h : 1 ≤ v) : [([] : Node)].take v = [[]] := List.take_of_length_le h
  rw [config, parts, finished, side, within]
  split_ifs <;> first | omega | simp (disch := omega) only [before, after, after_root]; ext (_ | _) <;> simp

/-- A node below the two children has a pebble only if the present walk through a subtree has put one there. -/
theorem cons_mem_config (deep : p ≠ []) : b :: p ∈ config (d + 1) u ↔ b = side d u ∧ p ∈ config d (within d u) := by
  rw [config_descend, finished]
  split_ifs <;> simp [deep, config]

/-- **Lemma 8.2(b).** The walker moves at an internal node only while both children have pebbles. -/
theorem child_mem_config (lt : u < steps d) (internal : (move d u).length < d) (b : F2) : move d u ++ [b] ∈ config d u := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    rw [steps_succ] at lt
    rw [move_descend] at internal ⊢
    split_ifs at internal ⊢ with root
    · have : finished d u = [[0]] ∧ side d u = 1 ∧ within d u = steps d := by grind [finished, side, within]
      rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [config_descend, this, steps]
    · exact (cons_mem_config (by simp)).2 ⟨rfl, ih (by grind [within]) (Nat.lt_of_succ_lt_succ internal)⟩

/-- **Lemma 8.2(c).** Pebbled nodes of the same depth have the same parent. -/
theorem same_parent (hp : p ++ [b] ∈ config d u) (hq : q ++ [c] ∈ config d u) (depth : p.length = q.length) : p = q := by
  induction d generalizing u p q with
  | zero => simpa using length_le_of_mem_config hp
  | succ d ih =>
    match p, q with
    | [], [] => rfl
    | _ :: p, _ :: q =>
      rw [List.cons_append, cons_mem_config (by simp)] at hp hq
      rw [hp.1, hq.1, ih hp.2 hq.2 (Nat.succ.inj depth)]

end NashFromLpn.Walk
