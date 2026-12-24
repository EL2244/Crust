import RangeAvoidance.Oracles.Search

/-!
# The tree of labels (Sections 2 and 8.1)

A word of height `h` has a block at the end of each path of `h` bits. The label of a leaf is the first preimage of its
block under `G`, and the label of any other node is the first preimage of the labels of its two children. If all the
labels exist, then the root label describes the word, and NP questions can check a proposed root label.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

section
variable {N B : ℕ} (G : Str N → Str B)

/-- A word gives the block at the end of each path from the root. -/
abbrev Word (B : ℕ) : Type := List F2 → Str B

/-- The half of a word in which the paths begin with `b`. -/
def Word.half (Y : Word B) (b : F2) : Word B := fun path => Y (b :: path)

/-- Two labels, padded with zeros to a block. -/
def join (B : ℕ) (τ : F2 → Str N) : Str B := sideBySide B N fun k => if k = 0 then τ 0 else if k = 1 then τ 1 else fun _ => 0

/-- The word `Y` of height `h` is compressible, with the root label `τ`. -/
def IsRoot : ℕ → Word B → Str N → Prop
  | 0, Y, τ => IsFirst (G · = Y []) τ
  | h + 1, Y, τ => ∃ σ : F2 → Str N, (∀ b, IsRoot h (Y.half b) (σ b)) ∧ IsFirst (G · = join B σ) τ

/-- The label that `τ` gives to its child `b`. -/
def child (τ : Str N) (b : F2) : Str N := slot N N (G τ) b.val

/-- The label that the root label `τ` gives to the node at the end of a path. -/
def expand (τ : Str N) (path : List F2) : Str N := path.foldl (child G) τ

/-- The block of which the label at the end of a path should be the first preimage, given the labels of the children. -/
def target (h : ℕ) (Y : Word B) (path : List F2) (children : F2 → Str N) : Str B :=
  if path.length = h then Y path else join B children

variable {G}

theorem IsRoot.unique {h : ℕ} {Y : Word B} {τ τ' : Str N} (r : IsRoot G h Y τ) (r' : IsRoot G h Y τ') : τ = τ' := by
  induction h generalizing Y τ τ' with
  | zero => exact IsFirst.unique r r'
  | succ h ih =>
    obtain ⟨σ, halves, top⟩ := r
    obtain ⟨σ', halves', top'⟩ := r'
    obtain rfl : σ = σ' := funext fun b => ih (halves b) (halves' b)
    exact top.unique top'

theorem child_eq (room : N * 2 ≤ B) {τ : Str N} {σ : F2 → Str N} (h : G τ = join B σ) : child G τ = σ := by
  funext b
  rw [child, h, join, slot_sideBySide _ le_rfl ((Nat.mul_le_mul_left N (ZMod.val_lt b)).trans room)]
  rcases F2.eq_zero_or_one b with rfl | rfl <;> rfl

/-- **Lemma 8.4.** A string is the root label if and only if its expansion is right at every node. -/
theorem isRoot_iff (room : N * 2 ≤ B) {h : ℕ} {Y : Word B} {τ : Str N} : IsRoot G h Y τ ↔
    ∀ path : List F2, path.length ≤ h → IsFirst (G · = target h Y path (child G (expand G τ path))) (expand G τ path) := by
  induction h generalizing Y τ with
  | zero => exact ⟨fun r path le => by rwa [List.length_eq_zero_iff.1 (Nat.le_zero.1 le)], fun r => r [] le_rfl⟩
  | succ h ih =>
    have below (b path) (σ : F2 → Str N) : target (h + 1) Y (b :: path) σ = target h (Y.half b) path σ := by
      simp [target, Word.half]
    constructor
    · rintro ⟨σ, halves, top⟩ path le
      obtain rfl := child_eq room top.1
      match path with
      | [] => exact top
      | b :: path => rw [below]; exact ih.1 (halves b) path (Nat.le_of_succ_le_succ le)
    · refine fun r => ⟨child G τ, fun b => ih.2 fun path le => ?_, r [] (Nat.zero_le _)⟩
      rw [← below]
      exact r (b :: path) (Nat.succ_le_succ le)

/-- Every block can be read from the root label. -/
theorem IsRoot.block {h : ℕ} {Y : Word B} {τ : Str N} (r : IsRoot G h Y τ) (room : N * 2 ≤ B) {path : List F2}
    (len : path.length = h) : G (expand G τ path) = Y path := ((isRoot_iff room).1 r path len.le).1.trans (ite_eq_left len)

end

/-! ## Expanding and checking a label -/

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N B n w k h : α → ℕ} {G : ∀ a, Ω → Str (N a) → Str (B a)}

@[ptime] theorem pdec_before {x y : ∀ a, Str (n a)} (hn : PTime e n) (hx : PTime e x) (hy : PTime e y) :
    PDec e fun a => Before (x a) (y a) := by simp only [before_iff]; ptime

@[ptime] theorem ptime_slot {y : ∀ a, Str (B a)} (hn : PTime e n) (hw : PTime e w) (hy : PTime e y) (hk : PTime e k) :
    PTime e fun a => slot (n a) (w a) (y a) (k a) := by unfold slot; ptime

@[ptime] theorem ptime_join {τ : ∀ a, F2 → Str (N a)} (hN : PTime e N) (hB : PTime e B) (hτ : PTime e τ) :
    PTime e fun a => join (B a) (τ a) := by unfold join sideBySide; ptime

/-- Any block of the word can be computed. -/
abbrev Readable (e : α → Tree) (K : Questions Ω) (Y : ∀ a, Ω → Word (B a)) : Prop :=
  Computes (ext e fun _ => List F2) K fun p ω => Y p.1 ω p.2

variable {Y : ∀ a, Ω → Word (B a)} {τ : ∀ a, Str (N a)} {path : α → List F2}

theorem Readable.on (hY : Readable e K Y) (hpath : PTime e path) : Computes e K fun a ω => Y a ω (path a) :=
  hY.pull (fun a => ⟨a, path a⟩) hpath.ptree_ext

theorem Readable.weaken {ι : α → Type} [∀ a, Coded (ι a)] (hY : Readable e K Y) : Readable (ext e ι) K fun p => Y p.1 :=
  hY.pull (fun q : Σ _ : Σ a, ι a, List F2 => ⟨q.1.1, q.2⟩) (by ptree)

/-- A label is found with one evaluation of `G` for each step of its path. -/
theorem Evaluates.expand (hG : Evaluates e G K) (hτ : PTime e τ) (hpath : PTime e path) :
    Computes e K fun a ω => expand (G a ω) (τ a) (path a) := by
  have := hG.inputs
  refine (Finds.loop (fun a ω i x => x = RangeAvoidance.expand (G a ω) (τ a) ((path a).take i)) (by ptime) hpath.length hτ
    ?_).mono fun a ω x h => by simpa only [List.take_length] using h rfl
  refine (hG.weaken.weaken.on .var).map (fun p y => slot (N p.1.1) (N p.1.1) y ((path p.1.1).getD p.1.2 0).val) (by ptime)
    fun p ω y eq lt old => ?_
  rw [eq, List.take_succ_eq_append_getElem lt, RangeAvoidance.expand, List.foldl_append, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt]
  exact congrArg (child _ · _) old

/-- The first preimage of a block is found with NP questions. -/
theorem Evaluates.preimage {y : ∀ a, Ω → Str (B a)} (hG : Evaluates e G K) (hy : Computes e K y) :
    Computes e K.merlin fun a ω => first (G a ω · = y a ω) :=
  .first _ hG.inputs ((hG.value.pair (hy.pull Sigma.fst ptree_ext)).test (fun _ v => v.1 = v.2) (by ptime))

/-- **Verify (Lemma 8.4(b)).** For each depth, an NP question asks for a node at which something is wrong. -/
theorem decides_isRoot (hG : Evaluates e G K) (room : ∀ a, N a * 2 ≤ B a) (hh : PTime e h) (hY : Readable e K Y)
    (hτ : PTime e τ) : Decides e K.merlin fun a ω => IsRoot (G a ω) (h a) (Y a ω) (τ a) := by
  have := hG.inputs
  have := hG.outputs
  let Wrong (a : α) (ω : Ω) (path : List F2) (x : Str (N a)) : Prop :=
    let τ' := expand (G a ω) (τ a) path
    G a ω τ' ≠ target (h a) (Y a ω) path (child (G a ω) τ') ∨ G a ω x = G a ω τ' ∧ Before x τ'
  have wrong : Decides (ext e fun a => List F2 × Str (N a)) K fun p ω => Wrong p.1 ω p.2.1 p.2.2 := by
    have hG' := hG.weaken (ι := fun a => List F2 × Str (N a))
    have label := hG'.expand hτ.weaken PTime.var.fst
    exact ((label.pair (hG'.after label)).pair ((hG'.on PTime.var.snd).pair (hY.weaken.on PTime.var.fst))).test
      (fun p v => v.1.2 ≠ (if p.2.1.length = h p.1 then v.2.2 else join (B p.1) fun b => slot (N p.1) (N p.1) v.1.2 b.val) ∨
        v.2.1 = v.1.2 ∧ Before p.2.2 v.1.1) (by ptime)
  refine (Decides.forall_lt (n := fun a => h a + 1) (fun a ω d => ¬∃ w : Str (N a + d),
    Wrong a ω ((List.ofFn w).drop (N a)) (ofList (N a) (List.ofFn w))) (by ptime) (Decides.exists _ (by ptime) ?_).not).congr
    fun a ω => (isRoot_iff (room a)).trans ⟨?_, fun right path le => ?_⟩
  · exact wrong.pull (fun q : Σ p : Σ _ : α, ℕ, Str (N p.1 + p.2) =>
      ⟨q.1.1, (List.ofFn q.2).drop (N q.1.1), ofList (N q.1.1) (List.ofFn q.2)⟩) (by ptree)
  · rintro right d lt ⟨w, bad⟩
    have node := right ((List.ofFn w).drop (N a)) (by simp; omega)
    exact bad.elim (· node.1) fun ⟨eq, before⟩ => node.not_before (eq.trans node.1) before
  · have fine (x) : ¬Wrong a ω path x := fun bad => right path.length (Nat.lt_succ_of_le le)
      ⟨ofList _ (List.ofFn x ++ path), by
        rwa [ofFn_ofList (by simp), ofList_ofFn_append, List.drop_left' List.length_ofFn]⟩
    have value := not_not.1 (not_or.1 (fine fun _ => 0)).1
    exact minimalFor_iff_forall_lt.2 ⟨value, fun x before eq => fine x (.inr ⟨eq.trans value.symm, before⟩)⟩

end RangeAvoidance
