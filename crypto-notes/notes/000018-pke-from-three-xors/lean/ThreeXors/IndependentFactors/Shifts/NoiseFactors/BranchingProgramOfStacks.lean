import ThreeXors.IndependentFactors.Shifts.Reduction.LayeredWires

/-! # From a shallow circuit to a branching program

Definition 25.3 and Lemma 25.4. A branching program evaluates the product of a known table and two wires of a layered
circuit. Its vertices are stacks of wires, and the value of a stack is the product of their values. An edge either
replaces the top wire by the two tails of one of its edges, or reads the hidden bit of an input wire and removes it. So
no edge reads more than one hidden bit. The main results are the equation of the program (`Head.val_eq`), that the rank
falls along tails (`rank_next`), and that there are few vertices (`ncard_isVertex_le`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

variable {X V : Type} {W : Wires X V} {L N : ℕ}

/-- Pushes a wire on a stack. Here `none` is the constant 1, which is left out. -/
def push (g : Option W.Wire) (r : List W.Wire) : List W.Wire := g.elim r (· :: r)

/-- The lists that can arise when wires of level at most `L` are evaluated: all entries are in `D`, and the level of an
entry plus the number of entries below it is at most `L + 1`. -/
def IsStack (D : Finset W.Wire) (L : ℕ) (r : List W.Wire) : Prop :=
  r.length ≤ L + 2 ∧ ∀ i : Fin r.length, r[i] ∈ D ∧ W.level r[i] + (r.length - 1 - i) ≤ L + 1

section
variable {D : Finset W.Wire} {g : W.Wire} {o : Option W.Wire} {r : List W.Wire}

theorem isStack_nil : IsStack D L [] := ⟨Nat.zero_le _, fun i => i.elim0⟩

theorem isStack_cons : IsStack D L (g :: r) ↔ (g ∈ D ∧ W.level g + r.length ≤ L + 1) ∧ IsStack D L r := by
  simp only [IsStack, List.length_cons, Fin.forall_fin_succ, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
    Fin.val_succ, List.getElem_cons_succ, Nat.add_sub_cancel, Nat.sub_zero]
  simp only [Nat.sub_sub, Nat.add_comm 1]
  exact ⟨fun ⟨_, h, h'⟩ => ⟨h, by omega, h'⟩, fun ⟨h, _, h'⟩ => ⟨by omega, h, h'⟩⟩

theorem IsStack.mem (h : IsStack D L r) (hg : g ∈ r) : g ∈ D := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  exact (h.2 ⟨i, hi⟩).1

/-- A wire can be pushed if its level is low enough for the height of the stack. -/
theorem IsStack.push (h : IsStack D L r) (ho : ∀ g, o = some g → g ∈ D ∧ W.level g + r.length ≤ L + 1) :
    IsStack D L (push o r) := by
  cases o with
  | none => exact h
  | some g => exact isStack_cons.2 ⟨ho g rfl, h⟩

theorem length_push_le : (push o r).length ≤ r.length + 1 := by
  cases o <;> simp [push]

/-- Pushing a wire multiplies the value of the stack by the value of the wire. -/
theorem prod_map_push (v : W.Wire → Table X) : ((push o r).map v).prod = o.elim 1 v * (r.map v).prod := by
  cases o <;> simp [push]

/-- Pushing a wire raises the total weight by at most the weight of the wire. -/
theorem sum_map_push_le {f : W.Wire → ℕ} {a : ℕ} (ho : ∀ g, o = some g → f g ≤ a) :
    ((push o r).map f).sum ≤ a + (r.map f).sum := by
  cases o with
  | none => exact Nat.le_add_left ..
  | some g => simpa [push] using ho g rfl

/-- With weight 3 to the power of the level, two wires of levels at most `n` together weigh less than a single
wire of level `n + 1`. -/
theorem sum_map_push_push_lt {o' : Option W.Wire} {n : ℕ} (ho : ∀ g, o = some g → W.level g ≤ n)
    (ho' : ∀ g, o' = some g → W.level g ≤ n) :
    ((push o (push o' r)).map fun g => 3 ^ W.level g).sum < 3 ^ (n + 1) + (r.map fun g => 3 ^ W.level g).sum := by
  have h₁ := sum_map_push_le (r := push o' r) (f := fun g => 3 ^ W.level g) (a := 3 ^ n)
    fun g h => Nat.pow_le_pow_right (by omega) (ho g h)
  have h₂ := sum_map_push_le (r := r) (f := fun g => 3 ^ W.level g) (a := 3 ^ n)
    fun g h => Nat.pow_le_pow_right (by omega) (ho' g h)
  have : 0 < 3 ^ n := Nat.pow_pos (by omega)
  omega

/-- There are at most `(|D| + 1) ^ n` lists of at most `n` elements of `D`, since they can be padded with blanks. -/
theorem exists_finset_lists {α : Type} (D : Finset α) (n : ℕ) :
    ∃ S : Finset (List α), S.card ≤ (D.card + 1) ^ n ∧ ∀ r : List α, r.length ≤ n → (∀ g ∈ r, g ∈ D) → r ∈ S := by
  refine ⟨(Fintype.piFinset fun _ : Fin n => D.insertNone).image fun f => (List.ofFn f).filterMap id, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [Finset.card_insertNone])
  · intro r hr hD
    refine Finset.mem_image.2 ⟨fun i => r[i.1]?, ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_insertNone]
      exact fun i a ha => hD a (List.mem_of_getElem? ha)
    · have : (List.ofFn fun i : Fin n => r[i.1]?) = r.map some ++ List.replicate (n - r.length) none := by
        refine List.ext_getElem (by simp; omega) fun i h h' => ?_
        by_cases hi : i < r.length <;> simp [List.getElem_append, hi]
      simp [this, List.filterMap_map]

end

/-- What a program multiplies: two entries, each a wire of level at most `L` or the constant 1 (`none`), with a window
that lies in the windows of both. -/
structure Head (W : Wires X V) (L : ℕ) : Type where
  wire : Bool → Option W.Wire
  win : Finset X
  level : ∀ z g, wire z = some g → W.level g ≤ L
  subset : ∀ z g, wire z = some g → win ⊆ W.win g

namespace Head
variable (B : W.Below L N) (ρ : Head W L)

/-- The descendants of the two entries. -/
noncomputable def desc : Finset W.Wire := (ρ.wire false).elim ∅ B.desc ∪ (ρ.wire true).elim ∅ B.desc

/-- The stacks of a program: `none` is the paper's ⋆, which holds the result, and the others are nonempty lists of
descendants. The empty list, whose value is 1, is not counted. -/
def IsVertex : Option (List W.Wire) → Prop
  | none => True
  | some r => r ≠ [] ∧ IsStack (ρ.desc B) L r

/-- The list at the tail of an edge. The edge `none`, the paper's ∘, leads from ⋆ to the two entries, or removes an
input wire. The edge `some e` replaces the top wire by the two tails of `e`. Unused edges get the empty list. -/
def tail : Option (List W.Wire) → Option W.Ed → List W.Wire
  | none, none => push (ρ.wire false) (push (ρ.wire true) [])
  | some (g :: r), none => if W.level g = 0 then r else []
  | some (g :: r), some e => if W.level g = 0 then [] else push (W.kid g e false) (push (W.kid g e true) r)
  | _, _ => []

/-- The stack at the tail of an edge, or `none` if the tail is the empty list. -/
def next (x : Option (List W.Wire)) (e : Option W.Ed) : Option (Option (List W.Wire)) :=
  if ρ.tail x e = [] then none else some (some (ρ.tail x e))

end Head

/-- The position of the hidden bit that an edge reads, if it reads one. -/
def scal : Option (List W.Wire) → Option W.Ed → Option V
  | some (g :: _), none => if W.level g = 0 then some (W.inp g) else none
  | _, _ => none

/-- The rank of a stack, which falls along tails. It orders the hybrids of Theorem 25.18. -/
def rank (L : ℕ) : Option (List W.Wire) → ℕ
  | none => 3 ^ (L + 1)
  | some r => (r.map fun g => 3 ^ W.level g).sum

/-- The coefficient of an edge, where `C` is the table of the program and `coef` gives the coefficients of the circuit.
Unused edges have the coefficient 0. -/
def tab (C : Table X) (coef : W.Wire → W.Ed → Table X) : Option (List W.Wire) → Option W.Ed → Table X
  | none, none => C
  | some (g :: _), none => if W.level g = 0 then 1 else 0
  | some (g :: _), some e => if W.level g = 0 then 0 else coef g e
  | _, _ => 0

namespace Head
variable {B : W.Below L N} {ρ : Head W L} {x y : Option (List W.Wire)} {e : Option W.Ed}

/-- The value of a stack: the product of the values of its wires, and for ⋆ the product of `C` and the two entries. -/
def val (ρ : Head W L) (C : Table X) (val : W.Wire → Table X) : Option (List W.Wire) → Table X
  | none => C * ((ρ.wire false).elim 1 val * (ρ.wire true).elim 1 val)
  | some r => (r.map val).prod

theorem mem_desc {z : Bool} {g g' : W.Wire} (h : ρ.wire z = some g) (hg : g' ∈ B.desc g) : g' ∈ ρ.desc B := by
  cases z <;> simp [desc, h, hg]

theorem exists_of_mem_desc {g' : W.Wire} (h : g' ∈ ρ.desc B) : ∃ z g, ρ.wire z = some g ∧ g' ∈ B.desc g := by
  have key (z) (h : g' ∈ (ρ.wire z).elim ∅ B.desc) : ∃ z g, ρ.wire z = some g ∧ g' ∈ B.desc g := by
    cases e : ρ.wire z with
    | none => simp [e] at h
    | some g => exact ⟨z, g, e, by simpa [e] using h⟩
  exact (Finset.mem_union.1 h).elim (key _) (key _)

/-- The descendants are closed under tails. -/
theorem kid_mem_desc {g g' : W.Wire} {a : W.Ed} {z : Bool} (h : g ∈ ρ.desc B) (hk : W.kid g a z = some g') :
    g' ∈ ρ.desc B :=
  let ⟨_, _, e, hg⟩ := exists_of_mem_desc h
  mem_desc e (B.kid _ _ _ _ _ hg hk)

/-- The window of a program lies in the window of each descendant. -/
theorem win_subset {g : W.Wire} (h : g ∈ ρ.desc B) : ρ.win ⊆ W.win g :=
  let ⟨_, _, e, hg⟩ := exists_of_mem_desc h
  (ρ.subset _ _ e).trans (B.win _ _ hg)

theorem card_desc_le : (ρ.desc B).card ≤ 2 * N := by
  have key (z) : ((ρ.wire z).elim ∅ B.desc).card ≤ N := by
    cases e : ρ.wire z with
    | none => simp
    | some g => exact B.card g (ρ.level z g e)
  have := key false
  have := key true
  exact (Finset.card_union_le ..).trans (by omega)

/-- If an edge has a next stack, then that stack is its tail, which is not empty. -/
theorem next_eq_some (h : ρ.next x e = some y) : ρ.tail x e ≠ [] ∧ y = some (ρ.tail x e) := by
  unfold next at h
  split_ifs at h with h'
  exact ⟨h', (Option.some.inj h).symm⟩

/-- Replacing a wire by two wires of the level below keeps the bound on levels and heights. -/
theorem IsVertex.isStack_tail (hx : ρ.IsVertex B x) (e) : IsStack (ρ.desc B) L (ρ.tail x e) := by
  match x, e with
  | none, none =>
    -- from ⋆ to the two entries, which have level at most `L`
    refine (isStack_nil.push fun g h => ⟨mem_desc h (B.self g), ?_⟩).push fun g h => ⟨mem_desc h (B.self g), ?_⟩
    · simpa using (ρ.level _ g h).trans L.le_succ
    · exact Nat.add_le_add (ρ.level _ g h) length_push_le
  | none, some _ => exact isStack_nil
  | some [], _ => exact (hx.1 rfl).elim
  | some (g :: r), none =>
    -- an input wire is removed
    simp only [tail]
    split_ifs
    exacts [(isStack_cons.1 hx.2).2, isStack_nil]
  | some (g :: r), some a =>
    -- a wire is replaced by two tails: the stack grows by one, and the level falls by one
    simp only [tail]
    split_ifs
    · exact isStack_nil
    obtain ⟨⟨hg, hl⟩, hr⟩ := isStack_cons.1 hx.2
    refine (hr.push fun g' h => ⟨kid_mem_desc hg h, ?_⟩).push fun g' h => ⟨kid_mem_desc hg h, ?_⟩
    · have := W.kid_level _ _ _ _ h
      omega
    · have := W.kid_level _ _ _ _ h
      have := length_push_le (o := W.kid g a true) (r := r)
      omega

/-- Lemma 25.4(a): a nonempty tail is again a stack of the program. -/
theorem IsVertex.next (hx : ρ.IsVertex B x) (h : ρ.next x e = some y) : ρ.IsVertex B y := by
  obtain ⟨h', rfl⟩ := next_eq_some h
  exact ⟨h', hx.isStack_tail e⟩

/-- Lemma 25.4(a): the tail of an edge has smaller rank. -/
theorem rank_next (hx : ρ.IsVertex B x) (h : ρ.next x e = some y) : rank L y < rank L x := by
  replace h := next_eq_some h
  obtain ⟨h, rfl⟩ := h
  match x, e with
  | none, none => exact sum_map_push_push_lt (r := []) (ρ.level _) (ρ.level _)
  | none, some _ => exact (h rfl).elim
  | some [], _ => exact (hx.1 rfl).elim
  | some (g :: r), none =>
    by_cases hg : W.level g = 0
    · simp [tail, rank, hg]
    · simp [tail, hg] at h
  | some (g :: r), some a =>
    by_cases hg : W.level g = 0
    · simp [tail, hg] at h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hg
    have key (z g') (h : W.kid g a z = some g') : W.level g' ≤ n := by
      have := W.kid_level _ _ _ _ h
      omega
    simpa [tail, rank, hn] using sum_map_push_push_lt (r := r) (key false) (key true)

/-- All stacks lie in a small finite set, in which ⋆ takes the place of the empty list. -/
theorem exists_finset_isVertex :
    ∃ S : Finset (Option (List W.Wire)), S.card ≤ (2 * N + 2) ^ (L + 2) ∧ {x | ρ.IsVertex B x} ⊆ S := by
  obtain ⟨S, hS, h⟩ := exists_finset_lists (ρ.desc B) (L + 2)
  refine ⟨S.image fun r => if r = [] then none else some r, ?_, fun x hx => ?_⟩
  · have := card_desc_le (B := B) (ρ := ρ)
    exact Finset.card_image_le.trans (hS.trans (Nat.pow_le_pow_left (by omega) _))
  · rw [Finset.mem_coe, Finset.mem_image]
    cases x with
    | none => exact ⟨[], h _ (by simp) (by simp), by simp⟩
    | some r => exact ⟨r, h r hx.2.1 fun _ => hx.2.mem, ite_eq_right hx.1⟩

theorem finite_isVertex : {x | ρ.IsVertex B x}.Finite :=
  let ⟨S, _, h⟩ := exists_finset_isVertex (B := B) (ρ := ρ)
  S.finite_toSet.subset h

/-- Lemma 25.4(b), with `2 * N + 2` for the paper's 2N + 1: a program has few stacks. -/
theorem ncard_isVertex_le : {x | ρ.IsVertex B x}.ncard ≤ (2 * N + 2) ^ (L + 2) :=
  let ⟨S, hS, h⟩ := exists_finset_isVertex (B := B) (ρ := ρ)
  (Set.ncard_le_ncard h S.finite_toSet).trans ((Set.ncard_coe_finset S).trans_le hS)

variable {c : V → F2} {coef : W.Wire → W.Ed → Table X} {v : W.Wire → Table X} {C : Table X}

/-- Lemma 25.4(c): the coefficients are blind to the window of the program. -/
theorem tab_mem (runs : W.Runs c coef v) (hC : C ∈ Bl ρ.win) (hx : ρ.IsVertex B x) (e) :
    tab C coef x e ∈ Bl ρ.win := by
  match x, e with
  | none, none => exact hC
  | none, some _ => exact zero_mem _
  | some [], _ => exact (hx.1 rfl).elim
  | some (g :: r), none =>
    simp only [tab]
    split_ifs
    exacts [one_mem_Bl, zero_mem _]
  | some (g :: r), some a =>
    simp only [tab]
    split_ifs
    exacts [zero_mem _, Bl.mono (runs.coef_mem g a) (win_subset (hx.2.mem List.mem_cons_self))]

/-- Lemma 25.4(c): the values of the stacks are blind to the window of the program. -/
theorem val_mem (runs : W.Runs c coef v) (hC : C ∈ Bl ρ.win) (hx : ρ.IsVertex B x) : ρ.val C v x ∈ Bl ρ.win := by
  cases x with
  | none =>
    have key (z) : (ρ.wire z).elim 1 v ∈ Bl ρ.win := by
      cases e : ρ.wire z with
      | none => exact one_mem_Bl
      | some g => exact Bl.mono (runs.val_mem g) (ρ.subset z g e)
    exact Bl.mul hC (Bl.mul (key _) (key _))
  | some r =>
    refine List.prod_induction (· ∈ Bl ρ.win) (fun _ _ => Bl.mul) one_mem_Bl fun f hf => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact Bl.mono (runs.val_mem g) (win_subset (hx.2.mem hg))

/-- The value at the tail of an edge, in a form that also covers the empty list. -/
theorem val_next : (ρ.next x e).elim 1 (ρ.val C v) = ((ρ.tail x e).map v).prod := by
  unfold next
  split_ifs with h
  · simp [h]
  · rfl

/-- Lemma 25.4(d): the value of a stack is the sum over its edges of the bit read, times the coefficient, times the
value of the tail. -/
theorem val_eq (runs : W.Runs c coef v) (hx : ρ.IsVertex B x) :
    ρ.val C v x = ∑ e, (scal x e).elim 1 c • (tab C coef x e * (ρ.next x e).elim 1 (ρ.val C v)) := by
  simp only [val_next, Fintype.sum_option]
  match x with
  | none => simp [val, scal, tab, tail, prod_map_push]
  | some [] => exact (hx.1 rfl).elim
  | some (g :: r) =>
    by_cases hg : W.level g = 0
    · funext p
      simp [val, scal, tab, tail, hg, runs.val_inp g hg]
    · simp [val, scal, tab, tail, hg, runs.val_eq g hg, prod_map_push, Finset.sum_mul, mul_assoc]

end Head

end Pke.IndependentFactors.Lane
