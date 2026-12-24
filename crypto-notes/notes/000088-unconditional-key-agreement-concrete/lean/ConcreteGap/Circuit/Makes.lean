import ConcreteGap.Circuit.Program

/-!
# Counting gates

The parties' circuit is described by saying which bits are computed from which, and at what cost. The judgement
`Makes e Γ s D y` says that the bits `y k`, for the indices `k` in `D`, are computed from the bits in the scope `Γ` with `s`
gates, by a circuit that is printed in polynomial time.

Everything depends on a *situation* `a : α`. It consists of the parameters, the counters of the loops that we are in, and
the values of the coins. The printer sees only `e a`, which leaves out the coins.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

/-- The bits that are at hand, on wires named by `ι`. -/
structure Scope (α ι : Type) where
  /-- The situations that can occur: all counters are in range. -/
  live : α → Prop
  /-- What is known about the bits on the wires. -/
  holds : α → (ι → F2) → Prop

variable {α α' ι ι' κ κ' : Type}

/-- A situation together with one more counter. -/
scoped macro "Counted " α:term:max : term => `(Σ _ : $α, ℕ)

/-- The printer sees the counter. -/
scoped macro "counted " e:term:max : term => `(Complexity.ext $e fun _ => ℕ)

namespace Scope
variable (Γ : Scope α ι)

/-- The scope after the bits `y` have been computed. -/
def push (D : α → κ → Prop) (y : α → κ → F2) : Scope α (ι ⊕ κ) :=
  ⟨Γ.live, fun a x => Γ.holds a (fun i => x (.inl i)) ∧ ∀ k, D a k → x (.inr k) = y a k⟩

/-- The scope inside a loop over the numbers below `n`. -/
def loop (n : α → ℕ) : Scope (Counted α) ι := ⟨fun p => Γ.live p.1 ∧ p.2 < n p.1, fun p => Γ.holds p.1⟩

/-- The scope inside a branch that is printed only if `c` holds. -/
def assume (c : α → Prop) : Scope α ι := ⟨fun a => Γ.live a ∧ c a, Γ.holds⟩

theorem live_push {D : α → κ → Prop} {y a} : (Γ.push D y).live a ↔ Γ.live a := .rfl
theorem live_loop {n p} : (Γ.loop n).live p ↔ Γ.live p.1 ∧ p.2 < n p.1 := .rfl
theorem live_assume {c a} : (Γ.assume c).live a ↔ Γ.live a ∧ c a := .rfl

end Scope

variable [Coded ι] [Coded ι'] [Coded κ] [Coded κ']

/-- The bits `y` are computed from the scope `Γ` with `s` gates. -/
def Makes (e : α → Tree) (Γ : Scope α ι) (s : α → ℕ) (D : α → κ → Prop) (y : α → κ → F2) : Prop :=
  ∃ (gates : α → List (Step ι)) (out : α → κ → Wire ι),
    PTime e gates ∧ PTime (ext e fun _ => κ) (fun p => out p.1 p.2) ∧ ∀ a, Γ.live a → (gates a).length ≤ s a ∧
      ∀ x v, Γ.holds a x → Solves (gates a) x v → ∀ k, D a k → fetch x v (gates a).length (out a k) = y a k

/-- The scope `Γ'` lies within `Γ`, so it has all of its bits. The map `π` forgets the additional counters. -/
class Within (e' : α' → Tree) (Γ' : Scope α' ι') (e : α → Tree) (Γ : Scope α ι) (π : outParam (α' → α)) : Prop where
  code : PTree e' fun a => e (π a)
  live : ∀ a, Γ'.live a → Γ.live (π a)
  wires : ∃ f : ι → ι', PTime enc f ∧ ∀ a x, Γ'.holds a x → Γ.holds (π a) fun i => x (f i)

variable {e : α → Tree} {e' : α' → Tree} {Γ : Scope α ι} {Γ' : Scope α' ι'} {π : α' → α}

instance Within.push [h : Within e' Γ' e Γ π] {D : α' → κ → Prop} {y} : Within e' (Γ'.push D y) e Γ π :=
  let ⟨_, hf, holds⟩ := h.wires
  ⟨h.code, h.live, _, hf.inl, fun a _ hx => holds a _ hx.1⟩

instance Within.loop [h : Within e' Γ' e Γ π] {n} : Within (counted e') (Γ'.loop n) e Γ fun p => π p.1 :=
  let ⟨f, hf, holds⟩ := h.wires
  ⟨h.code.pull _ ptree_ext, fun p hp => h.live p.1 hp.1, f, hf, fun p => holds p.1⟩

instance Within.assume [h : Within e' Γ' e Γ π] {c} : Within e' (Γ'.assume c) e Γ π :=
  ⟨h.code, fun a ha => h.live a ha.1, h.wires⟩

instance (priority := high) Within.refl : Within e Γ e Γ fun a => a :=
  ⟨.self, fun _ h => h, fun i => i, .self, fun _ _ h => h⟩

namespace Makes
variable {s t : α → ℕ} {D : α → κ → Prop} {y : α → κ → F2} {D' : α → κ' → Prop} {z : α → κ' → F2}

/-- Whatever can be computed in a scope can be computed within it. -/
theorem within (h : Makes e Γ s D y) [inside : Within e' Γ' e Γ π] :
    Makes e' Γ' (fun a => s (π a)) (fun a => D (π a)) fun a => y (π a) := by
  obtain ⟨gates, out, hgates, hout, right⟩ := h
  obtain ⟨f, hf, holds⟩ := inside.wires
  have hgates' := hgates.pull π inside.code
  have hout' : PTime (ext e' fun _ => κ) fun p => out (π p.1) p.2 := hout.pull _ (inside.code.ext_map _)
  have hf' : PTime (ext e' fun _ => ι) fun p => f p.2 := hf.pull _ PTime.var
  refine ⟨fun a => place (fun i => .inl (f i)) 0 (gates (π a)), fun a k => move (fun i => .inl (f i)) 0 (out (π a) k),
    by unfold place move freeze; dsimp only [Sum.elim_inl]; ptime, by unfold move freeze; dsimp only [Sum.elim_inl]; ptime,
    fun a live => ?_⟩
  obtain ⟨size, value⟩ := right (π a) (inside.live a live)
  refine ⟨by simpa using size, fun x v hx solves k hk => ?_⟩
  rw [length_place, ← Nat.zero_add (List.length _), fetch_move]
  exact value _ _ (holds a x hx) (Solves.right (first := []) solves) k hk

/-- Outputs may be renamed, repeated or dropped, and the cost may be rounded up. -/
theorem reindex (h : Makes e Γ s D y) (f : α → κ' → κ) (hf : PTime (ext e fun _ => κ') fun p => f p.1 p.2)
    (cost : ∀ a, Γ.live a → s a ≤ t a) (value : ∀ a, Γ.live a → ∀ k, D' a k → D a (f a k) ∧ y a (f a k) = z a k) :
    Makes e Γ t D' z := by
  obtain ⟨gates, out, hgates, hout, right⟩ := h
  refine ⟨gates, fun a k => out a (f a k), hgates, by ptime, fun a live =>
    ⟨(right a live).1.trans (cost a live), fun x v hx solves k hk => ?_⟩⟩
  exact ((right a live).2 x v hx solves _ (value a live k hk).1).trans (value a live k hk).2

theorem mono (h : Makes e Γ s D y) (cost : ∀ a, Γ.live a → s a ≤ t a) : Makes e Γ t D y :=
  h.reindex (fun _ k => k) .var cost fun _ _ _ hk => ⟨hk, rfl⟩

/-- Input wires and constants cost nothing. -/
theorem wires (w : α → κ → ι ⊕ F2) (hw : PTime (ext e fun _ => κ) fun p => w p.1 p.2)
    (value : ∀ a x, Γ.holds a x → ∀ k, D a k → (w a k).elim x id = y a k) : Makes e Γ (fun _ => 0) D y := by
  refine ⟨fun _ => [], fun a k => (w a k).elim .inl fun c => .inr (.inl c), .const _, by ptime, fun a _ =>
    ⟨le_rfl, fun x v hx _ k hk => ?_⟩⟩
  rw [← value a x hx k hk]
  dsimp only
  cases w a k <;> rfl

/-- The bits that were computed last are at hand. -/
theorem last : Makes e (Γ.push D y) (fun _ => 0) D y :=
  wires (fun _ k => .inl (.inr k)) (by ptime) fun _ _ hx => hx.2

/-- Compute `y` once, and then use it for free. -/
theorem bind (first : Makes e Γ s D y) (rest : Makes e (Γ.push D y) (fun _ => 0) D y → Makes e (Γ.push D y) t D' z) :
    Makes e Γ (fun a => s a + t a) D' z := by
  obtain ⟨gates, out, hgates, hout, right⟩ := first
  obtain ⟨gates', out', hgates', hout', right'⟩ := rest last
  refine ⟨fun a => gates a ++ place (fun i => i.elim .inl fun k => out a k) (gates a).length (gates' a),
    fun a k => move (fun i => i.elim .inl fun k => out a k) (gates a).length (out' a k),
    by unfold place move freeze; ptime, by unfold move freeze; ptime, fun a live =>
      ⟨by simpa using Nat.add_le_add (right a live).1 (right' a live).1, fun x v hx solves k hk => ?_⟩⟩
  rw [List.length_append, length_place, fetch_move]
  exact (right' a live).2 _ _ ⟨hx, (right a live).2 x v hx solves.left⟩ solves.right k hk

/-- One gate. -/
theorem gate (op : α → F2 → F2 → F2) (hop : PTime e op) (i j : ι) {w : α → F2}
    (value : ∀ a x, Γ.holds a x → op a (x i) (x j) = w a) :
    Makes e Γ (fun _ => 1) (fun _ (_ : Unit) => True) fun a _ => w a :=
  ⟨fun a => [(op a, .inl i, .inl j)], fun _ _ => .inr (.inr 0), by ptime, .const _, fun a _ =>
    ⟨le_rfl, fun x _ hx solves _ _ => (solves 0 Nat.one_pos).trans (value a x hx)⟩⟩

/-- Independent circuits side by side. -/
theorem each (n : α → ℕ) {s : Counted α → ℕ} {D : Counted α → κ → Prop} {y : Counted α → κ → F2}
    (body : Makes (counted e) (Γ.loop n) s D y) (hn : PTime e n) :
    Makes e Γ (fun a => ∑ i ∈ range (n a), s ⟨a, i⟩) (fun a (k : ℕ × κ) => k.1 < n a ∧ D ⟨a, k.1⟩ k.2)
      fun a k => y ⟨a, k.1⟩ k.2 := by
  obtain ⟨gates, out, hgates, hout, right⟩ := body
  obtain ⟨gates, rfl⟩ : ∃ g : α → ℕ → _, gates = fun p => g p.1 p.2 := ⟨fun a i => gates ⟨a, i⟩, rfl⟩
  obtain ⟨out, rfl⟩ : ∃ o : α → ℕ → κ → _, out = fun p => o p.1 p.2 := ⟨fun a i => out ⟨a, i⟩, rfl⟩
  dsimp only at hout
  refine ⟨fun a => placeAll (fun _ i => .inl i) (gates a) (n a),
    fun a k => freeze (offset (gates a) (k.1 + 1)) (move (fun i => .inl i) (offset (gates a) k.1) (out a k.1 k.2)),
    by unfold placeAll offset place move freeze; dsimp only [Sum.elim_inl]; ptime,
    by unfold offset move freeze; dsimp only [Sum.elim_inl]; ptime, fun a live => ?_⟩
  rw [length_placeAll]
  refine ⟨sum_le_sum fun i hi => (right ⟨a, i⟩ ⟨live, mem_range.1 hi⟩).1, fun x v hx solves k hk => ?_⟩
  rw [fetch_freeze (offset_mono hk.1), offset_succ, fetch_move]
  exact (right ⟨a, k.1⟩ ⟨live, hk.1⟩).2 _ _ hx (solves.part hk.1) _ hk.2

/-- A loop whose state after `i` rounds is the string `y i` of `w i` bits, and is empty at first. -/
theorem loop (n : α → ℕ) (w : α → ℕ → ℕ) (y : α → ℕ → ℕ → F2) {s : Counted α → ℕ} (empty : ∀ a, w a 0 = 0)
    (body : Makes (counted e) ((Γ.loop n).push (fun p k => k < w p.1 p.2) fun p => y p.1 p.2) s
      (fun p k => k < w p.1 (p.2 + 1)) fun p => y p.1 (p.2 + 1))
    (hn : PTime e n) (hw : PTime (ext e fun _ => ℕ) fun p => w p.1 p.2) :
    Makes e Γ (fun a => ∑ i ∈ range (n a), s ⟨a, i⟩) (fun a k => k < w a (n a)) fun a => y a (n a) := by
  obtain ⟨gates, out, hgates, hout, right⟩ := body
  obtain ⟨gates, rfl⟩ : ∃ g : α → ℕ → _, gates = fun p => g p.1 p.2 := ⟨fun a i => gates ⟨a, i⟩, rfl⟩
  obtain ⟨out, rfl⟩ : ∃ o : α → ℕ → ℕ → _, out = fun p => o p.1 p.2 := ⟨fun a i => out ⟨a, i⟩, rfl⟩
  dsimp only at hout
  -- The printer keeps the list of the wires that carry the state.
  let zero : Wire ι := .inr (.inl 0)
  let feed (l : List (Wire ι)) (i : ι ⊕ ℕ) : Wire ι := i.elim .inl fun k => l.getD k zero
  let next (a i l) := (List.range (w a (i + 1))).map fun k => move (feed l) (offset (gates a) i) (out a i k)
  obtain ⟨state, start, step⟩ : ∃ state : α → ℕ → List (Wire ι), (∀ a, state a 0 = []) ∧
      ∀ a i, state a (i + 1) = next a i (state a i) := ⟨fun a i => i.rec [] (next a), fun _ => rfl, fun _ _ => rfl⟩
  have hstate : PTime (ext e fun _ => ℕ) fun p => state p.1 p.2 := by
    -- The list stays short, since a wire that is only passed on was made in an earlier round.
    let made (a i) := zero :: (List.range i).flatMap fun j => next a j []
    have hmade : PTime (ext e fun _ => ℕ) fun p => made p.1 p.2 := by unfold made next feed offset move freeze; ptime
    have among (a m i) (hi : i ≤ m) : ∀ u ∈ state a i, u ∈ made a m := by
      induction i with
      | zero => simp [start]
      | succ i ih =>
        rw [step]
        refine List.forall_mem_map.2 fun k hk => ?_
        have fresh : move (feed []) (offset (gates a) i) (out a i k) ∈ made a m :=
          .tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨k, hk, rfl⟩⟩)
        rcases h : out a i k with (_ | k') | _ <;> rw [h] at fresh
        · exact fresh
        · have old : (state a i).getD k' zero ∈ made a m := by
            rw [List.getD_eq_getElem?_getD]
            cases found : (state a i)[k']? with
            | none => exact .head _
            | some u => exact ih (by omega) u (List.mem_of_getElem? found)
          change freeze _ ((state a i).getD k' zero) ∈ _
          generalize (state a i).getD k' zero = u at old
          rcases u with _ | _ | g
          · exact old
          · exact old
          · simp only [freeze, Sum.elim_inr]; split_ifs; exacts [old, .head _]
        · exact fresh
    refine PTime.recurrence_of_small (σ := fun (p : Counted α) i => state p.1 i) (f := fun p => next p.1) (n := fun p => p.2)
      (b := fun p => (∑ j ∈ range p.2, w p.1 (j + 1)) * ((enc (made p.1 p.2)).size + 1) + 1) (fun p i _ => step p.1 i) .var
      ((PTime.const []).congr fun p => start p.1) (by unfold next feed offset move freeze; ptime)
      (((PTime.pbound (by ptime)).mul (PBound.add hmade.size (.const 1))).add (.const 1)) fun p i hi => ?_
    refine (size_enc_list_le fun u hu => size_enc_le_of_mem (among p.1 p.2 i hi u hu)).trans ?_
    gcongr
    cases i with
    | zero => simp [start]
    | succ i => simpa [step, next] using single_le_sum (f := fun j => w p.1 (j + 1)) (by simp) (mem_range.2 hi)
  refine ⟨fun a => placeAll (fun i => feed (state a i)) (gates a) (n a), fun a k => (state a (n a)).getD k zero,
    by unfold placeAll feed offset place move freeze; ptime, by ptime, fun a live => ?_⟩
  rw [length_placeAll]
  refine ⟨sum_le_sum fun i hi => (right ⟨a, i⟩ ⟨live, mem_range.1 hi⟩).1, fun x v hx solves => ?_⟩
  suffices ∀ i ≤ n a, ∀ k < w a i, fetch x v (offset (gates a) i) ((state a i).getD k zero) = y a i k from this _ le_rfl
  intro i hi
  induction i with
  | zero => simp [empty]
  | succ i ih =>
    intro k hk
    rw [show (state a (i + 1)).getD k zero = move (feed (state a i)) (offset (gates a) i) (out a i k) by
      simp [step, next, hk], offset_succ, fetch_move]
    exact (right ⟨a, i⟩ ⟨live, hi⟩).2 (fun k => fetch x v (offset (gates a) i) (feed (state a i) k)) _ ⟨hx, ih (by omega)⟩
      (solves.part hi) k hk

/-- A choice between two circuits, which the printer makes. -/
theorem cases (c : α → Prop) [DecidablePred c] (yes : Makes e (Γ.assume c) s D y) (no : Makes e (Γ.assume (¬c ·)) t D y)
    (hc : PDec e c) : Makes e Γ (fun a => if c a then s a else t a) D y := by
  obtain ⟨gates, out, hgates, hout, right⟩ := yes
  obtain ⟨gates', out', hgates', hout', right'⟩ := no
  refine ⟨fun a => if c a then gates a else gates' a, fun a k => if c a then out a k else out' a k, by ptime, by ptime,
    fun a live => ?_⟩
  dsimp only
  split_ifs with h
  exacts [right a ⟨live, h⟩, right' a ⟨live, h⟩]

end Makes
end ConcreteGap.Circuit
