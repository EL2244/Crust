import Foundations.Math.ListSum
import Foundations.PolyTime.Calculus.Tactic

/-! Code sizes, bounds, and rules for three kinds of loop: along a list, with a counter, and by list recursion. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

/-! ## Sizes -/

theorem size_enc_list {β : Type} [Coded β] (l : List β) :
    (enc l).size = (l.map fun b => (enc b).size + 1).sum + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change (enc b).size + (enc l).size + 1 = _
    rw [ih, List.map_cons, List.sum_cons]
    omega
theorem size_enc_cons {β : Type} [Coded β] (b : β) (l : List β) :
    (enc (b :: l)).size = (enc b).size + (enc l).size + 1 := rfl
theorem size_enc_append {β : Type} [Coded β] (l l' : List β) :
    (enc (l ++ l')).size + 1 = (enc l).size + (enc l').size := by
  simpa [enc] using Tree.size_ofList_append (l.map enc) (l'.map enc)
theorem size_enc_le_of_sublist {β : Type} [Coded β] {l l' : List β} (h : l.Sublist l') :
    (enc l).size ≤ (enc l').size := by
  rw [size_enc_list, size_enc_list]
  exact Nat.succ_le_succ ((h.map _).sum_le_sum (by simp))
theorem size_enc_le_of_mem {β : Type} [Coded β] {l : List β} {b : β} (h : b ∈ l) : (enc b).size ≤ (enc l).size :=
  le_trans (by rw [size_enc_cons]; omega) (size_enc_le_of_sublist (List.singleton_sublist.2 h))
theorem length_lt_size_enc {β : Type} [Coded β] (l : List β) : l.length < (enc l).size :=
  (List.length_map enc).ge.trans_lt (Tree.length_lt_size_ofList (l.map enc))
theorem size_enc_list_le {β : Type} [Coded β] {l : List β} {k : ℕ} (h : ∀ b ∈ l, (enc b).size ≤ k) :
    (enc l).size ≤ l.length * (k + 1) + 1 :=
  (size_enc_list l).trans_le (Nat.succ_le_succ (sum_map_le_length_mul fun b hb => Nat.succ_le_succ (h b hb)))
theorem size_enc_nat (n : ℕ) : (enc n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + (enc n).size + 1 = _
    omega

/-- A number computable in polynomial time has a polynomial bound. -/
theorem PTime.pbound {n : α → ℕ} (h : PTime e n) : PBound e n := h.size.of_le fun a => by rw [size_enc_nat]; omega
theorem PBound.size_enc_nat {n : α → ℕ} (h : PBound e n) : PSize e n :=
  (((PBound.const 2).mul h).add (.const 1)).of_le fun _ => (Unif.size_enc_nat _).le
/-- A list of polynomial length whose entries have polynomial size has a code of polynomial size. -/
theorem PSize.list {l : ∀ a, List (β a)} (len : PBound e fun a => (l a).length)
    (mem : PSize (fun p : Σ a, {x // x ∈ l a} => e p.1) fun p => p.2.1) : PSize e l :=
  let ⟨_, hb, le⟩ := Bounded.of_psize (β := fun a => {x // x ∈ l a}) mem
  ((len.mul (hb.add (.const 1))).add (.const 1)).of_le fun a => size_enc_list_le fun x hx => le a ⟨x, hx⟩
theorem Bounded.psize_list {l : ∀ a, List (β a)} (h : Bounded e β) (len : PBound e fun a => (l a).length) :
    PSize e l := .list len ((h.pull _ .self).psize _)
/-- Lists of bounded length: if the entries form a bounded type and `n` is polynomially bounded,
then the lists of length at most `n a` form a bounded type. -/
theorem Bounded.list {n : α → ℕ} (h : Bounded e β) (hn : PBound e n) :
    Bounded e fun a => {l : List (β a) // l.length ≤ n a} :=
  .of_psize ((h.pull _ .self).psize_list ((hn.pull _ .self).of_le fun p => p.2.2))

/-! ## Bounds in terms of a number, and bounds uniform in a variable -/

/-- A quantity polynomially bounded in a number at least two is at most a fixed power of that number. -/
theorem PBound.exists_le_pow {m n : α → ℕ} (hm : PBound (fun a => enc (n a)) m) (two : ∀ a, 2 ≤ n a) :
    ∃ c, ∀ a, m a ≤ n a ^ c := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨3 * c, fun a => (hc a).trans ?_⟩
  have base : 2 * n a + 2 ≤ n a ^ 3 := by monomial_bound two a
  rw [pow_mul, Unif.size_enc_nat]
  exact Nat.pow_le_pow_left base c

/-- A power stays bounded when its base is exchanged for a number polynomial in that base. -/
theorem PBound.pow_of_base {m n v : α → ℕ} (hm : PBound (fun a => enc (n a)) m) (two : ∀ a, 2 ≤ n a)
    (bd : PBound e fun a => n a ^ v a) : PBound e fun a => m a ^ v a :=
  let ⟨c, hc⟩ := hm.exists_le_pow two
  (bd.pow c).of_le fun a => (Nat.pow_le_pow_left (hc a) _).trans_eq (pow_right_comm ..)

/-- A bound that may depend on an extra variable can be made uniform over the small values of that variable. -/
theorem PBound.uniform {m : ∀ a, β a → ℕ} {k : α → ℕ} (hm : PBound (ext e β) fun p => m p.1 p.2) (hk : PBound e k) :
    ∃ b, PBound e b ∧ ∀ a x, (enc x).size ≤ k a → m a x ≤ b a :=
  let ⟨c, hc⟩ := hm
  ⟨_, ((PBound.size.add hk).add (.const 2)).pow c, fun a x h =>
    (hc ⟨a, x⟩).trans (Nat.pow_le_pow_left (by simp only [ext, Tree.size]; omega) c)⟩
/-- A bound that may depend on an extra variable of bounded type can be made independent of the variable. -/
theorem PBound.exists_forall_le {m : (Σ a, β a) → ℕ} (hm : PBound (ext e β) m) (hβ : Bounded e β) :
    ∃ b, PBound e b ∧ ∀ p, m p ≤ b p.1 :=
  let ⟨_, hk, le⟩ := hβ
  let ⟨b, hb, le'⟩ := PBound.uniform (m := fun a x => m ⟨a, x⟩) hm hk
  ⟨b, hb, fun p => le' p.1 p.2 (le p.1 p.2)⟩
/-- If a type is bounded given an extra number, then one bound serves for all small values of that number. -/
theorem Bounded.uniform {β : α → ℕ → Type} [∀ a n, Coded (β a n)] {b : α → ℕ}
    (hβ : Bounded (ext e fun _ => ℕ) fun p => β p.1 p.2) (hb : PBound e b) :
    ∃ c, PBound e c ∧ ∀ a, ∀ n ≤ b a, ∀ x : β a n, (enc x).size ≤ c a :=
  let ⟨c, hc, h⟩ := hβ
  let ⟨c', hc', h'⟩ := PBound.uniform (m := fun a n => c ⟨a, n⟩) hc hb.size_enc_nat
  ⟨c', hc', fun a n le x => (h ⟨a, n⟩ x).trans (h' a n (by rw [size_enc_nat, size_enc_nat]; omega))⟩

/-! ## Rules for loops -/

/-- A loop that consumes a list from the front, with state `σ a i` once `i` entries have been read. -/
theorem PTree.along {l : α → List Tree} {σ : α → ℕ → Tree} {b : α → ℕ} (hl : PTree e fun a => .ofList (l a))
    (start : PTree e fun a => σ a 0) (hb : PBound e b) (small : ∀ a, ∀ i ≤ (l a).length, (σ a i).size ≤ b a)
    (step : PTree (fun p : Σ a, Fin (l a).length => .node (.node (e p.1) (σ p.1 p.2)) (l p.1)[p.2])
      fun p => σ p.1 (p.2 + 1)) : PTree e fun a => σ a (l a).length := by
  let τ (a : α) (i : ℕ) : Tree := .node (.node (e a) (σ a i)) (.ofList ((l a).drop i))
  let P := {p : α × ℕ // p.2 < (l p.1).length}
  have state : PTree (fun p : P => τ p.1.1 p.1.2) fun p => τ p.1.1 p.1.2 := .self
  have rest (p : P) : Tree.ofList ((l p.1.1).drop p.1.2) =
      .node ((l p.1.1)[p.1.2]'p.2) (.ofList ((l p.1.1).drop (p.1.2 + 1))) := by
    rw [List.drop_eq_getElem_cons p.2]; rfl
  have next := step.pull (fun p : P => ⟨p.1.1, p.1.2, p.2⟩)
    (state.fst.node (state.snd.fst.congr fun p => (congrArg Tree.fst (rest p)).symm))
  refine (PTree.loop (σ := τ) (c := fun a i => .ofList ((l a).drop i)) ((PTree.self.node start).node hl)
    (hl.size.of_le fun a => (Tree.length_lt_size_ofList _).le) (((PBound.size.add hb).add hl.size).add (.const 2))
    (fun a i hi => ?_) PTree.self.snd (fun a i hi => ?_) (fun a => by rw [List.drop_length]; rfl)
    ((state.fst.fst.node next).node (state.snd.snd.congr fun p => (congrArg Tree.snd (rest p)).symm))).fst.snd
  · have := small a i hi
    have := Tree.size_ofList_append ((l a).take i) ((l a).drop i)
    have := (Tree.ofList ((l a).take i)).size_pos
    simp only [τ, Tree.size, List.take_append_drop] at *
    omega
  · exact fun h => nomatch (rest ⟨(a, i), hi⟩).symm.trans h

/-- A loop with a counter, described by its sequence of states, whose type may change from step to step. -/
theorem PTime.trajectory {δ : α → ℕ → Type} [∀ a i, Coded (δ a i)] {σ : ∀ a i, δ a i} {n b : α → ℕ}
    (hn : PTime e n) (start : PTime e fun a => σ a 0) (hb : PBound e b)
    (small : ∀ a, ∀ i ≤ n a, (enc (σ a i)).size ≤ b a)
    (step : PTime (fun p : Σ a, Fin (n a) => .node (ext e (fun a => Fin (n a)) p) (enc (σ p.1 p.2)))
      fun p => σ p.1 (p.2 + 1)) : PTime e fun a => σ a (n a) := by
  let τ (a : α) (i : ℕ) : Tree := .node (enc i) (enc (σ a i))
  let P := Σ a, Fin (List.replicate (n a) Tree.nil).length
  have state : PTree (fun p : P => .node (.node (e p.1) (τ p.1 p.2)) (List.replicate (n p.1) Tree.nil)[p.2])
      fun p => .node (e p.1) (τ p.1 p.2) := PTree.self.fst
  have next := PTree.pull step (fun p : P => ⟨p.1, p.2.cast List.length_replicate⟩)
    ((state.fst.node state.snd.fst).node state.snd.snd)
  refine (PTree.along (σ := τ) hn ((PTree.const .nil).node start) ((hn.size.add hb).add (.const 1))
    (fun a i hi => ?_) (((PTree.const .nil).node state.snd.fst).node next)).snd.congr fun a => ?_
  · rw [List.length_replicate] at hi
    have := small a i hi
    simp only [τ, Tree.size, size_enc_nat]
    omega
  · rw [List.length_replicate]; rfl

/-- A recursively defined sequence with small terms. -/
theorem PTime.recurrence_of_small {σ : ∀ a, ℕ → β a} {f : ∀ a, ℕ → β a → β a} {n b : α → ℕ}
    (h : ∀ a, ∀ i < n a, σ a (i + 1) = f a i (σ a i)) (hn : PTime e n) (start : PTime e fun a => σ a 0)
    (hf : PTime (ext (ext e fun _ => ℕ) fun p => β p.1) fun p => f p.1.1 p.1.2 p.2) (hb : PBound e b)
    (small : ∀ a, ∀ i ≤ n a, (enc (σ a i)).size ≤ b a) : PTime e fun a => σ a (n a) :=
  PTime.trajectory hn start hb small
    ((hf.pull (fun p : Σ a, Fin (n a) => ⟨⟨p.1, p.2⟩, σ p.1 p.2⟩) .self).congr fun p => h _ _ p.2.2)
/-- A recursively defined sequence with values in a bounded type. -/
theorem PTime.recurrence {σ : ∀ a, ℕ → β a} {f : ∀ a, ℕ → β a → β a} {n : α → ℕ} (hβ : Bounded e β)
    (h : ∀ a, ∀ i < n a, σ a (i + 1) = f a i (σ a i)) (hn : PTime e n) (start : PTime e fun a => σ a 0)
    (hf : PTime (ext (ext e fun _ => ℕ) fun p => β p.1) fun p => f p.1.1 p.1.2 p.2) :
    PTime e fun a => σ a (n a) :=
  let ⟨_, hb, le⟩ := hβ
  .recurrence_of_small h hn start hf hb fun _ _ _ => le _ _
/-- A recursively defined sequence of numbers that is bounded. -/
theorem PTime.natRecurrence {σ : α → ℕ → ℕ} {f : α → ℕ → ℕ → ℕ} {n b : α → ℕ}
    (h : ∀ a, ∀ i < n a, σ a (i + 1) = f a i (σ a i)) (hn : PTime e n) (start : PTime e fun a => σ a 0)
    (hf : PTime (ext (ext e fun _ => ℕ) fun _ => ℕ) fun p => f p.1.1 p.1.2 p.2) (hb : PBound e b)
    (small : ∀ a, ∀ i ≤ n a, σ a i ≤ b a) : PTime e fun a => σ a (n a) :=
  .recurrence_of_small h hn start hf hb.size_enc_nat fun a i hi => by
    have := small a i hi
    simp only [size_enc_nat]
    omega
/-- Iteration of a function when the intermediate values are small. -/
theorem PTime.iterate_of_small {f : ∀ a, β a → β a} {n b : α → ℕ} {x : ∀ a, β a}
    (hf : PTime (ext e β) fun p => f p.1 p.2) (hn : PTime e n) (hx : PTime e x) (hb : PBound e b)
    (small : ∀ a, ∀ i ≤ n a, (enc ((f a)^[i] (x a))).size ≤ b a) : PTime e fun a => (f a)^[n a] (x a) :=
  .recurrence_of_small (σ := fun a i => (f a)^[i] (x a)) (f := fun a _ => f a)
    (fun _ _ _ => Function.iterate_succ_apply' ..) hn hx (by ptime [hf.substAlong, PTree.self]) hb small
@[ptime] theorem PTime.iterate {f : ∀ a, β a → β a} {n : α → ℕ} {x : ∀ a, β a} (hβ : Bounded e β)
    (hf : PTime (ext e β) fun p => f p.1 p.2) (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => (f a)^[n a] (x a) :=
  let ⟨_, hb, le⟩ := hβ
  .iterate_of_small hf hn hx hb fun _ _ _ => le _ _

variable {l : ∀ a, List (β a)}

/-- A left fold over a list when the intermediate results are small. -/
theorem PTime.foldl_of_small {f : ∀ a, γ a → β a → γ a} {x : ∀ a, γ a} {b : α → ℕ}
    (hl : PTime e l) (hx : PTime e x) (hf : PTime (ext (ext e γ) fun p => β p.1) fun p => f p.1.1 p.1.2 p.2)
    (hb : PBound e b) (small : ∀ a i, (enc (((l a).take i).foldl (f a) (x a))).size ≤ b a) :
    PTime e fun a => (l a).foldl (f a) (x a) := by
  let σ (a : α) (i : ℕ) : γ a := ((l a).take i).foldl (f a) (x a)
  have lt (p : Σ a, Fin ((l a).map enc).length) : p.2 < (l p.1).length := by simpa using p.2.2
  refine (PTree.along (σ := fun a i => enc (σ a i)) hl hx hb (fun a i _ => small a i)
    (PTree.congr (hf.pull (fun p => ⟨⟨p.1, σ p.1 p.2⟩, (l p.1)[p.2.1]'(lt p)⟩) (PTree.self.congr fun p => ?_))
      fun p => congrArg enc ?_)).congr fun a => by simp [σ]
  · simp [ext]
  · simp only [σ, List.take_succ_eq_append_getElem (lt p), List.foldl_append, List.foldl_cons, List.foldl_nil]
@[ptime] theorem PTime.foldl {f : ∀ a, γ a → β a → γ a} {x : ∀ a, γ a} (hγ : Bounded e γ)
    (hl : PTime e l) (hx : PTime e x) (hf : PTime (ext (ext e γ) fun p => β p.1) fun p => f p.1.1 p.1.2 p.2) :
    PTime e fun a => (l a).foldl (f a) (x a) :=
  let ⟨_, hb, le⟩ := hγ
  .foldl_of_small hl hx hf hb fun _ _ => le _ _

@[ptime] theorem PTime.reverse (hl : PTime e l) : PTime e fun a => (l a).reverse :=
  (PTree.reverse hl).congr fun _ => congrArg Tree.ofList List.map_reverse

/-- A function defined by list recursion, with small values on the suffixes of the list. -/
theorem PTime.listRec {σ : ∀ a, List (β a) → γ a} {f : ∀ a, β a → γ a → γ a} {b : α → ℕ}
    (h : ∀ a x s, σ a (x :: s) = f a x (σ a s)) (hl : PTime e l) (start : PTime e fun a => σ a [])
    (hf : PTime (ext (ext e γ) fun p => β p.1) fun p => f p.1.1 p.2 p.1.2) (hb : PBound e b)
    (small : ∀ a s, s <:+ l a → (enc (σ a s)).size ≤ b a) : PTime e fun a => σ a (l a) := by
  have fold (a : α) (s : List (β a)) : s.reverse.foldl (fun y x => f a x y) (σ a []) = σ a s := by
    induction s with
    | nil => rfl
    | cons x s ih => rw [List.reverse_cons, List.foldl_append, ih, h]; rfl
  refine (PTime.foldl_of_small (f := fun a y x => f a x y) hl.reverse start hf hb fun a i => ?_).congr
    fun a => (fold a _).symm
  rw [List.take_reverse, fold]
  exact small a _ (List.drop_suffix ..)

@[ptime] theorem PTime.succ {n : α → ℕ} (hn : PTime e n) : PTime e fun a => (n a).succ := PTree.node (.const .nil) hn

@[ptime] theorem PTime.length (hl : PTime e l) : PTime e fun a => (l a).length :=
  .listRec (σ := fun _ s => s.length) (f := fun _ _ n => n.succ) (fun _ _ _ => rfl) hl (.const 0) (by ptime)
    (PBound.size_enc_nat hl.size) fun a s hs => by
      have := hs.length_le
      have := length_lt_size_enc (l a)
      simp only [size_enc_nat]
      omega

/-- The size of the parameter code is computable in polynomial time. -/
theorem ptime_size : PTime e fun a => (e a).size :=
  (PTime.length (l := fun a => (e a).word) PTree.self.word).congr fun _ => (Tree.length_word _).symm

end Pke.Unif
