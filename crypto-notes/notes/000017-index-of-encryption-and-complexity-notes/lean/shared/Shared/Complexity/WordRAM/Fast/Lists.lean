import Shared.Complexity.WordRAM.Fast.Numbers

/-! # Lists and sorting -/

noncomputable section

namespace Complexity.WordRAM

variable {α : Type} [Stored α] {β γ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)] {T m n : α → ℕ}
  {l l' : ∀ a, List (β a)}

theorem Small.prod {I : ∀ a, β a → Prop} {J : ∀ a, γ a → Prop} (h : Small T I) (h' : Small T J) :
    Small T fun a (p : β a × γ a) => I a p.1 ∧ J a p.2 := fun k =>
  let ⟨c, h⟩ := h k
  let ⟨d, h'⟩ := h' k
  ⟨c + d, fun a B ad _ hp => ⟨fits_mono (h a B ad _ hp.1) (ad.pow_le (by omega)), fits_mono (h' a B ad _ hp.2) (ad.pow_le (by omega))⟩⟩

/-- A pass over a list, in which the member `b` takes the time `C a b`. -/
theorem Fast.foldl {z : ∀ a, γ a} (φ : ∀ a, γ a → β a → γ a) (C : ∀ a, β a → ℕ) (hl : Fast T l) (hz : Fast T z)
    (small : Small T fun a s => ∃ pre, pre <+: l a ∧ s = pre.foldl (φ a) (z a))
    (hφ : Fast (fun p : {p : Σ a, γ a × β a // p.2.2 ∈ l p.1} => C p.1.1 p.1.2.2) fun p => φ p.1.1 p.1.2.1 p.1.2.2)
    (time : Within T fun a => ((l a).map (C a)).sum + (l a).length) : Fast T fun a => (l a).foldl (φ a) (z a) := by
  let I (a : α) (s : γ a × List (β a)) := ∃ pre, l a = pre ++ s.2 ∧ s.1 = pre.foldl (φ a) (z a)
  have rest : Small T fun a (s : List (β a)) => s ⊆ l a := hl.small_one fun _ _ _ _ fits _ sub b mem => fits b (sub mem)
  have mem (p : {p : Σ a, γ a × List (β a) // I p.1 p.2 ∧ ¬p.2.2 = []}) : p.1.2.2.head p.2.2 ∈ l p.1.1 := by
    obtain ⟨_, eq, -⟩ := p.2.1
    rw [eq]
    exact List.mem_append_right _ (List.head_mem _)
  have one : Fast (fun p : {p : Σ a, γ a × List (β a) // I p.1 p.2 ∧ ¬p.2.2 = []} => (p.1.2.2.head?.map (C p.1.1)).getD 0)
      fun p => φ p.1.1 p.1.2.1 (p.1.2.2.head p.2.2) :=
    hφ.call (fun p : {p : Σ a, γ a × List (β a) // I p.1 p.2 ∧ ¬p.2.2 = []} => ⟨⟨p.1.1, p.1.2.1, p.1.2.2.head p.2.2⟩, mem p⟩) (by fast)
      fun p => by rw [List.head?_eq_some_head p.2.2]; exact le_rfl
  obtain ⟨f, hf, last⟩ := Fast.while (T := T) I (fun _ s => ¬s.2 = []) (fun a s _ ne => (φ a s.1 (s.2.head ne), s.2.tail))
    (fun a s => (s.2.head?.map (C a)).getD 0) (fun a s => (s.2.map (C a)).sum + s.2.length) (hz.pair hl)
    (fun k => (small.prod rest k).imp fun _ h a B ad s ⟨pre, eq, eq'⟩ =>
      h a B ad s ⟨⟨pre, ⟨_, eq.symm⟩, eq'⟩, eq ▸ List.subset_append_right ..⟩) (by fast)
    (by fast)
    (fun _ => ⟨[], rfl, rfl⟩) time (by
      rintro a ⟨s, _ | ⟨b, u⟩⟩ ⟨pre, eq, eq'⟩ ne
      · exact absurd rfl ne
      · exact ⟨⟨pre ++ [b], by simp [eq], by simp [← eq']⟩, by simp; omega⟩)
  refine hf.fst.congr fun a => ?_
  obtain ⟨⟨pre, eq, eq'⟩, nil⟩ := last a
  rw [eq, eq', not_not.1 nil, List.append_nil]

theorem Fast.reverseAppend (hl : Fast T l) (hl' : Fast T l') (le : ∀ a, (l a).length ≤ T a) :
    Fast T fun a => (l a).reverse ++ l' a := by
  refine (hl.foldl (fun _ s b => b :: s) (fun _ _ => 0) hl' ((hl.pair hl').small_one ?_) (by fast)
    (Within.self.mono (by simpa using le))).congr fun a => by simp
  rintro a B - - fits _ ⟨pre, h, rfl⟩ b mem
  rcases (by simpa using mem : b ∈ pre ∨ b ∈ l' a) with mem | mem
  exacts [fits.1 b (h.subset mem), fits.2 b mem]

@[fast_rule] theorem Fast.reverse (hl : Fast T l) (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => (l a).reverse :=
  (hl.reverseAppend .nil le).congr fun _ => by simp
@[fast_rule] theorem Fast.append (hl : Fast T l) (hl' : Fast T l') (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => l a ++ l' a :=
  ((hl.reverse le).reverseAppend hl' (by simpa using le)).congr fun _ => by simp

/-- The length of a list, and the list as an array. -/
theorem Fast.index (hl : Fast T l) (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => ((l a).length, fun i : ℕ => (l a)[i]?) := by
  have fold {β : Type} (l : List β) : l.foldl (fun (s : ℕ × (ℕ → Option β)) b => (s.1 + 1, Function.update s.2 s.1 (.some b)))
      (0, fun _ => .none) = (l.length, fun i : ℕ => l[i]?) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih =>
      rw [List.foldl_append, ih]
      refine Prod.ext (by simp) (funext fun i => ?_)
      simp only [List.foldl, Function.update_apply]
      grind
  refine (hl.foldl (z := fun _ => (0, fun _ => .none))
    (fun a (s : ℕ × (ℕ → Option (β a))) b => (s.1 + 1, Function.update s.2 s.1 (.some b))) (fun _ _ => 0) (by fast)
    (hl.small_one ?_) (by fast) (Within.self.mono (by simpa using le))).congr fun a => (fold _).symm
  rintro a B - time fits _ ⟨pre, h, rfl⟩
  rw [fold]
  exact ⟨h.length_le.trans ((le a).trans time), fun i => fits_option.2 fun b eq => fits b (h.subset (List.mem_of_getElem? eq))⟩

@[fast_rule] theorem Fast.length (hl : Fast T l) (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => (l a).length := (hl.index le).fst
@[fast_rule] theorem Fast.getElem? (hl : Fast T l) (hn : Fast T n) (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => (l a)[n a]? :=
  .app (fun a i => (l a)[i]?) n (hl.index le).snd hn
@[fast_rule] theorem Fast.getD {b : ∀ a, β a} (hl : Fast T l) (hn : Fast T n) (hb : Fast T b) (le : ∀ a, (l a).length ≤ T a) :
    Fast T fun a => (l a).getD (n a) (b a) := (hl.getElem? hn le).optionGetD hb

/-- `let b := f a`, where the rest may use that `b` is this value. -/
theorem Samples.given {f : ∀ a, β a} {μ : ∀ a, Law (γ a)} (h : Fast T f)
    (h' : Samples (fun p : {p : Σ a, β a // p.2 = f p.1} => T p.1.1) fun p => μ p.1.1) : Samples T μ :=
  h'.comp (φ := fun a => ⟨⟨a, f a⟩, rfl⟩) (by fast) fun _ => le_rfl
theorem Fast.given {f : ∀ a, β a} {g : ∀ a, γ a} (h : Fast T f)
    (h' : Fast (fun p : {p : Σ a, β a // p.2 = f p.1} => T p.1.1) fun p => g p.1.1) : Fast T g := Samples.given h h'
/-- A value that is given costs nothing. -/
theorem Fast.known (f : ∀ a, β a) {T : {p : Σ a, β a // p.2 = f p.1} → ℕ} : Fast T fun p => f p.1.1 :=
  Fast.self.subtypeVal.sigmaSnd.congr fun p => p.2.symm

/-- The list as an array of its length. -/
theorem Fast.get (hl : Fast T l) (le : ∀ a, (l a).length ≤ T a) : Fast T fun a (i : Fin (l a).length) => (l a)[i.val] := by
  refine (hl.index le).given ?_
  have known := Fast.known (fun a => ((l a).length, fun i : ℕ => (l a)[i]?)) (T := fun _ => 0)
  refine Fast.lam (known.fst.mono fun _ => Nat.zero_le _) (.of_some ?_) fun p => le _
  have entry : Fast (fun _ : Σ p : {p : Σ a, ℕ × (ℕ → Option (β a)) // p.2 = ((l p.1).length, fun i : ℕ => (l p.1)[i]?)},
    Fin (l p.1.1).length => 0) fun q => q.1.1.2.2 q.2.val := by fast
  exact (entry.mono fun _ => Nat.zero_le _).congr fun q =>
    (List.getElem?_eq_getElem q.2.2).symm.trans (congrArg (fun s => s.2 q.2.val) q.1.2).symm

@[fast_rule] theorem Fast.ofFn {f : ∀ a, Fin (n a) → β a} (hn : Fast T n) (h : Fast T f) (le : ∀ a, n a ≤ T a) :
    Fast T fun a => List.ofFn (f a) := by
  refine (hn.pair h).given ?_
  have known := Fast.known (fun a => (n a, f a)) (T := fun _ => 0)
  have hn' := known.fst
  have h' := known.snd
  dsimp only at hn' h'
  clear hn h
  refine ((Fast.forRange (fun (p : {p : Σ a, ℕ × (Fin (n a) → β a) // p.2 = (n p.1, f p.1)}) i =>
    ((List.ofFn (f p.1.1)).take i).reverse) (fun p i s => if h : i < n p.1.1 then p.1.2.2 ⟨i, h⟩ :: s else s) (fun _ _ => 0)
    (hn'.mono fun _ => Nat.zero_le _) .nil ((h'.mono fun _ => Nat.zero_le _).small_one ?_) (by fast)
    (fun p i lt => by simp [List.take_add_one, lt, p.2]) (Within.self.mono fun p => by simpa using le _)).reverse
    fun p => by simpa using le _).congr fun p => by simp [List.take_of_length_le]
  rintro p B - - fits _ ⟨i, -, rfl⟩ b mem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take (List.mem_reverse.1 mem))
  exact fits j

@[fast_rule] theorem Fast.range (hn : Fast T n) (le : ∀ a, n a ≤ T a) : Fast T fun a => List.range (n a) :=
  (hn.ofFn (hn.lam (f := fun _ i => i.val) (by fast) le) le).congr fun _ => List.ext_getElem (by simp) (by simp)

@[fast_rule] theorem Fast.map {φ : ∀ a, β a → γ a} (hl : Fast T l)
    (hφ : Fast (fun p : {p : Σ a, β a // p.2 ∈ l p.1} => T p.1.1 / (l p.1.1).length) fun p => φ p.1.1 p.1.2)
    (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => (l a).map (φ a) := by
  refine ((hl.length le).ofFn (f := fun a i => φ a (l a)[i.val]) ((hl.get le).given ?_) le).congr fun _ =>
    List.ext_getElem (by simp) (by simp)
  refine Fast.lam (hl.length le).weaken.restrict ?_ fun _ => le _
  have entry : Fast (fun q : Σ p : {p : Σ a, Fin (l a).length → β a // p.2 = fun i => (l p.1)[i.val]}, Fin (l p.1.1).length =>
      T q.1.1.1 / (l q.1.1.1).length) fun q => φ q.1.1.1 (q.1.1.2 q.2) :=
    hφ.call (fun q : Σ p : {p : Σ a, Fin (l a).length → β a // p.2 = fun i => (l p.1)[i.val]}, Fin (l p.1.1).length =>
      ⟨⟨q.1.1.1, q.1.1.2 q.2⟩, List.mem_of_getElem (congrFun q.1.2 q.2).symm⟩) (by fast) fun _ => le_rfl
  exact entry.congr fun q => congrArg (φ q.1.1.1) (congrFun q.1.2 q.2).symm

@[fast_rule] theorem Fast.flatten {l : ∀ a, List (List (β a))} (hl : Fast T l) (le : ∀ a, (l a).length ≤ T a)
    (le' : ∀ a, (l a).flatten.length ≤ T a) : Fast T fun a => (l a).flatten := by
  have fold {β : Type} (l : List (List β)) : l.foldl (fun s u => u ++ s) [] = l.reverse.flatten := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih => rw [List.foldl_append, ih]; simp
  refine ((hl.reverse le).foldl (fun _ s u => u ++ s) (fun _ => List.length) .nil (hl.small_one ?_) (by fast)
    (.add (Within.self.mono (by simpa [List.sum_reverse] using le')) (Within.self.mono (by simpa using le)))).congr
    fun a => by rw [fold, List.reverse_reverse]
  rintro a B - - fits _ ⟨pre, h, rfl⟩ b mem
  obtain ⟨u, hu, mem⟩ := List.mem_flatten.1 (fold pre ▸ mem)
  exact fits u (List.mem_reverse.1 (h.subset (List.mem_reverse.1 hu))) b mem

@[fast_rule] theorem Fast.filter {p : ∀ a, β a → Bool} (hl : Fast T l)
    (hp : Fast (fun x : {x : Σ a, β a // x.2 ∈ l x.1} => T x.1.1 / (l x.1.1).length) fun x => p x.1.1 x.1.2)
    (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => (l a).filter (p a) := by
  have eq (a) : (l a).filter (p a) = ((l a).map fun b => bif p a b then [b] else []).flatten := by
    induction l a with
    | nil => rfl
    | cons b l ih => cases h : p a b <;> simp [h, ih]
  exact ((hl.map (φ := fun a b => bif p a b then [b] else []) (hp.cond (by fast) .nil) le).flatten (by simpa using le)
    fun a => eq a ▸ (List.length_filter_le ..).trans (le a)).congr eq

@[fast_rule] theorem Fast.find? {p : ∀ a, β a → Bool} (hl : Fast T l)
    (hp : Fast (fun x : {x : Σ a, β a // x.2 ∈ l x.1} => T x.1.1 / (l x.1.1).length) fun x => p x.1.1 x.1.2)
    (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => (l a).find? (p a) :=
  (hl.filter hp le).head?.congr fun _ => List.head?_filter.symm

/-- The largest member of a list of numbers, or `n` if that is larger. -/
theorem Fast.foldr_max {l : α → List ℕ} (hl : Fast T l) (hn : Fast T n) (le : ∀ a, (l a).length ≤ T a) :
    Fast T fun a => (l a).foldr max (n a) := by
  refine ((hl.reverse le).foldl (fun _ s b => max b s) (fun _ _ => 0) hn (((hl.reverse le).pair hn).small_one ?_) (by fast)
    (Within.self.mono (by simpa using le))).congr fun a => List.foldl_reverse.symm
  rintro a B - - fits _ ⟨pre, h, rfl⟩
  exact List.foldlRecOn (motive := (· ≤ B)) pre _ fits.2 fun s hs b mem => max_le (fits.1 b (h.subset mem)) hs

theorem fast_pass : Fast (fun p : Σ a, ℕ × List (ℕ × β a) => p.2.2.length)
    fun p => p.2.2.filter (fun x => !x.1.testBit p.2.1) ++ p.2.2.filter fun x => x.1.testBit p.2.1 := by
  fast
  exact List.length_filter_le ..

/-- **Sorting** by a numerical key, one binary digit at a time. -/
theorem Fast.sort {l : ∀ a, List (ℕ × β a)} (hl : Fast T l) (le : ∀ a, (l a).length ≤ T a) :
    ∃ s : ∀ a, List (ℕ × β a), Fast T s ∧ ∀ a, (s a).Perm (l a) ∧ (s a).Pairwise fun x y => x.1 ≤ y.1 := by
  let pass (a : α) (i : ℕ) (u : List (ℕ × β a)) := u.filter (fun x => !x.1.testBit i) ++ u.filter fun x => x.1.testBit i
  let s (a : α) (i : ℕ) : List (ℕ × β a) := Nat.rec (l a) (pass a) i
  have perm (a i) : (s a i).Perm (l a) := by
    induction i with
    | zero => exact .rfl
    | succ i ih => exact (List.perm_append_comm.trans (List.filter_append_perm ..)).trans ih
  have sorted (a i) : (s a i).Pairwise fun x y => x.1 % 2 ^ i ≤ y.1 % 2 ^ i := by
    induction i with
    | zero => exact List.pairwise_of_forall (by simp [Nat.mod_one])
    | succ i ih =>
      have digit (x : ℕ) : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x.testBit i).toNat := by
        rw [Nat.mod_pow_succ, Nat.toNat_testBit]
      refine List.pairwise_append.2 ⟨List.pairwise_filter.2 (ih.imp ?_), List.pairwise_filter.2 (ih.imp ?_), fun x hx y hy => ?_⟩
      · simp +contextual [digit]
      · simp +contextual [digit]
      · have := Nat.mod_lt x.1 (Nat.two_pow_pos i)
        simp only [List.mem_filter, Bool.not_eq_true'] at hx hy
        simp [digit, hx.2, hy.2]
        omega
  have start : Fast T fun a => s a 0 := hl
  have succ (a i) : s a (i + 1) = pass a i (s a i) := rfl
  clear_value s
  have top : Fast T fun a => ((l a).map fun x : ℕ × β a => x.1).foldr max 0 :=
    (hl.map (φ := fun _ x => x.1) (by fast) le).foldr_max (.const 0) (by simpa using le)
  refine ⟨_, Fast.forRange s pass (fun a _ => (l a).length) (top.log2.addNat (.const 1)) start (hl.small_one ?_) ?_ (fun a i _ => succ a i)
    (((Within.of_le fun a => Nat.succ_le_succ (le a)).log_mul top).mono (by simp)), fun a => ⟨perm a _, ?_⟩⟩
  · rintro a B - - fits _ ⟨i, -, rfl⟩ x mem
    exact fits x ((perm a i).subset mem)
  · have short (p : {p : Σ a, ℕ × List (ℕ × β a) // p.2.1 < (((l p.1).map fun x : ℕ × β p.1 => x.1).foldr max 0).log2 + 1 ∧ p.2.2 = s p.1 p.2.1}) :
      p.1.2.2.length ≤ (l p.1.1).length := by rw [p.2.2, (perm ..).length_eq]
    have one := Fast.restrict (fast_pass (β := β))
      (p := fun p : Σ a, ℕ × List (ℕ × β a) => p.2.1 < (((l p.1).map fun x : ℕ × β p.1 => x.1).foldr max 0).log2 + 1 ∧ p.2.2 = s p.1 p.2.1)
    exact one.mono short
  · have lt {x} (mem : x ∈ l a) : x.1 < 2 ^ ((((l a).map fun x : ℕ × β a => x.1).foldr max 0).log2 + 1) := by
      refine Nat.lt_of_le_of_lt ?_ Nat.lt_log2_self
      generalize l a = u at mem
      induction mem with
      | head => exact le_max_left ..
      | tail _ _ ih => exact ih.trans (le_max_right ..)
    refine (sorted a _).imp_of_mem fun hx hy h => ?_
    rwa [Nat.mod_eq_of_lt (lt ((perm a _).subset hx)), Nat.mod_eq_of_lt (lt ((perm a _).subset hy))] at h

end Complexity.WordRAM
