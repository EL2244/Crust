import SatTimeSpace.Background.PolynomialTime.Closure
/-!
# Loops and folds

A loop takes polynomial time if it has polynomially many rounds and its data stay of polynomial size.
The usual operations on lists are folds in which each step adds little.
-/
namespace SatTimeSpace

variable {α β γ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ] {s : α → σ} {l m : α → List β}

namespace PolyTime

/-- The instruction `loop`. On the input `x` it makes `n x` rounds. -/
theorem of_loop {F : σ → σ} {n B : α → ℕ} (hF : PolyTime F) (hs : PolyTime s) (hn : Poly n)
    (hB : Poly B) (short : ∀ x k, k ≤ n x → sz (F^[k] (s x)) ≤ B x)
    (continues : ∀ x k, k < n x → (enc (F^[k] (s x))).left ≠ .nil)
    (stops : ∀ x, (enc (F^[n x] (s x))).left = .nil) : PolyTime fun x => F^[n x] (s x) := by
  obtain ⟨body, t, det, time, -, round⟩ := hF
  obtain ⟨start, t', det', time', -, starts⟩ := hs
  obtain ⟨C, hC, quick⟩ := time.uniformly hB
  have rounds (x j) : ∀ k, k + j = n x → ∃ u ≤ j * (C x + 1) + 1,
      Eval (.loop body) (enc (F^[k] (s x))) (enc (F^[n x] (s x))) u := by
    induction j with
    | zero => rintro k (rfl : k = n x); exact ⟨1, by omega, .loop0 (stops x)⟩
    | succ j ih =>
      intro k total
      obtain ⟨u, _, rest⟩ := ih (k + 1) (by omega)
      have := quick x _ (short x k (by omega))
      rw [Function.iterate_succ_apply'] at rest
      exact ⟨_, by rw [Nat.succ_mul]; omega, .loop1 (continues x k (by omega)) (round _) rest⟩
  refine of_program (.comp (.loop body) start) (T := fun x => t' x + n x * (C x + 1) + 2) ⟨det, det'⟩
    ((time'.add (hn.mul (hC.add Poly.const))).add Poly.const)
    (hB.of_le fun x => short x _ le_rfl) fun x => ?_
  obtain ⟨u, _, runs⟩ := rounds x (n x) 0 (Nat.zero_add _)
  exact ⟨_, by omega, .comp (starts x) runs⟩

/-- Repeat `f` while `c` holds. -/
theorem while_loop {f : α → σ → σ} {c : α → σ → Bool} {n B : α → ℕ} (hf : PolyTime2 f)
    (hc : PolyTime2 c) (hs : PolyTime s) (hn : Poly n) (hB : Poly B)
    (short : ∀ x k, k ≤ n x → sz ((f x)^[k] (s x)) ≤ B x)
    (continues : ∀ x k, k < n x → c x ((f x)^[k] (s x)) = true)
    (stops : ∀ x, c x ((f x)^[n x] (s x)) = false) :
    PolyTime fun x => (f x)^[n x] (s x) := by
  -- The program keeps the condition, the input and the current value.
  let round (z : Bool × α × σ) := (c z.2.1 (f z.2.1 z.2.2), z.2.1, f z.2.1 z.2.2)
  have state (x k) :
      round^[k] (c x (s x), x, s x) = (c x ((f x)^[k] (s x)), x, (f x)^[k] (s x)) :=
    (Function.Semiconj.iterate_right (f := fun v => (c x v, x, v)) (fun _ => rfl) k _).symm
  suffices loop : PolyTime fun x => round^[n x] (c x (s x), x, s x) from
    loop.snd.snd.congr fun x => by rw [state]
  refine of_loop (B := fun x => sz x + B x + 3) (by dsimp only [round]; pt) (by pt) hn
    ((Poly.sz.add hB).add Poly.const) (fun x k hk => ?_)
    (fun x k hk => by rw [state, continues x k hk]; nofun) fun x => by rw [state, stops]; rfl
  have := sz_bool (c x ((f x)^[k] (s x)))
  have := short x k hk
  rw [state, sz_pair, sz_pair]
  omega

/-! ## Folds -/

/-- A fold in which every intermediate value has polynomial size. -/
theorem foldl {f : α → σ → β → σ} {B : α → ℕ} (hf : PolyTime3 f) (hs : PolyTime s)
    (hl : PolyTime l) (hB : Poly B) (short : ∀ x k, sz (((l x).take k).foldl (f x) (s x)) ≤ B x) :
    PolyTime fun x => (l x).foldl (f x) (s x) := by
  rcases isEmpty_or_nonempty β with empty | ⟨⟨b⟩⟩
  · exact hs.congr fun x => by rw [Subsingleton.elim (l x) []]; rfl
  let round (x : α) (z : List β × σ) := (z.1.tail, f x z.2 (z.1.headD b))
  have state (x k) (hk : k ≤ (l x).length) :
      (round x)^[k] (l x, s x) = ((l x).drop k, ((l x).take k).foldl (f x) (s x)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), List.drop_eq_getElem_cons hk,
        List.take_succ_eq_append_getElem hk, List.foldl_append]
      rfl
  suffices loop : PolyTime fun x => (round x)^[(l x).length] (l x, s x) from
    loop.snd.congr fun x => by rw [state x _ le_rfl, List.take_length]
  refine while_loop (c := fun _ z => !z.1.isEmpty) (B := fun x => sz (l x) + B x + 1)
    (by dsimp only [round]; pt) (by pt) (by pt) (hl.poly.of_le fun x => length_le_sz _)
    ((hl.poly.add hB).add Poly.const) (fun x k hk => ?_) (fun x k hk => ?_) fun x => ?_
  · rw [state x k hk]
    exact Nat.succ_le_succ (Nat.add_le_add (sz_drop _ k) (short x k))
  · rw [state x k hk.le, List.drop_eq_getElem_cons hk]; rfl
  · rw [state x _ le_rfl, List.drop_length]; rfl

/-- A fold in which each step adds a polynomial amount. -/
theorem foldl_grow {f : α → σ → β → σ} {B : α × β → ℕ} (hf : PolyTime3 f) (hs : PolyTime s)
    (hl : PolyTime l) (hB : Poly B) (grows : ∀ x c a, sz (f x c a) ≤ sz c + B (x, a)) :
    PolyTime fun x => (l x).foldl (f x) (s x) := by
  obtain ⟨C, hC, little⟩ := hB.uniformly ((Poly.sz.add hl.poly).add (Poly.const (c := 1)))
  have total (x) (part : List β) (within : part ⊆ l x) (c : σ) :
      sz (part.foldl (f x) c) ≤ sz c + part.length * C x := by
    induction part generalizing c with
    | nil => exact Nat.le_add_right _ _
    | cons a part ih =>
      obtain ⟨mem, rest⟩ := List.cons_subset.1 within
      have := ih rest (f x c a)
      have := grows x c a
      have := little x (x, a) (by have := sz_mem mem; rw [sz_pair]; omega)
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  refine foldl hf hs hl (hs.poly.add (hl.poly.mul hC)) fun x k => ?_
  grw [total x _ (List.take_subset _ _), List.length_take_le', length_le_sz]

@[pt] theorem reverse (hl : PolyTime l) : PolyTime fun x => (l x).reverse :=
  (foldl_grow (f := fun _ c a => a :: c) (by pt) (const (c := [])) hl Poly.sz
    fun x c a => by rw [sz_cons, sz_pair]; omega).congr fun x => by simp

theorem foldr {f : α → β → σ → σ} {B : α → ℕ} (hf : PolyTime3 f) (hs : PolyTime s)
    (hl : PolyTime l) (hB : Poly B) (short : ∀ x k, sz (((l x).drop k).foldr (f x) (s x)) ≤ B x) :
    PolyTime fun x => (l x).foldr (f x) (s x) :=
  (foldl (f := fun x c a => f x a c) (by pt) hs hl.reverse hB fun x k => by
    rw [List.take_reverse, List.foldl_reverse]; exact short x _).congr fun x => by
    rw [List.foldl_reverse]

theorem foldr_grow {f : α → β → σ → σ} {B : α × β → ℕ} (hf : PolyTime3 f) (hs : PolyTime s)
    (hl : PolyTime l) (hB : Poly B) (grows : ∀ x a c, sz (f x a c) ≤ sz c + B (x, a)) :
    PolyTime fun x => (l x).foldr (f x) (s x) :=
  (foldl_grow (f := fun x c a => f x a c) (by pt) hs hl.reverse hB
    fun x c a => grows x a c).congr fun x => by rw [List.foldl_reverse]

/-! ## Operations on lists -/

@[pt] theorem append (hl : PolyTime l) (hm : PolyTime m) : PolyTime fun x => l x ++ m x :=
  (foldr_grow (f := fun _ a c => a :: c) (by pt) hm hl Poly.sz
    fun x a c => by rw [sz_cons, sz_pair]; omega).congr fun x => by simp

@[pt] theorem flatMap {f : α → β → List γ} (hf : PolyTime2 f) (hl : PolyTime l) :
    PolyTime fun x => (l x).flatMap (f x) :=
  (foldr_grow (f := fun x a c => f x a ++ c) (by pt) (const (c := [])) hl (poly hf)
    fun x a c => by rw [sz_append, Nat.add_comm]).congr fun x => by
    induction l x with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, ← ih, List.flatMap_cons]

@[pt] theorem map {f : α → β → γ} (hf : PolyTime2 f) (hl : PolyTime l) :
    PolyTime fun x => (l x).map (f x) :=
  (flatMap (f := fun x a => [f x a]) (by pt) hl).congr fun _ => List.map_eq_flatMap

@[pt] theorem filter {f : α → β → Bool} (hf : PolyTime2 f) (hl : PolyTime l) :
    PolyTime fun x => (l x).filter (f x) :=
  (flatMap (f := fun x a => cond (f x a) [a] []) (by pt) hl).congr fun x => by
    induction l x with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ← ih, List.filter_cons]; cases f x a <;> rfl

@[pt] theorem any {f : α → β → Bool} (hf : PolyTime2 f) (hl : PolyTime l) :
    PolyTime fun x => (l x).any (f x) :=
  (filter hf hl).isEmpty.not.congr fun x => by rw [Bool.eq_iff_iff]; simp

@[pt] theorem all {f : α → β → Bool} (hf : PolyTime2 f) (hl : PolyTime l) :
    PolyTime fun x => (l x).all (f x) :=
  (any (f := fun x a => !f x a) (by pt) hl).not.congr fun _ => List.all_eq_not_any_not

end PolyTime

@[pt] theorem PolyPred.forall_mem {p : α → β → Prop} (hp : PolyPred fun z : α × β => p z.1 z.2)
    (hl : PolyTime l) : PolyPred fun x => ∀ a ∈ l x, p x a :=
  of_bool (PolyTime.all (f := fun x a => @decide (p x a) (Classical.propDecidable _)) hp hl)
    fun x => by simp

@[pt] theorem PolyPred.exists_mem {p : α → β → Prop} (hp : PolyPred fun z : α × β => p z.1 z.2)
    (hl : PolyTime l) : PolyPred fun x => ∃ a ∈ l x, p x a :=
  of_bool (PolyTime.any (f := fun x a => @decide (p x a) (Classical.propDecidable _)) hp hl)
    fun x => by simp

end SatTimeSpace
