import Rust.Std.Spec
/-! # Loops that push, append and add up -/
namespace VrfRefine.Vole
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ControlFlow
open Common (Bytes)
variable {T σ : Type} [Inhabited T]

theorem get_set (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst_vars; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem get_left {l : List T} (m : List T) {j : ℕ} (h : j < l.length) : (l ++ m)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem get_right {l : List T} (m : List T) {n : ℕ} (h : l.length = n) (j : ℕ) : (l ++ m)[n + j]! = m[j]! := by
  simp [List.getElem!_eq_getElem?_getD, ← h, List.getElem?_append_right]
theorem get_replicate {n j : ℕ} (x : T) (h : j < n) : (List.replicate n x)[j]! = x := by
  simp [List.getElem!_eq_getElem?_getD, h]
theorem get_map {U : Type} {f : T → U} {g : T → U} {l m : List T} (h : l.map f = m.map g) :
    l.length = m.length ∧ ∀ j < m.length, f l[j]! = g m[j]! := by
  have e : l.length = m.length := by simpa using congrArg List.length h
  refine ⟨e, fun j hj => ?_⟩
  have := congrArg (·[j]?) h
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (e ▸ hj)] using this

/-- The list has n items, and item j meets P j. -/
def Are (l : List T) (n : ℕ) (P : ℕ → T → Prop) : Prop := l.length = n ∧ ∀ j < n, P j l[j]!
theorem Are.nil {P : ℕ → T → Prop} : Are [] 0 P := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Are.snoc {l : List T} {n P x} (h : Are l n P) (hx : P n x) : Are (l ++ [x]) (n + 1) P := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
  · rw [get_left _ (h.1 ▸ c)]; exact h.2 j c
  · rw [← Nat.add_zero j, get_right _ h.1]; exact hx
theorem Are.mono {l : List T} {n P Q} (h : Are l n P) (e : ∀ j < n, ∀ x, P j x → Q j x) : Are l n Q :=
  ⟨h.1, fun j hj => e j hj _ (h.2 j hj)⟩
theorem Are.get {l : List T} {n P} (h : Are l n P) {j} (hj : j < l.length) : P j l[j] := by
  rw [← getElem!_pos l j hj]; exact h.2 j (h.1 ▸ hj)

/-- A loop that pushes one item a turn. -/
theorem push_loop (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (b : Usize) (v : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = v.val.length + i.val →
      body (it, x) ⦃ r => ∃ y x', P i.val y ∧ alloc.vec.Vec.val x' = x.val ++ [y] ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => ∃ m, r.val = v.val ++ m ∧ Are m b.val P ⦄ := by
  refine index_loop body (fun k x => ∃ m, x.val = v.val ++ m ∧ Are m k P) _ _ b v (by simp) ⟨[], by simp, .nil⟩ ?_ ?_
  · rintro i it it' x hi e ⟨m, h1, h2⟩
    refine spec_mono (hs i it it' x hi e (by simp [h1, h2.1])) ?_
    rintro _ ⟨y, x', hy, hx, rfl⟩
    exact ⟨_, rfl, m ++ [y], by simp [hx, h1], h2.snoc hy⟩
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩
omit [Inhabited T] in
theorem length_flat {g : ℕ → List T} {w : ℕ} (n : ℕ) (h : ∀ i, (g i).length = w) : ((List.range n).flatMap g).length = w * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [h, Nat.mul_add]
/-- A loop that appends w bytes a turn. -/
theorem flat_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (g : ℕ → Bytes) (w : ℕ) (hg : ∀ i, (g i).length = w) (b : Usize) (v : alloc.vec.Vec U8)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8), i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length = v.val.length + w * i.val →
      body (it, x) ⦃ r => ∃ x', bytes (alloc.vec.Vec.val x') = bytes x.val ++ g i.val ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => bytes r.val = bytes v.val ++ (List.range b.val).flatMap g ⦄ := by
  refine index_loop body (fun k x => bytes x.val = bytes v.val ++ (List.range k).flatMap g) _ _ b v (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e (by simpa [-List.length_flatMap, length_flat _ hg] using congrArg List.length h)) ?_
    rintro _ ⟨x', hx, rfl⟩
    exact ⟨_, rfl, by simp [hx, h, List.range_succ]⟩
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩
/-- A loop that adds g i at turn i, as read through abs. -/
theorem sum_loop {M : Type} [AddCommMonoid M] (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (abs : σ → M) (g : ℕ → M)
    (b : Usize) (s : σ)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x', abs x' = abs x + g i.val ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => abs r = abs s + ∑ i ∈ Finset.range b.val, g i ⦄ := by
  refine index_loop body (fun k x => abs x = abs s + ∑ i ∈ Finset.range k, g i) _ _ b s (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨x', hx, rfl⟩
    exact ⟨_, rfl, by rw [hx, h, Finset.sum_range_succ, add_assoc]⟩
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩
/-- One shifted left by a small amount. -/
theorem shl_val {a r : Usize} {k : ℕ} (h : r.val = (a.val <<< k) % Usize.size) (l : a.val * 2 ^ k < 2 ^ 32) : r.val = a.val * 2 ^ k := by
  rw [h, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by have := usize_big; scalar_tac)
theorem numBits_big : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
end VrfRefine.Vole
