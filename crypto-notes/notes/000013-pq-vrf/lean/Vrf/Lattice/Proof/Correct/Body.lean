import Vrf.Lattice.Proof.Correct.Closed
import Vrf.Lattice.Proof.Correct.Table
import Vrf.Lattice.Proof.Bytes.Pack
/-! The list of a state's symbols, what `encode` writes and what `decode` reads. -/
noncomputable section
namespace Vrf.Lattice.Coding
open Common (Bytes)

/-- A symbol with its table, or none for a hint that does not exist. -/
abbrev Item := Option (Table × ℕ)
def push (w : Written) (o : Item) : Written := o.bind fun s => w.map (s :: ·)
def put (o : Item) (M : ℕ) : ℕ := o.elim M fun s => s.1.write s.2 M
def Good (o : Item) : Prop := ∃ f s, o = some (f, s) ∧ f.sum = 2 ^ 16 ∧ 0 < f.getD s 0
def Writes {α : Type} (a : StateM Written α) (L : List Item) (x : α) : Prop := ∀ w, a w = (x, L.foldl push w)
def Reads {α : Type} (b : StateM ℕ α) (L : List Item) (x : α) : Prop := (∀ o ∈ L, Good o) → ∀ M, b (L.foldr put M) = (x, M)
theorem writes : Closed @Writes := ⟨fun _ _ => rfl, fun {_ _ a f _ _ _ _} ha hf w => by
  show (match a w with | (x, s) => f x s) = _
  rw [ha, List.foldl_append]; exact hf _⟩
theorem reads : Closed @Reads := ⟨fun _ _ _ => rfl, fun {_ _ a f _ _ _ _} ha hf h M => by
  show (match a _ with | (x, s) => f x s) = _
  rw [List.foldr_append, ha fun o ho => h o (List.mem_append_left _ ho)]
  exact hf (fun o ho => h o (List.mem_append_right _ ho)) _⟩
theorem reads_one (f : Table) (s : ℕ) : Reads f.read [some (f, s)] s := fun h M => by
  obtain ⟨_, _, ⟨⟩, h1, h2⟩ := h _ (List.mem_singleton_self _)
  exact read_write h1 h2 M

theorem foldl_push_none (L : List Item) : L.foldl push none = none := by
  induction L with
  | nil => rfl
  | cons o L ih => cases o <;> exact ih
theorem foldl_push (L : List Item) (l : List (Table × ℕ)) :
    ((L.foldl push (some l)).map fun l' M => l'.foldl (fun M s => s.1.write s.2 M) M) =
      if none ∈ L then none else some fun M => l.foldl (fun M s => s.1.write s.2 M) (L.foldr put M) := by
  induction L generalizing l with
  | nil => rfl
  | cons o L ih => cases o with
    | none => simp [push, foldl_push_none]
    | some s => simpa [push, put] using ih (s :: l)

def hintItems (δ : ℕ) (W u a : ℤ) : List Item :=
  if bucket δ W u < 32 ∧ (hint W u a = 0 ∨ hint W u a = 1) then [some (hintTable (bucket δ W u), (hint W u a).toNat)]
  else if hint W u a = 0 then [] else [none]
def layerItems (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) : List Item :=
  join fun d => join fun i => join fun k => hintItems M.step (M.width d) (M.argument m φ d i k) (m d i k)
theorem floor_eq (W u a : ℤ) : (u - a) / W = u / W + way W u * hint W u a := by
  unfold hint way; split_ifs <;> ring
variable (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n)
theorem writes_layer : Writes (M.digits (hinting M.step m) φ) (layerItems M m φ) (result M m φ) :=
  writes.digits M m φ fun d => writes.eachCoef fun i k w => by
    refine Prod.ext rfl ?_
    unfold hintItems hint
    dsimp only
    split_ifs <;> rfl
theorem reads_layer : Reads (M.digits (hinted M.step) φ) (layerItems M m φ) (result M m φ) :=
  reads.digits M m φ fun d => reads.eachCoef fun i k => by
    show Reads _ _ ((_ - _) / _)
    rw [floor_eq]
    generalize M.width d = W, M.argument m φ d i k = u, m d i k = a
    unfold hintItems
    split_ifs with h1 h2 h3 h4 h5
    · have := reads.map (fun h : ℕ => u / W + way W u * h) (reads_one (hintTable (bucket M.step W u)) (hint W u a).toNat)
      rwa [Int.toNat_of_nonneg (by omega)] at this
    · exact (h2 ⟨h1, .inl h3⟩).elim
    · intro h; obtain ⟨_, _, ⟨⟩, -⟩ := h none (by simp)
    · exact (h1 h4.1).elim
    · rw [h5]; exact reads.pure _
    · intro h; obtain ⟨_, _, ⟨⟩, -⟩ := h none (by simp)
theorem none_mem_layer : none ∉ layerItems M m φ ↔ M.Hints m φ := by
  simp only [layerItems, mem_join, not_exists, Masked.Hints]
  refine forall₃_congr fun d i k => ?_
  unfold hintItems HintExists
  split_ifs <;> simp <;> tauto
theorem good_layer {o} (ho : o ∈ layerItems M m φ) (h : o ≠ none) : Good o := by
  simp only [layerItems, mem_join] at ho
  obtain ⟨d, i, k, ho⟩ := ho
  unfold hintItems at ho
  split_ifs at ho with h1 h2
  · exact ⟨_, _, List.mem_singleton.1 ho, hint_sum h1.1, hint_pos h1.1 (by omega)⟩
  · simp at ho
  · exact (h (List.mem_singleton.1 ho)).elim

variable {P : Params} (F : Tables) (K : Head P) (y : State P)
def cItems : List Item := join fun j => [some (F.c, (y.1 j + 8).toNat)]
def zItems : List Item := join fun i => join fun k => [some (F.z, (y.2.1 i k + P.Z).toNat)]
def items1 : List Item := layerItems P.L1 y.2.2.1 (K.K1.phase (low y.1) y.2.1)
def items2 : List Item := layerItems P.L2 y.2.2.2 (K.K2.phase (low y.1) (y.middle K))
def items : List Item := cItems F y ++ (zItems F y ++ (items1 K y ++ items2 K y))
theorem middle_eq : y.middle K = result P.L1 y.2.2.1 (K.K1.phase (low y.1) y.2.1) := digits_masked ..
theorem closed_stretch' {σ : Type} {T : {α : Type} → StateM σ α → List Item → α → Prop} (h : Closed T) {cut1 cut2}
    (h1 : ∀ φ, T (P.L1.digits cut1 φ) (layerItems P.L1 y.2.2.1 φ) (result P.L1 y.2.2.1 φ))
    (h2 : ∀ φ, T (P.L2.digits cut2 φ) (layerItems P.L2 y.2.2.2 φ) (result P.L2 y.2.2.2 φ)) :
    T (stretch K cut1 cut2 (low y.1) y.2.1) (items1 K y ++ items2 K y) (result P.L2 y.2.2.2 (K.K2.phase (low y.1) (y.middle K))) := by
  refine h.bind (h1 _) ?_
  rw [← middle_eq]; exact h2 _
theorem stretch_eq : y.stretch K = result P.L2 y.2.2.2 (K.K2.phase (low y.1) (y.middle K)) :=
  closed_stretch' K y (T := fun a _ x => (a ()).1 = x) ⟨fun _ => rfl, fun ha hf => by subst ha; exact hf⟩
    (digits_masked _ _) (digits_masked _ _)
theorem closed_stretch {σ : Type} {T : {α : Type} → StateM σ α → List Item → α → Prop} (h : Closed T) {cut1 cut2}
    (h1 : ∀ φ, T (P.L1.digits cut1 φ) (layerItems P.L1 y.2.2.1 φ) (result P.L1 y.2.2.1 φ))
    (h2 : ∀ φ, T (P.L2.digits cut2 φ) (layerItems P.L2 y.2.2.2 φ) (result P.L2 y.2.2.2 φ)) :
    T (stretch K cut1 cut2 (low y.1) y.2.1) (items1 K y ++ items2 K y) (y.stretch K) :=
  stretch_eq K y ▸ closed_stretch' K y h h1 h2
theorem join_one {α : Type} {n : ℕ} (f : Fin n → α) : join (fun i => [f i]) = List.ofFn f := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [join, List.ofFn_succ] using ih fun i => f i.succ
theorem foldl_push_some (l l' : List (Table × ℕ)) : (l.map some).foldl push (some l') = some (l.reverse ++ l') := by
  induction l generalizing l' with
  | nil => rfl
  | cons a l ih => simpa [push] using ih (a :: l')
theorem encode_eq : encode F K y.1 y.2.1 y.2.2.1 y.2.2.2 = if none ∈ items F K y then none else
    if (items F K y).foldr put 0 < 256 ^ P.body then some (toLE P.body ((items F K y).foldr put 0)) else none := by
  have h := closed_stretch K y writes (writes_layer _ _) (writes_layer _ _)
  have e : cItems F y ++ zItems F y = List.map some ((List.ofFn y.1).map (fun a : ℤ => (F.c, (a + 8).toNat)) ++
      y.2.1.list.map fun a : ℤ => (F.z, (a + P.Z).toNat)) := by
    simp only [cItems, zItems, join_one, List.map_append, Vec.list, List.map_flatten, List.map_ofFn, Function.comp_def]
    have m (v : Fin 256 → ℤ) : List.map some (List.map (fun a : ℤ => (F.z, (a + P.Z).toNat)) (List.ofFn v)) =
      List.ofFn fun i => some (F.z, (v i + P.Z).toNat) := by simp only [List.map_ofFn, Function.comp_def]
    exact congrArg _ (congrArg join (funext fun x => (m _).symm))
  have k := foldl_push (items F K y) []
  rw [items, ← List.append_assoc, List.foldl_append, e, foldl_push_some, List.append_nil, ← e, List.append_assoc, ← items] at k
  unfold encode
  simp only [StateT.run]
  rw [h]
  dsimp only
  generalize List.foldl push _ _ = w at k
  clear h e
  cases w with
  | none => split_ifs at k ⊢ <;> simp_all
  | some l =>
    split_ifs at k with h
    · simp at k
    · have e : l.foldl (fun M s => s.1.write s.2 M) 0 = (items F K y).foldr put 0 := congrFun (Option.some.inj k) 0
      rw [if_neg h, Option.bind_some, e]

variable {F K y}
theorem none_mem_items : none ∉ items F K y ↔ y.Hints K := by
  simp [items, cItems, zItems, mem_join, items1, items2, none_mem_layer, State.Hints]
theorem good_items (hP : P.Sized) (hy : Bounded y) (h : none ∉ items P.tables K y) : ∀ o ∈ items P.tables K y, Good o := by
  intro o ho
  have hn : o ≠ none := fun e => h (e ▸ ho)
  simp only [items, List.mem_append, cItems, zItems, mem_join, List.mem_singleton] at ho
  rcases ho with ⟨j, rfl⟩ | ⟨i, k, rfl⟩ | ho | ho
  · have := abs_le.1 (hy.1 j)
    exact ⟨_, _, rfl, gauss_sum _ (by norm_num), gauss_pos _ _ (by omega)⟩
  · have := abs_le.1 (hy.2 i k)
    exact ⟨_, _, rfl, gauss_sum _ hP.table.2.2.le, gauss_pos _ _ (by omega)⟩
  all_goals exact good_layer _ _ _ ho hn
theorem reads_c (hy : Bounded y) :
    Reads (inOrder P.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> F.c.read) (cItems F y) y.1 := reads.inOrder fun j => by
  have := abs_le.1 (hy.1 j)
  have h := reads.map (fun s : ℕ => (s : ℤ) - 8) (reads_one F.c (y.1 j + 8).toNat)
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h
theorem reads_z (hy : Bounded y) :
    Reads (eachCoef P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> F.z.read) (zItems F y) y.2.1 := reads.eachCoef fun i k => by
  have := abs_le.1 (hy.2 i k)
  have h := reads.map (fun s : ℕ => (s : ℤ) - P.Z) (reads_one F.z (y.2.1 i k + P.Z).toNat)
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h
theorem encode_some {body : Bytes} (h : y.encode K = some body) :
    none ∉ items P.tables K y ∧ body.length = P.body ∧ le body = (items P.tables K y).foldr put 0 := by
  rw [State.encode, encode_eq] at h
  split_ifs at h with h1 h2
  cases h
  exact ⟨h1, toLE_length .., le_toLE h2⟩

theorem decodes : Decodes := fun P K y body hP hy h => by
  obtain ⟨h1, h2, h3⟩ := encode_some h
  refine ⟨h2, ?_⟩
  rw [decode, h3]
  exact reads.bind (reads_c hy) (reads.bind (reads_z hy) (reads.map (fun v => (y.1, y.2.1, v))
    (closed_stretch K y reads (reads_layer _ _) (reads_layer _ _)))) (good_items hP hy h1) 0
theorem middle_body {body : Bytes} (hP : P.Sized) (hy : Bounded y) (h : y.encode K = some body) :
    middle P.tables K body = y.middle K := by
  obtain ⟨h1, -, h3⟩ := encode_some h
  have := reads.bind (f := fun c => do
      let z ← eachCoef P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> P.tables.z.read
      P.L1.digits (hinted P.L1.step) (K.K1.phase (low c) z)) (reads_c (F := P.tables) hy)
    (reads.bind (f := fun z => P.L1.digits (hinted P.L1.step) (K.K1.phase (low y.1) z)) (reads_z hy) (reads_layer _ y.2.2.1 _))
    (fun o ho => good_items hP hy h1 o (by
      simp only [items, items1, List.mem_append] at ho ⊢; tauto)) ((items2 K y).foldr put 0)
  rw [middle, h3, middle_eq, items, ← List.append_assoc, ← List.append_assoc, List.foldr_append, List.append_assoc]
  exact congrArg Prod.fst this

/-! ## The length -/
def itemCost (o : Item) : ℝ := o.elim 0 fun s => s.1.cost s.2
theorem put_le {L : List Item} (h : ∀ o ∈ L, Good o) (M : ℕ) :
    ((L.foldr put M + 2 ^ 16 : ℕ) : ℝ) ≤ (M + 2 ^ 16 : ℕ) * 2 ^ (L.map itemCost).sum := by
  induction L with
  | nil => simp
  | cons o L ih =>
    obtain ⟨f, s, rfl, h1, h2⟩ := h o List.mem_cons_self
    have ih := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
    have g : ((f.write s (L.foldr put M) + 2 ^ 16 : ℕ) : ℝ) * f.getD s 0 ≤ (L.foldr put M + 2 ^ 16 : ℕ) * 2 ^ 16 := by
      exact_mod_cast writeGrows f s (L.foldr put M) h1 h2
    have p : (0 : ℝ) < f.getD s 0 := by exact_mod_cast h2
    rw [List.map_cons, List.sum_cons, Real.rpow_add two_pos, itemCost, Option.elim_some, Table.cost,
      Real.rpow_logb two_pos (by norm_num) (by positivity), mul_left_comm, div_mul_eq_mul_div, le_div_iff₀ p, mul_comm (2 ^ 16 : ℝ)]
    exact g.trans (by gcongr)
theorem cost_layer {M : Masked} {n : ℕ} {m : Blocks (M.ℓ + 1) n} {φ : Blocks M.ℓ n} (h : M.Hints m φ) :
    ((layerItems M m φ).map itemCost).sum = M.cost m φ := by
  simp only [layerItems, sum_join, Masked.cost]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have := h d i k
  unfold hintItems hintCost; unfold HintExists at this
  split_ifs <;> simp [itemCost] <;> tauto
theorem bodyFits : BodyFits := fun P K y hP hy => by
  refine ⟨fun h hc => ?_, fun h => ?_⟩
  · have hn := (none_mem_items (F := P.tables)).2 h
    have e : ((items P.tables K y).map itemCost).sum = y.cost K := by
      simp only [items, List.map_append, List.sum_append, items1, items2, cost_layer h.1, cost_layer h.2, cItems, zItems, sum_join,
        State.cost, add_assoc]
      simp [itemCost]
    have b := put_le (good_items hP hy hn) 0
    rw [e] at b
    have : (((items P.tables K y).foldr put 0 + 2 ^ 16 : ℕ) : ℝ) ≤ (256 ^ P.body : ℕ) := b.trans <| by
      calc _ ≤ ((0 + 2 ^ 16 : ℕ) : ℝ) * 2 ^ (8 * P.body - 16 : ℝ) := by gcongr; norm_num
        _ = _ := by
          rw [Real.rpow_sub two_pos, pow_256, show (8 * P.body : ℝ) = (8 * P.body : ℕ) by push_cast; rfl, Real.rpow_natCast]
          push_cast; field_simp; norm_num
    rw [State.encode, encode_eq, if_neg hn, if_pos (by have := Nat.cast_le.1 this; omega)]; rfl
  · obtain ⟨body, h⟩ := Option.isSome_iff_exists.1 h
    exact none_mem_items.1 (encode_some h).1
end Vrf.Lattice.Coding
