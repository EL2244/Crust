import ThresholdCircuits.Networks.Factors
import ThresholdCircuits.Reductions.System

/-!
# Networks on a set of points

A tensor is a function of bits, its legs, and each leg `i` is at a point `loc i`. This file has the rules for building
networks that compute tensors.
-/

namespace ThresholdCircuits

open Finset

variable {ι ι' κ α V V' W : Type} {c c' : Cost} {S S' : Finset V} {loc : ι → V} {y y' : Load V}

/-- The load of a family of wires. -/
def loadOf [Fintype W] (ends : W → V × V) : Load V := ∑ w, {ends w}

@[simp] theorem card_loadOf [Fintype W] (ends : W → V × V) : (loadOf ends).card = Fintype.card W := by
  simp [loadOf, Multiset.card_sum]

theorem loadOf_eq_map [Fintype W] (ends : W → V × V) : loadOf ends = univ.val.map ends := by
  rw [← Multiset.sum_map_singleton (univ.val.map ends), Multiset.map_map]; rfl

@[simp] theorem mem_loadOf [Fintype W] {ends : W → V × V} {e} : e ∈ loadOf ends ↔ ∃ w, ends w = e := by
  simp [loadOf_eq_map]

theorem loadOf_elim [Fintype W] [Fintype κ] (e : W → V × V) (e' : κ → V × V) :
    loadOf (Sum.elim e e') = loadOf e + loadOf e' := Fintype.sum_sum_type _

theorem loadOf_fst [Fintype W] [Fintype κ] (e : W → V × V) :
    loadOf (fun p : W × κ => e p.1) = Fintype.card κ • loadOf e := by
  simp [loadOf, Fintype.sum_prod_type_right]

theorem push_loadOf [Fintype W] (π : V → V') (e : W → V × V) :
    push π (loadOf e) = loadOf fun w => (π (e w).1, π (e w).2) := by
  simp only [push, loadOf_eq_map, Multiset.map_map, Function.comp_def]

theorem exists_loadOf (y : Load V) : ∃ (W : Type) (_ : Fintype W) (ends : W → V × V), loadOf ends = y := by
  classical
  exact ⟨y, inferInstance, (↑), (loadOf_eq_map _).trans y.map_univ_coe⟩

/-- All wires of `y` have both ends in `S`. -/
def Within (y : Load V) (S : Finset V) : Prop := ∀ e ∈ y, e.1 ∈ S ∧ e.2 ∈ S

/-- The node at `v` sees its legs and its wires. -/
def Sees (loc : ι → V) (ends : W → V × V) (v : V) : ι ⊕ W → Prop :=
  Sum.elim (loc · = v) fun w => (ends w).1 = v ∨ (ends w).2 = v

/-- `T` is the value of a network with load at most `y`, and with one node of cost at most `c` at each point of `S`. -/
def Net (S : Finset V) (loc : ι → V) (y : Load V) (c : Cost) (T : (ι → Bool) → ℤ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (ends : W → V × V) (F : (ι ⊕ W → Bool) → ℤ),
    loadOf ends ≤ y ∧ Factors S (Sees loc ends) c F ∧ ∀ x, T x = ∑ z, F (Sum.elim x z)

/-- Test that two bits are equal. -/
theorem Affordable.eq (i j : ι) : Affordable ⟨0, 6, 2⟩ fun x : ι → Bool => if x i = x j then 1 else 0 where
  abs_le x := by split_ifs <;> simp
  cheap := (((Cheap.test bitCells i 0).mul (.test _ j 0)).add ((Cheap.test bitCells i 1).mul (.test _ j 1))).congr
    fun x => by cases h : x i <;> cases h' : x j <;> simp [bitCells, h, h']

theorem Factors.prod {sees : V → ι → Prop} (I : Finset α) {F : α → (ι → Bool) → ℤ} (h : ∀ a, Factors S sees c (F a)) :
    Factors S sees (c.times #I) fun x => ∏ a ∈ I, F a x := by
  choose f ha hr e using h
  exact ⟨_, fun v => .prod I fun a _ => ha a v, fun v x x' h => prod_congr rfl fun a _ => hr a v h,
    fun x => by simp only [e]; exact prod_comm⟩

namespace Net

variable {T T' : (ι → Bool) → ℤ}

theorem congr (h : Net S loc y c T) (e : ∀ x, T' x = T x) : Net S loc y c T' := (funext e : T' = T) ▸ h

theorem mono (h : Net S loc y c T) (hS : S ⊆ S') (hy : y ≤ y') (hc : c ≤ c') : Net S' loc y' c' T :=
  let ⟨W, _, _, ends, F, hl, hF, e⟩ := h; ⟨W, _, _, ends, F, hl.trans hy, hF.mono hS hc, e⟩

/-- Each wire at most doubles the value. -/
theorem abs_le (h : Net S loc y c T) (x : ι → Bool) : |T x| ≤ 2 ^ (y.card + #S * c.height) := by
  obtain ⟨W, _, _, ends, F, hl, hF, e⟩ := h
  have : Fintype.card W ≤ y.card := by simpa using Multiset.card_le_card hl
  rw [e, pow_add]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => hF.abs_le _).trans ?_)
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) this

theorem of_factors (h : Factors S (fun v i => loc i = v) c T) : Net S loc 0 c T :=
  ⟨Empty, inferInstance, inferInstance, Empty.elim, _, by simp [loadOf], h.rename Sum.inl fun _ _ => id, by simp⟩

/-- A single node. -/
theorem single {p : V} (hp : p ∈ S) (ha : Affordable c T) (hr : DependsOn T {i | loc i = p}) : Net S loc 0 c T :=
  of_factors (.single hp ha hr)

theorem one : Net S loc 0 ⟨0, 1, 1⟩ fun _ => 1 := of_factors .one

/-- Two networks side by side. Their nodes at the same point merge. -/
theorem mul (h : Net S loc y c T) (h' : Net S loc y' c' T') : Net S loc (y + y') (c + c') fun x => T x * T' x := by
  obtain ⟨W, _, _, ends, F, hl, hF, e⟩ := h
  obtain ⟨W', _, _, ends', F', hl', hF', e'⟩ := h'
  refine ⟨W ⊕ W', inferInstance, inferInstance, Sum.elim ends ends', _, (loadOf_elim _ _).trans_le (add_le_add hl hl'),
    (hF.rename (Sum.map id .inl) ?_).mul (hF'.rename (Sum.map id .inr) ?_), fun x => ?_⟩
  iterate 2 rintro (i | w) v <;> exact id
  dsimp only
  rw [e, e', sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.sumArrowEquivProdArrow W W' Bool).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  congr 2 <;> funext i <;> rcases i <;> rfl

theorem prod (I : Finset α) {y : α → Load V} {T : α → (ι → Bool) → ℤ} (h : ∀ a ∈ I, Net S loc (y a) c (T a)) :
    Net S loc (∑ a ∈ I, y a) (c.times #I) fun x => ∏ a ∈ I, T a x := by
  induction I using Finset.cons_induction with
  | empty => simpa using one
  | cons a I ha ih =>
    refine (((h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))).mono subset_rfl (sum_cons _).ge ?_).congr
      fun _ => prod_cons _
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times, card_cons, add_one_mul]
    omega

/-- A leg can be replaced by another leg at the same point, or by a constant. -/
theorem comp {loc' : ι' → V} (h : Net S loc y c T) (φ : (ι' → Bool) → ι → Bool)
    (hφ : IsRenaming φ fun i j => loc' j = loc i) : Net S loc' y c fun x => T (φ x) := by
  obtain ⟨W, _, _, ends, F, hl, hF, e⟩ := h
  refine ⟨W, _, _, ends, _, hl, hF.comp (fun x => Sum.elim (φ fun i => x (.inl i)) fun w => x (.inr w)) ?_,
    fun x => e _⟩
  rintro (i | w)
  · obtain ⟨j, hj, e⟩ | ⟨b, e⟩ := hφ i
    exacts [.inl ⟨.inl j, fun _ => hj.trans, fun _ => e _⟩, .inr ⟨b, fun _ => e _⟩]
  · exact .inl ⟨.inr w, fun _ => id, fun _ => rfl⟩

theorem rename {loc' : ι' → V} (h : Net S loc y c T) (ρ : ι → ι') (hρ : ∀ i, loc' (ρ i) = loc i) :
    Net S loc' y c fun x => T fun i => x (ρ i) :=
  h.comp _ fun i => .inl ⟨ρ i, hρ i, fun _ => rfl⟩

/-- Sum over some of the legs. -/
theorem sum [Fintype κ] [DecidableEq κ] {loc' : κ → V} {T : (ι ⊕ κ → Bool) → ℤ} (h : Net S (Sum.elim loc loc') y c T)
    (hS : ∀ k, loc' k ∈ S) : Net S loc y (c + .bits (Fintype.card κ)) fun x => ∑ z, T (Sum.elim x z) := by
  obtain ⟨W, _, _, ends, F, hl, hF, e⟩ := h
  have := hF.rename (sees' := fun v => Sum.elim (Sees loc ends v) (loc' · = v))
    (Sum.elim (Sum.map .inl id) (.inl ∘ .inr)) (by rintro ((i | k) | w) v <;> exact id)
  refine ⟨W, _, inferInstance, ends, _, hl, this.sum loc' hS (fun _ _ => id) fun _ _ => id, fun x => ?_⟩
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => congrArg F (funext ?_)
  rintro ((i | k) | w) <;> rfl

/-- Plug the tensor `G` into the legs `κ` of the tensor `F`. -/
theorem contract [Fintype κ] [DecidableEq κ] {loc' : κ → V} {F : (ι ⊕ κ → Bool) → ℤ} {G : (κ → Bool) → ℤ}
    (hF : Net S (Sum.elim loc loc') y c F) (hG : Net S loc' y' c' G) (hS : ∀ k, loc' k ∈ S) :
    Net S loc (y + y') (c + c' + .bits (Fintype.card κ)) fun x => ∑ z, F (Sum.elim x z) * G z :=
  (hF.mul (hG.rename Sum.inr fun _ => rfl)).sum hS

/-- Bare wires, from the legs `i w` to the legs `j w`. -/
theorem wires [Fintype W] (i j : W → ι) (hi : ∀ w, loc (i w) ∈ S) (hj : ∀ w, loc (j w) ∈ S) :
    Net S loc (loadOf fun w => (loc (i w), loc (j w))) (.times (Fintype.card W) ⟨0, 12, 4⟩)
      fun x => if ∀ w, x (i w) = x (j w) then 1 else 0 := by
  classical
  refine ⟨W, _, inferInstance, _, _, le_rfl, Factors.prod univ fun w =>
    (Factors.single (hi w) (.eq (.inl (i w)) (.inr w)) fun x x' h => ?_).mul
      (.single (hj w) (.eq (.inl (j w)) (.inr w)) fun x x' h => ?_), fun x => ?_⟩
  · simp only [h (.inl (i w)) rfl, h (.inr w) (.inl rfl)]
  · simp only [h (.inl (j w)) rfl, h (.inr w) (.inr rfl)]
  · rw [Fintype.sum_eq_single fun w => x (j w)]
    · exact Fintype.prod_boole.symm.trans (prod_congr rfl fun w _ => by by_cases h : x (i w) = x (j w) <;> simp [h])
    · intro z hz
      obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
      exact prod_eq_zero (mem_univ w) (by simp [hw.symm])

/-- Move the points. -/
protected theorem push {S' : Finset V'} (h : Net S loc y c T) (π : V → V') (hS : ∀ v ∈ S, π v ∈ S') :
    Net S' (fun i => π (loc i)) (push π y) (c.times #S) T := by
  obtain ⟨W, _, _, ends, F, hl, hF, e⟩ := h
  refine ⟨W, _, _, _, F, (push_loadOf π ends).ge.trans (Multiset.map_le_map hl), hF.push π hS ?_, e⟩
  rintro v (i | w) h
  exacts [congrArg π h, Or.imp (congrArg π) (congrArg π) h]

end Net

end ThresholdCircuits
