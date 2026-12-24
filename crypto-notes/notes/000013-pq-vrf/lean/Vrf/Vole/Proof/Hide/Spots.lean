import Vrf.Vole.Proof.Hide.Only
import Vrf.Math.Ahead.Tables
/-! # Runs whose calls read separate parts of one draw

If each call of a program is new and its answer is read from coordinates that no other call reads, a run on fresh random oracles
is a run on the table that one uniform draw gives. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Function Vrf.Ahead
open scoped ENNReal
variable {Z α β ι I : Type} {V : Z → Type} {B : I → Type}

/-- The program calls y on the tables g. -/
def called (g : (z : Z) → V z) : Prog Z V α → Z → Prop
  | .ret _, _ => False
  | .draw p k, y => called g (k p.support_nonempty.some) y
  | .ask z k, y => y = z ∨ called g (k (g z)) y
/-- The table after the run. -/
def noted (g : (z : Z) → V z) (p : Prog Z V α) (T : Tab V) : Tab V := fun z => if called g p z then some (g z) else T z
section Called
variable {g : (z : Z) → V z} {y : Z}
@[simp] theorem called_pure (a : α) : ¬ called g (pure a : Prog Z V α) y := id
@[simp] theorem called_ret (a : α) : ¬ called g (.ret a : Prog Z V α) y := id
@[simp] theorem called_call (z : Z) : called g (call z) y ↔ y = z := or_iff_left id
@[simp] theorem called_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    called g (p >>= f) y ↔ called g p y ∨ called g (f (val g p)) y := by
  induction p with
  | ret a => exact (or_iff_right id).symm
  | draw p k ih => exact ih _
  | ask z k ih => exact (or_congr_right (ih _)).trans or_assoc.symm
@[simp] theorem called_map (f : α → β) (p : Prog Z V α) : called g (f <$> p) y ↔ called g p y :=
  (called_bind p _).trans (or_iff_left id)
theorem called_ite (c : Prop) [Decidable c] (p p' : Prog Z V α) :
    called g (if c then p else p') y ↔ if c then called g p y else called g p' y := by split <;> rfl
@[simp] theorem called_each {n : ℕ} (f : Fin n → Prog Z V α) : called g (each n f) y ↔ ∃ i, called g (f i) y := by
  induction n with
  | zero => simp [each]
  | succ n ih => simp [each, ih, Fin.exists_fin_succ]
@[simp] theorem called_all [Fintype ι] (f : ι → Prog Z V α) : called g (all f) y ↔ ∃ i, called g (f i) y := by
  simp only [all, called_map, called_each]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨Fintype.equivFin ι i, by simpa using h⟩⟩
@[simp] theorem called_allD {β : ι → Type} [Fintype ι] (f : (i : ι) → Prog Z V (β i)) :
    called g (allD f) y ↔ ∃ i, called g (f i) y := by
  have (l : List ι) : called g (allD.go f l) y ↔ ∃ i ∈ l, called g (f i) y := by
    induction l with
    | nil => simp [allD.go]
    | cons a l ih => simp [allD.go, ih]
  simp [allD, this]
theorem Only.called {A : Z → Prop} {p : Prog Z V α} (h : Only A p) (c : called g p y) : A y := by
  induction p with
  | ret a => exact c.elim
  | draw p k ih => exact ih _ (h _) c
  | ask z k ih => exact c.elim (· ▸ h.1) (ih _ (h.2 _))
theorem Only.called_iff {A : Z → Prop} {p : Prog Z V α} (h : Only A p) {g' : (z : Z) → V z} (e : ∀ z, A z → g z = g' z) :
    Vole.called g p y ↔ Vole.called g' p y := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _ (h _)
  | ask z k ih => simp only [Vole.called]; rw [e z h.1, ih _ (h.2 _)]
theorem noted_ne {p : Prog Z V α} {T : Tab V} : noted g p T y ≠ none ↔ called g p y ∨ T y ≠ none := by
  unfold noted; split <;> simp [*]
end Called

/-- Each call is in ok and reads some coordinates in A, which later calls do not read. -/
def Spots (ok : Z → Prop) (uses : Z → Set I) : Prog Z V α → Set I → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask z k, A => ok z ∧ (uses z).Nonempty ∧ uses z ⊆ A ∧ ∀ v, Spots ok uses (k v) (A \ uses z)
variable {ok : Z → Prop} {uses : Z → Set I} {A A' : Set I}
theorem Spots.mono {p : Prog Z V α} (h : Spots ok uses p A) (i : A ⊆ A') : Spots ok uses p A' := by
  induction p generalizing A A' with
  | ret a => trivial
  | draw p k ih => exact h
  | ask z k ih => exact ⟨h.1, h.2.1, h.2.2.1.trans i, fun v => ih v (h.2.2.2 v) (Set.sdiff_subset_sdiff_left i)⟩
theorem Spots.only {p : Prog Z V α} (h : Spots ok uses p A) : Only (fun z => ok z ∧ (uses z).Nonempty ∧ uses z ⊆ A) p := by
  induction p generalizing A with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask z k ih => exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, fun v => (ih v (h.2.2.2 v)).mono fun _ e => ⟨e.1, e.2.1, e.2.2.trans Set.sdiff_subset⟩⟩
theorem spots_pure (a : α) : Spots ok uses (pure a : Prog Z V α) A := trivial
theorem spots_call {z : Z} (h : ok z) (n : (uses z).Nonempty) (s : uses z ⊆ A) : Spots ok uses (call z : Prog Z V (V z)) A :=
  ⟨h, n, s, fun _ => trivial⟩
theorem spots_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Spots ok uses p A) (hf : ∀ a, Spots ok uses (f a) A')
    (d : Disjoint A A') : Spots ok uses (p >>= f) (A ∪ A') := by
  induction p generalizing A with
  | ret a => exact (hf a).mono Set.subset_union_right
  | draw p k ih => exact hp.elim
  | ask z k ih =>
    refine ⟨hp.1, hp.2.1, hp.2.2.1.trans Set.subset_union_left, fun v => (ih v (hp.2.2.2 v) (d.mono_left Set.sdiff_subset)).mono ?_⟩
    rintro i (h | h)
    · exact ⟨.inl h.1, h.2⟩
    · exact ⟨.inr h, fun u => Set.disjoint_left.1 d (hp.2.2.1 u) h⟩
theorem spots_map {p : Prog Z V α} (f : α → β) (hp : Spots ok uses p A) : Spots ok uses (f <$> p) A :=
  (spots_bind (A' := ∅) (f := fun a => pure (f a)) hp (fun _ => trivial) (by simp)).mono (by simp)
theorem spots_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} {C : ι → Set I} (h : ∀ i, Spots ok uses (f i) (C i))
    (d : ∀ i j, i ≠ j → Disjoint (C i) (C j)) : Spots ok uses (allD f) (⋃ i, C i) := by
  have (l : List ι) (n : l.Nodup) : Spots ok uses (allD.go f l) (⋃ i ∈ l, C i) := by
    induction l with
    | nil => trivial
    | cons a l ih =>
      refine (spots_bind (h a) (fun _ => spots_map _ (ih n.of_cons)) ?_).mono (by simp)
      simp only [Set.disjoint_iUnion_right]
      exact fun j hj => d a j fun e => (List.nodup_cons.1 n).1 (e ▸ hj)
  exact spots_map _ ((this _ (nodup_toList _)).mono (by simp))
theorem spots_each {n : ℕ} {f : Fin n → Prog Z V α} {C : Fin n → Set I} (h : ∀ i, Spots ok uses (f i) (C i))
    (d : ∀ i j, i ≠ j → Disjoint (C i) (C j)) : Spots ok uses (each n f) (⋃ i, C i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine (spots_bind (h 0) (fun _ => spots_map _ (ih (fun i => h i.succ) fun i j e => d _ _ (by simpa using e))) ?_).mono ?_
    · simp only [Set.disjoint_iUnion_right]; exact fun j => d _ _ (Fin.succ_ne_zero j).symm
    · exact Set.union_subset (Set.subset_iUnion _ 0) (Set.iUnion_subset fun i => Set.subset_iUnion _ i.succ)
theorem spots_all [Fintype ι] {f : ι → Prog Z V α} {C : ι → Set I} (h : ∀ i, Spots ok uses (f i) (C i))
    (d : ∀ i j, i ≠ j → Disjoint (C i) (C j)) : Spots ok uses (all f) (⋃ i, C i) :=
  spots_map _ ((spots_each (C := fun n => C ((Fintype.equivFin ι).symm n)) (fun _ => h _) fun i j e => d _ _ (by simpa using e)).mono
    (Set.iUnion_subset fun _ => Set.subset_iUnion C _))

variable [Finite I] [∀ i, Finite (B i)] [∀ i, Nonempty (B i)]
/-- Fresh values on a set of coordinates keep a draw uniform. -/
theorem U_mix (A : Set I) (F : ((i : I) → B i) → ℝ≥0∞) :
    (mean (U ((i : I) → B i)) fun x => mean (U ((i : I) → B i)) fun y => F (A.piecewise y x)) = mean (U _) F :=
  (U_invol (fun v : ((i : I) → B i) × ((i : I) → B i) => (A.piecewise v.2 v.1, A.piecewise v.1 v.2)) (fun v => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases h : i ∈ A <;> simp [h]) fun v => F v.1).trans (by simp)
/-- Two draws, read on A and off A, are one draw. -/
theorem U_merge (A : Set I) (F : ((i : I) → B i) → ((i : I) → B i) → ℝ≥0∞)
    (h : ∀ x y, F x y = F (A.piecewise y x) (A.piecewise y x)) :
    (mean (U ((i : I) → B i)) fun x => mean (U ((i : I) → B i)) fun y => F x y) = mean (U _) fun x => F x x := by
  rw [← U_mix A fun x => F x x]; exact congrArg _ (funext fun x => congrArg _ (funext fun y => h x y))
variable (ν : (z : Z) → PMF (V z)) (g : ((i : I) → B i) → (z : Z) → V z)
theorem Spots.law (dep : ∀ z x y, ok z → (∀ i ∈ uses z, x i = y i) → g x z = g y z)
    (law : ∀ z, ok z → (U ((i : I) → B i)).map (g · z) = ν z) {p : Prog Z V α} (h : Spots ok uses p A) {T : Tab V}
    (hT : ∀ z, ok z → (uses z).Nonempty → uses z ⊆ A → T z = none) (φ : α × Tab V → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) φ = mean (U ((i : I) → B i)) fun x => φ (val (g x) p, noted (g x) p T) := by
  induction p generalizing A T with
  | ret a =>
    have (x : (i : I) → B i) : noted (g x) (.ret a) T = T := funext fun z => if_neg id
    simp [lawWith, this]
  | draw p k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨o, n, s, h⟩ := h
    rw [lawWith, mean_bind, ro_none ν (hT z o n s), mean_map, ← law z o, mean_map,
      ← U_mix (uses z) fun x => φ (val (g x) (.ask z k), noted (g x) (.ask z k) T), mean_comm]
    refine congrArg _ (funext fun y => ?_)
    rw [ih _ (h _) fun z' o' n' s' => ?_]
    · refine congrArg _ (funext fun x => ?_)
      have e : g ((uses z).piecewise y x) z = g y z := dep z _ _ o fun i hi => by simp [hi]
      have e' : ∀ z', ok z' ∧ (uses z').Nonempty ∧ uses z' ⊆ A \ uses z → g x z' = g ((uses z).piecewise y x) z' :=
        fun z' c => dep z' _ _ c.1 fun i hi => by simp [(c.2.2 hi).2]
      rw [val_ask, e, ← (h _).only.val_eq e']
      congr 2; funext w
      simp only [noted, called, e, ← (h _).only.called_iff e']
      by_cases c : called (g x) (k (g y z)) w
      · simp [c, e' w ((h _).only.called c)]
      · by_cases c' : w = z
        · subst c'; simp [c, e]
        · simp [c, c']
    · have : z' ≠ z := by rintro rfl; obtain ⟨i, hi⟩ := n'; exact (s' hi).2 hi
      exact (update_of_ne this _ _).trans <| hT z' o' n' (s'.trans Set.sdiff_subset)
/-- A map to a group that each shift of the draw can move by any amount is uniform. -/
theorem U_shift {Ω M : Type} [Finite Ω] [Nonempty Ω] [Finite M] [AddCommGroup M] (f : Ω → M)
    (h : ∀ b, ∃ e : Ω ≃ Ω, ∀ x, f (e x) = f x + b) (m : M) : mean (U Ω) (fun x => ind (f x = m)) = (Nat.card M : ℝ≥0∞)⁻¹ := by
  have k (b : M) : mean (U Ω) (fun x => ind (f x = m)) = mean (U Ω) fun x => ind (b = m - f x) := by
    obtain ⟨e, he⟩ := h b
    rw [← U_equiv e]; simp only [he, eq_sub_iff_add_eq']
  rw [← mean_const (U M) (mean (U Ω) _), show (fun _ : M => _) = _ from funext k, mean_comm]
  simp [mean_ind_eq, U_apply]
end Vrf.Vole
