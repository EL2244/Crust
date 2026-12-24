import ThresholdCircuits.Formulas.Defs

/-!
# Building formulas

Sums, products, changes of variables, sums over new cells, and tables, each with its cost in size and degree.
-/

namespace ThresholdCircuits

open Finset

variable {Ω Ω' ι ι' κ α A : Type} {s s' m m' : ℕ}

namespace IsFormula

variable {f : (ι → ℕ) → ℤ}

theorem congr {g : (ι → ℕ) → ℤ} (h : IsFormula s m f) (e : ∀ x, g x = f x) : IsFormula s m g :=
  (funext e : g = f) ▸ h

theorem one_le (h : IsFormula s m f) : 1 ≤ s ∧ 1 ≤ m := by induction h <;> omega

/-- The value of a formula is at most its size to the power of its degree. -/
theorem abs_le (h : IsFormula s m f) (x : ι → ℕ) : |f x| ≤ (s : ℤ) ^ m := by
  suffices (f x).natAbs ≤ s ^ m by rw [Int.abs_eq_natAbs]; exact_mod_cast this
  induction h with
  | const c => simp
  | test i a => simp only [pow_one]; split_ifs <;> omega
  | @add ι s s' m f g hf _ ihf ihg =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hf.one_le; omega⟩
    refine (Int.natAbs_add_le _ _).trans ((add_le_add (ihf x) (ihg x)).trans ?_)
    rw [pow_succ, pow_succ, pow_succ, mul_add]
    gcongr <;> omega
  | mul _ _ ihf ihg =>
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul ((ihf x).trans (Nat.pow_le_pow_left (by omega) _))
      ((ihg x).trans (Nat.pow_le_pow_left (by omega) _))
  | sum n _ ih =>
    refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun a _ => ih _).trans ?_)
    rw [card_range, smul_eq_mul, pow_succ']
    gcongr <;> omega
  | mono h hs hm ih => exact (ih x).trans ((Nat.pow_le_pow_right h.one_le.1 hm).trans (Nat.pow_le_pow_left hs _))

/-- Each cell can be replaced by another cell or by a constant. -/
theorem subst (h : IsFormula s m f) (ρ : ι → κ ⊕ ℕ) : IsFormula s m fun x : κ → ℕ => f fun i => (ρ i).elim x id := by
  induction h generalizing κ with
  | const c => exact .const c
  | test i a =>
    rcases e : ρ i with k | b
    · exact (test k a).congr fun x => by simp [e]
    · exact ((const (if b = a then 1 else 0)).mono (by split_ifs <;> simp) le_rfl).congr fun x => by simp [e]
  | add _ _ ihf ihg => exact (ihf ρ).add (ihg ρ)
  | mul _ _ ihf ihg => exact (ihf ρ).mul (ihg ρ)
  | sum n _ ih =>
    refine ((ih fun o => o.elim (.inl none) fun i => (ρ i).map some id).sum n).congr fun x =>
      sum_congr rfl fun a _ => ?_
    congr 1
    funext o
    rcases o with _ | i
    · rfl
    · rcases e : ρ i <;> simp [e]
  | mono _ hs hm ih => exact (ih ρ).mono hs hm

/-- A formula of size `s` cannot tell apart the numbers from `s` on. -/
theorem eq_of_min (h : IsFormula s m f) {x y : ι → ℕ} (e : ∀ i, min (x i) s = min (y i) s) : f x = f y := by
  induction h with
  | const c => rfl
  | test i a => have := e i; dsimp only; split_ifs <;> omega
  | add _ _ ihf ihg | mul _ _ ihf ihg =>
    dsimp only
    rw [ihf (x := x) (y := y) fun i => by have := e i; omega, ihg (x := x) (y := y) fun i => by have := e i; omega]
  | sum n _ ih =>
    refine sum_congr rfl fun a _ => ih fun o => ?_
    rcases o with _ | i
    · rfl
    · have := e i; simp only [Option.elim]; omega
  | mono _ hs _ ih => exact ih fun i => by have := e i; omega

/-- Sum over `k` new cells, one after the other. -/
theorem sum_fin (n k : ℕ) {f : (ι ⊕ Fin k → ℕ) → ℤ} (h : IsFormula s m f) :
    IsFormula (s + k * n) (m + k) fun x : ι → ℕ => ∑ z : Fin k → Fin n, f (Sum.elim x fun j => z j) := by
  induction k generalizing ι with
  | zero =>
    refine ((h.subst (Sum.elim .inl fun _ => .inr 0 : _ → ι ⊕ ℕ)).mono (by omega) le_rfl).congr fun x => ?_
    rw [Fintype.sum_unique]
    congr 1
    funext i
    rcases i with i | j
    exacts [rfl, j.elim0]
  | succ k ih =>
    have rest := ih (h.subst (κ := Option ι ⊕ Fin k) fun i => .inl (i.elim (.inl ∘ some) (Fin.cases (.inl none) .inr)))
    refine ((rest.sum n).mono (by ring_nf; rfl) le_rfl).congr fun x => ?_
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, Finset.sum_range]
    refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => congrArg f (funext fun i => ?_)
    rcases i with i | j
    · rfl
    · cases j using Fin.cases <;> simp [Fin.consEquiv_apply]

end IsFormula

/-- The given cells, and one more that holds a number below `Y`. -/
def withCell (cells : Ω → ι → ℕ) (Y : ℕ) (p : Ω × Fin Y) (o : Option ι) : ℕ := o.elim p.2 (cells p.1)

/-- The size of a table with entries `0` and `±1`, on three cells that hold numbers below `Y`. -/
def tripleSize (Y : ℕ) : ℕ := Y ^ 3 * (3 * Y + 1 + 2) + 1

namespace Cheap

variable {cells : Ω → ι → ℕ} {f g : Ω → ℤ}

theorem one_le (h : Cheap cells s m f) : 1 ≤ s ∧ 1 ≤ m := let ⟨_, h, _⟩ := h; h.one_le

theorem abs_le (h : Cheap cells s m f) (ω : Ω) : |f ω| ≤ (s : ℤ) ^ m := let ⟨_, h, e⟩ := h; e ω ▸ h.abs_le _

theorem mono (h : Cheap cells s m f) (hs : s ≤ s') (hm : m ≤ m') : Cheap cells s' m' f :=
  let ⟨g, h, e⟩ := h; ⟨g, h.mono hs hm, e⟩

theorem congr (h : Cheap cells s m f) (e' : ∀ ω, g ω = f ω) : Cheap cells s m g :=
  let ⟨g, h, e⟩ := h; ⟨g, h, fun ω => (e' ω).trans (e ω)⟩

theorem const (c : ℤ) (hc : c.natAbs ≤ s := by omega) (hs : 1 ≤ s := by omega) (hm : 1 ≤ m := by omega) :
    Cheap cells s m fun _ => c :=
  ⟨_, (IsFormula.const c).mono (by omega) hm, fun _ => rfl⟩

theorem test (cells : Ω → ι → ℕ) (i : ι) (a : ℕ) : Cheap cells (a + 1) 1 fun ω => if cells ω i = a then 1 else 0 :=
  ⟨_, .test i a, fun _ => rfl⟩

theorem add (hf : Cheap cells s m f) (hg : Cheap cells s' m g) : Cheap cells (s + s') m fun ω => f ω + g ω :=
  let ⟨_, hf, ef⟩ := hf; let ⟨_, hg, eg⟩ := hg; ⟨_, hf.add hg, fun ω => by simp only [ef, eg]⟩

theorem mul (hf : Cheap cells s m f) (hg : Cheap cells s' m' g) : Cheap cells (s + s') (m + m') fun ω => f ω * g ω :=
  let ⟨_, hf, ef⟩ := hf; let ⟨_, hg, eg⟩ := hg; ⟨_, hf.mul hg, fun ω => by simp only [ef, eg]⟩

/-- A sum over alternatives costs size, but no degree. -/
theorem sum (I : Finset α) {f : α → Ω → ℤ} (h : ∀ a ∈ I, Cheap cells s m (f a)) (hm : 1 ≤ m := by omega) :
    Cheap cells (#I * s + 1) m fun ω => ∑ a ∈ I, f a ω := by
  induction I using Finset.cons_induction with
  | empty => exact (const 0).congr fun _ => rfl
  | cons a I ha ih =>
    exact (((h a (by simp)).add (ih fun b hb => h b (by simp [hb]))).mono (by rw [card_cons]; ring_nf; rfl)
      le_rfl).congr fun _ => sum_cons _

theorem prod (I : Finset α) {f : α → Ω → ℤ} {s m : α → ℕ} (h : ∀ a ∈ I, Cheap cells (s a) (m a) (f a)) :
    Cheap cells (∑ a ∈ I, s a + 1) (∑ a ∈ I, m a + 1) fun ω => ∏ a ∈ I, f a ω := by
  induction I using Finset.cons_induction with
  | empty => exact (const 1).congr fun _ => rfl
  | cons a I ha ih =>
    exact (((h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))).mono (by rw [sum_cons]; omega)
      (by rw [sum_cons]; omega)).congr fun _ => prod_cons _

theorem prod_univ [Fintype α] {f : α → Ω → ℤ} (h : ∀ a, Cheap cells s m (f a)) :
    Cheap cells (Fintype.card α * s + 1) (Fintype.card α * m + 1) fun ω => ∏ a, f a ω := by
  simpa using prod univ fun a _ => h a

/-- Change of variables, where each old cell is a new cell or a constant. -/
theorem comp {cells' : Ω' → ι' → ℕ} (h : Cheap cells s m f) (φ : Ω' → Ω)
    (hφ : ∀ i, (∃ j, ∀ ω, cells (φ ω) i = cells' ω j) ∨ ∃ a, ∀ ω, cells (φ ω) i = a) :
    Cheap cells' s m fun ω => f (φ ω) := by
  obtain ⟨g, h, e⟩ := h
  have (i : ι) : ∃ r : ι' ⊕ ℕ, ∀ ω, cells (φ ω) i = r.elim (cells' ω) id := by
    obtain ⟨j, hj⟩ | ⟨a, ha⟩ := hφ i
    exacts [⟨.inl j, hj⟩, ⟨.inr a, ha⟩]
  choose ρ hρ using this
  exact ⟨_, h.subst ρ, fun ω => (e _).trans (congrArg g (funext fun i => hρ i ω))⟩

/-- Sum over the content of one new cell. -/
theorem sum_cell {Y : ℕ} {f : Ω × Fin Y → ℤ} (h : Cheap (withCell cells Y) s m f) :
    Cheap cells (s + Y) (m + 1) fun ω => ∑ a, f (ω, a) :=
  let ⟨_, h, e⟩ := h; ⟨_, h.sum Y, fun ω => by rw [Finset.sum_range]; exact sum_congr rfl fun a _ => e (ω, a)⟩

/-- Sum over data that fill the new cells `κ` with numbers below `n`. -/
theorem sum_cells {Z : Type} [Fintype Z] [Fintype κ] {n : ℕ} (e : Z ≃ (κ → Fin n)) {f : Ω → Z → ℤ}
    (h : Cheap (fun p : Ω × Z => Sum.elim (cells p.1) fun k => (e p.2 k : ℕ)) s m fun p => f p.1 p.2) :
    Cheap cells (s + Fintype.card κ * n) (m + Fintype.card κ) fun ω => ∑ z, f ω z := by
  obtain ⟨g, h, eg⟩ := h
  refine ⟨_, (h.subst fun i => .inl (i.map id (Fintype.equivFin κ))).sum_fin n _, fun ω => ?_⟩
  refine Fintype.sum_equiv (e.trans ((Fintype.equivFin κ).arrowCongr (.refl _))) _ _ fun z => (eg (ω, z)).trans ?_
  congr 1
  funext i
  rcases i <;> simp

/-- Sum over a family of letters. -/
theorem sum_letters [Fintype A] [Fintype κ] [DecidableEq κ] (code : Code A) {f : Ω → (κ → A) → ℤ}
    (h : Cheap (fun p : Ω × (κ → A) => Sum.elim (cells p.1) (code.cells p.2)) s m fun p => f p.1 p.2) :
    Cheap cells (s + Fintype.card κ * code.length * code.base) (m + Fintype.card κ * code.length)
      fun ω => ∑ z, f ω z := by
  simpa using sum_cells (cells := cells) (f := f)
    (((Equiv.refl κ).arrowCongr code.equiv).trans (Equiv.curry _ _ _).symm) h

/-- Test the contents of several cells. -/
theorem tests [Fintype κ] (cells : Ω → ι → ℕ) (i : κ → ι) {n : ℕ} (a : κ → Fin n) :
    Cheap cells (Fintype.card κ * n + 1) (Fintype.card κ + 1) fun ω => if ∀ k, cells ω (i k) = a k then 1 else 0 :=
  ((prod_univ fun k => (test cells (i k) (a k)).mono (a k).2 le_rfl).mono le_rfl (by omega)).congr fun ω => by
    rw [Fintype.prod_boole]

/-- Any function of a few cells can be looked up in a table. -/
theorem table [Fintype κ] (i : κ → ι) {n c : ℕ} (hn : ∀ ω k, cells ω (i k) < n) (hc : ∀ ω, |f ω| ≤ c)
    (hf : ∀ ω ω', (∀ k, cells ω (i k) = cells ω' (i k)) → f ω = f ω') :
    Cheap cells (n ^ Fintype.card κ * (Fintype.card κ * n + c + 2) + 1) (Fintype.card κ + 2) f := by
  classical
  have (a : κ → Fin n) : ∃ v : ℤ, |v| ≤ c ∧ ∀ ω, (∀ k, cells ω (i k) = a k) → f ω = v := by
    by_cases h : ∃ ω, ∀ k, cells ω (i k) = a k
    · obtain ⟨ω, h⟩ := h
      exact ⟨f ω, hc ω, fun ω' h' => hf _ _ fun k => (h' k).trans (h k).symm⟩
    · exact ⟨0, by simp, fun ω h' => absurd ⟨ω, h'⟩ h⟩
  choose v hv ev using this
  have term (a : κ → Fin n) := (tests cells i a).mul
    (const (s := c + 1) (m := 1) (v a) (by have := _root_.abs_le.1 (hv a); omega))
  refine ((sum univ fun a _ => term a).mono (le_of_eq (by simp; omega)) le_rfl).congr fun ω => ?_
  rw [Fintype.sum_eq_single fun k => ⟨_, hn ω k⟩]
  · simpa using ev _ ω fun _ => rfl
  · intro a ha
    rw [ite_eq_right fun h => ha (funext fun k => Fin.ext (h k).symm), zero_mul]

theorem table_three (i j k : ι) {Y : ℕ} (small : ∀ ω, cells ω i < Y ∧ cells ω j < Y ∧ cells ω k < Y)
    (sign : ∀ ω, |f ω| ≤ 1)
    (hf : ∀ ω ω', cells ω i = cells ω' i → cells ω j = cells ω' j → cells ω k = cells ω' k → f ω = f ω') :
    Cheap cells (tripleSize Y) 5 f := by
  refine (table ![i, j, k] (n := Y) (c := 1) (fun ω t => ?_) sign fun ω ω' e => hf ω ω' (e 0) (e 1) (e 2)).mono
    (by rw [Fintype.card_fin, tripleSize]) (by simp)
  fin_cases t
  exacts [(small ω).1, (small ω).2.1, (small ω).2.2]

end Cheap

end ThresholdCircuits
