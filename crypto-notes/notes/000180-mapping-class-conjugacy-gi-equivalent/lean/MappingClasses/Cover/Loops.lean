import MappingClasses.Circle.Translation
import MappingClasses.Cover.Deck

/-!
# Punctures and the loops around them

The symmetries of the tessellation that fix a cusp are the powers of one of them, the *step*, which turns each edge in
the fan of edges at the cusp to the next. Its least positive power in the deck group is the loop around the puncture.
The punctures are the orbits of cusps, and they correspond to the cycles of `next * rev` that `vertices` counts.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A map of the circle that fixes `p` keeps the order of the line that is left when `p` is removed. -/
theorem PreservesOrder.keepsLine {α : Type*} [LinearOrder α] {g : Perm α} {p : α} (h : PreservesOrder g)
    (fixed : g p = p) : KeepsLine (Ccw p) {x | x ≠ p} g :=
  ⟨fun _ => g.injective.ne_iff' fixed, fun x _ y _ => by simpa only [fixed] using h.ccw_iff (x := p) (y := x) (z := y)⟩

/-- The symmetry `ρ` turns each edge at `p` to the next one on its left. -/
structure IsFanStep (p : Cusp) (ρ : Perm Cusp) : Prop where
  mem : ρ ∈ modular
  apply_eq : ρ p = p
  triangle : ∀ {y}, Farey p y → FareyTriangle p y (ρ y)
  transitive : ∀ {x y}, Farey p x → Farey p y → ρ.SameCycle x y

theorem exists_isFanStep (p : Cusp) : ∃ ρ, IsFanStep p ρ := by
  obtain ⟨a, e⟩ := exists_farey p
  obtain ⟨ρ, mem, fixed, next⟩ := e.exists_modular e.triangle.2.2.1.symm
  have triangle {y : Cusp} : ρ.SameCycle a y → FareyTriangle p y (ρ y) := by
    rintro ⟨k, rfl⟩
    have t := e.triangle.map (zpow_mem mem k)
    rwa [Perm.zpow_apply_eq_self_of_apply_eq_self fixed, ← next, ← Perm.mul_apply, ((Commute.refl ρ).zpow_left k).eq]
      at t
  have orbit {y : Cusp} (h : Farey p y) : ρ.SameCycle a y := by
    refine e.induction_around ⟨0, rfl⟩ (fun y z t => ⟨fun k => k.trans ⟨1, ?_⟩, fun k => ?_⟩) h
    · simpa using (triangle k).unique t
    · have back : ρ.SameCycle a (ρ⁻¹ z) := k.symm_apply_right
      have t' : FareyTriangle p (ρ⁻¹ z) z := by simpa using triangle back
      exact t'.rotate.rotate.unique t.rotate.rotate ▸ back
  exact ⟨ρ, mem, fixed, fun h => triangle (orbit h), fun hx hy => (orbit hx).symm.trans (orbit hy)⟩

namespace IsFanStep

variable {ρ : Perm Cusp} {p : Cusp}

/-- The step shifts the line of all other cusps. -/
theorem isLine (h : IsFanStep p ρ) : IsLine (Ccw p) {x | x ≠ p} ρ :=
  have keeps := (modular.preservesOrder h.mem).keepsLine h.apply_eq
  { irrefl _ := not_ccw_self_right
    trans := .trans
    total _ hx _ hy := ccw_trichotomy hx hy
    keeps
    lt_apply x hx := by
      by_cases e : Farey p x
      · exact (h.triangle e).ccw
      obtain ⟨E, t, left⟩ := exists_first_edge (Ne.symm hx) e
      have k := (keeps.lt_iff E.2 t.ccw.ne₁₃ x hx).2 (by by_picture [t.ccw, left])
      by_picture [t.ccw, left, (h.triangle t.2.2.1).unique t.rotate.rotate, k]
    cofinal x hx y hy := by
      obtain ⟨u, -, hu, -, below, -⟩ := exists_farey_ccw (Ne.symm hx)
      obtain ⟨-, v, -, hv, -, above⟩ := exists_farey_ccw (Ne.symm hy)
      obtain ⟨k, rfl⟩ := h.transitive hu hv
      exact ⟨k, above.trans (((keeps.zpow k).lt_iff u below.ne₁₂.symm x hx).2 below)⟩ }

/-- The loop is the least positive power of the step that is a deck transformation. -/
theorem exists_isLoop (h : IsFanStep p ρ) (T : Triangulation) :
    ∃ n, 0 < n ∧ n ≤ T.size ∧ T.IsLoop p (ρ ^ n) ∧ ∀ k < n, ρ ^ k ∈ T.deck → k = 0 := by
  obtain ⟨n, dvd⟩ : ∃ n : ℕ, ∀ k : ℤ, ρ ^ k ∈ T.deck ↔ ↑n ∣ k :=
    ⟨MulAction.period ρ ((1 : Perm Cusp) : Perm Cusp ⧸ T.deck), fun k => by
      simp [← MulAction.zpow_smul_eq_iff_period_dvd, QuotientGroup.eq]⟩
  have dvd' {k : ℕ} : ρ ^ k ∈ T.deck ↔ n ∣ k := mod_cast dvd k
  obtain ⟨m, pos', le, mem⟩ := T.exists_pow_mem_deck h.mem
  have pos := Nat.pos_of_dvd_of_pos (dvd'.1 mem) pos'
  refine ⟨n, pos, (Nat.le_of_dvd pos' (dvd'.1 mem)).trans le,
    ⟨dvd'.2 dvd_rfl, Perm.pow_apply_eq_self_of_apply_eq_self h.apply_eq n, (h.isLine.pow pos).lt_apply, ?_⟩,
    fun k lt mem => Nat.eq_zero_of_dvd_of_lt (dvd'.1 mem) lt⟩
  intro δ hδ fixed
  obtain ⟨y, e⟩ := exists_farey p
  obtain ⟨k, eq⟩ := h.transitive e (by simpa only [fixed] using e.map (T.deck_le_modular hδ) : Farey p (δ y))
  obtain rfl := modular.ext (zpow_mem h.mem k) (T.deck_le_modular hδ) e.ne
    (by rw [fixed, Perm.zpow_apply_eq_self_of_apply_eq_self h.apply_eq]) eq
  obtain ⟨q, rfl⟩ := (dvd k).1 hδ
  exact ⟨q, by rw [zpow_mul, zpow_natCast]⟩

end IsFanStep

namespace Triangulation

variable {T T' : Triangulation} {γ δ φ : Perm Cusp} {p q x y x' y' : Cusp} {e e' : Fin T.size} {i j : ℤ}

/-! ## Loops -/

variable (T) in
/-- Every cusp has a peripheral loop. -/
theorem isLoop_loop (p : Cusp) : T.IsLoop p (T.loop p) :=
  let ⟨_, h⟩ := exists_isFanStep p
  let ⟨_, _, _, k, _⟩ := h.exists_isLoop T
  Classical.epsilon_spec ⟨_, k⟩

/-- A cusp has only one peripheral loop. -/
theorem IsLoop.loop_eq (h : T.IsLoop p γ) : T.loop p = γ := by
  obtain ⟨ρ, step⟩ := exists_isFanStep p
  obtain ⟨n, pos, -, l, -⟩ := step.exists_isLoop T
  suffices ∀ γ, T.IsLoop p γ → γ = ρ ^ n by rw [this γ h, this _ (T.isLoop_loop p)]
  intro γ h
  obtain ⟨y, e⟩ := exists_farey p
  have order (i j : ℤ) := (step.isLine.pow pos).zpow_lt_iff (x := y) e.ne.symm (i := i) (j := j)
  generalize ρ ^ n = τ at l order
  obtain ⟨k, rfl⟩ := l.generates γ h.mem h.apply_eq
  obtain ⟨m, eq⟩ := h.generates τ l.mem l.apply_eq
  have pos := (order 0 k).1 (by simpa using h.ccw y e.ne.symm)
  have h₁ := order (k * m) 1
  have h₂ := order 1 (k * m)
  simp only [zpow_mul, ← eq, zpow_one, not_ccw_self_right, false_iff] at h₁ h₂
  rw [Int.eq_one_of_mul_eq_one_right pos.le (show k * m = 1 by omega), zpow_one]

variable (T) in
theorem isLine_loop (p : Cusp) : IsLine (Ccw p) {x | x ≠ p} (T.loop p) :=
  let ⟨_, h⟩ := exists_isFanStep p
  let ⟨_, pos, _, k, _⟩ := h.exists_isLoop T
  k.loop_eq ▸ h.isLine.pow pos

variable (T) in
theorem loop_mem (p : Cusp) : T.loop p ∈ T.deck := (T.isLoop_loop p).mem

variable (T) in
@[simp] theorem loop_apply_self (p : Cusp) : T.loop p p = p := (T.isLoop_loop p).apply_eq

variable (T) in
@[simp] theorem zpow_loop_apply_self (p : Cusp) (k : ℤ) : (T.loop p ^ k) p = p :=
  Perm.zpow_apply_eq_self_of_apply_eq_self (T.loop_apply_self p) k

variable (T) in
theorem ccw_loop (h : x ≠ p) : Ccw p x (T.loop p x) := (T.isLoop_loop p).ccw x h

/-- The loop generates the stabilizer of its cusp. -/
theorem exists_eq_zpow_loop (h : γ ∈ T.deck) (fixed : γ p = p) : ∃ k : ℤ, γ = T.loop p ^ k :=
  (T.isLoop_loop p).generates γ h fixed

theorem ccw_zpow_loop_iff (h : x ≠ p) : Ccw p ((T.loop p ^ i) x) ((T.loop p ^ j) x) ↔ i < j :=
  (T.isLine_loop p).zpow_lt_iff h

theorem zpow_loop_apply_eq_iff : (T.loop p ^ i) x = x ↔ x = p ∨ i = 0 := by
  refine ⟨fun eq => or_iff_not_imp_left.2 fun ne => ?_, by rintro (rfl | rfl) <;> simp⟩
  have h₁ := T.ccw_zpow_loop_iff ne (i := i) (j := 0)
  have h₂ := T.ccw_zpow_loop_iff ne (i := 0) (j := i)
  simp [eq] at h₁ h₂
  omega

theorem zpow_loop_inj : T.loop p ^ i = T.loop p ^ j ↔ i = j := by
  refine ⟨fun eq => ?_, (· ▸ rfl)⟩
  obtain ⟨y, e⟩ := exists_farey p
  have := (T.zpow_loop_apply_eq_iff (p := p) (x := y) (i := i - j)).1 (by simp [zpow_sub, eq])
  exact sub_eq_zero.1 (this.resolve_left e.ne.symm)

variable (T) in
theorem loop_ne_one (p : Cusp) : T.loop p ≠ 1 := fun eq =>
  one_ne_zero ((T.zpow_loop_inj (p := p) (i := 1) (j := 0)).1 (by simpa using eq))

variable (T) in
theorem loop_injective : Function.Injective T.loop := fun p q eq =>
  not_not.1 fun ne => (T.ccw_loop ne).ne₂₃ (by rw [← eq, loop_apply_self])

/-- Classes take peripheral loops to peripheral loops. -/
theorem IsLoop.conj (l : T.IsLoop p γ) (h : IsLift T T' φ) : T'.IsLoop (φ p) (φ * γ * φ⁻¹) where
  mem := (h.conj_mem_iff γ).2 l.mem
  apply_eq := by simp [l.apply_eq]
  ccw x ne := by simpa using h.ccw (l.ccw (φ⁻¹ x) fun eq => ne (by simp [← eq]))
  generates δ mem fixed := by
    obtain ⟨k, eq⟩ := l.generates (φ⁻¹ * δ * φ) ((h.conj_mem_iff _).1 (by simpa [mul_assoc] using mem))
      (by simp [fixed])
    exact ⟨k, by rw [conj_zpow, ← eq]; simp [mul_assoc]⟩

theorem loop_deck_apply (h : γ ∈ T.deck) (p : Cusp) : T.loop (γ p) = γ * T.loop p * γ⁻¹ :=
  IsLoop.loop_eq <| (T.isLoop_loop p).conj ⟨(preservesOrder_of_mem h ·), fun _ => by
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem h), Subgroup.mul_mem_cancel_left _ h]⟩

variable (T) in
/-- The images of `x` under the powers of the loop at `p` divide the rest of the circle into half-open intervals. -/
theorem exists_floor_loop (hx : x ≠ p) (hy : y ≠ p) :
    ∃ k : ℤ, ¬ Ccw p y ((T.loop p ^ k) x) ∧ Ccw p y ((T.loop p ^ (k + 1)) x) :=
  (T.isLine_loop p).exists_floor hx hy

variable (T) in
/-- The loop at `p` turns an edge at `p` to the left until it first lies over the same edge again. -/
theorem exists_loop_eq_walk (h : Farey p y) : ∃ n, 0 < n ∧ n ≤ T.size ∧ T.loop p y = (apex p)^[n] y ∧
    ∀ i < n, ∀ j < n, T.under p ((apex p)^[i] y) = T.under p ((apex p)^[j] y) → i = j := by
  obtain ⟨ρ, step⟩ := exists_isFanStep p
  obtain ⟨n, pos, le, l, least⟩ := step.exists_isLoop T
  have fixed := Perm.pow_apply_eq_self_of_apply_eq_self step.apply_eq
  have edge (k : ℕ) : Farey p ((ρ ^ k) y) := by simpa only [fixed] using h.map (pow_mem step.mem k)
  have walk (k : ℕ) : (apex p)^[k] y = (ρ ^ k) y := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, (step.triangle (edge k)).apex_eq, pow_succ', Perm.mul_apply]
  have key {i j : ℕ} (lt : j < n) (eq : T.under p ((ρ ^ i) y) = T.under p ((ρ ^ j) y)) : ¬ i < j := fun ij => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ij.le
    have := least k (by omega) ((mem_deck_iff (edge i)).2
      ⟨pow_mem step.mem k, by rw [fixed, eq, pow_add, Perm.mul_apply]⟩)
    omega
  simp only [walk, l.loop_eq]
  exact ⟨n, pos, le, rfl, fun i hi j hj eq => le_antisymm (not_lt.1 (key hi eq.symm)) (not_lt.1 (key hj eq))⟩

/-! ## Punctures -/

variable (T) in
theorem isLeast_puncture (x : Cusp) : IsLeast {n | ∃ y e, T.Over x y e ∧ e.val = n} (T.puncture x) :=
  let ⟨y, h⟩ := exists_farey x
  isLeast_csInf ⟨_, y, _, T.over_under h, rfl⟩

variable (T) in
theorem puncture_lt (x : Cusp) : T.puncture x < T.size :=
  let ⟨_, e, _, eq⟩ := (T.isLeast_puncture x).1
  eq ▸ e.2

theorem puncture_deck_apply (h : γ ∈ T.deck) (x : Cusp) : T.puncture (γ x) = T.puncture x := by
  have le {γ : Perm Cusp} (h : γ ∈ T.deck) (x : Cusp) : T.puncture (γ x) ≤ T.puncture x :=
    let ⟨y, e, lies, eq⟩ := (T.isLeast_puncture x).1
    (T.isLeast_puncture (γ x)).2 ⟨γ y, e, lies.map h, eq⟩
  exact (le h x).antisymm (by simpa using le (inv_mem h) (γ x))

/-- Two cusps lie over the same puncture if and only if a deck transformation takes one to the other. -/
theorem puncture_eq_iff : T.puncture x = T.puncture y ↔ ∃ γ ∈ T.deck, γ x = y := by
  refine ⟨fun eq => ?_, fun ⟨γ, h, eq⟩ => eq ▸ (puncture_deck_apply h x).symm⟩
  obtain ⟨_, e, h, _⟩ := (T.isLeast_puncture x).1
  obtain ⟨_, e', h', _⟩ := (T.isLeast_puncture y).1
  obtain rfl : e = e' := Fin.ext (by omega)
  exact (h.exists_deck h').imp fun _ k => ⟨k.1, k.2.1⟩

/-- The edges that begin at one puncture form a cycle of `next * rev`. -/
theorem Over.exists_over_iff (h : T.Over x y e) : (∃ y', T.Over x y' e') ↔ (T.next * T.rev).SameCycle e e' := by
  constructor
  · rintro ⟨y', h'⟩
    rw [← h'.under_eq]
    refine h.farey.induction_around (P := fun y => (T.next * T.rev).SameCycle e (T.under x y)) ⟨0, h.under_eq.symm⟩
      (fun y z t => ?_) h'.farey
    have step : (T.next * T.rev).SameCycle (T.under x z) (T.under x y) :=
      ⟨1, by rw [under_next t.rotate.rotate, under_rev t.2.2.1.symm, zpow_one, Perm.mul_apply]⟩
    exact ⟨(·.trans step.symm), (·.trans step)⟩
  · intro same
    obtain ⟨n, rfl⟩ := same.exists_nat_pow_eq
    clear same
    induction n with
    | zero => exact ⟨y, by simpa using h⟩
    | succ n ih => exact pow_succ' (T.next * T.rev) n ▸ ih.elim fun _ k => ⟨_, k.rev.next k.rev.farey.triangle⟩

theorem Over.puncture_eq_iff (h : T.Over x y e) (h' : T.Over x' y' e') :
    T.puncture x = T.puncture x' ↔ (T.next * T.rev).SameCycle e e' := by
  rw [← h.exists_over_iff, eq_comm, Triangulation.puncture_eq_iff]
  exact ⟨fun ⟨γ, mem, eq⟩ => ⟨γ y', eq ▸ h'.map mem⟩, fun ⟨_, k⟩ => (h'.exists_deck k).imp fun _ k => ⟨k.1, k.2.1⟩⟩

variable (T) in
/-- There are as many punctures as vertices. -/
theorem ncard_range_puncture : (Set.range T.puncture).ncard = T.vertices := by
  let cycle (n : ℕ) : Set (Fin T.size) := {e | T.puncture (T.liftEdge e).1 = n}
  have eq {x y : Cusp} {e : Fin T.size} (h : T.Over x y e) :
      cycle (T.puncture x) = {e' | (T.next * T.rev).SameCycle e e'} :=
    Set.ext fun e' => eq_comm.trans (h.puncture_eq_iff (T.over_liftEdge e'))
  have lies (x : Cusp) : ∃ y e, T.Over x y e := (exists_farey x).imp fun _ h => ⟨_, T.over_under h⟩
  refine Set.ncard_congr (fun n _ => cycle n) ?_ ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨_, e, h⟩ := lies x
    exact ⟨e, (eq h).symm⟩
  · rintro _ n ⟨x, rfl⟩ _ same
    obtain ⟨_, e, h⟩ := lies x
    have mem : e ∈ cycle (T.puncture x) := eq h ▸ ⟨0, rfl⟩
    exact Eq.trans (Eq.symm mem) (same ▸ mem : e ∈ cycle n)
  · rintro _ ⟨e, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, eq (T.over_liftEdge e)⟩

end Triangulation

end MappingClasses
