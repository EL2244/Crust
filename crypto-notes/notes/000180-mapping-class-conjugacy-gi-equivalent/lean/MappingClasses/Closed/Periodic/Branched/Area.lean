import MappingClasses.Closed.Pushing.Circle
import MappingClasses.Groups.Holonomy
import MappingClasses.Compute.Lifts

/-!
# The area of a contractible loop

A contractible loop is a product of loops around the puncture, and their number, counted with signs, is its area. The
area modulo `n` can be read in a finite cover. Take two edges that cross at the puncture, and let them act on `(ℤ/n)²`
as the generators of the Heisenberg group. The loop around the puncture then acts as their commutator, which is central.
-/

noncomputable section

namespace MappingClasses.Branched

open Complexity Equiv Triangulation

variable {T : Triangulation} {G : Type} [Group G] {n : ℕ} {e : Fin T.size} {φ ν : Perm Cusp}

/-- The cocycle with the value `a` on the edge `e`, and `b` on the next edge at the puncture. -/
def onHandle (T : Triangulation) (a b : G) (e i : Fin T.size) : G :=
  if i = e then a else if T.rev i = e then a⁻¹
  else if i = T.next (T.rev e) then b else if T.rev i = T.next (T.rev e) then b⁻¹ else 1

theorem isCocycle_onHandle (a b : G) (e : Fin T.size) : T.IsCocycle (onHandle T a b e) := fun i => by
  have := T.rev_ne i
  simp only [onHandle, T.rev_rev]
  split_ifs <;> first | omega | simp

/-- For some edge, the word that is read around the puncture is the commutator. We take an edge whose two ends are as
near as possible at the puncture, so that it crosses the next edge there. -/
theorem exists_readAround_onHandle (T : Triangulation) [T.IsClosed] (a b : G) : ∃ e n,
    MulAction.period (T.next * T.rev) e = n ∧ T.readAround (onHandle T a b e) e n = a * b * a⁻¹ * b⁻¹ := by
  have cycle (e e') : ∃ k : ℕ, ((T.next * T.rev) ^ k) e = e' :=
    (((T.over_liftEdge e).puncture_eq_iff (T.over_liftEdge e')).1
      (puncture_eq_iff.2 (T.exists_deck_apply _ _))).exists_nat_pow_eq
  obtain ⟨k, ⟨e, hk⟩, nearest⟩ : ∃ k, IsLeast {k : ℕ | ∃ e, ((T.next * T.rev) ^ k) e = T.rev e} k :=
    ⟨_, isLeast_csInf ((cycle ⟨0, T.size_pos⟩ _).imp fun _ h => ⟨_, h⟩)⟩
  let n := MulAction.period (T.next * T.rev) e
  have pos : 0 < n := T.valence_pos e
  refine ⟨e, n, rfl, ?_⟩
  let w (i : ℕ) := ((T.next * T.rev) ^ i) e
  have add (i j) : w (i + j) = ((T.next * T.rev) ^ i) (w j) := by simp only [w, pow_add, Perm.mul_apply]
  have distinct {i j} (hi : i < n) (hj : j < n) : w i = w j ↔ i = j :=
    Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj
  have listed (e') : ∃ m < n, w m = e' :=
    have ⟨m, eq⟩ := cycle e e'
    ⟨m % n, Nat.mod_lt m pos, Function.iterate_mod_minimalPeriod_eq.trans eq⟩
  obtain ⟨m, lt, hm⟩ := listed (T.rev (w 1))
  replace hk : w k = T.rev (w 0) := hk
  have one : 1 < k := by
    rcases k with _ | _ | k
    exacts [absurd hk.symm (T.rev_ne _), absurd hk (T.next_ne _), by omega]
  have later : k < m := by
    obtain _ | m := m
    · obtain ⟨l, hl, eq⟩ := listed (T.rev e)
      have := nearest ⟨e, eq⟩
      exact absurd ((distinct (by omega) (by omega)).1 (hk.trans (hm ▸ T.rev_rev _))) one.ne'
    · exact Nat.lt_succ_of_le (nearest ⟨w 1, (add m 1).symm.trans hm⟩)
  have read (i) (le : i ≤ n) : T.readAround (onHandle T a b e) e i =
      if i = 0 then 1 else if i = 1 then a else if i ≤ k then a * b else if i ≤ m then a * b * a⁻¹
        else a * b * a⁻¹ * b⁻¹ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have back {x y} : T.rev x = y ↔ x = T.rev y := by rw [← T.rev.injective.eq_iff, T.rev_rev]
      have letter : onHandle T a b e (w i) = if i = 0 then a else if i = k then a⁻¹ else if i = 1 then b
          else if i = m then b⁻¹ else 1 :=
        if_congr (distinct le pos) rfl <| if_congr (back.trans (hk ▸ distinct le (later.trans lt) :)) rfl <|
          if_congr (distinct (j := 1) le (by omega)) rfl <| if_congr (back.trans (hm ▸ distinct le lt :)) rfl rfl
      rw [readAround_succ, ih (by omega), letter]
      obtain h | h | h | h | h | h | h : i = 0 ∨ i = 1 ∨ 1 < i ∧ i < k ∨ i = k ∨ k < i ∧ i < m ∨ i = m ∨ m < i := by
        omega
      all_goals simp (disch := omega) only [ite_eq_left, ite_eq_right, one_mul, mul_one]
  simp (disch := omega) only [read n le_rfl, ite_eq_right]

/-- The first generator of the Heisenberg group. -/
def slide (n : ℕ) : Perm (ZMod n × ZMod n) :=
  ⟨fun s => (s.1 + 1, s.2), fun s => (s.1 - 1, s.2), fun _ => by simp, fun _ => by simp⟩

/-- The second generator. -/
def shear (n : ℕ) : Perm (ZMod n × ZMod n) :=
  ⟨fun s => (s.1, s.2 + s.1), fun s => (s.1, s.2 - s.1), fun _ => by simp, fun _ => by simp⟩

/-- The sheet of the cover from which the loop `γ` leads to the sheet `s`. -/
@[irreducible] def sheet (T : Triangulation) (e : Fin T.size) (γ : Perm Cusp) (s : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (T.holonomy (onHandle T (slide n) (shear n) e) (ofEdge (γ ⊤) (γ 0)))⁻¹ s

theorem sheet_eq {γ : Perm Cusp} (hγ : γ ∈ T.deck) (s : ZMod n × ZMod n) :
    sheet T e γ s = (T.holonomy (onHandle T (slide n) (shear n) e) γ)⁻¹ s := by
  rw [sheet, modular.ofEdge_eq (deck_le_modular hγ)]

theorem sheet_one (s : ZMod n × ZMod n) : sheet T e 1 s = s := by
  rw [sheet_eq (one_mem _), (isCocycle_onHandle _ _ e).holonomy_one]
  rfl

theorem sheet_mul {γ δ : Perm Cusp} (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) (s : ZMod n × ZMod n) :
    sheet T e (γ * δ) s = sheet T e δ (sheet T e γ s) := by
  rw [sheet_eq hγ, sheet_eq hδ, sheet_eq (mul_mem hγ hδ), (isCocycle_onHandle _ _ e).holonomy_mul hγ hδ]
  rfl

/-- The loop `γ` has area `k`, as seen in the cover that belongs to `e`. -/
structure HasArea (T : Triangulation) (e : Fin T.size) (γ : Perm Cusp) (k : ZMod n) : Prop where
  mem : γ ∈ T.deck
  sheet : ∀ s : ZMod n × ZMod n, sheet T e γ s = s - (0, k)

/-- The Heisenberg group commutes with shifts of the second coordinate. -/
private theorem develop_sub {x y : Cusp} (edge : Farey x y) (s : ZMod n × ZMod n) (k : ZMod n) :
    T.develop (onHandle T (slide n) (shear n) e) x y (s - (0, k)) =
      T.develop (onHandle T (slide n) (shear n) e) x y s - (0, k) := by
  let K := Subgroup.centralizer {Equiv.subRight ((0, k) : ZMod n × ZMod n)}
  have mem {a} : a ∈ K ↔ ∀ s, a (s - (0, k)) = a s - (0, k) :=
    Subgroup.mem_centralizer_singleton_iff.trans Equiv.ext_iff
  have a : slide n ∈ K := mem.2 fun s => Prod.ext (by simp [slide]) rfl
  have b : shear n ∈ K := mem.2 fun s => Prod.ext rfl (by simp [shear, sub_add_eq_add_sub])
  refine mem.1 ((isCocycle_onHandle _ _ e).develop_mem (fun i => ?_) edge) s
  unfold onHandle
  split_ifs
  exacts [a, inv_mem a, b, inv_mem b, one_mem K]

namespace HasArea

variable {γ δ : Perm Cusp} {k l : ZMod n}

theorem one : HasArea T e 1 (0 : ZMod n) := ⟨one_mem _, fun s => (sheet_one s).trans (sub_zero s).symm⟩

theorem mul (h : HasArea T e γ k) (h' : HasArea T e δ l) : HasArea T e (γ * δ) (k + l) :=
  ⟨mul_mem h.mem h'.mem, fun s => by simp [sheet_mul h.mem h'.mem, h.sheet, h'.sheet, sub_sub]⟩

theorem inv (h : HasArea T e γ k) : HasArea T e γ⁻¹ (-k) := ⟨inv_mem h.mem, fun s => by
  have := sheet_mul (e := e) (inv_mem h.mem) h.mem s
  rw [inv_mul_cancel, sheet_one, h.sheet, eq_sub_iff_add_eq] at this
  simp [← this, sub_eq_add_neg]⟩

theorem zpow (h : HasArea T e γ k) (i : ℤ) : HasArea T e (γ ^ i) ((i : ZMod n) * k) := by
  induction i using Int.induction_on with
  | zero => simpa using one
  | succ i ih => simpa [zpow_add_one, add_mul] using ih.mul h
  | pred i ih => simpa [zpow_add, sub_eq_add_neg, add_mul] using ih.mul h.inv

theorem conj (h : HasArea T e γ k) (hδ : δ ∈ T.deck) : HasArea T e (δ * γ * δ⁻¹) k := by
  refine ⟨mul_mem (mul_mem hδ h.mem) (inv_mem hδ), fun s => ?_⟩
  rw [sheet_mul (mul_mem hδ h.mem) (inv_mem hδ), sheet_mul hδ h.mem, h.sheet, sheet_eq (inv_mem hδ), sheet_eq hδ,
    (isCocycle_onHandle _ _ e).holonomy_inv hδ, inv_inv, holonomy, develop_sub (farey_base.map (deck_le_modular hδ))]
  simp

variable [T.IsClosed] {p : Cusp}

theorem loop (h : HasArea T e (T.loop p) k) (q : Cusp) : HasArea T e (T.loop q) k := by
  obtain ⟨δ, hδ, rfl⟩ := T.exists_deck_apply p q
  exact loop_deck_apply hδ p ▸ h.conj hδ

/-- Lifts preserve area. -/
theorem exists_forall_conj (unit : HasArea T e (T.loop p) (1 : ZMod n)) (hν : ν ∈ T.contractible) :
    ∃ l : ZMod n, ∀ φ, IsLift T T φ → HasArea T e (φ * ν * φ⁻¹) l := by
  induction hν using Subgroup.closure_induction with
  | mem γ h =>
    obtain ⟨hγ, q, fixed⟩ := h
    obtain ⟨i, rfl⟩ := exists_eq_zpow_loop hγ fixed
    exact ⟨_, fun φ hφ => by simpa only [hφ.loop_apply, conj_zpow] using (unit.loop (φ q)).zpow i⟩
  | one => exact ⟨0, fun φ _ => by simpa using one⟩
  | mul γ δ _ _ a b =>
    obtain ⟨⟨k, a⟩, l, b⟩ := And.intro a b
    exact ⟨k + l, fun φ hφ => by simpa [mul_assoc] using (a φ hφ).mul (b φ hφ)⟩
  | inv γ _ a => exact a.elim fun k a => ⟨-k, fun φ hφ => by simpa [mul_assoc] using (a φ hφ).inv⟩

/-- So changing a lift by a contractible loop does not change the area of its `n`-th power modulo `n`. -/
theorem contractible_mul_pow (unit : HasArea T e (T.loop p) (1 : ZMod n)) (hφ : IsLift T T φ) (hν : ν ∈ T.contractible)
    (h : HasArea T e (φ ^ n) k) : HasArea T e ((ν * φ) ^ n) k := by
  obtain ⟨l, area⟩ := unit.exists_forall_conj hν
  have all (i : ℕ) : HasArea T e ((ν * φ) ^ i * (φ ^ i)⁻¹) ((i : ZMod n) * l) := by
    induction i with
    | zero => simpa using one
    | succ i ih => simpa [pow_succ, mul_assoc, add_mul] using ih.mul (area _ (hφ.pow i))
  simpa using (all n).mul h

end HasArea

/-- For some edge, the loop around the puncture has area one. -/
theorem exists_hasArea_loop (T : Triangulation) [T.IsClosed] (n : ℕ) : ∃ e, HasArea T e (T.loop ⊤) (1 : ZMod n) := by
  obtain ⟨e, m, least, read⟩ := exists_readAround_onHandle T (slide n) (shear n)
  have lies := T.over_liftEdge e
  refine ⟨e, HasArea.loop (p := (T.liftEdge e).1) ⟨T.loop_mem _, fun s => ?_⟩ ⊤⟩
  have central (s) : (slide n * shear n * (slide n)⁻¹ * (shear n)⁻¹) s = s - (0, 1) :=
    Prod.ext (by show s.1 - 1 + 1 = s.1 - 0; ring) (by show s.2 - s.1 + (s.1 - 1) = s.2 - 1; ring)
  rw [sheet_eq (T.loop_mem _), (isCocycle_onHandle _ _ e).holonomy_loop lies least, conj_inv, inv_inv, read,
    Perm.mul_apply, Perm.mul_apply, central, develop_sub lies.farey]
  simp

open Compressed in
/-- The cover is a finite automaton, which can be run over a compressed word. -/
@[polytime] theorem ptime_sheet {A : Type} {c : A → Tree} {T : A → Triangulation} {N : A → ℕ} {e : ∀ a, Fin (T a).size}
    {γ : A → Perm Cusp} {s : ∀ a, ZMod (N a + 1) × ZMod (N a + 1)} (hT : PTime c T) (hN : PTime c N) (he : PTime c e)
    (hγ : LiftTime c γ) (hs : PTime c s) : PTime c fun a => sheet (T a) (e a) (γ a) (s a) := by
  obtain ⟨w, hw, eq⟩ := Spelled.ofEdge (hγ.apply (.const ⊤)) (hγ.apply (.const 0))
  let step (a : A) (q : Fin (T a).size × ZMod (N a + 1) × ZMod (N a + 1)) (g : Bool) := (move (T a) q.1 g,
    if g then
      if q.1 = e a then (q.2.1 - 1, q.2.2) else if (T a).rev q.1 = e a then (q.2.1 + 1, q.2.2)
      else if q.1 = (T a).next ((T a).rev (e a)) then (q.2.1, q.2.2 - q.2.1)
      else if (T a).rev q.1 = (T a).next ((T a).rev (e a)) then (q.2.1, q.2.2 + q.2.1) else q.2
    else q.2)
  refine .congr (f := fun a => ((w a).foldl (step a) (⟨0, (T a).size_pos⟩, s a)).2)
    (by unfold step; polytime) fun a => ?_
  have D := (isCocycle_onHandle (slide (N a + 1)) (shear _) (e a)).develops
  have := foldl_spell (step := step a)
    (state := fun γ => ((T a).under (γ ⊤) (γ 0), ((T a).holonomy (onHandle (T a) (slide _) (shear _) (e a)) γ)⁻¹ (s a)))
    (fun γ hγ g => Prod.ext (under_mul_generator _ hγ g) ?_) (one_mem _) (w a).toList
  · simp only [one_mul, holonomy, Perm.one_apply, under_base, D.base, inv_one, ← eq] at this
    rw [sheet]
    exact congrArg Prod.snd this
  cases g
  · simp [step, holonomy, Compressed.generator, D.next (fareyTriangle_base.map hγ)]
  · have : (T a).holonomy (onHandle (T a) (slide _) (shear _) (e a)) (γ * Compressed.generator true) = _ :=
      .trans (by simp [holonomy, Compressed.generator]) (D.rev ((T a).over_under (farey_base.map hγ)))
    simp only [step, this, mul_inv_rev, Perm.mul_apply, ite_true]
    rw [onHandle]
    split_ifs <;> rfl

end MappingClasses.Branched
