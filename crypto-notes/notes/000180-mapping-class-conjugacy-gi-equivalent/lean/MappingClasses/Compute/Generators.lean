import MappingClasses.Compute.ValidTables

/-!
# Generators of the deck group, and building lifts

A deck transformation can be written as a compressed word in Schreier's generators, so they suffice to test whether a
permutation is a lift between two given surfaces. A lift can be built from the images of a few triangles, or from its
action on the deck group.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Compressed

namespace Triangulation

variable (T : Triangulation)

/-- Schreier's generator: from the chosen lift of the edge `i`, make the move `g`, and compare with the chosen lift
there. -/
def schreier (i : Fin T.size) (g : Bool) : Lift :=
  toLift (ofEdge (T.edge i).1 (T.edge i).2 * (if g then ofEdge 0 ⊤ else ofEdge 0 1) *
    (ofEdge (T.edge (move T i g)).1 (T.edge (move T i g)).2)⁻¹)

/-- A list of generators of the deck group. -/
def generators : List Lift := (List.finRange T.size).flatMap fun i => [T.schreier i false, T.schreier i true]

/-- The member of the modular group that takes the base edge to the chosen lift of the edge `i`. -/
private def chosen (i : Fin T.size) : Perm Cusp := ofEdge (T.edge i).1 (T.edge i).2

private theorem under_chosen (i : Fin T.size) : T.under (T.chosen i ⊤) (T.chosen i 0) = i := by
  rw [chosen, (T.over_edge i).farey.ofEdge_top, (T.over_edge i).farey.ofEdge_zero, (T.over_edge i).under_eq]

private theorem coe_schreier (i : Fin T.size) (g : Bool) :
    (T.schreier i g).1 = T.chosen i * generator g * (T.chosen (move T i g))⁻¹ :=
  coe_toLift (modular_le_lifts (mul_mem (mul_mem (ofEdge_mem _ _) (generator_mem g)) (inv_mem (ofEdge_mem _ _))))

variable {T} in
theorem mem_deck_of_mem_generators {γ : Lift} (h : γ ∈ T.generators) : γ.1 ∈ T.deck := by
  obtain ⟨i, g, rfl⟩ : ∃ i g, γ = T.schreier i g := by simpa [generators] using h
  rw [coe_schreier]
  refine T.colors.mem (T.chosen i * generator g) (mul_mem (ofEdge_mem _ _) (generator_mem g)) (T.chosen _)
    (ofEdge_mem _ _) ?_
  simp only [under_mul_generator T (γ := T.chosen i) (ofEdge_mem _ _), under_chosen]

end Triangulation

/-- A deck transformation can be written as a compressed word in the generators. -/
theorem canFind_factors : CanFind (fun p : Triangulation × Lift => p.2.1 ∈ p.1.deck)
    fun p (w : Word Lift) => (∀ δ ∈ w.toList, δ ∈ p.1.generators) ∧ w.toList.prod = p.2 := by
  let first (T : Triangulation) : Fin T.size := ⟨0, T.size_pos⟩
  obtain ⟨w, hw, eq⟩ : Spelled (sub enc fun p : Triangulation × Lift => p.2.1 ∈ p.1.deck) fun p =>
      (p.1.1.chosen (first _))⁻¹ * p.1.2.1 * p.1.1.chosen (first _) :=
    .mul (.mul (by polytime) (LiftTime.spelled (by polytime) fun p => p.1.1.deck_le_modular p.2)) (by polytime)
  refine .of_ptime (f := fun p => (w p).transduce (move p.1.1) (fun i g => ⟨[p.1.1.schreier i g]⟩) (first _))
    (by polytime) fun ⟨(T, γ), hγ⟩ => ?_
  have run (i : Fin T.size) (l : List Bool) :
      (∀ δ ∈ transduce (move T) (fun i g => [T.schreier i g]) i l, δ ∈ T.generators) ∧
      (transduce (move T) (fun i g => [T.schreier i g]) i l).prod.1 =
        T.chosen i * spell l * (T.chosen (l.foldl (move T) i))⁻¹ := by
    induction l generalizing i with
    | nil => simp [transduce]
    | cons g l ih =>
      refine ⟨List.forall_mem_cons.2 ⟨List.mem_flatMap.2 ⟨i, by simp, by cases g <;> simp⟩, (ih _).1⟩, ?_⟩
      rw [transduce, List.singleton_append, List.prod_cons, Subgroup.coe_mul, (ih _).2]
      simp [T.coe_schreier, mul_assoc]
  have closed := foldl_spell (state := fun γ => T.under (γ ⊤) (γ 0)) (fun _ => under_mul_generator T)
    (γ := T.chosen (first T)) (ofEdge_mem _ _) (w ⟨(T, γ), hγ⟩).toList
  simp only [← eq, mul_assoc, mul_inv_cancel_left] at closed
  simp only [Perm.mul_apply, T.under_apply hγ, T.under_chosen] at closed
  exact ⟨(run _ _).1, Subtype.ext ((run _ _).2.trans (by simp [← closed, ← eq, mul_assoc]))⟩

/-- One can find a deck transformation between two cusps over the same puncture. -/
theorem canFind_carryCusp : CanFind (fun _ : Triangulation × Cusp × Cusp => True)
    fun (T, x, y) (γ : Lift) => γ.1 ∈ T.deck ∧ (T.puncture x = T.puncture y → γ.1 x = y) := by
  classical
  obtain ⟨γ, hγ, top⟩ := exists_spelled (PTime.self (α := Cusp))
  obtain ⟨other, fast, edge⟩ : ∃ other : Cusp → Cusp, PolyTime other ∧ ∀ x, Farey x (other x) :=
    ⟨_, (hγ.apply (.const 0)).polyTime, fun x => by simpa only [top] using farey_base.map (hγ.mem x)⟩
  -- Take an edge at `x` to the edge at `y` that comes `k` corners after a given one.
  let guess (x y : Cusp) (k : ℕ) := ofEdge y (other y) * (S * N) ^ (k : ℤ) * (ofEdge x (other x))⁻¹
  have guess_mem (x y k) : guess x y k ∈ modular :=
    mul_mem (mul_mem (ofEdge_mem _ _) (zpow_mem (mul_mem S_mem N_mem) _)) (inv_mem (ofEdge_mem _ _))
  have guess_apply (x y k) : guess x y k x = y := by
    have fixed : ((S * N) ^ k) ⊤ = ⊤ := Perm.pow_apply_eq_self_of_apply_eq_self (by simp) k
    simp only [guess, Perm.mul_apply, Perm.inv_eq_iff_eq.2 (edge x).ofEdge_top.symm, zpow_natCast, fixed,
      (edge y).ofEdge_top]
  -- Some guess is a deck transformation. Leaving out whole turns about `y`, we can take `k` less than `T.size`.
  have right (T : Triangulation) (x y) (same : T.puncture x = T.puncture y) : ∃ k < T.size, guess x y k ∈ T.deck := by
    obtain ⟨k, hk⟩ := (((T.over_under (edge y)).puncture_eq_iff (T.over_under (edge x))).1 same.symm).exists_nat_pow_eq
    have mem (k : ℕ) := mul_mem (ofEdge_mem y (other y)) (pow_mem (mul_mem S_mem N_mem) k)
    have turn (k : ℕ) : T.under ((ofEdge y (other y) * (S * N) ^ k) ⊤) ((ofEdge y (other y) * (S * N) ^ k) 0) =
        ((T.next * T.rev) ^ k) (T.under y (other y)) := by
      induction k with
      | zero => simp [(edge y).ofEdge_top, (edge y).ofEdge_zero]
      | succ k ih =>
        rw [pow_succ' (T.next * T.rev), Perm.mul_apply (T.next * T.rev), ← ih]
        simpa [pow_succ, generator, move] using
          foldl_spell (state := fun γ => T.under (γ ⊤) (γ 0)) (fun _ => under_mul_generator T) (mem k) [true, false]
    have far := T.colors.mem _ (mem k) _ (ofEdge_mem x (other x))
      (by simp only [turn, hk, (edge x).ofEdge_top, (edge x).ofEdge_zero])
    obtain ⟨n, pos, le, loop⟩ := T.exists_pow_mem_deck (guess_mem y y 1)
    refine ⟨k % n, (Nat.mod_lt _ pos).trans_le le, (mul_mem_cancel_left (pow_mem loop (k / n))).1 ?_⟩
    rw [← Nat.div_add_mod k n, pow_add] at far
    simp only [guess, zpow_natCast, conj_pow, ← pow_mul]
    simpa [mul_assoc] using far
  refine ⟨fun (T, x, y) => (((List.range T.size).map fun k => toLift (guess x y k)).find? fun γ => γ.1 ∈ T.deck).getD 1,
    ?_, fun (T, x, y) _ => ?_⟩
  · have : PolyTime fun p : Cusp × Cusp × ℕ => toLift (guess p.1 p.2.1 p.2.2) :=
      (ptime_toLift (Spelled.liftTime (by polytime))).polyTime
    polytime
  dsimp only
  cases h : List.find? _ _ with
  | none =>
    refine ⟨one_mem _, fun same => ?_⟩
    obtain ⟨k, lt, mem⟩ := right T x y same
    simpa [coe_toLift (modular_le_lifts (guess_mem x y k)), mem] using
      List.find?_eq_none.1 h _ (List.mem_map_of_mem (List.mem_range.2 lt))
  | some δ =>
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    exact ⟨by simpa using List.find?_some h, fun _ => by
      rw [Option.getD_some, coe_toLift (modular_le_lifts (guess_mem x y k)), guess_apply]⟩

/-- A deck transformation that takes `x` to `y`, if they lie over the same puncture. -/
def Triangulation.carryCusp (T : Triangulation) (x y : Cusp) : Lift := canFind_carryCusp.run (T, x, y)

theorem Triangulation.carryCusp_mem (T : Triangulation) (x y : Cusp) : (T.carryCusp x y).1 ∈ T.deck :=
  (canFind_carryCusp.spec (T, x, y) trivial).1

theorem Triangulation.carryCusp_apply {T : Triangulation} {x y : Cusp} (h : T.puncture x = T.puncture y) :
    (T.carryCusp x y).1 x = y := (canFind_carryCusp.spec (T, x, y) trivial).2 h

variable {A : Type} {e : A → Tree} {T T' : A → Triangulation} {φ ψ : A → Perm Cusp}

/-- To test whether a lift runs from `T` to `T'`, we conjugate the generators of both deck groups. -/
@[ptime] theorem pdec_isLift (hT : PTime e T) (hT' : PTime e T') (hφ : LiftTime e φ) :
    PDec e fun a => IsLift (T a) (T' a) (φ a) := by
  have all {T T' : Triangulation} {φ γ : Perm Cusp} (h : ∀ δ ∈ T.generators, φ * δ.1 * φ⁻¹ ∈ T'.deck)
      (hγ : γ ∈ T.deck) : φ * γ * φ⁻¹ ∈ T'.deck := by
    obtain ⟨letters, eq⟩ := canFind_factors.spec (T, ⟨γ, T.deck_le_lifts hγ⟩) hγ
    rw [← show _ = γ from congrArg Subtype.val eq]
    exact ((T'.deck.comap (MulAut.conj φ).toMonoidHom).subgroupOf lifts).list_prod_mem fun δ hδ => h δ (letters δ hδ)
  refine .congr (p := fun a => (∀ δ ∈ (T a).generators, φ a * δ.1 * (φ a)⁻¹ ∈ (T' a).deck) ∧
      ∀ δ ∈ (T' a).generators, (φ a)⁻¹ * δ.1 * (φ a)⁻¹⁻¹ ∈ (T a).deck) (by polytime) fun a =>
    ⟨fun h => ⟨fun _ hδ => h.conj_mem ((T a).mem_deck_of_mem_generators hδ),
      fun _ hδ => h.inv.conj_mem ((T' a).mem_deck_of_mem_generators hδ)⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨_, _, lift⟩ := mem_lifts_iff.1 (hφ.mem a)
  exact ⟨lift.ccw, fun γ => ⟨fun hγ => by simpa [mul_assoc] using all h' hγ, all h⟩⟩

/-- One can test whether a lift conjugates one class to another. -/
@[ptime] theorem pdec_conjugates {φ' : A → Perm Cusp} (hT : PTime e T) (hT' : PTime e T') (hψ : LiftTime e ψ)
    (hφ : LiftTime e φ) (hφ' : LiftTime e φ') : PDec e fun a => Conjugates (T a) (T' a) (ψ a) (φ a) (φ' a) :=
  ((pdec_isLift hT hT' hψ).and (pdec_mem_deck hT' (((hψ.mul hφ).mul hψ.inv).mul hφ'.inv))).congr fun _ =>
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ## Building a lift -/

/-- A lift can be applied to any cusp, once the images of the base edge and of one triangle beside each edge are
known. -/
theorem ptime_apply_of_triangles {t : A → ℕ → Cusp × Cusp × Cusp} (lift : ∀ a, IsLift (T a) (T' a) (φ a))
    (hT : PTime e T) (base : PTime e fun a => (φ a ⊤, φ a 0)) (ht : PTime (ext e fun _ => ℕ) fun p => t p.1 p.2)
    (image : ∀ a (i : Fin (T a).size),
      ∃ x y z, (T a).Over x y i ∧ FareyTriangle x y z ∧ t a i = (φ a x, φ a y, φ a z)) :
    PTime (ext e fun _ => Cusp) fun p => φ p.1 p.2 := by
  let M (a : A) : Table := ⟨(T a).size, (T a).under ⊤ 0, move (T a), fun i => t a i⟩
  have hM : PTime e M := by polytime
  refine .congr (f := fun p => carry (((M p.1).image (M p.1).start).1, ((M p.1).image (M p.1).start).2.1)
    (φ p.1 ⊤, φ p.1 0) ((M p.1).eval p.2))
    ((Spelled.carry (by polytime) base.weaken).apply (Table.ptime_eval hM.weaken .var)) ?_
  rintro ⟨a, x⟩
  have describes : (M a).Describes (φ a) fun γ => (T a).under (γ ⊤) (γ 0) := by
    refine ⟨(φ a).injective, rfl, fun _ => under_mul_generator _, fun γ hγ => ?_⟩
    obtain ⟨x, y, z, lies, triangle, eq⟩ := image a ((T a).under (γ ⊤) (γ 0))
    have := congruent_shape ((lift a).colors.mem γ hγ _ (ofEdge_mem x y)
      (by simp only [lies.farey.ofEdge_top, lies.farey.ofEdge_zero, lies.under_eq]))
    rwa [shape, ← apex_edgeOf (ofEdge_mem x y), lies.farey.ofEdge_top, lies.farey.ofEdge_zero, triangle.apex_eq,
      ← eq] at this
  obtain ⟨μ, lays : (M a).Lays (φ a) μ (M a).start 1⟩ := describes.congruent 1 (one_mem _)
  dsimp only
  rw [carry_eq lays.1 ?_ lays.2.1 lays.2.2.1, describes.apply_eval lays]
  exact fun eq => (φ a).injective.ne farey_base.ne (lays.2.1.symm.trans ((congrArg μ eq).trans lays.2.2.1))

/-- A lift can be applied to any cusp, once its action on the deck group is known: it takes the loop at a cusp to the
loop at the image. -/
theorem ptime_apply_of_conj (lift : ∀ a, IsLift (T a) (T' a) (φ a)) (hT : PTime e T) {c : A → Lift → Lift}
    (hc : PTime (ext e fun _ => Lift) fun p => c p.1 p.2)
    (conj : ∀ a γ, γ.1 ∈ (T a).deck → (c a γ).1 = φ a * γ.1 * (φ a)⁻¹) :
    PTime (ext e fun _ => Cusp) fun p => φ p.1 p.2 := by
  refine ptime_of_spelled_loop (T := fun p => T' p.1)
    (LiftTime.spelled ?_ fun _ => (T' _).deck_le_modular ((T' _).loop_mem _))
  refine .congr (φ := fun p => (c p.1 (toLift ((T p.1).loop p.2))).1) (by polytime) fun ⟨a, x⟩ => ?_
  have loop := coe_toLift ((T a).deck_le_lifts ((T a).loop_mem x))
  rw [conj _ _ (loop.symm ▸ (T a).loop_mem x), loop, (lift a).loop_apply]

/-- A lift can be written down if it and its inverse can be applied to cusps. -/
theorem LiftTime.of_apply (lift : ∀ a, IsLift (T a) (T' a) (φ a)) (hT : PTime e T) (hT' : PTime e T')
    (forward : PTime (ext e fun _ => Cusp) fun p => φ p.1 p.2)
    (backward : PTime (ext e fun _ => Cusp) fun p => (φ p.1)⁻¹ p.2) : LiftTime e φ :=
  ⟨fun a => (lift a).mem_lifts, Presented.ptime_lift
    ⟨fun a => (φ a).injective, forward, fun a => (T a).size, fun a E => (T a).under E.1 E.2, by polytime, by polytime,
      fun a => (lift a).colors⟩
    ⟨fun a => (φ a)⁻¹.injective, backward, fun a => (T' a).size, fun a E => (T' a).under E.1 E.2, by polytime,
      by polytime, fun a => (lift a).inv.colors⟩⟩

end MappingClasses
