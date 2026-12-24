import MappingClasses.Compute.Lifts
import MappingClasses.Tracing.Arcs
import MappingClasses.Cover.Norm

/-!
# Classes and their coordinates

One can pass in polynomial time from a lift to the coordinates of its class (`codeOfClass`), and back (`traceClass`).
The second direction is how every algorithm reads its input.

The coordinates of a class give the image of each edge up to a deck transformation. The images of two sides of a
triangle fit together in only one way, because the angle between them is at most a full turn. The images of the
triangles then determine a lift. The numbers of crossings of the inverse class are the transposes of those of the class,
so it is found in the same way.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Triangulation

variable {A : Type} {e : A → Tree} {T T' : Triangulation}

/-- The end of the lift of `d` that begins at the end of `c`, and comes next after `c` in the clockwise direction. -/
def Triangulation.fitSide (T : Triangulation) (c d : Chord) : Cusp :=
  let z := (T.carryCusp d.1 c.2).1 d.2
  (T.loop c.2 ^ (-((canFind_wholeTurns.run (T, c.2, c.1, z)).val + 1))) z

theorem Triangulation.fitSide_spec {c d : Chord} (hc : c.1 ≠ c.2) (hd : d.1 ≠ d.2)
    (meet : T.puncture d.1 = T.puncture c.2) :
    T.SameArc d (c.2, T.fitSide c d) ∧ Ccw c.2 (T.fitSide c d) c.1 ∧ ¬ Ccw c.2 (T.loop c.2 (T.fitSide c d)) c.1 := by
  have start := carryCusp_apply meet
  obtain ⟨low, high⟩ := canFind_wholeTurns.spec (T, c.2, c.1, (T.carryCusp d.1 c.2).1 d.2)
    ⟨hc, fun eq => hd (Equiv.injective _ (start.trans eq.symm))⟩
  simp only [fitSide]
  generalize (canFind_wholeTurns.run _).val = k at low high
  have order (j : ℤ) := preservesOrder_of_mem (zpow_mem (T.loop_mem c.2) j)
  refine ⟨⟨_, mul_mem (zpow_mem (T.loop_mem c.2) (-(k + 1))) (T.carryCusp_mem d.1 c.2), ?_, rfl⟩, ?_, ?_⟩
  · rw [Perm.mul_apply, start, zpow_loop_apply_self]
  · rwa [← (order (k + 1)).ccw_iff, zpow_loop_apply_self, ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
  · rwa [← (order k).ccw_iff, zpow_loop_apply_self, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add_one, ← zpow_add,
      add_neg_cancel, zpow_zero]

/-- If `c` and `d` are lifts of the images of consecutive sides of a triangle, this completes the image of the
triangle. -/
theorem IsLift.fitSide_eq {φ : Perm Cusp} (h : IsLift T T' φ) {x y : Cusp} {i : Fin T.size} {d : Chord}
    (first : T.Over x y i) (second : T.Over d.1 d.2 (T.next i)) : T'.fitSide (φ x, φ y) (φ • d) = φ (apex x y) := by
  have triangle := first.farey.triangle
  obtain ⟨same, before, near⟩ := T'.fitSide_spec (c := (φ x, φ y)) (d := φ • d) (φ.injective.ne first.farey.ne)
    (φ.injective.ne second.farey.ne) (h.puncture_eq_iff.2 ((second.puncture_eq_iff (first.next triangle)).2 (.refl ..)))
  obtain ⟨z, eq⟩ := φ.surjective (T'.fitSide (φ x, φ y) (φ • d))
  rw [← eq] at same before near ⊢
  obtain ⟨γ, hγ, hy, hz⟩ := (sameArc_smul_iff (b := (y, z)) h).1 same
  have lies : T.Over y z (T.next i) := by simpa only [hy, hz] using second.map hγ
  obtain ⟨δ, hδ, fixed, rfl⟩ := (first.next triangle).exists_deck lies
  obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hδ fixed
  replace before := h.ccw_iff.1 before
  replace near : ¬ Ccw y (T.loop y ((T.loop y ^ k) (apex x y))) x := by simpa [h.loop_apply, h.ccw_iff] using near
  have order (i j : ℤ) := ccw_zpow_loop_iff (T := T) (i := i) (j := j) triangle.ccw.ne₂₃.symm
  have le : ¬ 0 < k := by
    rw [← order, zpow_zero, Perm.one_apply]
    by_picture [triangle.ccw, before, lies.farey.not_linked triangle.rotate.rotate.farey]
  have ge : 0 < 1 + k := by
    rw [← order, zpow_zero, Perm.one_apply, zpow_one_add, Perm.mul_apply]
    by_picture [triangle.ccw, near, T.ccw_loop before.ne₁₂.symm]
  simp [show k = 0 by omega]

section
variable {T T' : A → Triangulation} {φ : A → Perm Cusp}

/-- From lifts of the images of the edges, one can compute the action of some lift of the class. -/
theorem exists_ptime_apply_of_arcs {c : A → ℕ → Chord} (lift : ∀ a, IsLift (T a) (T' a) (φ a)) (hT : PTime e T)
    (hT' : PTime e T') (hc : PTime (ext e fun _ => ℕ) fun p => c p.1 p.2)
    (image : ∀ a (i : Fin (T a).size), ∃ E : Chord, (T a).Over E.1 E.2 i ∧ (T' a).SameArc (φ a • E) (c a i)) :
    ∃ δ : A → Perm Cusp, (∀ a, δ a ∈ (T' a).deck) ∧ PTime (ext e fun _ => Cusp) fun p => (δ p.1 * φ p.1) p.2 := by
  have same (a) {i} {E : Chord} (lies : (T a).Over E.1 E.2 i) : (T' a).SameArc (φ a • E) (c a i) :=
    let ⟨_, lies', h⟩ := image a i
    (SameArc.map (lies.exists_deck lies') (lift a)).trans h
  choose δ mem base using fun a => same a (E := (⊤, 0)) .base
  have lift' (a) := (lift a).deck_mul (mem a)
  refine ⟨δ, mem, ptime_apply_of_triangles (t := fun a i => ((c a i).1, (c a i).2,
    (T' a).fitSide (c a i) (c a ((List.ofFn fun j => ((T a).next j).val).getD i 0)))) lift' hT
    (PTime.congr (f := fun a => c a 0) (by polytime) fun a => Prod.ext (base a).1 (base a).2) (by polytime)
    fun a i => ?_⟩
  have exact (i : Fin (T a).size) : ∃ E : Chord, (T a).Over E.1 E.2 i ∧ c a i = (δ a * φ a) • E := by
    obtain ⟨E, lies, γ, hγ, eq⟩ := image a i
    exact ⟨(_, _), lies.map ((lift a).inv_conj_mem (mul_mem (inv_mem (mem a)) hγ)),
      Prod.ext (by simp [← eq.1]) (by simp [← eq.2])⟩
  obtain ⟨⟨x, y⟩, first, eq⟩ := exact i
  obtain ⟨d, second, eq'⟩ := exact ((T a).next i)
  refine ⟨x, y, _, first, first.farey.triangle, ?_⟩
  rw [← (lift' a).fitSide_eq first second, ← eq']
  simp [eq]

/-- The preimage of the edge `i` crosses the edge `j` as often as the image of `j` crosses `i`. So it can be traced. -/
private theorem exists_ptime_preimages (lift : ∀ a, IsLift (T a) (T' a) (φ a)) (hT : PTime e T) (hT' : PTime e T')
    (forward : PTime (ext e fun _ => Cusp) fun p => φ p.1 p.2) :
    ∃ c : A → ℕ → Chord, (PTime (ext e fun _ => ℕ) fun p => c p.1 p.2) ∧
      ∀ a (i : Fin (T' a).size), (T a).SameArc ((φ a)⁻¹ • (T' a).edge i) (c a i) := by
  classical
  refine ⟨fun a i =>
    let E := (T' a).edge i
    let code : SystemCode := List.ofFn fun j : Fin (T a).size =>
      ⟨(T' a).crossings (φ a ((T a).edge j).1) (φ a ((T a).edge j).2) ((T' a).under E.1 E.2)⟩
    (((T a).arcCandidates code).find? fun c => (T' a).SameArc (φ a c.1, φ a c.2) E).getD (⊤, 0),
    by dsimp only; polytime, fun a i => ?_⟩
  have lies := (T' a).over_edge i
  have back (c : Chord) : (T' a).SameArc (φ a c.1, φ a c.2) ((T' a).edge i) ↔
      (T a).SameArc c ((φ a)⁻¹ • (T' a).edge i) := by
    rw [← sameArc_smul_iff (lift a), smul_inv_smul, smul_chord]
  dsimp only
  cases found : List.find? _ ((T a).arcCandidates _) with
  | some c => exact ((back c).1 (of_decide_eq_true (List.find?_some found :))).symm
  | none =>
    refine (((isArc_of_farey lies.farey).map (lift a).inv).arcCandidates_spec ?_).2.elim fun c ⟨mem, same⟩ =>
      (List.find?_eq_none.1 found c mem (decide_eq_true ((back c).2 same.symm))).elim
    refine congrArg List.ofFn (funext fun j => congrArg Binary.mk ?_)
    rw [lies.under_eq, crossings_eq_arcInter lies, crossings_eq_arcInter ((T a).over_edge j), arcInter_comm,
      ← arcInter_smul (lift a)]
    simp [smul_chord]

/-- A lift can be computed, together with its inverse, as soon as it can be applied to cusps. -/
theorem LiftTime.of_forward {T T' : A → Triangulation} {φ : A → Perm Cusp} (lift : ∀ a, IsLift (T a) (T' a) (φ a))
    (hT : PTime e T) (hT' : PTime e T') (forward : PTime (ext e fun _ => Cusp) fun p => φ p.1 p.2) : LiftTime e φ := by
  obtain ⟨c, hc, same⟩ := exists_ptime_preimages lift hT hT' forward
  obtain ⟨δ, mem, backward⟩ :=
    exists_ptime_apply_of_arcs (fun a => (lift a).inv) hT' hT hc fun a i => ⟨_, (T' a).over_edge i, same a i⟩
  -- This is the inverse up to a deck transformation `δ`, which is known from what it does to one edge.
  have error : LiftTime e δ := LiftTime.congr (φ := fun a => MappingClasses.carry (⊤, 0)
    ((δ a * (φ a)⁻¹) (φ a ⊤), (δ a * (φ a)⁻¹) (φ a 0))) (by polytime) fun a =>
      (carry_eq (deck_le_modular (mem a)) farey_base.ne (by simp) (by simp)).symm
  exact .of_apply lift hT hT' forward ((error.inv.weaken.apply backward).congr fun _ => by simp)
end

/-- The coordinates of a class, read off lifts of the edges that can be computed. -/
def codeOfClass (T T' : Triangulation) (φ : Lift) : ClassCode := T.edges.map fun c => T'.arcCode (φ.1 c.1) (φ.1 c.2)

@[ptime] theorem ptime_codeOfClass {T T' : A → Triangulation} {φ : A → Lift} (hT : PTime e T) (hT' : PTime e T')
    (hφ : PTime e φ) : PTime e fun i => codeOfClass (T i) (T' i) (φ i) := by
  unfold codeOfClass
  polytime

/-- These are the coordinates of Definition 6.2. -/
theorem IsLift.codeOfClass_eq {φ : Lift} (h : IsLift T T' φ.1) : codeOfClass T T' φ = classCode T T' φ.1 := by
  refine List.ext_getElem (by simp [codeOfClass, classCode, edges]) fun i _ lt => ?_
  simp only [codeOfClass, classCode, edges, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact (SameArc.map (a := T.edge i) ((T.over_edge ⟨i, by simpa [classCode] using lt⟩).exists_deck (T.over_liftEdge _))
    h).arcCode_eq

/-- A class can be found from its coordinates. -/
theorem exists_traceClass : ∃ trace : Triangulation × Triangulation × ClassCode → Lift, PolyTime trace ∧
    ∀ T T' φ, IsLift T T' φ → ∃ δ ∈ T'.deck, (trace (T, T', classCode T T' φ)).1 = δ * φ := by
  let P (p : Triangulation × Triangulation × ClassCode) : Prop :=
    ∃ φ, IsLift p.1 p.2.1 φ ∧ p.2.2 = classCode p.1 p.2.1 φ
  choose φ lift code using fun p : {p // P p} => p.2
  obtain ⟨δ, mem, forward⟩ := exists_ptime_apply_of_arcs (e := sub enc P)
    (c := fun p i => p.1.2.1.traceArc (p.1.2.2.getD i [])) lift (by polytime) (by polytime) (by polytime)
    fun p i => ⟨_, p.1.1.over_liftEdge i, by
      simpa [code p, classCode, tidyArc] using
        ((isArc_of_farey (p.1.1.over_liftEdge i).farey).map (lift p)).sameArc_tidyArc⟩
  obtain ⟨trace, fast, right⟩ := CanFind.of_ptime (P := P)
    (Q := fun p (ψ : Lift) => ∀ φ, IsLift p.1 p.2.1 φ → p.2.2 = classCode p.1 p.2.1 φ → ∃ δ ∈ p.2.1.deck, ψ.1 = δ * φ)
    (LiftTime.of_forward (fun p => (lift p).deck_mul (mem p)) (by polytime) (by polytime) forward).ptime
    fun p ψ hψ eq =>
      ⟨_, mul_mem (mem p) ((classCode_eq_iff (lift p) hψ).1 ((code p).symm.trans eq)), by simp [mul_assoc]⟩
  exact ⟨trace, fast, fun T T' φ h => right (T, T', _) ⟨φ, h, rfl⟩ φ h rfl⟩

/-- A lift of the class with the given coordinates. -/
@[irreducible] def traceClass (T T' : Triangulation) (code : ClassCode) : Lift := exists_traceClass.choose (T, T', code)

/-- Another lift of the same class. It is computed from the coordinates alone, so its code is short however `φ` was
obtained. -/
def tidyClass (T T' : Triangulation) (φ : Lift) : Lift := traceClass T T' (codeOfClass T T' φ)

@[ptime] theorem ptime_traceClass {T T' : A → Triangulation} {code : A → ClassCode} (hT : PTime e T) (hT' : PTime e T')
    (hc : PTime e code) : PTime e fun i => traceClass (T i) (T' i) (code i) := by
  unfold traceClass
  exact exists_traceClass.choose_spec.1.call (by polytime)

@[ptime] theorem ptime_tidyClass {T T' : A → Triangulation} {φ : A → Lift} (hT : PTime e T) (hT' : PTime e T')
    (hφ : PTime e φ) : PTime e fun i => tidyClass (T i) (T' i) (φ i) := by
  unfold tidyClass
  polytime

/-- Tracing the coordinates of a class gives a lift of that class. -/
theorem IsLift.traceClass_eq {φ : Perm Cusp} (h : IsLift T T' φ) :
    ∃ δ ∈ T'.deck, (traceClass T T' (classCode T T' φ)).1 = δ * φ := by
  unfold traceClass
  exact exists_traceClass.choose_spec.2 T T' φ h

/-- Tidying does not change the class. -/
theorem IsLift.tidyClass_eq {φ : Lift} (h : IsLift T T' φ.1) : ∃ δ ∈ T'.deck, (tidyClass T T' φ).1 = δ * φ.1 := by
  simpa only [tidyClass, h.codeOfClass_eq] using h.traceClass_eq

/-- A tidied class has a code of length polynomial in the size of the surface and the logarithm of its norm. -/
theorem smallIf_tidyClass {m H : A → ℕ} (hm : PBound e m) (hH : PBound e H) :
    SmallIf e fun i (ψ : Lift) => ∃ (T T' : Triangulation) (φ : Lift),
      T.size ≤ m i ∧ T'.size ≤ m i ∧ NormBits φ.1 (H i) ∧ ψ = tidyClass T T' φ := by
  refine (smallIf_image ((smallIf_size_le hm).prod ((smallIf_size_le hm).prod ((smallIf_arcCode hm hH).list hm)))
    (f := fun p : Triangulation × Triangulation × ClassCode => traceClass p.1 p.2.1 p.2.2) (by polytime)).mono
    fun i _ ⟨T, T', φ, size, size', norm, eq⟩ =>
      ⟨(T, T', codeOfClass T T' φ), ⟨size, size', by simpa [codeOfClass, edges] using size, ?_⟩, eq⟩
  simp only [codeOfClass, edges, List.forall_mem_map, List.mem_range]
  exact fun j lt => ⟨T', _, _, size', (norm _ _ (T.over_edge ⟨j, lt⟩).farey).1, rfl⟩

/-- One can compute the number of bits in the largest weight of an image or preimage of an edge. Up to an additive
constant, this is the logarithm of the norm. -/
theorem canFind_normBits : CanFind (fun ((T, T', φ) : Triangulation × Triangulation × Lift) => IsLift T T' φ.1)
    fun (_, _, φ) (H : ℕ) => IsLeast {H | NormBits φ.1 H} H := by
  let bits (T : Triangulation) (φ : Lift) : ℕ :=
    Finset.univ.sup fun i : Fin T.size => Nat.clog 2 (weight (φ.1 (T.edge i).1) (φ.1 (T.edge i).2) + 1)
  have le (T φ H) : bits T φ ≤ H ↔ ∀ i : Fin T.size, weight (φ.1 (T.edge i).1) (φ.1 (T.edge i).2) < 2 ^ H := by
    simp [bits, Nat.clog_le_iff_le_pow, Nat.add_one_le_iff]
  refine ⟨fun (T, T', φ) => max (bits T φ) (bits T' φ⁻¹), by polytime, fun (T, T', φ) lift => ⟨?_, fun H norm => ?_⟩⟩
  · exact IsLift.normBits lift (fun i => ⟨_, _, T.over_edge i, (le T φ _).1 (le_max_left ..) i⟩)
      fun i => ⟨_, _, T'.over_edge i, (le T' φ⁻¹ _).1 (le_max_right ..) i⟩
  · exact max_le ((le ..).2 fun i => (norm _ _ (T.over_edge i).farey).1)
      ((le ..).2 fun i => (norm _ _ (T'.over_edge i).farey).2)

open Compressed in
/-- The code of a lift shows the image of every edge, up to the modular group. -/
private theorem exists_weight_image_lt {f : A → Lift} (hf : PTime e f) :
    ∃ H, PBound e H ∧ ∀ a x y, Farey x y → weight ((f a).1 x) ((f a).1 y) < 2 ^ H a := by
  obtain ⟨H, hH, lt⟩ := BTime.exists_length
    (n := fun a => ∑ i, weight ((table (f a).1).image i).1 ((table (f a).1).image i).2.1)
    ((by polytime : PolyTime fun M : Table => Binary.mk (∑ i, weight (M.image i).1 (M.image i).2.1)).call
      (presented_lift hf).ptime_table)
  refine ⟨H, hH.pbound, fun a x y edge => lt_of_le_of_lt ?_ (lt a)⟩
  obtain ⟨state, describes, -⟩ := describes_lift (f a)
  obtain ⟨γ, hγ, rfl, rfl⟩ := farey_base.exists_modular edge
  obtain ⟨μ, hμ, (hx : _ = (f a).1 (γ ⊤)), (hy : _ = (f a).1 (γ 0)), -⟩ := describes.congruent γ hγ
  rw [← hx, ← hy, modular.weight_apply hμ]
  exact Finset.single_le_sum (f := fun i => weight ((table (f a).1).image i).1 ((table (f a).1).image i).2.1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- The norm of a lift is at most exponential in the length of its code. -/
theorem exists_normBits_codeLength : ∃ c, ∀ φ : Lift, NormBits φ.1 ((codeLength φ + 1) ^ c) := by
  obtain ⟨H, hH, forward⟩ := exists_weight_image_lt (e := enc) (f := fun φ : Lift => φ) (by polytime)
  obtain ⟨K, hK, backward⟩ := exists_weight_image_lt (e := enc) (f := fun φ : Lift => φ⁻¹) (by polytime)
  refine (hH.add hK).imp fun c le φ => NormBits.mono (H := H φ + K φ) (fun x y edge => ?_) (codeLength_eq φ ▸ le φ)
  exact ⟨(forward φ x y edge).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)),
    (backward φ x y edge).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))⟩

end MappingClasses
