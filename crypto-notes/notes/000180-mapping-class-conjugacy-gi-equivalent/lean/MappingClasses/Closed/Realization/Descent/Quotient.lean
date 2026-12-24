import MappingClasses.Closed.Realization.Covering

/-!
# The quotient by a rotation of prime order

The lifts of the classes of the closed surface are the classes of the punctured one. So a lift of prime order is a
periodic class `g` of the punctured surface, which amounts to putting the puncture at its centre. The quotient by `g` is
an orbifold with one puncture. We call it `Q` once its cone points have been punctured too.

There are then three groups, each a quotient of the one before: the deck group of `Q`, the group `T.overgroup g` of the
punctured orbifold, and the group `T.extended g` of the closed one. We give them standard presentations on the same
generators. We say that a lift `Φ` on `Q` *describes* a lift `F` on the closed surface, and write `Descends O.act Φ F`,
if the map from the first group to the third carries conjugation by `Φ` to conjugation by `F`.
-/

noncomputable section

namespace MappingClasses

namespace Orbifold.Descent

open Equiv Triangulation Branched

/-- Every peripheral loop is a conjugate of a hole. -/
theorem exists_conj_hole {Q : Triangulation} {σ : Shape} {S : Letter → Q.deck} {cusp : ℕ → Cusp}
    (std : IsStandard Q σ S cusp) (x : Cusp) :
    ∃ j ∈ σ.holes, ∃ δ : Q.deck, δ.1 (cusp j) = x ∧ around Q x = δ * S (.x j) * δ⁻¹ := by
  obtain ⟨j, hj, δ, rfl⟩ := std.exists_hole x
  exact ⟨j, hj, δ, rfl, std.hole_eq_around hj ▸ around_apply δ _⟩

/-! ## Filling in the centre -/

variable {T : Triangulation} [T.IsClosed] {g φ : Perm Cusp} {p : ℕ}

theorem filled_mem_pi_iff (hφ : IsLift T T φ) : T.filled φ ∈ T.pi ↔ T.act φ ∈ T.pi :=
  mul_mem_cancel_left (push_mem_pi (T.position_mem _))

/-- Pushing the puncture never gives a periodic class, except the identity. -/
theorem mem_deck_of_filled_mem (hφ : IsLift T T φ) (periodic : T.IsPeriodic φ) (mem : T.filled φ ∈ T.pi) :
    φ ∈ T.deck := by
  obtain ⟨n, pos, pow⟩ := periodic
  exact (act_eq_one_iff hφ).1
    (Lines.eq_one_of_pow_eq_one ((filled_mem_pi_iff hφ).1 mem) pos (by rw [← act_pow hφ, act_of_mem pow]))

/-- The lifts of the powers of `g`, seen on the closed surface. -/
def fill (hg : IsLift T T g) : T.overgroup g →* T.extended g :=
  .mk' (fun κ => ⟨T.filled κ.1, mul_mem (Lines.pi_le_extended (push_mem_pi (T.position_mem _))) <| by
    obtain ⟨j, same⟩ := (mem_overgroup hg).1 κ.2
    rw [(act_eq_act_iff (isLift_of_mem_overgroup hg κ.2) (hg.zpow j)).2 same, act_zpow hg]
    exact zpow_mem (Subgroup.subset_closure (.inl rfl)) j⟩)
    fun κ κ' => Subtype.ext (filled_mul (isLift_of_mem_overgroup hg κ.2) (isLift_of_mem_overgroup hg κ'.2))

theorem coe_fill (hg : IsLift T T g) (κ : T.overgroup g) : (fill hg κ).1 = T.filled κ.1 := rfl

theorem fill_surjective (hg : IsLift T T g) : Function.Surjective (fill hg) := fun ψ => by
  let K := ((T.extended g).subtype.comp (fill hg)).range
  have pushes : T.pi ≤ K := fun _ h =>
    have ⟨γ, hγ, eq⟩ := mem_pi_iff.1 h
    ⟨⟨γ, deck_le_overgroup hγ⟩, (filled_of_mem hγ).trans eq⟩
  have self : T.act g ∈ K :=
    (mul_mem_cancel_left (pushes (push_mem_pi (T.position_mem (g ⊤))))).1 ⟨⟨g, self_mem_overgroup⟩, rfl⟩
  exact ((Subgroup.closure_le K).2 (Set.insert_subset self pushes) ψ.2).imp fun _ => Subtype.ext

/-! ## The quotient -/

/-- `g` is a class of prime order `p` of the punctured surface. -/
structure HasPrimeOrder (T : Triangulation) (g : Perm Cusp) (p : ℕ) : Prop where
  isLift : IsLift T T g
  prime : p.Prime
  pow_mem : g ^ p ∈ T.deck
  notMem : g ∉ T.deck

namespace HasPrimeOrder

variable (h : HasPrimeOrder T g p) {κ : T.overgroup g} {x : Cusp}
include h

theorem closedPeriodic : T.ClosedPeriodic g :=
  ⟨p, h.prime.pos, by rw [← act_pow h.isLift, act_of_mem h.pow_mem]; exact one_mem _⟩

omit [T.IsClosed] in
theorem order_eq : T.order g = p :=
  have periodic : T.IsPeriodic g := ⟨p, h.prime.pos, h.pow_mem⟩
  (h.prime.eq_one_or_self_of_dvd _ (pow_mem_iff_orderMod_dvd.1 h.pow_mem)).resolve_left fun one : T.order g = 1 =>
    h.notMem (by simpa [one] using periodic.pow_order_mem)

omit [T.IsClosed] in
theorem pow_mem_deck (κ : T.overgroup g) : κ.1 ^ p ∈ T.deck := by
  obtain ⟨j, same⟩ := (mem_overgroup h.isLift).1 κ.2
  have := mul_mem ((h.isLift.zpow j).pow_mul_inv_mem same p) (zpow_mem h.pow_mem j)
  rwa [← zpow_natCast g, ← zpow_mul, mul_comm (p : ℤ), zpow_mul, zpow_natCast, inv_mul_cancel_right] at this

theorem fill_mem_pi_iff : (fill h.isLift κ).1 ∈ T.pi ↔ κ.1 ∈ T.deck :=
  ⟨mem_deck_of_filled_mem (isLift_of_mem_overgroup h.isLift κ.2) ⟨p, h.prime.pos, h.pow_mem_deck κ⟩,
    fun mem => by rw [coe_fill, filled_of_mem mem]; exact push_mem_pi mem⟩

/-- The loop around the puncture of the quotient is a `p`-th root of the loop upstairs. -/
theorem root_pow (root : T.IsRootOfLoop x κ) : κ.1 ∉ T.deck ∧ κ.1 ^ p = T.loop x := by
  have proper : κ.1 ∉ T.deck := fun mem => by
    obtain ⟨δ, hδ, fixed⟩ := T.exists_deck_apply (g x) x
    obtain ⟨i, eq⟩ := root.generates ⟨δ * g, mul_mem (deck_le_overgroup hδ) self_mem_overgroup⟩ fixed
    replace eq : δ * g = κ.1 ^ i := by simpa using congrArg Subtype.val eq
    exact h.notMem ((mul_mem_cancel_left hδ).1 (eq ▸ zpow_mem mem i))
  obtain ⟨e, loop⟩ := root.exists_pow
  obtain ⟨k, eq⟩ := exists_eq_zpow_loop (h.pow_mem_deck κ) (Perm.pow_apply_eq_self_of_apply_eq_self root.apply_eq p)
  have dvd : (p : ℤ) = e * k := (zpow_loop_inj (T := T) (p := x)).1 <| by
    rw [mul_comm, zpow_mul, ← eq, ← loop, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
  obtain rfl | rfl := h.prime.eq_one_or_self_of_dvd e (Int.natCast_dvd_natCast.1 ⟨k, dvd⟩)
  · exact (proper (pow_one κ.1 ▸ loop ▸ T.loop_mem x)).elim
  · exact ⟨proper, loop⟩

theorem fill_root_pow (root : T.IsRootOfLoop x κ) : fill h.isLift κ ^ p = 1 := Subtype.ext <| by
  rw [← map_pow, coe_fill, Subgroup.coe_pow, (h.root_pow root).2, filled_of_mem (T.loop_mem x), push_loop]
  rfl

/-- Filling in the puncture turns it into a cone point. -/
theorem presentsClosed {σ : Shape} {S : Letter → T.overgroup g} (presents : σ.Presents S)
    (holes : ∀ j ∈ σ.holes, IsOfFinOrder (S (.x j)) ∨ ∃ x, T.IsRootOfLoop x (S (.x j))) {j : ℕ} (hj : j ∈ σ.holes)
    (root : T.IsRootOfLoop x (S (.x j))) : σ.PresentsClosed fun l => fill h.isLift (S l) := by
  refine ⟨presents.map (fill_surjective h.isLift) fun χ orders κ one => ?_, fun j hj => (holes j hj).elim
    (fill h.isLift).isOfFinOrder fun ⟨_, root⟩ => isOfFinOrder_iff_pow_eq_one.2 ⟨p, h.prime.pos, h.fill_root_pow root⟩⟩
  have kills : χ (S (.x j)) ^ p = 1 := by simpa using orders j hj p (by simpa using h.fill_root_pow root)
  have le : T.contractible ≤ χ.ker.map (T.overgroup g).subtype := (Subgroup.closure_le _).2 fun γ ⟨hγ, y, fixed⟩ => by
    obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hγ fixed
    obtain ⟨δ, hδ, rfl⟩ := T.exists_deck_apply x y
    let δ' : T.overgroup g := ⟨δ, deck_le_overgroup hδ⟩
    refine (χ.ker.map (T.overgroup g).subtype).zpow_mem ⟨δ' * S (.x j) ^ p * δ'⁻¹, by simp [kills], ?_⟩ k
    simp [δ', (h.root_pow root).2, loop_deck_apply hδ]
  have deck : κ.1 ∈ T.deck := h.fill_mem_pi_iff.1 (one ▸ one_mem _)
  obtain ⟨κ', killed, eq⟩ := le ((push_eq_one_iff deck).1 ((filled_of_mem deck).symm.trans (congrArg Subtype.val one)))
  exact Subtype.ext eq ▸ killed

end HasPrimeOrder

/-- The quotient by `g`, punctured at its cone points. The hole `base` lies under the puncture of `T`. -/
structure Quotient (T : Triangulation) [T.IsClosed] (g : Perm Cusp) (p : ℕ) : Type extends HasPrimeOrder T g p where
  Q : Triangulation
  σ : Shape
  S : Letter → Q.deck
  cusp : ℕ → Cusp
  std : IsStandard Q σ S cusp
  /-- Putting the cone points back. -/
  η : Q.deck →* T.overgroup g
  presents : σ.Presents fun l => η (S l)
  closed : σ.PresentsClosed fun l => fill isLift (η (S l))
  base : ℕ
  base_mem : base ∈ σ.holes
  /-- The cusp of `T` about which the generator of the hole `base` turns. -/
  centre : Cusp
  root : T.IsRootOfLoop centre (η (S (.x base)))
  order : ∀ j ∈ σ.holes, j ≠ base → orderOf (η (S (.x j))) = p
  folded : ∀ j ∈ σ.holes, j ≠ base → Q.HasValenceOne (cusp j)

/-- A class of prime order has such a quotient. -/
theorem HasPrimeOrder.nonempty_quotient (h : HasPrimeOrder T g p) : Nonempty (Quotient T g p) := by
  obtain ⟨σ, S, presents, holes, unique, base, head, centre, root⟩ :=
    exists_presents_overgroup h.isLift ⟨p, h.prime.pos, h.pow_mem⟩
  have base_mem := List.mem_of_mem_head? head
  have negative : 2 < 2 * σ.genus + σ.holes.length := by
    have lt := (h.presentsClosed presents (fun j hj => (holes j hj).2) base_mem root).isHyperbolic
      h.isLift h.closedPeriodic
    have le (n : ℕ → ℕ) (l : List ℕ) : (l.map fun j => 1 - 1 / (n j : ℚ)).sum ≤ l.length := by
      simpa using List.sum_le_length_nsmul (l.map fun j => 1 - 1 / (n j : ℚ)) 1 (by simp)
    exact_mod_cast lt.trans_le (add_le_add le_rfl (le _ σ.holes))
  obtain ⟨Q, S', cusp, std, folded⟩ := σ.exists_triangulation (List.ne_nil_of_mem base_mem) negative
  obtain ⟨η, eq⟩ := std.exists_hom_of_relator presents.relator
  have presents' : σ.Presents fun l => η (S' l) :=
    ⟨(Shape.relator_congr eq).trans presents.relator, (congrArg _ (Set.image_congr eq)).trans presents.generates,
      fun Y relator orders => (presents.exists_hom Y relator fun j hj => eq (.x j) hj ▸ orders j hj).imp
        fun _ h l hl => (congrArg _ (eq l hl)).trans (h l hl)⟩
  have root' : T.IsRootOfLoop centre (η (S' (.x base))) := (eq (.x base) base_mem).symm ▸ root
  refine ⟨h, Q, σ, S', cusp, std, η, presents',
    h.presentsClosed presents' (fun j hj => by simpa only [eq (.x j) hj] using (holes j hj).2) base_mem root',
    base, base_mem, centre, root', fun j hj ne => ?_, fun j hj ne => folded j ?_⟩
  · obtain ⟨n, pos, one⟩ := isOfFinOrder_iff_pow_eq_one.1 <| (holes j hj).2.resolve_right fun ⟨x, other⟩ => by
      obtain ⟨δ, hδ, rfl⟩ := T.exists_deck_apply centre x
      exact ne ((unique centre).unique ⟨hj, δ, deck_le_overgroup hδ, other⟩ ⟨base_mem, 1, one_mem _, root⟩)
    have : Fact p.Prime := ⟨h.prime⟩
    refine eq (.x j) hj ▸ orderOf_eq_prime (Subtype.ext ?_) (holes j hj).1
    refine eq_one_of_pow_eq_one (T := T) (by simpa using h.pow_mem_deck (S (.x j))) pos ?_
    rw [← Subgroup.coe_pow, ← pow_mul, pow_mul', one, one_pow]
    rfl
  · rw [List.eq_cons_of_mem_head? head] at hj
    exact (List.mem_cons.1 hj).resolve_left ne

namespace Quotient

variable (O : Quotient T g p)

/-- A loop of `Q`, as a lift of a power of `g` on the closed surface. -/
def toClosed : O.Q.deck →* T.extended g := (fill O.isLift).comp O.η

/-- The action of the loops of `Q` on the circle of the closed surface. -/
def act : O.Q.deck →* Perm T.Circle := (T.extended g).subtype.comp O.toClosed

theorem act_apply (γ : O.Q.deck) : O.act γ = (O.toClosed γ).1 := rfl

theorem exists_act_eq {ψ : Perm T.Circle} (mem : ψ ∈ T.pi) : ∃ γ, O.act γ = ψ :=
  (O.closed.surjective (φ := O.toClosed) ⟨ψ, Lines.pi_le_extended mem⟩).imp fun _ => congrArg Subtype.val

/-- All cone points of the closed orbifold have order `p`. -/
theorem orderOf_hole {j : ℕ} (hj : j ∈ O.σ.holes) : orderOf (O.toClosed (O.S (.x j))) = p := by
  have : Fact p.Prime := ⟨O.prime⟩
  have deck (one : O.toClosed (O.S (.x j)) = 1) : (O.η (O.S (.x j))).1 ∈ T.deck :=
    O.fill_mem_pi_iff.1 ((congrArg Subtype.val one).symm ▸ one_mem T.pi : (O.toClosed _).1 ∈ T.pi)
  by_cases first : j = O.base
  · subst first
    exact orderOf_eq_prime (O.fill_root_pow O.root) fun one => (O.root_pow O.root).1 (deck one)
  have order := orderOf_eq_prime_iff.1 (O.order j hj first)
  exact orderOf_eq_prime (by rw [toClosed, MonoidHom.comp_apply, ← map_pow, order.1, map_one]) fun one =>
    order.2 (Subtype.ext (eq_one_of_pow_eq_one (deck one) O.prime.pos (by simpa using congrArg Subtype.val order.1)))

/-- A lift on `Q` describes at most one lift on the closed surface. -/
theorem descends_unique {Φ : Perm Cusp} {ψ ψ' : Perm T.Circle} (h : Descends O.act Φ ψ) (h' : Descends O.act Φ ψ')
    (hψ : ψ ∈ T.mod) (hψ' : ψ' ∈ T.mod) : ψ = ψ' := by
  refine Equiv.ext fun x => Circle.push_injective ?_
  obtain ⟨γ, eq⟩ := O.exists_act_eq x.push_mem_pi
  rw [Circle.push_apply hψ, Circle.push_apply hψ', ← eq, ← h.conj, ← h'.conj]

end Quotient

end Orbifold.Descent

end MappingClasses
