import MappingClasses.Closed.Realization.Descent.Quotient
import MappingClasses.Closed.Periodic.Branched.Area

/-!
# A class that commutes with a rotation descends to the quotient

This is the existence half of the theorem of Birman and Hilden, and `Faithful` is the uniqueness half. Such a class acts
on the group of the closed orbifold, and permutes its cone points. By Kneser's theorem it comes from a map of the
punctured quotient `Q`. If that map has degree one, then it is a class of `Q`.

To find the degree we use the *area* of a contractible loop, which is the signed number of times that it encloses the
puncture (`Closed/Periodic/Branched/Area`). Classes preserve the area.
-/

noncomputable section

namespace MappingClasses

namespace Orbifold.Descent

open Equiv Triangulation Branched

variable {T : Triangulation} [T.IsClosed] {f g : Perm Cusp} {p : ℕ}

/-- The area of contractible loops. We count it in `ℤ`, which is `ZMod 0`. -/
private theorem exists_area (T : Triangulation) [T.IsClosed] : ∃ area : Perm Cusp → ℤ,
    IsCharacter T.contractible area ∧ (∀ x, area (T.loop x) = 1) ∧
      ∀ φ, IsLift T T φ → ∀ ν ∈ T.contractible, area (φ * ν * φ⁻¹) = area ν := by
  obtain ⟨e, unit⟩ := exists_hasArea_loop T 0
  let area (ν : Perm Cusp) : ZMod 0 := -(sheet T e ν (0, 0)).2
  have value {ν : Perm Cusp} {k : ZMod 0} (h : HasArea T e ν k) : area ν = k := by simp [area, h.sheet]
  have all {ν : Perm Cusp} (hν : ν ∈ T.contractible) : ∃ k : ZMod 0, HasArea T e ν k ∧ ∀ φ, IsLift T T φ →
      HasArea T e (φ * ν * φ⁻¹) k := (unit.exists_forall_conj hν).imp fun k h => ⟨by simpa using h 1 (.one T), h⟩
  refine ⟨area, fun γ hγ δ hδ => ?_, fun x => value (unit.loop x), fun φ hφ ν hν => ?_⟩
  · obtain ⟨⟨k, h, -⟩, l, h', -⟩ := And.intro (all hγ) (all hδ)
    exact (value (h.mul h')).trans (congrArg₂ (· + ·) (value h) (value h')).symm
  · obtain ⟨k, h, conj⟩ := all hν
    exact (value (conj φ hφ)).trans (value h).symm

open Classical in
/-- Let `d` be a character of a normal subgroup of finite index. Where `d` is constant on a conjugacy class of the whole
group, its transfer `V` is the index times `d`. -/
private theorem exists_transfer {G C M : Type} [Group G] [Group C] [Fintype C] [AddCommGroup M] {ρ : G →* C}
    (onto : Function.Surjective ρ) {d : G → M} (add : ∀ a b, ρ a = 1 → ρ b = 1 → d (a * b) = d a + d b) :
    ∃ V : G →* Multiplicative M, ∀ a m, ρ a = 1 → (∀ u, d (u * a * u⁻¹) = m) → (V a).toAdd = Fintype.card C • m := by
  let χ : ρ.ker →* Multiplicative M := .mk' (fun a => .ofAdd (d a)) fun a b => add a b a.2 b.2
  refine ⟨χ.transfer, fun a m one value => ?_⟩
  have power (u : G) (n : ℕ) (mem) : χ ⟨u⁻¹ * a ^ n * u, mem⟩ = .ofAdd m ^ n := by
    rw [← value u⁻¹]
    exact (congrArg χ (Subtype.ext (by simp [-inv_inv, conj_pow]; simp))).trans (χ.map_pow ⟨_, by simp [one]⟩ n)
  have := ρ.ker.fintypeQuotientOfFiniteIndex
  simp [χ.transfer_eq_prod_quotient_orbitRel_zpowers_quot, power, Finset.prod_pow_eq_pow_sum,
    ← Subgroup.index_eq_sum_minimalPeriod, Subgroup.index_ker, ρ.range_eq_top.2 onto]

/-- The holes sum to zero in homology. -/
private theorem sum_holes {G M : Type} [Group G] [AddCommGroup M] {σ : Shape} {S : Letter → G}
    (relator : σ.relator S = 1) (V : G →* Multiplicative M) : (σ.holes.map fun j => (V (S (.x j))).toAdd).sum = 0 := by
  simpa [relator, Shape.relator_eq_prod, Function.comp_def] using congr($(σ.map_relator (S := S) V).toAdd).symm

namespace Quotient

variable (O : Quotient T g p)

/-- An automorphism of the group of the closed orbifold permutes the cone points. -/
private theorem exists_perm (θ : T.extended g ≃* T.extended g) : ∃ τ : ℕ → ℕ, (O.σ.holes.map τ).Perm O.σ.holes ∧
    ∀ j ∈ O.σ.holes, ∃ m : ℕ, IsConj (O.toClosed (O.S (.x (τ j))) ^ m) (θ (O.toClosed (O.S (.x j)))) := by
  have one {j : ℕ} (hj : j ∈ O.σ.holes) {m : ℕ} : O.toClosed (O.S (.x j)) ^ m = 1 ↔ p ∣ m := by
    rw [← orderOf_dvd_iff_pow_eq_one, O.orderOf_hole hj]
  have ne {j : ℕ} (hj : j ∈ O.σ.holes) : θ (O.toClosed (O.S (.x j))) ≠ 1 := fun eq =>
    O.prime.not_dvd_one ((one hj).1 (θ.injective (by rw [pow_one, eq, map_one])))
  choose! τ mem m conj using fun j hj =>
    O.closed.exists_isConj_pow O.isLift O.closedPeriodic (θ.toMonoidHom.isOfFinOrder (O.closed.finite j hj)) (ne hj)
  refine ⟨τ, (List.subperm_of_subset (O.σ.nodup.map_on fun i hi j hj same => ?_) ?_).perm_of_length_le (by simp),
    fun j hj => ⟨m j, conj j hj⟩⟩
  · obtain ⟨u, hu : u * O.toClosed (O.S (.x (τ i))) ^ m i * u⁻¹ = θ (O.toClosed (O.S (.x i)))⟩ :=
      isConj_iff.1 (conj i hi)
    obtain ⟨v, hv : v * O.toClosed (O.S (.x (τ j))) ^ m j * v⁻¹ = θ (O.toClosed (O.S (.x j)))⟩ :=
      isConj_iff.1 (conj j hj)
    have eq : θ.symm (v * u⁻¹) * O.toClosed (O.S (.x i)) ^ m j * (θ.symm (v * u⁻¹))⁻¹ =
        O.toClosed (O.S (.x j)) ^ m i := by
      refine θ.injective ?_
      rw [map_mul θ, map_mul θ, map_inv θ, θ.apply_symm_apply, map_pow, map_pow, ← hu, ← hv, conj_pow, conj_pow, same,
        ← pow_mul, ← pow_mul']
      simp [mul_assoc]
    exact (O.closed.malnormal O.isLift O.closedPeriodic hi hj
      (fun h => ne hj (by simp [← hv, (one (mem j hj)).2 ((one hi).1 h)])) eq).1
  · exact List.forall_mem_map.2 mem

/-- A map `Y` of `Q` that describes a class `f` of the closed surface has degree `ε = 1`. The images of a loop of `T`
under `f` and under `Y` differ by a contractible loop, whose area is a character. We transfer this character to `Q`. Its
values on the holes then sum to `1 - ε`, but the holes sum to zero in homology. -/
private theorem degree_eq_one (hf : IsLift T T f) {Y : O.Q.deck →* O.Q.deck}
    (descends : ∀ γ, O.act (Y γ) = T.filled f * O.act γ * (T.filled f)⁻¹) {τ : ℕ → ℕ}
    (perm : (O.σ.holes.map τ).Perm O.σ.holes) {ε : ℤ}
    (holes : ∀ j ∈ O.σ.holes, IsConj (O.S (.x (τ j)) ^ ε) (Y (O.S (.x j)))) : ε = 1 := by
  obtain ⟨area, add, unit, conj⟩ := exists_area T
  obtain ⟨ρ, hρ⟩ := exists_isMonodromy O.isLift O.order_eq
  have : NeZero p := ⟨O.prime.ne_zero⟩
  -- Going `p` times around the hole `j` encloses the area `a j`.
  let a (j : ℕ) : ℤ := if j = O.base then 1 else 0
  have hole {j : ℕ} (hj : j ∈ O.σ.holes) {k : ℤ} {γ : O.Q.deck} (h : IsConj (O.S (.x j) ^ k) γ) :
      (O.η (γ ^ p)).1 ∈ T.contractible ∧ area (O.η (γ ^ p)).1 = k * a j := by
    obtain ⟨u, rfl⟩ := isConj_iff.1 h
    obtain ⟨mem, value⟩ : (O.η (O.S (.x j))).1 ^ p ∈ T.contractible ∧ area ((O.η (O.S (.x j))).1 ^ p) = a j := by
      by_cases first : j = O.base
      · simp [a, first, (O.root_pow O.root).2, T.loop_mem_contractible, unit]
      · rw [← Subgroup.coe_pow, orderOf_dvd_iff_pow_eq_one.1 (O.order j hj first).dvd]
        simp [a, first, add.one]
    have lift := isLift_of_mem_overgroup O.isLift (O.η u).2
    rw [show (O.η ((u * O.S (.x j) ^ k * u⁻¹) ^ p)).1 = (O.η u).1 * ((O.η (O.S (.x j))).1 ^ p) ^ k * (O.η u).1⁻¹ by
      rw [conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul]; simp]
    exact ⟨lift.conj_mem_contractible (zpow_mem mem k),
      by rw [conj _ lift _ (zpow_mem mem k), add.zpow mem, value, smul_eq_mul]⟩
  -- The character and its transfer `V`.
  let error (γ : O.Q.deck) : Perm Cusp := f * (O.η γ).1 * f⁻¹ * (O.η (Y γ)).1⁻¹
  have contractible {γ : O.Q.deck} (one : ρ (O.η γ) = 1) : error γ ∈ T.contractible := by
    have mem := (hρ.eq_one_iff _).1 one
    have eq : T.filled (O.η (Y γ)).1 = T.push (f * (O.η γ).1 * f⁻¹) := by
      rw [push_conj hf mem, ← filled_of_mem mem]
      exact descends γ
    have mem' : (O.η (Y γ)).1 ∈ T.deck :=
      O.fill_mem_pi_iff.1 (by rw [coe_fill, eq]; exact push_mem_pi (hf.conj_mem mem))
    exact (push_eq_push_iff (hf.conj_mem mem) mem').1 (eq.symm.trans (filled_of_mem mem'))
  obtain ⟨V, transfer⟩ := exists_transfer (ρ := ρ.comp O.η) (hρ.surjective.comp O.presents.surjective)
    (d := fun γ => area (error γ)) fun γ δ hγ hδ => by
      have lift := isLift_of_mem_overgroup O.isLift (O.η (Y γ)).2
      rw [← conj _ lift _ (contractible hδ), ← add _ (contractible hγ) _ (lift.conj_mem_contractible (contractible hδ))]
      simp [error, mul_assoc]
  -- Evaluate it on each hole, and add up.
  have value (j : ℕ) (hj : j ∈ O.σ.holes) : (V (O.S (.x j))).toAdd + ε * a (τ j) = a j := by
    have := transfer (O.S (.x j) ^ p) (a j - ε * a (τ j))
        ((hρ.eq_one_iff _).2 (by simpa using O.pow_mem_deck _)) fun u => by
      obtain ⟨mem, eq⟩ := hole hj (k := 1) (γ := u * O.S (.x j) * u⁻¹) (isConj_iff.2 ⟨u, by simp⟩)
      obtain ⟨mem', eq'⟩ := hole (perm.subset (List.mem_map_of_mem hj)) (γ := Y (u * O.S (.x j) * u⁻¹))
        ((holes j hj).trans (isConj_iff.2 ⟨Y u, by simp⟩))
      simp only [error]
      rw [← conj_pow, map_pow Y, add _ (hf.conj_mem_contractible mem) _ (inv_mem mem'), conj f hf _ mem,
        add.inv mem', eq, eq']
      simp [sub_eq_add_neg]
    exact eq_sub_iff_add_eq.1 (by simpa [O.prime.ne_zero] using this)
  have total : (O.σ.holes.map a).sum = 1 := by
    rw [← List.sum_toFinset _ O.σ.nodup]
    simp [a, O.base_mem]
  have sum := congrArg List.sum (List.map_congr_left value)
  have total' : (O.σ.holes.map fun j => a (τ j)).sum = 1 := by
    simpa [total, Function.comp_def] using (perm.map a).sum_eq
  rw [List.sum_map_add, List.sum_map_mul_left, sum_holes O.std.relator, total, total'] at sum
  simpa using sum

/-- A lift on the closed surface that normalizes the group of the orbifold is described by a lift on `Q`. -/
theorem exists_descends {F : Perm T.Circle} (hF : F ∈ T.mod)
    (normal : ∀ ψ, F * ψ * F⁻¹ ∈ T.extended g ↔ ψ ∈ T.extended g) : ∃ Φ, Descends O.act Φ F := by
  let θ := (T.extended g).normalizerMonoidHom ⟨F, fun ψ => (normal ψ).symm⟩
  obtain ⟨τ, perm, cones⟩ := O.exists_perm θ
  obtain ⟨Y, ε, lies, relator, -, holes⟩ := O.std.kneser (η := O.toClosed) O.closed
    (O.closed.isHyperbolic O.isLift O.closedPeriodic)
    (X := fun l => θ.toMonoidHom.comp O.toClosed (O.S l))
    (by rw [← Shape.map_relator, O.std.relator, map_one]) perm cones
  obtain ⟨χ, eq⟩ := O.std.exists_hom_of_relator relator
  have descends (γ : O.Q.deck) : O.act (χ γ) = F * O.act γ * F⁻¹ := congrArg Subtype.val <|
    O.std.hom_ext (f := O.toClosed.comp χ) (f' := θ.toMonoidHom.comp O.toClosed)
      (fun l hl => (congrArg O.toClosed (eq l hl)).trans (lies l hl)) γ
  obtain ⟨f, hf, top, rfl⟩ := mem_mod_iff.1 hF
  obtain rfl : ε = 1 := O.degree_eq_one hf (Y := χ) (filled_of_apply_top (T := T) top ▸ descends) perm fun j hj =>
    (eq (.x j) hj).symm ▸ holes j hj
  obtain ⟨Φ, hΦ, same⟩ := exists_induced χ fun x => by
    obtain ⟨j, hj, δ, -, loop⟩ := exists_conj_hole O.std x
    obtain ⟨u, conj⟩ := isConj_iff.1 (holes j hj)
    refine ⟨(χ δ * u).1 (O.cusp (τ j)), ?_⟩
    rw [around_apply, ← O.std.hole_eq_around (perm.subset (List.mem_map_of_mem hj)), loop]
    simp [eq (.x j) hj, ← conj, mul_assoc]
  exact ⟨Φ, hΦ, fun γ => same γ ▸ descends γ⟩

end Quotient

end Orbifold.Descent

end MappingClasses
