import MappingClasses.Closed.Periodic.Branched.Cover
import MappingClasses.Closed.Periodic.Branched.Linking
import MappingClasses.Closed.Periodic.Defs

/-!
# A rotation fixes exactly one vertex

A branched cover triangulates the universal cover of the closed surface. The vertices of this plane are the cusps, up to
the kernel of `Φ`. We show that a non-trivial lift of finite order fixes exactly one of them.

With a hyperbolic metric this would be obvious, but we use homology. Divide the plane by the given lift, and remove the
vertices. The loops around different vertices are independent in the homology of this surface (`Branched/Linking`), so
the lift cannot turn about two of them. And if none of its non-trivial powers fixed a vertex, then filling the vertices
in would create torsion.
-/

noncomputable section

namespace MappingClasses.Branched

open Equiv MulAction Triangulation

variable {T : Triangulation} [T.IsClosed] {F : Perm T.Circle} {v w : Cusp}

/-- A contractible loop is a product of loops around finitely many cusps. -/
private theorem exists_finset_of_contractible {S : Triangulation} {K : Subgroup (Perm Cusp)} {ν : Perm Cusp}
    (hν : ν ∈ S.contractible) (le : S.contractible ≤ K) : ∃ V : Finset Cusp, ∀ χ : Perm Cusp → ℤ, IsCharacter K χ →
      ∀ d, (∀ p ∈ V, d ∣ χ (S.loop p)) → d ∣ χ ν := by
  classical
  induction hν using Subgroup.closure_induction with
  | mem γ h =>
    obtain ⟨hγ, p, fixed⟩ := h
    obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hγ fixed
    exact ⟨{p}, fun χ hχ d all => hχ.zpow (le (S.loop_mem_contractible p)) k ▸ (all p (by simp)).mul_left k⟩
  | one => exact ⟨∅, fun χ hχ d _ => hχ.one ▸ dvd_zero d⟩
  | mul γ δ hγ hδ a b =>
    obtain ⟨⟨V, a⟩, W, b⟩ := And.intro a b
    exact ⟨V ∪ W, fun χ hχ d all => hχ γ (le hγ) δ (le hδ) ▸
      dvd_add (a χ hχ d fun p hp => all p (by simp [hp])) (b χ hχ d fun p hp => all p (by simp [hp]))⟩
  | inv γ hγ a => exact a.imp fun V a χ hχ d all => hχ.inv (le hγ) ▸ dvd_neg.2 (a χ hχ d all)

namespace Cover

variable {B : Cover T F} {κ κ' : B.G}

/-- The loops that act as powers of `κ`. They form the fundamental group of the plane divided by `κ`, with its vertices
removed. -/
private def powers (κ : B.G) : Subgroup (Perm Cusp) := ((Subgroup.zpowers (B.Φ κ)).comap B.Φ).map B.G.subtype

private theorem mem_powers (i : ℤ) (eq : B.Φ κ ^ i = B.Φ κ') : κ'.1 ∈ powers κ := ⟨κ', ⟨i, eq⟩, rfl⟩

private theorem contractible_le_powers : B.S.contractible ≤ powers κ :=
  (Subgroup.closure_le _).2 fun γ ⟨hγ, _, fixed⟩ =>
    mem_powers (κ' := ⟨γ, deck_le_overgroup hγ⟩) 0 (map_eq_one hγ fixed).symm

private theorem isInfiniteCover (finite : IsOfFinOrder (B.Φ κ)) : IsInfiniteCover B.Q (powers κ) where
  le := fun _ ⟨γ, _, eq⟩ => eq ▸ B.covers.ge γ.2
  loops p := by
    obtain ⟨n, eq⟩ := (B.isRootOfLoop p).exists_pow
    exact ⟨n, Nat.pos_of_ne_zero fun zero => B.S.loop_ne_one p (by rw [← eq, zero, pow_zero]),
      contractible_le_powers (eq ▸ B.S.loop_mem_contractible p :)⟩
  far V := by
    -- The fundamental group of the closed surface is infinite, and acts freely on the vertices of the plane.
    by_contra! near
    have x : T.Circle := default
    obtain ⟨γ, hγ, acts⟩ := B.exists_map_eq x.push_mem_pi
    have meets (i : ℕ) : ∃ β : B.G, (B.Φ β, (β * γ ^ i).1 ⊤) ∈ (Subgroup.zpowers (B.Φ κ) : Set (Perm T.Circle)) ×ˢ
        (V : Set Cusp) := by
      obtain ⟨_, hp, ⟨_, β, hβ, rfl⟩, rfl⟩ := near ((γ ^ i).1 ⊤)
      exact ⟨β, hβ, hp⟩
    choose β mem using meets
    obtain ⟨i, j, lt, eq⟩ := (Set.Finite.prod finite.finite_zpowers V.finite_toSet).exists_lt_map_eq_of_forall_mem mem
    obtain ⟨same, place⟩ := Prod.mk.inj eq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have loop : B.Φ ((β i * γ ^ i)⁻¹ * (β (i + k + 1) * γ ^ (i + k + 1))) = x.push ^ (k + 1) := by
      simp [same, acts, mul_assoc, pow_add]
    have one := loop.symm.trans (map_eq_one (x := ⊤) (map_mem_pi_iff.1 (loop ▸ pow_mem x.push_mem_pi _))
      (Perm.inv_eq_iff_eq.2 place.symm))
    obtain ⟨y, hy⟩ := x.side_nonempty
    simpa [(preservesOrder_of_mem_mod x.push_mem_mod).eq_one_of_apply_eq k.succ_pos one x.push_apply_self] using
      Circle.ccw_push hy

theorem isOfFinOrder_of_apply_eq (fixed : κ.1 v = v) : IsOfFinOrder (B.Φ κ) :=
  have ⟨n, pos, _, mem⟩ := B.S.exists_pow_mem_deck (deck_le_modular (B.covers.ge κ.2))
  isOfFinOrder_iff_pow_eq_one.2
    ⟨n, pos, map_pow B.Φ κ n ▸ map_eq_one (κ := κ ^ n) mem (Perm.pow_apply_eq_self_of_apply_eq_self fixed n)⟩

/-- A rotation fixes at most one vertex of the plane. -/
theorem exists_apply_eq_of_map_eq (hv : κ.1 v = v) (hw : κ'.1 w = w) (same : B.Φ κ = B.Φ κ') (ne : B.Φ κ ≠ 1) :
    ∃ ν : B.G, B.Φ ν = 1 ∧ ν.1 v = w := by
  classical
  suffices w ∈ orbit (powers κ) v by
    obtain ⟨⟨_, β, ⟨i, power⟩, rfl⟩, rfl⟩ := this
    exact ⟨β * κ ^ (-i), by simp [← power], congrArg β.1 (Perm.zpow_apply_eq_self_of_apply_eq_self hv _)⟩
  by_contra apart
  have H := isInfiniteCover (isOfFinOrder_of_apply_eq hv)
  have loop (p) : B.S.loop p ∈ powers κ := contractible_le_powers (B.S.loop_mem_contractible p)
  obtain ⟨V, divides⟩ := exists_finset_of_contractible (K := powers κ)
    (mem_contractible (κ := κ * κ'⁻¹) (by simp [same])) contractible_le_powers
  -- Count the turns about `v`. A contractible loop makes whole turns and `κ'` makes none, so `κ` makes whole turns.
  obtain ⟨χ, hχ, values⟩ := H.exists_character v (insert v (insert w V))
  have own (k : ℤ) : χ (generator B.Q (powers κ) v ^ k) = k := by
    simp [hχ.zpow (H.generator_mem v), values v (by simp)]
  have other {p γ} (hp : p ∈ insert w V) (apart : p ∉ orbit (powers κ) v) (hγ : γ ∈ powers κ) (fixed : γ p = p) :
      χ γ = 0 := by
    obtain ⟨k, rfl⟩ := H.exists_eq_zpow hγ fixed
    simp [hχ.zpow (H.generator_mem p), values p (Finset.mem_insert_of_mem hp), apart]
  have hκ : κ.1 ∈ powers κ := mem_powers 1 (zpow_one _)
  have hκ' : κ'.1 ∈ powers κ := mem_powers 1 ((zpow_one _).trans same)
  obtain ⟨n, hn⟩ := H.exists_eq_zpow (loop v) (B.S.loop_apply_self v)
  obtain ⟨k, hk⟩ := H.exists_eq_zpow hκ hv
  obtain ⟨c, multiple⟩ := divides χ hχ n fun p hp => by
    by_cases mem : p ∈ orbit (powers κ) v
    · obtain ⟨⟨β, hβ⟩, (rfl : β v = p)⟩ := mem
      rw [(isLift_of_mem_overgroup B.isLift (B.covers.le (H.le hβ))).loop_apply, hχ.conj hβ (loop v), hn, own]
    · exact other (Finset.mem_insert_of_mem hp) mem (loop p) (B.S.loop_apply_self p) ▸ dvd_zero n
  rw [Subgroup.coe_mul, Subgroup.coe_inv, hχ _ hκ _ (inv_mem hκ'), hχ.inv hκ', other (by simp) apart hκ' hw, hk, own,
    neg_zero, add_zero] at multiple
  exact ne (map_eq_one (by rw [hk, multiple, zpow_mul, ← hn]; exact zpow_mem (B.S.loop_mem v) c) hv)

/-- A lift of finite order fixes a vertex of the plane. -/
theorem exists_apply_eq (finite : IsOfFinOrder (B.Φ κ)) (ne : B.Φ κ ∉ T.pi) :
    ∃ (v : Cusp) (κ' : B.G), κ'.1 v = v ∧ B.Φ κ' = B.Φ κ := by
  classical
  have H := isInfiniteCover finite
  -- Some non-trivial power fixes a vertex. Otherwise the monodromy would lift to the integers, and so vanish on `κ`.
  obtain ⟨v, branched⟩ : ∃ v, generator B.Q (powers κ) v ∉ B.S.deck := by
    by_contra! free
    obtain ⟨ρ, hρ⟩ := exists_isMonodromy B.isLift rfl
    obtain ⟨n, pos, one⟩ := isOfFinOrder_iff_pow_eq_one.1 finite
    obtain ⟨V, divides⟩ := exists_finset_of_contractible (K := powers κ)
      (mem_contractible (κ := κ ^ n) (by simp [one])) contractible_le_powers
    have mem {γ} (hγ : γ ∈ powers κ) : γ ∈ B.G := B.covers.le (H.le hγ)
    obtain ⟨χ, hχ, lifts, zero⟩ := H.exists_lift (ρ := fun γ => if h : γ ∈ B.G then (ρ ⟨γ, h⟩).toAdd else 0)
      (fun γ hγ δ hδ => by
        simp only [dite_eq_left (mem hγ), dite_eq_left (mem hδ), dite_eq_left (mem (mul_mem hγ hδ))]
        exact map_mul ρ ⟨γ, mem hγ⟩ ⟨δ, mem hδ⟩)
      (fun p => (dite_eq_left (mem (H.generator_mem p))).trans ((hρ.eq_one_iff _).2 (free p))) V
    have hκ : κ.1 ∈ powers κ := mem_powers 1 (zpow_one _)
    have : (n : ℤ) * χ κ.1 = 0 := (hχ.zpow hκ n).symm.trans <| zero_dvd_iff.1 <| divides χ hχ 0 fun p hp => by
      obtain ⟨k, eq⟩ := H.exists_eq_zpow (contractible_le_powers (B.S.loop_mem_contractible p)) (B.S.loop_apply_self p)
      simp [eq, hχ.zpow (H.generator_mem p), zero p hp]
    have trivial := lifts _ hκ
    rw [(mul_eq_zero.1 this).resolve_left (by omega), Int.cast_zero, dite_eq_left κ.2] at trivial
    exact ne (map_mem_pi ((hρ.eq_one_iff κ).1 trivial.symm))
  -- That power fixes only one vertex, and `κ` commutes with it.
  obtain ⟨β, ⟨i, power⟩, eq : β.1 = _⟩ := H.generator_mem v
  have fixed : β.1 v = v := eq ▸ Perm.pow_apply_eq_self_of_apply_eq_self (B.Q.loop_apply_self v) _
  obtain ⟨ν, one, moves⟩ := exists_apply_eq_of_map_eq (κ' := κ * β * κ⁻¹) (w := κ.1 v) fixed (by simp [fixed])
    (by rw [map_mul, map_mul, map_inv, ← power, ← (Commute.zpow_self _ i).eq, mul_inv_cancel_right])
    fun one => branched (eq ▸ map_mem_pi_iff.1 (one ▸ one_mem _))
  exact ⟨v, ν⁻¹ * κ, Perm.inv_eq_iff_eq.2 moves.symm, by simp [one]⟩

variable (B) in
/-- A lift of a non-trivial power of the class fixes a vertex, if it has finite order. -/
theorem exists_vertex {ψ : Perm T.Circle} {j : ℕ} (coset : ψ * (F ^ j)⁻¹ ∈ T.pi) (ne : F ^ j ∉ T.pi)
    (finite : IsOfFinOrder ψ) : ∃ (v : Cusp) (κ : B.G), κ.1 v = v ∧ B.Φ κ = ψ := by
  obtain ⟨γ, -, eq⟩ := B.exists_map_eq coset
  have acts : B.Φ (γ * ⟨B.g, self_mem_overgroup⟩ ^ j) = ψ := by
    simp only [map_mul, map_pow, B.map_self, eq, inv_mul_cancel_right]
  exact acts ▸ exists_apply_eq (acts ▸ finite) fun mem =>
    ne (inv_mem_iff.1 ((T.pi.mul_mem_cancel_left (acts ▸ mem)).1 coset))

/-- Two rotations over the same class have the same centre exactly when they fix the same vertex of the surface. -/
theorem mem_centre_iff (hv : κ.1 v = v) (hw : κ'.1 w = w) (coset : B.Φ κ' * (B.Φ κ)⁻¹ ∈ T.pi) (ne : B.Φ κ' ≠ 1) :
    B.Φ κ' ∈ T.centre (B.Φ κ) ↔ B.S.puncture v = B.S.puncture w := by
  constructor
  · rintro ⟨p, hp, conj⟩
    obtain ⟨γ, hγ, rfl⟩ := B.exists_map_eq hp
    obtain ⟨ν, one, moves⟩ := exists_apply_eq_of_map_eq (κ' := γ * κ * γ⁻¹) (w := γ.1 v) hw (by simp [hv])
      (by simp [conj]) ne
    rw [← puncture_deck_apply hγ, ← moves, puncture_deck_apply (map_mem_pi_iff.1 (one ▸ one_mem _))]
  · intro same
    obtain ⟨γ, hγ, rfl⟩ := puncture_eq_iff.1 same
    let β : B.G := ⟨γ, deck_le_overgroup hγ⟩
    have hβ : B.Φ β ∈ T.pi := map_mem_pi hγ
    have := map_eq_one (κ := β⁻¹ * κ' * β * κ⁻¹) (x := κ.1 v) (map_mem_pi_iff.1 (by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hβ) (conj_mem_pi (B.mem_mod κ') hβ)) coset))
      (.trans (by simp [β, hw]) hv.symm)
    simp only [map_mul, map_inv, mul_inv_eq_one] at this
    exact ⟨_, hβ, by simp [← this, mul_assoc]⟩

end Cover

end MappingClasses.Branched
