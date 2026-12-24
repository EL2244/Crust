import Tanner.Twists.LeadingMonomial
import Tanner.Twists.Minors

/-!
# `Φ` has a nonzero sum (Lemma C.4, Steps 2 and 3)

The entries above the diagonal are coordinates on the group `Ĝ` of all unitriangular periodic matrices, and an entry
of height `l` gets the weight `l²`. Each minor is then led by its diagonal, and the diagonals of the six minors in
`Mₖ` cover every entry of height at least `5` exactly once. So `Φ` has the largest possible degree in these entries,
and its sum is nonzero on some coset of the subgroup `P` that changes only them.
-/

noncomputable section

namespace Tanner.Twists
open Finset Periodic

variable {F : Type} [Field F] {m e : ℕ} [NeZero e]

/-! ## Coordinates -/

/-- The variable `(a, l)` is the entry of height `l + 1` in the row `a`. -/
abbrev Variable (m : ℕ) := ZMod 3 × Fin m

def coordinates (g : level F m 1) (i : Variable m) : F := g.1.val.entry i.1 (i.2 + 1)

def squaredHeight (i : Variable m) : ℕ := (i.2 + 1) ^ 2

theorem entry_diagonal {g : (Periodic F m)ˣ} (hg : g ∈ level F m 1) (a : ZMod 3) : g.val.entry a 0 = 1 := by
  simpa [entry_one, sub_eq_zero] using mem_level.1 hg a 0 Nat.one_pos

theorem coordinates_bijective : (coordinates : level F m 1 → _).Bijective := by
  refine ⟨fun g g' same => Subtype.ext (Units.ext (Periodic.ext fun a n hn => ?_)), fun c => ?_⟩
  · cases n with
    | zero => rw [entry_diagonal g.2, entry_diagonal g'.2]
    | succ l => exact congrFun same (a, ⟨l, hn⟩)
  · let x : Periodic F m := .of m fun
      | _, 0 => 1
      | a, l + 1 => if h : l < m then c (a, ⟨l, h⟩) else 0
    have unitriangular : (x - 1).VanishesBelow 1 := fun a n hn => by
      rw [Nat.lt_one_iff.1 hn, entry_sub, entry_of m.zero_le, entry_one]
      exact sub_self 1
    obtain ⟨g, hg⟩ := unitriangular.isUnit
    refine ⟨⟨g, mem_level.2 (hg ▸ unitriangular)⟩, funext fun i => ?_⟩
    rw [coordinates, hg, entry_of i.2.2]
    exact dite_eq_left i.2.2

/-! ## The leading monomial -/

/-- The variable at the position `(a, b)` of the minor `M_{k, j + 1}`. -/
def minorVariable (k : ZMod 3) (j : ℕ) (b a : Fin (minorSize m (j + 1))) : Variable m :=
  (k - (j + 1 + a : ℕ), ⟨j + a + b, by have := height_le a b; omega⟩)

/-- The variables on the diagonals of the six minors in `Mₖ`. -/
def diagonals (m : ℕ) (k : ZMod 3) (d : Σ j : Fin 6, Fin (minorSize m (j + 1))) : Variable m :=
  minorVariable k d.1 d.2 d.2

theorem leads_minor (k : ZMod 3) (j : ℕ) :
    Leads coordinates squaredHeight (exponents fun a => minorVariable k j a a)
      fun g : level F m 1 => minor k (j + 1) g.1.val := by
  have entries (g : level F m 1) : column k (j + 1) g.1.val = fun b a => coordinates g (minorVariable k j b a) := by
    ext b a
    exact congrArg (g.1.val.entry _) (by show _ = j + a + b + 1; omega)
  simp only [minor, entries]
  refine leads_det _ fun b a ne => ?_
  have : (0 : ℤ) < ((b : ℕ) - (a : ℕ)) ^ 2 := sq_pos_iff.2 (by omega)
  simp only [squaredHeight, minorVariable]
  zify
  linarith

theorem leads_sixMinors (k : ZMod 3) :
    Leads coordinates squaredHeight (exponents (diagonals m k)) fun g : level F m 1 => sixMinors k g.1.val := by
  convert Leads.prod (fun j : Fin 6 => leads_minor (F := F) (m := m) k j) univ using 1
  · ext i; simp only [exponents, Fintype.sum_sigma, Finset.sum_apply]; rfl
  · ext g; simp only [sixMinors, Finset.prod_apply]

/-- The six diagonals contain no variable twice, -/
theorem diagonals_injective (k : ZMod 3) : (diagonals m k).Injective := by
  rintro ⟨j, a⟩ ⟨j', a'⟩ h
  simp only [diagonals, minorVariable, Prod.mk.injEq, sub_right_inj, ZMod.natCast_eq_natCast_iff', Fin.mk.injEq] at h
  obtain rfl : j = j' := Fin.ext (by omega)
  obtain rfl : a = a' := Fin.ext (by omega)
  rfl

/-- and they contain every variable of height at least `5`. -/
theorem exists_diagonals_eq (k : ZMod 3) {i : Variable m} (high : 4 ≤ i.2.val) : ∃ d, diagonals m k d = i := by
  have := (k - i.1).val_lt
  -- The last three positions at which a diagonal can have this height lie in three different rows.
  obtain ⟨j, a, hj, height, row⟩ : ∃ j a : ℕ, j < 6 ∧ j + a + a = i.2 ∧ (j + 1 + a) % 3 = (k - i.1).val % 3 :=
    let t := ((k - i.1).val + 2 * (i.2 - i.2 / 2 + 1)) % 3
    ⟨i.2 % 2 + 2 * t, i.2 / 2 - t, by omega⟩
  refine ⟨⟨⟨j, hj⟩, a, by simp only [minorSize]; omega⟩, Prod.ext ?_ (Fin.ext height)⟩
  show k - (j + 1 + a : ℕ) = i.1
  rw [(ZMod.natCast_eq_natCast_iff' ..).2 row, ZMod.natCast_zmod_val, sub_sub_cancel]

theorem sum_digits : ∑ y : ZMod e, 2 ^ y.val = 2 ^ e - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  exact (Fin.sum_univ_eq_sum_range (2 ^ ·) (n + 1)).trans ((Nat.geomSum_eq le_rfl _).trans (Nat.div_one _))

/-- **The leading monomial of `Φ`** has the exponent `q - 1` in every entry of height at least `5`, and no larger
one. -/
theorem leads_Φ (J : ZMod e → ZMod 3) : ∃ E, (Leads coordinates squaredHeight E fun g : level F m 1 => Φ J g.1.val) ∧
    (∀ i, E i ≤ 2 ^ e - 1) ∧ ∀ i : Variable m, 4 ≤ i.2.val → E i = 2 ^ e - 1 := by
  have count (k i) : exponents (diagonals m k) i = #{d | diagonals m k d = i} := (card_filter ..).symm
  have atMost (k i) : exponents (diagonals m k) i ≤ 1 := count k i ▸ card_le_one.2 fun d hd d' hd' =>
    diagonals_injective k ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm)
  have exactly (k) {i : Variable m} (high : 4 ≤ i.2.val) : exponents (diagonals m k) i = 1 :=
    (atMost k i).antisymm (count k i ▸ card_pos.2 ((exists_diagonals_eq k high).imp fun _ hd => by simpa using hd))
  refine ⟨∑ y, 2 ^ y.val • exponents (diagonals m (J y)), ?_, fun i => ?_, fun i high => ?_⟩
  · convert Leads.prod (fun y => (leads_sixMinors (F := F) (m := m) (J y)).pow (2 ^ y.val)) univ using 1
    ext g; simp only [Φ, Finset.prod_apply, Pi.pow_apply]
  · rw [← sum_digits, Finset.sum_apply]
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (Nat.zero_le _) (atMost (J y) i)
  · simp only [Finset.sum_apply, Pi.smul_apply, exactly _ high, smul_eq_mul, mul_one, sum_digits]

/-! ## The sum -/

/-- A sum over a group is zero if it is zero on every left coset of a subgroup. -/
theorem sum_eq_zero_of_cosets {Γ P : Type} [Group Γ] [Fintype Γ] [Group P] [Fintype P] {ι : P →* Γ}
    (hι : Function.Injective ι) {f : Γ → F} (h : ∀ g, ∑ p, f (g * ι p) = 0) : ∑ g, f g = 0 := by
  classical
  have := Fintype.ofFinite (Γ ⧸ ι.range)
  rw [← sum_fiberwise univ (QuotientGroup.mk : Γ → Γ ⧸ ι.range) f]
  refine sum_eq_zero fun coset _ => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective coset
  refine Eq.trans (.symm ?_) (h g)
  refine sum_bij (fun p _ => g * ι p) (fun p _ => ?_) (fun _ _ _ _ h => hι (mul_left_cancel h)) (fun g' hg' => ?_)
    fun _ _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, QuotientGroup.eq.2 ⟨p⁻¹, by simp⟩⟩
  · obtain ⟨p, hp⟩ := QuotientGroup.eq.1 (mem_filter.1 hg').2
    exact ⟨p⁻¹, mem_univ _, by simp [hp]⟩

variable (F m) in
/-- The subgroup `P` of the elements of `G` whose twelve entries of heights `1, 2, 3, 4` vanish. -/
def deep : Subgroup (group F m) := (level F m 5).comap (group F m).subtype

instance [Finite F] : Fintype (deep F m) := Fintype.ofFinite _

/-- **`Φ` has a nonzero sum over some coset of `P`.** -/
theorem exists_sum_Φ_ne_zero [Fintype F] (hF : Fintype.card F = 2 ^ e) (J : ZMod e → ZMod 3) :
    ∃ x : Periodic F m, ∑ p : deep F m, Φ J (x * mat p.1) ≠ 0 := by
  have := Fintype.ofFinite (level F m 1)
  obtain ⟨E, leads, reduced, full⟩ := leads_Φ (F := F) (m := m) J
  rw [← hF] at reduced full
  let ι := (Subgroup.inclusion group_le_level).comp (deep F m).subtype
  -- The monomial ψ that fills up the exponents involves only the twelve low entries, which P does not change.
  let ψ : level F m 1 → F := monomial coordinates fun i => Fintype.card F - 1 - E i
  have invariant (g p) : ψ (g * ι p) = ψ g := prod_congr rfl fun i _ => by
    rcases Nat.lt_or_ge i.2 4 with low | high
    · have same := (g.1.val.vanishesBelow_zero.mul (mem_level.1 p.2)) i.1 (i.2 + 1) (by omega)
      rw [mul_sub, mul_one, entry_sub, sub_eq_zero] at same
      exact congrArg (· ^ _) same
    · simp [full i high]
  by_contra! zero
  refine leads.sum_ne_zero coordinates_bijective reduced (sum_eq_zero_of_cosets (ι := ι)
    ((Subgroup.inclusion_injective group_le_level).comp Subtype.val_injective) fun g => ?_)
  show ∑ p, ψ (g * ι p) * Φ J (g.1.val * mat p.1) = 0
  simp only [invariant, ← mul_sum, zero, mul_zero]

/-- `P` has index at most `q ^ 12`, as the twelve low entries of an element determine its coset. -/
theorem card_group_le [Fintype F] : Fintype.card (group F m) ≤ Fintype.card F ^ 12 * Fintype.card (deep F m) := by
  let low (g : group F m) (i : ZMod 3 × Fin 4) : F := (mat g).entry i.1 (i.2 + 1)
  have coset {g g'} (h : low g = low g') : g⁻¹ * g' ∈ deep F m := by
    have close : (mat g' - mat g).VanishesBelow 5 := fun a n hn => by
      rw [entry_sub, sub_eq_zero]
      cases n with
      | zero => exact (entry_diagonal (group_le_level g'.2) a).trans (entry_diagonal (group_le_level g.2) a).symm
      | succ l => exact congrFun h.symm (a, ⟨l, by omega⟩)
    have := (mat g⁻¹).vanishesBelow_zero.mul close
    rwa [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
  let split (g : group F m) : _ × deep F m := (low g, ⟨_, coset (Function.invFun_eq (f := low) ⟨g, rfl⟩)⟩)
  have injective : split.Injective := fun g g' h => by
    obtain ⟨same, rest⟩ := Prod.ext_iff.1 h
    simpa only [split, show low g = low g' from same, mul_right_inj] using congrArg Subtype.val rest
  simpa using Fintype.card_le_of_injective split injective

end Tanner.Twists
