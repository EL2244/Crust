import Vrf.Symmetric.Keys.Proof.PlantInst
import Vrf.Qrom.Proof.Plant.Top
/-! # Plantings in a uniform primitive with one weight, and planting in a permutation -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Finset Function Equiv
open scoped ENNReal
variable {Ω U Z C ι α : Type} {V : Z → Type}

theorem tsum_ind [Finite ι] (ω : ℝ≥0∞) (P : ι → Prop) : ∑' i, ω * ind (P i) = ω * {i | P i}.ncard := by
  have := Fintype.ofFinite ι
  rw [ENNReal.tsum_mul_left, tsum_fintype, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
  simp [ind]
/-- Triples of one weight `ω`, for the indices that `ok` admits. -/
structure Simple (U Ω C : Type) where
  (ι : Type) [fin : Finite ι] (ω : ℝ) (pos : 0 ≤ ω) (ok : Ω → ι → Prop) (alt : U → Ω → ι → U) (out : U → Ω → ι → C → Prop)
attribute [instance] Simple.fin
namespace Simple
variable (S : Simple U Ω C)
def planting (names : Ω → α → Finset C) : Planting (U × Ω) α :=
  ⟨S.ι, fun u i => .ofReal S.ω * ind (S.ok u.2 i), fun u i => (S.alt u.1 u.2 i, u.2), fun u i y => ∃ c ∈ names u.2 y, S.out u.1 u.2 i c⟩
/-- At least `1 / ω` pairs of a draw and an index give `u'` and hold `c`. -/
def Reach (u' : U) (w : Ω) (c : C) : Prop := ∃ (B : Type) (_ : Fintype B) (g : B → U × S.ι), g.Injective ∧ 1 ≤ Fintype.card B * S.ω ∧
  ∀ b, S.ok w (g b).2 ∧ S.alt (g b).1 w (g b).2 = u' ∧ S.out (g b).1 w (g b).2 c
variable [Fintype U] [Nonempty U]
theorem covers (τ : PMF Ω) (names : Ω → α → Finset C) {amb : U → Ω → C → Prop} (cov : ∀ u w c, amb u w c → S.Reach u w c) :
    (S.planting names).Covers (pair (unif U) τ) fun u y => ∃ c ∈ names u.2 y, amb u.1 u.2 c := by
  rintro ⟨u', w⟩ y ⟨c, hc, a⟩
  obtain ⟨B, _, g, inj, big, ok⟩ := cov u' w c a
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (f := fun b => (((g b).1, w), (g b).2))
    (fun b b' e => inj (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2) e))) _)
  have (b : B) : pair (unif U) τ ((g b).1, w) * (S.planting names).weight ((g b).1, w) (g b).2 *
      ind ((S.planting names).altered ((g b).1, w) (g b).2 = (u', w) ∧ (S.planting names).outputs ((g b).1, w) (g b).2 y) =
      pair (unif U) τ (u', w) * .ofReal S.ω := by
    rw [ind_pos ⟨Prod.ext (ok b).2.1 rfl, c, hc, (ok b).2.2⟩]
    simp only [planting, ind_pos (ok b).1, pair_apply, PMF.uniformOfFintype_apply, mul_one]
  simp only [this]
  rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 big)
theorem hard (t : U → Table V) (τ : PMF Ω) {amb : U → Ω → C → Prop} {n : ℕ} {s : Ω → ℝ≥0∞} {ε : ℝ} (h0 : 0 ≤ ε)
    (cov : ∀ u w c, amb u w c → S.Reach u w c)
    (load : ∀ u w z, .ofReal S.ω * {i | S.ok w i ∧ t (S.alt u w i) z ≠ t u z}.ncard ≤ s w) (avg : mean τ s ≤ .ofReal ε)
    (heap : mean (pair (unif U) τ) (fun u => ⨆ c, .ofReal S.ω * {i | S.ok u.2 i ∧ S.out u.1 u.2 i c}.ncard) ≤ .ofReal (n * ε)) :
    Hard (unif U) t τ amb n s ε := fun Z' α V' tab names m few => by
  have inn (u z) : (S.planting names).load (tabs t tab) u (.inl z) ≤ s u.2 := by
    refine le_trans (le_of_eq ?_) (load u.1 u.2 z)
    rw [← tsum_ind]; simp only [Planting.load, planting, ind_and, mul_assoc]; rfl
  have off (u z) : (S.planting names).load (tabs t tab) u (.inr z) = 0 := by simp [Planting.load, planting, tabs]
  have hp : mean (pair (unif U) τ) (fun u => ⨆ y, (S.planting names).heap u y) ≤ .ofReal (n * m * ε) := by
    rw [mul_right_comm, mul_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine le_trans (mean_mono _ fun u _ => iSup_le fun y => ?_) ((mean_mul ..).le.trans (mul_le_mul_right heap _))
    calc _ ≤ ∑' i, ∑ c ∈ names u.2 y, .ofReal S.ω * ind (S.ok u.2 i ∧ S.out u.1 u.2 i c) := ENNReal.tsum_le_tsum fun i => by
            simp only [planting, ind_and, ← mul_assoc, ← mul_sum]
            exact mul_le_mul_right (ind_exists_mem_le _ _) _
      _ = ∑ c ∈ names u.2 y, ∑' i, .ofReal S.ω * ind (S.ok u.2 i ∧ S.out u.1 u.2 i c) :=
            Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ _ := by
            simp only [tsum_ind]
            refine (sum_le_card_nsmul _ _ _ fun c _ => le_iSup (fun c => ENNReal.ofReal S.ω *
              {i | S.ok u.2 i ∧ S.out u.1 u.2 i c}.ncard) c).trans ?_
            rw [nsmul_eq_mul]; exact mul_le_mul_left (Nat.cast_le.2 (few _ _)) _
  refine ⟨fun p j q d h cp => ?_, avg, S.planting names, S.covers τ names cov, inn, off, hp⟩
  have := (plant _ _ _ _ _ (tabs t tab) (S.planting names) _ p _ j q d h ε (n * m * ε) h0 (by positivity) cp (S.covers τ names cov)
    (fun u z hz => by cases z with | inl z => simp at hz | inr z => exact off u z)
    (le_trans (mean_mono _ (g' := fun u => s u.2) fun u _ => iSup_le fun
      | .inl z => inn u z | .inr z => (off u z).le.trans zero_le) (by rw [mean_pair]; simpa using avg)) hp).2.1 (n * m) (by simp)
  simpa using this
end Simple
theorem Hard.mono {μ : PMF U} {t : U → Table V} {τ : PMF Ω} {amb : U → Ω → C → Prop} {n s s' ε ε'} (h : Hard μ t τ amb n s ε)
    (hs : ∀ w, s w ≤ s' w) (avg : mean τ s' ≤ .ofReal ε') (l : ε ≤ ε') : Hard μ t τ amb n s' ε' := fun Z' α V' tab names m few => by
  obtain ⟨a, -, P, cov, inn, off, hp⟩ := h Z' α V' tab names m few
  exact ⟨fun p j q d h cp => (a p j q d h cp).trans (mul_le_mul_of_nonneg_left l (sq_nonneg _)), avg, P, cov,
    fun u z => (inn u z).trans (hs _), off, hp.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩
/-- Commitments of another form, read through the side draw. -/
theorem Hard.comap {C' : Type} {μ : PMF U} {t : U → Table V} {τ : PMF Ω} {amb : U → Ω → C → Prop} {n s ε} (h : Hard μ t τ amb n s ε)
    {amb' : U → Ω → C' → Prop} (f : Ω → C' → C) (e : ∀ u w c, amb' u w c ↔ amb u w (f w c)) : Hard μ t τ amb' n s ε :=
  fun Z' α V' tab names m few => by
    have := h Z' α V' tab (fun w y => (names w y).image (f w)) m fun w y => card_image_le.trans (few w y)
    simpa only [mem_image, exists_exists_and_eq_and, ← e] using this

/-! ## Permutations -/
variable {X κ : Type}
/-- Plants `x ↦ y`. -/
def plantAt (π : Perm X) (x y : X) : Perm X := swap (π x) y * π
@[simp] theorem plantAt_self (π : Perm X) (x y) : plantAt π x y x = y := by simp [plantAt]
theorem plantAt_ne {π : Perm X} {x y z} (h : plantAt π x y z ≠ π z) : z = x ∨ π z = y := by
  by_contra c
  exact h (swap_apply_of_ne_of_ne (fun e => c (.inl (π.injective e))) fun e => c (.inr e))
theorem plantAt_other {π : Perm X} {x y z} (h : z ≠ x) (h' : π z ≠ y) : plantAt π x y z = π z :=
  by_contra fun c => (plantAt_ne c).elim h h'
theorem plantAt_back (π : Perm X) (x y) : plantAt (plantAt π x y) x (π x) = π := by
  rw [plantAt, plantAt_self, plantAt, ← mul_assoc, swap_comm, swap_mul_self, one_mul]
theorem plantAt_back' {π : Perm X} {x v} (h : π x = v) (y) : plantAt (plantAt π x y) x v = π := h ▸ plantAt_back π x y
/-- The input of the pair that a call reads. -/
def src (π : Perm X) (z : Bool × X) : X := if z.1 then z.2 else π.symm z.2
theorem both_ne {π π' : Perm X} {z} (h : both π' z ≠ both π z) : π' (src π z) ≠ π (src π z) := fun e => h <| by
  rcases z with ⟨_ | _, v⟩
  · simp only [src, both, Bool.false_eq_true, if_false, apply_symm_apply] at *; exact (symm_apply_eq _).2 e.symm
  · exact e
variable [Fintype X]
theorem perm_le [Fintype ι] {x : ι → X} (hx : x.Injective) (y : ι → X) :
    mean (unif (Perm X)) (fun π => ind (∀ j, π (x j) = y j)) ≤ .ofReal (1 / (Fintype.card X).descFactorial (Fintype.card ι)) := by
  by_cases hy : y.Injective
  · have := Ideal.perm_count (univ.image fun j => (x j, y j))
      (by rintro _ h _ h' e; obtain ⟨a, -, rfl⟩ := mem_image.1 h; obtain ⟨b, -, rfl⟩ := mem_image.1 h'; rw [hx e])
      (by rintro _ h _ h' e; obtain ⟨a, -, rfl⟩ := mem_image.1 h; obtain ⟨b, -, rfl⟩ := mem_image.1 h'; rw [hy e])
    rw [card_image_of_injective _ fun a b e => hx (congrArg Prod.fst e), card_univ] at this
    have pos := Nat.descFactorial_pos.2 (Fintype.card_le_of_injective x hx)
    rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 pos), ENNReal.ofReal_natCast, ← this]
    simp only [forall_mem_image, mem_univ, forall_const]; convert le_rfl
  · rw [(mean_ind_eq_zero _ _).2 fun π _ w => hy fun a b e => hx (π.injective (by rw [w, w, e]))]; exact zero_le
/-- Entries under different cipher keys `a i`, at different inputs under each. -/
theorem entries_le {J : Type} [Fintype κ] [Fintype ι] [Fintype J] {a : ι → κ} (ha : a.Injective) {x : ι → J → X}
    (hx : ∀ i, (x i).Injective) (y : ι → J → X) : mass (ciphers κ X) {E | ∀ i j, E (a i) (x i j) = y i j} ≤
      (1 / (Fintype.card X).descFactorial (Fintype.card J)) ^ Fintype.card ι := by
  rw [mass_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_pow (by positivity)]
  exact places_le ha (fun i (π : Perm X) => ∀ j, π (x i j) = y i j) fun i => perm_le (hx i) (y i)
end Vrf.Symmetric.Keys
