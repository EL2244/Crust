import NearLinearGoldreich.Identity.Lengths
import NearLinearGoldreich.Identity.Digest
import NearLinearGoldreich.Identity.Coefficients

/-! # Using the tools on fresh blocks

Every use of a tool needs blocks on which nothing depends yet. We take them from left to right. `Early t t' g` says
that g reads only the first t short blocks and the first t' long blocks. This file restates Lemmas 13.2 and 13.4 for the
next few blocks of a row, which is what the paper calls substitution. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {A α : Type} {L : Layout} {t t' s s' m m' Q D Λ : ℕ} {ω ω' : A × L.Row}

/-- The address, the first t short blocks and the first t' long blocks. -/
def upTo (t t' : ℕ) (ω : A × L.Row) : A × ({i : Fin L.T // i.1 < t} → V L.f) × ({i : Fin L.T' // i.1 < t'} → V L.f') :=
  (ω.1, fun i => ω.2.1 i.1, fun i => ω.2.2 i.1)

def Early (t t' : ℕ) (g : A × L.Row → α) : Prop := g.FactorsThrough (upTo t t')

theorem upTo_eq : upTo t t' ω = upTo t t' ω' ↔
    ω.1 = ω'.1 ∧ (∀ i : Fin L.T, i.1 < t → ω.2.1 i = ω'.2.1 i) ∧ ∀ i : Fin L.T', i.1 < t' → ω.2.2 i = ω'.2.2 i := by
  simp only [upTo, Prod.mk.injEq, funext_iff (α := Subtype _), Subtype.forall]

theorem Early.mono {g : A × L.Row → α} (h : Early t t' g) (le : t ≤ s) (le' : t' ≤ s') : Early s s' g := fun _ _ e =>
  have e := upTo_eq.1 e
  h (upTo_eq.2 ⟨e.1, fun i hi => e.2.1 i (by omega), fun i hi => e.2.2 i (by omega)⟩)

/-- The entries of a tuple from t on, renamed by κ, and the other entries. -/
theorem exists_fresh (κ β : Type) [Fintype κ] {T : ℕ} (room : t + Fintype.card κ ≤ s) (le : s ≤ T) :
    ∃ (e : κ → Fin T) (O : Type) (other : (Fin T → β) → O), (∀ k, t ≤ (e k).1 ∧ (e k).1 < s) ∧
      (∀ y y', (fun k => y (e k)) = (fun k => y' (e k)) → other y = other y' → y = y') ∧
      ∀ k y y', (∀ i, i ≠ e k → y i = y' i) → other y = other y' ∧ ∀ j, j ≠ k → y (e j) = y' (e j) := by
  let n := Fintype.equivFin κ
  let e (k : κ) : Fin T := ⟨t + n k, by have := (n k).2; omega⟩
  refine ⟨e, {i // ∀ k, i ≠ e k} → β, fun y i => y i.1, fun k => ⟨Nat.le_add_right .., show t + (n k).1 < s by have := (n k).2; omega⟩,
    fun y y' h h' => funext fun i => ?_, fun k y y' h => ⟨funext fun i => h i.1 (i.2 k), fun j hj => h _ fun eq => hj ?_⟩⟩
  · by_cases hi : ∃ k, i = e k
    · obtain ⟨k, rfl⟩ := hi
      exact congrFun h k
    · exact congrFun h' ⟨i, fun k eq => hi ⟨k, eq⟩⟩
  · exact n.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))

/-- A team of fresh short blocks. Each has a player who knows everything early and all the other blocks. -/
theorem exists_short_team (A κ : Type) [Fintype κ] (t' : ℕ) (room : t + Fintype.card κ ≤ s) (le : s ≤ L.T) :
    ∃ (team : L.Row → κ → V L.f) (O : Type) (other : L.Row → O), (Early s t' fun ω : A × L.Row => team ω.2) ∧
      (∀ y y', team y = team y' → other y = other y' → y = y') ∧
      ∀ k, ∃ i, (∀ y, team y k = y.1 i) ∧ ∀ ω ω' : A × L.Row, withoutShort i ω = withoutShort i ω' →
        upTo t t' ω = upTo t t' ω' ∧ other ω.2 = other ω'.2 ∧ ∀ j, j ≠ k → team ω.2 j = team ω'.2 j := by
  obtain ⟨e, O, other, range, all, player⟩ := exists_fresh κ (V L.f) room le
  refine ⟨fun y k => y.1 (e k), _, fun y => (other y.1, y.2), fun ω ω' h => funext fun k => (upTo_eq.1 h).2.1 _ (range k).2,
    fun y y' h h' => Prod.ext (all _ _ h (Prod.mk.inj h').1) (Prod.mk.inj h').2, fun k => ⟨e k, fun _ => rfl, fun ω ω' h => ?_⟩⟩
  simp only [withoutShort, Prod.mk.injEq, update_eq_update] at h
  exact ⟨upTo_eq.2 ⟨h.1, fun i hi => h.2.1 i (by rintro rfl; have := range k; omega), fun i _ => congrFun h.2.2 i⟩,
    Prod.ext (player k _ _ h.2.1).1 h.2.2, (player k _ _ h.2.1).2⟩

/-- The same for long blocks. -/
theorem exists_long_team (A κ : Type) [Fintype κ] (t : ℕ) (room : t' + Fintype.card κ ≤ s') (le : s' ≤ L.T') :
    ∃ (team : L.Row → κ → V L.f') (O : Type) (other : L.Row → O), (Early t s' fun ω : A × L.Row => team ω.2) ∧
      (∀ y y', team y = team y' → other y = other y' → y = y') ∧ ∀ k, ∃ i, ∀ ω ω' : A × L.Row, withoutLong i ω = withoutLong i ω' →
        upTo t t' ω = upTo t t' ω' ∧ other ω.2 = other ω'.2 ∧ ∀ j, j ≠ k → team ω.2 j = team ω'.2 j := by
  obtain ⟨e, O, other, range, all, player⟩ := exists_fresh κ (V L.f') room le
  refine ⟨fun y k => y.2 (e k), _, fun y => (other y.2, y.1), fun ω ω' h => funext fun k => (upTo_eq.1 h).2.2 _ (range k).2,
    fun y y' h h' => Prod.ext (Prod.mk.inj h').2 (all _ _ h (Prod.mk.inj h').1), fun k => ⟨e k, fun ω ω' h => ?_⟩⟩
  simp only [withoutLong, Prod.mk.injEq, update_eq_update] at h
  exact ⟨upTo_eq.2 ⟨h.1, fun i _ => congrFun h.2.1 i, fun i hi => h.2.2 i (by rintro rfl; have := range k; omega)⟩,
    Prod.ext (player k _ _ h.2.2).1 h.2.1, (player k _ _ h.2.2).2⟩

/-- Any function of the address can be substituted for the address. -/
theorem lin_comp {A' : Type} {g : A × L.Row → F2} (hg : g ∈ Lin A L) (φ : A' → A) : (fun ω => g (φ ω.1, ω.2)) ∈ Lin A' L := by
  have le : Lin A L ≤ (Lin A' L).comap (LinearMap.funLeft F2 F2 fun ω : A' × L.Row => (φ ω.1, ω.2)) :=
    iSup_le fun i g hg => Submodule.mem_iSup_of_mem i fun ω ω' e => hg _ _ (congrArg (fun ω : A' × L.Row => (φ ω.1, ω.2)) e)
  exact le hg

/-! ## Terms of low degree in one block -/

/-- The sums of functions that each have degree at most D in one short block. -/
def Low (A : Type) (L : Layout) (D : ℕ) : Submodule F2 (A × L.Row → F2) :=
  ⨆ i, Via (withoutShort i) * NormalForm.Poly D (bitsOf fun ω : A × L.Row => ω.2.1 i)

/-- Each monomial in one block is known to the player of any other block. -/
theorem cyl_of_low (two : 2 ≤ L.T) (few : L.T * (L.f + 1) ^ D ≤ 2 ^ Λ) {g : A × L.Row → F2} (hg : g ∈ Low A L D) :
    (Cyl withoutShort).At Λ g := by
  let term (j : Fin L.T × (Fin D → Option (Fin L.f))) : Submodule F2 (A × L.Row → F2) :=
    (Via (withoutShort j.1)).map (LinearMap.mulRight F2 fun ω => monVal j.2 (ω.2.1 j.1))
  have le : Low A L D ≤ ⨆ j, term j := iSup_le fun i => mul_poly_le fun a ha S hS => by
    obtain ⟨T, eq⟩ := exists_monVal_eq_monom S hS
    exact Submodule.mem_iSup_of_mem (i, T) ⟨a, ha, by simp only [eq]; rfl⟩
  obtain ⟨c, hc, eq⟩ := exists_sum_of_mem_iSup (le hg)
  refine ⟨_, inferInstance, c, by simpa using few, fun j => ?_, eq⟩
  obtain ⟨a, ha, eq⟩ := hc j
  have := Fin.nontrivial_iff_two_le.2 two
  obtain ⟨i, hi⟩ := exists_ne j.1
  rw [← eq]
  refine (IsCylinder.of_player j.1 ha).mul (.of_player i fun ω ω' h => ?_)
  simp only [withoutShort, Prod.mk.injEq, update_eq_update] at h
  exact congrArg (monVal j.2) (h.2.1 _ hi.symm)

/-! ## The two digests -/

/-- **Lemma 13.2** on fresh blocks, with further arguments z and coefficients M. -/
theorem digest_on_fresh_blocks (tool : HasDigest Q L.f m m') {J : Type} [Fintype J] (room : t + Fintype.card J * Q ^ 4 ≤ s)
    (le : s ≤ L.T) {p : A × L.Row → J → V m} {z : A × L.Row → α} (hp : Early t t' p) (hz : Early t t' z) :
    ∃ ζ : L.Row → (J → V m) → V m', (Early s t' fun ω : A × L.Row => ζ ω.2) ∧ ∀ M ≤ Via (upTo t t'), ∀ a,
      M * Via (fun ω => (p ω a, z ω, ω.2)) ≤
        M * NormalForm.Poly (Q ^ 6 * L.f) (bitsOf (p · a)) * Via (fun ω => (ζ ω.2 (p ω), z ω, ω.2)) ⊔ Low A L (Q ^ 4) := by
  classical
  obtain ⟨ζ, stands⟩ := tool J
  obtain ⟨team, O, other, early, all, player⟩ := exists_short_team A (J × Fin (Q ^ 4)) (t := t) t' (by simpa using room) le
  refine ⟨fun y p => ζ p (team y), fun ω ω' h => by simp only [early h], fun M hM a => ?_⟩
  have expand := (via_le_mul (v := fun ω => (p ω a, z ω, ω.2)) (fun ω => (p ω a, team ω.2)) (fun ω => (z ω, other ω.2))
    fun ω ω' h h' => by simp only [Prod.mk.injEq] at h h' ⊢; exact ⟨h.1, h'.1, all _ _ h.2 h'.2⟩).trans
      (mul_le_mul' (stands _ p (team ·.2) a) le_rfl)
  refine (mul_le_mul' le_rfl expand).trans ?_
  rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.iSup_mul, Submodule.mul_iSup]
  refine sup_le_sup ?_ (iSup_le fun k => ?_)
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (Via.mul_le (Via.le_via (by read_off)) (Via.le_via (by read_off))))
  · obtain ⟨i, block, knows⟩ := player (a, k)
    refine le_iSup_of_le i ?_
    simp only [block]
    rw [mul_assoc, mul_left_comm, mul_comm]
    refine mul_le_mul' (Via.mul_le (hM.trans (Via.le_via fun ω ω' h => (knows ω ω' h).1)) (Via.mul_le ?_ ?_)) le_rfl
    · exact Via.le_via fun ω ω' h => Prod.ext (hp (knows ω ω' h).1) (update_eq_update.2 (knows ω ω' h).2.2)
    · exact Via.le_via fun ω ω' h => Prod.ext (hz (knows ω ω' h).1) (knows ω ω' h).2.1

/-- **Lemma 13.4** on fresh blocks, with further arguments z. -/
theorem coefficients_on_fresh_blocks {I : Type} [Fintype I] {T : ℕ} (tool : RemovesCoefficients (Fintype.card I) D T L.f' m)
    (room : t' + T ≤ s') (le : s' ≤ L.T') {p : A × L.Row → I → F2} {z : A × L.Row → α} (hp : Early t t' p) (hz : Early t t' z) :
    ∃ ζ : L.Row → (I → F2) → V m, (Early t s' fun ω : A × L.Row => ζ ω.2) ∧
      NormalForm.Poly D (bitsOf p) * Via (fun ω => (z ω, ω.2)) ≤ Via (fun ω => (ζ ω.2 (p ω), z ω, ω.2)) ⊔ Lin A L := by
  obtain ⟨ζ, stands⟩ := tool
  obtain ⟨team, O, other, early, all, player⟩ := exists_long_team A (Fin T) (t' := t') t (by simpa using room) le
  let n := Fintype.equivFin I
  refine ⟨fun y p => ζ (fun i => p (n.symm i)) (team y), fun ω ω' h => by simp only [early h], ?_⟩
  have bits : bitsOf p ≤ bitsOf fun ω i => p ω (n.symm i) := bitsOf_le fun i => by
    simpa only [Equiv.symm_apply_apply] using bit_mem_bitsOf (fun ω i => p ω (n.symm i)) (n i)
  have expand := via_le_mul (v := fun ω => (z ω, ω.2)) (fun ω => team ω.2) (fun ω => (z ω, other ω.2))
    fun ω ω' h h' => Prod.ext (Prod.mk.inj h').1 (all _ _ h (Prod.mk.inj h').2)
  refine (mul_le_mul' (Poly.mono le_rfl bits) expand).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul' (stands _ _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, Submodule.iSup_mul]
  refine sup_le_sup (Via.mul_le (Via.le_via (by read_off)) (Via.le_via (by read_off))) (iSup_le fun k => ?_)
  obtain ⟨i, knows⟩ := player k
  refine le_iSup_of_le i (Via.mul_le ?_ ?_)
  · exact Via.le_via fun ω ω' h => Prod.ext (by simp only [hp (knows ω ω' h).1]) (update_eq_update.2 (knows ω ω' h).2.2)
  · exact Via.le_via fun ω ω' h => Prod.ext (hz (knows ω ω' h).1) (knows ω ω' h).2.1

end NearLinearGoldreich.Shortening
