import EKEX.Geometry.Forgetting
import EKEX.Geometry.Minors

/-! # Resampling: one code stands for all

Apply a uniform isometry to a few coordinates of a code, and reduce `D` pairs of them. The mean of a function of the result
hardly depends on the code with which we started: its variance is about `p ^ (-D)` times that of the function.

The reason is seen on the other coordinates. Up to an isometry of the few, a code is determined by its parity checks on the
others. The reduced code has `D` more of these, and averaging forgets them. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I J : Type} [Fintype I] [Fintype J] {H D j : ℕ} {W L E X Y : Code p I} {g s : Isom p I}

/-- The codewords that are orthogonal to `L`, together with `L`. Reducing at `L` sees only this much of the code. -/
def absorb (L Y : Code p I) : Code p I := Y ⊓ L.dual ⊔ L

theorem absorb_smul (a : Fixes L g) (Y : Code p I) : absorb L (g • Y) = g • absorb L Y := by
  rw [absorb, absorb, smul_sup, smul_inf, smul_dual, a.smul_of_le le_rfl]

theorem hull_sup_eq (o : X ≤ X.dual) (k : E ⊓ X.dual ≤ X) : hull (X ⊔ E) = X ⊓ E.dual := by
  rw [hull, dual_sup, ← inf_assoc, sup_inf_assoc_of_le _ o, sup_eq_left.2 k]

/-- Up to an isometry within `E`, a code `X` is determined by `X ⊔ E`. -/
theorem average_eq_of_sup (o : X ≤ X.dual) (k : E ⊓ X.dual ≤ X) (a : Fixes E g) (b : Fixes E s) (e : s • (X ⊔ E) = X ⊔ E)
    (φ : Code p I → ℝ) : average E.dual φ ((g * s) • X) = average E.dual φ (g • X) := by
  obtain ⟨r, c, same⟩ := witt_code (W := E.dual) (X := X) (X' := s • X) ⟨o, rfl⟩ (selfOrthogonal_smul.2 ⟨o, rfl⟩)
    (by rw [dual_dual, ← e, smul_sup, b.smul_of_le le_rfl]) (by
      rw [← hull_sup_eq o k, ← e, hull, ← smul_dual, ← smul_inf, ← hull, hull_sup_eq o k, smul_inf, smul_dual,
        b.smul_of_le le_rfl])
  have c := c.conj g
  rw [smul_dual, a.smul_of_le le_rfl] at c
  rw [← invariant_average _ φ _ c (g • X)]; simp only [mul_smul, inv_smul_smul, same]

theorem dual_absorb_sup (le : L ≤ W) (Y : Code p I) : dual (absorb L Y ⊔ W) = (Y.dual ⊔ L) ⊓ W.dual := by
  rw [absorb, sup_assoc, sup_eq_right.2 le, dual_sup, dual_inf, dual_dual]

/-- The parity checks outside `W`, before and after the reduction. -/
theorem forgets_checks (flat : hull W = ⊥) (le : L ≤ W) (l : SelfOrthogonal D L) (y : SelfOrthogonal H Y) (d : Detects Y W)
    (two : 2 ≤ j) (size : W.dim = j + 2 * D) (large : W.dim + 5 ≤ H) :
    Forgets W (dual (Y ⊔ W)) (dual (absorb L Y ⊔ W)) j D := by
  have meet {X : Code p I} (sub : X ≤ Y) : dim (X ⊔ W) = X.dim + W.dim := by
    rw [← dim_sup, show X ⊓ W = ⊥ from bot_unique fun x m => (Submodule.mem_bot _).2 (detects_iff.1 d x m.2 (y.1 (sub m.1))),
      dim_bot, add_zero]
  have checks : (hull (dual (Y ⊔ W))).dim + W.dim = H := by
    rw [hull, dual_dual, inf_comm, ← hull, hull_sup_eq y.1 (le_of_eq_of_le d bot_le), d.dim_inf, y.2]
  have := meet le_rfl; have := dim_add_dim_dual (Y ⊔ W); have := y.2
  refine ⟨dual_le_dual le_sup_right, (disjoint_iff.2 flat).mono_right (dual_le_dual le_sup_right), ?_, fun x m => ?_, ?_, two,
    ?_, by omega⟩
  · rw [dual_absorb_sup le, dual_sup]; exact inf_le_inf_right _ le_sup_left
  · rw [dual_absorb_sup le] at m
    obtain ⟨c, mc, a, ma, rfl⟩ := Submodule.mem_sup.1 m.1
    obtain ⟨u, mu, z, mz, rfl⟩ := Submodule.mem_sup.1 (d.sup_dual.ge (Submodule.mem_top (x := a)))
    rw [dual_dual, dual_sup, ← add_assoc]
    refine Submodule.add_mem_sup
      (Submodule.mem_inf.2 ⟨add_mem mc (y.1 mu), (W.dual.add_mem_iff_left mz).1 (by rw [add_assoc]; exact m.2)⟩) ?_
    exact (Submodule.add_mem_iff_right _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_inf.2 ⟨mu, (L.dual.add_mem_iff_left (dual_le_dual le mz)).1 (l.1 ma)⟩)))).1 (Submodule.mem_sup_right (le ma))
  · rw [absorb, sup_assoc, sup_eq_right.2 le]
    have := meet (inf_le_left : Y ⊓ L.dual ≤ Y); have := dim_add_dim_dual (Y ⊓ L.dual ⊔ W)
    have := (d.mono le).dim_inf; have := l.2
    omega
  · have r := room_add (W ⊔ dual (Y ⊔ W))
    rw [hull_sup (le_dual_comm.1 (dual_le_dual le_sup_right)), flat, bot_sup_eq] at r
    have := dim_sup W (dual (Y ⊔ W))
    omega

/-- The bound among the codes that take all values on `W`. They form one orbit of the isometries of the other coordinates. -/
theorem variance_average_absorb (flat : hull W = ⊥) (le : L ≤ W) (l : SelfOrthogonal D L) (y : SelfOrthogonal H Y)
    (d : Detects Y W) (two : 2 ≤ j) (size : W.dim = j + 2 * D) (large : W.dim + 5 ≤ H) {F : Code p I → ℝ}
    (reads : ∀ Y, F (absorb L Y) = F Y) :
    (uniformOn fun Y => SelfOrthogonal H Y ∧ Detects Y W).variance (average W.dual F) ≤
      forgetting p j D * (uniformOn fun Y => SelfOrthogonal H Y ∧ Detects Y W).variance F := by
  have orbit : ((fixing W).map fun g => g • Y) = uniformOn fun Y => SelfOrthogonal H Y ∧ Detects Y W :=
    fixing_orbit fun _ => ⟨fun k => witt_of_detects y k.1 d k.2, fun ⟨_, a, e⟩ => e ▸ ⟨selfOrthogonal_smul.2 y, d.smul a⟩⟩
  have stable : Stable W.dual (uniformOn fun Y => SelfOrthogonal H Y ∧ Detects Y W) := fun g a =>
    ex_uniformOn_equiv ⟨Y, y, d⟩ (MulAction.toPerm g) fun X =>
      and_congr selfOrthogonal_smul <| by
        rw [Detects, Detects, ← smul_left_cancel_iff g (x := W ⊓ X.dual), smul_inf, smul_dual,
          a.smul_of_dual_le (dual_dual W).le, a.smul_of_le bot_le]; rfl
  generalize (uniformOn fun Y => SelfOrthogonal H Y ∧ Detects Y W) = ν at *
  let E : Code p I := W ⊓ L.dual
  have finer : W.dual ≤ E.dual := dual_le_dual inf_le_left
  have reduced (Y : Code p I) : average E.dual F Y = average E.dual F (absorb L Y) := fixing_congr fun k a => by
    rw [← absorb_smul (a.mono (le_dual_comm.1 inf_le_right)), reads]
  have cut : absorb L Y ⊔ E = (absorb L Y ⊔ W) ⊓ L.dual := (sup_inf_assoc_of_le _ (sup_le inf_le_right l.1)).symm
  have b := (forgets_checks flat le l y d two size large).covariance_sq_le
    (φ := fun g => average W.dual F (g • Y)) (ψ := fun g => average E.dual F (g • Y))
    (fun g s a b => average_eq_of_sup y.1 (le_of_eq_of_le d bot_le) a (b.mono le_sup_left)
      ((b.mono le_sup_right).smul_of_dual_le (dual_dual _).le) F)
    fun g s a b e => by
      rw [reduced, reduced (g • Y), absorb_smul ((a.mul b).mono le), absorb_smul (a.mono le)]
      refine average_eq_of_sup (orth_sup (orth_mono y.1 inf_le_left) l.1 inf_le_right) (fun x m => ?_) (a.mono inf_le_left)
        (b.mono inf_le_left) ?_ F
      · have k := dual_le_dual (le_sup_left : Y ⊓ L.dual ≤ absorb L Y) m.2
        rw [dual_inf, dual_dual] at k
        obtain ⟨c, mc, a, ma, rfl⟩ := Submodule.mem_sup.1 k
        rw [detects_iff.1 d c ((W.add_mem_iff_left (le ma)).1 m.1.1) mc, zero_add]
        exact Submodule.mem_sup_right ma
      · rw [smul_dual] at e
        rw [← absorb, cut, smul_inf, dual_injective e, smul_dual, b.smul_of_le le]
  replace b : ν.covariance (average W.dual F) (average E.dual F) ^ 2 ≤
    ν.variance (average W.dual F) * (forgetting p j D * ν.variance (average E.dual F)) := orbit ▸ b
  rw [← stable.covariance_average (invariant_average _ _), average_average finer, Law.covariance_self, sq] at b
  have c := (forgetting_pos (p := p) j D).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((stable.mono finer).variance_average_le F) c)
  rcases (ν.variance_nonneg (average W.dual F)).eq_or_lt with zero | pos
  · exact zero.ge.trans (mul_nonneg c (ν.variance_nonneg _))
  · exact le_of_mul_le_mul_left b pos

theorem variance_average_le_forgetting (flat : hull W = ⊥) (le : L ≤ W) (l : SelfOrthogonal D L) (two : 2 ≤ j)
    (size : W.dim = j + 2 * D) (large : W.dim + 65 ≤ H) (d : 2 * H ≤ Fintype.card I) {F : Code p I → ℝ}
    (reads : ∀ Y, F (absorb L Y) = F Y) (bounded : ∀ Y, 0 ≤ F Y ∧ F Y ≤ 1) :
    (randomCode p I H).variance (average W.dual F) ≤ forgetting p j D * (randomCode p I H).variance F + 4 * tiny := by
  obtain ⟨Y, y, k⟩ := exists_detects d large
  have a := variance_le_of_close (close_detects d large) (average_mem (W := W.dual) bounded)
  have b := mul_le_mul_of_nonneg_left (variance_le_of_close (close_detects d large).symm bounded) (forgetting_pos (p := p) j D).le
  linarith [variance_average_absorb flat le l y k two size (by omega) reads, tiny_pos,
    mul_le_mul_of_nonneg_right (forgetting_le (p := p) j D) tiny_pos.le]

/-- **Resampling.** Let an isometry act on a set `B` of `j + 2 D` coordinates that contains `J`, and then take the minor by a
code `L` of dimension `D`. The mean of `φ` over the isometry has about `p ^ (-D)` times the variance of `φ`. -/
theorem variance_resample_le {L : Code p J} {B : Finset (J ⊕ I)} {h : ℕ} (l : SelfOrthogonal D L) (sub : ∀ a, Sum.inl a ∈ B)
    (two : 2 ≤ j) (size : #B = j + 2 * D) (dims : H + D = h + Fintype.card J) (large : #B + 65 ≤ H)
    (d : 2 * H ≤ Fintype.card J + Fintype.card I) {φ : Code p I → ℝ} (bounded : ∀ X, 0 ≤ φ X ∧ φ X ≤ 1) :
    (randomCode p (J ⊕ I) H).variance (averageOn B fun Y => φ (minor L Y)) ≤
      forgetting p j D * (randomCode p I h).variance φ + negligible := by
  let pad : (J → ZMod p) →ₗ[ZMod p] J ⊕ I → ZMod p :=
    ⟨⟨fun a => Sum.elim a 0, fun a b => by ext (j | i) <;> simp⟩, fun c a => by ext (j | i) <;> simp⟩
  have dot (a b : J → ZMod p) (x : I → ZMod p) : pad a ⬝ᵥ Sum.elim b x = a ⬝ᵥ b :=
    (sumElim_dotProduct_sumElim ..).trans (by simp)
  have a := variance_average_le_forgetting (W := space p B) (L := L.map pad) (D := D) (H := H) (F := fun Y => φ (minor L Y))
    (disjoint_space_dual B) (by rintro _ ⟨a, _, rfl⟩; exact mem_space.2 (Sum.forall.2 ⟨fun j => absurd (sub j), fun _ _ => rfl⟩))
    ⟨by rintro _ ⟨a, m, rfl⟩ _ ⟨b, k, rfl⟩; exact (dot b a 0).trans (l.1 m b k),
      (Submodule.finrank_map_of_injective (fun a b e => funext fun j => congrFun e (.inl j)) L).trans l.2⟩
    two (by rwa [dim_space]) (by rwa [dim_space]) (by simpa using d) (fun Y => congrArg φ <| by
      ext x; simp only [mem_minor]; constructor
      · rintro ⟨a, ma, m⟩
        obtain ⟨y, my, _, ⟨b, mb, rfl⟩, e⟩ := Submodule.mem_sup.1 m
        refine ⟨a - b, sub_mem ma mb, ?_⟩
        rw [show Sum.elim (a - b) x = y by rw [eq_sub_of_add_eq e]; ext (j | i) <;> simp [pad]]; exact my.1
      · rintro ⟨a, ma, m⟩
        exact ⟨a, ma, Submodule.mem_sup_left ⟨m, by rintro _ ⟨b, mb, rfl⟩; exact (dot b a x).trans (l.1 ma b mb)⟩⟩)
    fun _ => bounded _
  have few : Fintype.card J ≤ #B := card_le_card_of_injOn (s := univ) Sum.inl (fun a _ => sub a) Sum.inl_injective.injOn
  have b := mul_le_mul_of_nonneg_left (variance_le_of_close (close_minor l dims d (by omega)) bounded)
    (forgetting_pos (p := p) j D).le
  rw [Law.variance_map] at b
  have e : negligible = 2 ^ 30 * tiny := by rw [tiny]; ring
  exact a.trans (by linarith [tiny_pos, mul_le_mul_of_nonneg_right (forgetting_le (p := p) j D) tiny_pos.le])

end EKEX.Geometry
