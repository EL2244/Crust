import EKEX.Run.Signs
import EKEX.Geometry.Containment

/-! # Uniform codes of any rate

Below rate ½ the parties send a uniform self-orthogonal code, and above it the dual of one. -/

noncomputable section
namespace EKEX.Run
open Matrix
variable {p : ℕ} [Modulus p] {I J : Type} [Coordinates I] [Coordinates J] {h : ℕ} {x : ℤ}

/-- A bound on each of the statistical errors in a run. -/
def slip : ℝ := 1 / 2 ^ 120

theorem slip_pos : 0 < slip := by unfold slip; positivity

theorem exists_code (le : 2 * h ≤ Fintype.card I) : ∃ X : Code p I, SelfOrthogonal h X :=
  (randomCode p I h).support_nonempty.imp fun _ => (Geometry.mem_support_randomCode le).1

theorem randomCode_restrict (e : J ≃ I) : ((randomCode p I h).map fun X => X.restrict e) = randomCode p J h :=
  Geometry.randomCode_restrict e h

/-- The dual of a uniform code almost never meets a fixed space of smaller dimension. -/
theorem pr_meets_dual (W : Code p I) (le : 2 * h ≤ Fintype.card I) (long : 1000 ≤ Fintype.card I) (small : W.dim + 24 ≤ h) :
    ((randomCode p I h).pr fun X => ¬∀ w ∈ W, w ∈ X.dual → w = 0) ≤ slip := by
  simp only [← Geometry.detects_iff]
  refine (Geometry.pr_not_detects le (by omega) W).trans ?_
  have large : (37 : ℝ) ≤ p := by exact_mod_cast Modulus.large
  have : (p : ℝ) ^ W.dim / p ^ h ≤ 1 / 37 ^ 24 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (p : ℝ) ^ W.dim * 37 ^ 24 ≤ p ^ W.dim * p ^ 24 := by gcongr
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) small
  unfold slip; linarith

/-- The code with the hull `X` whose dimension exceeds that of its dual by `x`. It is also the hull of that code. -/
def ofHull (x : ℤ) (X : Code p I) : Code p I := if x < 0 then X else X.dual

@[simp] theorem ofHull_ofHull (X : Code p I) : ofHull x (ofHull x X) = X := by
  unfold ofHull; split_ifs <;> simp

/-- A uniform code whose dimension exceeds that of its dual by `x`. -/
def codeLaw (p : ℕ) [Modulus p] (I : Type) [Coordinates I] (x : ℤ) : Law (Code p I) :=
  (randomCode p I ((Fintype.card I - x.natAbs) / 2)).map (ofHull x)

theorem codeLaw_of_nonneg (e : 2 * h + x = Fintype.card I) (nonneg : 0 ≤ x) :
    codeLaw p I x = (randomCode p I h).map LinearCode.dual := by
  rw [codeLaw, show (Fintype.card I - x.natAbs) / 2 = h by omega]
  exact Law.map_congr _ fun _ => ite_eq_right nonneg.not_gt

theorem codeLaw_of_nonpos (e : 2 * h - x = Fintype.card I) (nonpos : x ≤ 0) : codeLaw p I x = randomCode p I h := by
  rw [codeLaw, show (Fintype.card I - x.natAbs) / 2 = h by omega]
  refine (Law.map_congr_support _ fun X hX => ?_).trans (Law.map_id _)
  have so := (mem_support_uniformOn (exists_code (by omega))).1 hX
  refine ite_eq_left_iff.2 fun zero => (Submodule.eq_of_le_of_finrank_eq so.1 ?_).symm
  have := X.dim_add_dim_dual
  have := so.2
  show X.dim = X.dual.dim
  omega

theorem dual_flip (s : I → Bool) (C : Code p I) : (flip s C).dual = flip s C.dual := by
  have dot (c z : I → ZMod p) : (fun i => sign (s i) * c i) ⬝ᵥ z = c ⬝ᵥ fun i => sign (s i) * z i :=
    Finset.sum_congr rfl fun _ _ => by ring
  ext z
  exact ⟨fun h c hc => (dot c z).symm.trans (h _ (by simpa [mem_flip])), fun h c hc => by
    simpa [dot] using mem_flip.1 h _ (mem_flip.1 hc)⟩

theorem randomCode_flip (s : I → Bool) : (randomCode p I h).map (flip s) = randomCode p I h := by
  have keeps (X : Code p I) (so : SelfOrthogonal h X) : SelfOrthogonal h (flip s X) :=
    ⟨dual_flip s X ▸ Submodule.comap_mono so.1, by
      have twice : Function.Involutive (signed (p := p) (1, s)) := fun _ => by ext; simp
      rw [show flip s X = Submodule.map (signed (1, s)) X from
        Submodule.ext fun y => ⟨fun h => ⟨_, h, twice y⟩, by rintro ⟨c, hc, rfl⟩; simpa [mem_flip] using hc⟩]
      exact (Submodule.equivMapOfInjective _ twice.injective X).finrank_eq.symm.trans so.2⟩
  refine Geometry.randomCode_map_equiv ⟨flip s, flip s, fun _ => flip_flip, fun _ => flip_flip⟩ ?_
    fun X => ⟨fun so => by simpa using keeps _ so, keeps X⟩
  exact bot_unique ((Submodule.comap_mono bot_le).trans (flip_flip (s := s)).le)

theorem dual_restrict (e : J ≃ I) (C : Code p I) : (C.restrict e).dual = C.dual.restrict e := by
  have dot (c : I → ZMod p) (z : J → ZMod p) : c ∘ e ⬝ᵥ z = c ⬝ᵥ fun i => z (e.symm i) :=
    Fintype.sum_equiv e _ _ fun _ => by simp
  ext z
  rw [mem_restrict_equiv]
  exact ⟨fun h c hc => (dot c z).symm.trans (h _ ⟨c, hc, rfl⟩), by rintro h _ ⟨c, hc, rfl⟩; exact (dot c z).trans (h c hc)⟩

theorem ofHull_restrict (e : J ≃ I) (C : Code p I) : ofHull x (C.restrict e) = (ofHull x C).restrict e := by
  unfold ofHull; split_ifs; exacts [rfl, dual_restrict e C]

theorem codeLaw_restrict (e : J ≃ I) : ((codeLaw p I x).map fun C => C.restrict e) = codeLaw p J x := by
  rw [codeLaw, codeLaw, ← randomCode_restrict e, Fintype.card_congr e]
  simp only [Law.map_map, ofHull_restrict]

theorem codeLaw_flip (s : I → Bool) : (codeLaw p I x).map (flip s) = codeLaw p I x := by
  conv_rhs => rw [codeLaw, ← randomCode_flip s]
  rw [codeLaw, Law.map_map, Law.map_map]
  exact Law.map_congr _ fun X => by unfold ofHull; split_ifs; exacts [rfl, (dual_flip s X).symm]

end EKEX.Run
