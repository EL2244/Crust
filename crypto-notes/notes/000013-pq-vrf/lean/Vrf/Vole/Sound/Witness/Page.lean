import Vrf.Vole.Sound.Figures
/-! # Two more instances: section 1 as written, and the slim proof at degree 2 -/
noncomputable section
namespace Vrf.Vole.Real
open Classical Common Gadget Fintype Polynomial Vrf.Math
variable {K W : Type} [Field K] [Fintype W] (w₀ : W)

/-- All constraints go into the degree check. -/
@[reducible] def high : Rel K W Empty := plain (St := K) (NQ := Empty) (NH := Option W) (fun _ k => k.elim)
  fun s k x => k.elim (x w₀ ^ 9 - s) fun k => x k ^ 2 - x k
theorem high_graded : (high (K := K) w₀).Graded 9 := ⟨fun _ _ k => k.elim, fun s m l k => by
  rcases k with _ | k
  · exact (graded w₀).high s m l ()
  · exact fun w v => ((graded w₀).quad s m k w v).imp fun _ h => ⟨h.1.trans (by norm_num), h.2⟩⟩
theorem high_flat : (high (K := K) w₀).Flat := plain_flat _ _
/-- The statement enters the first digest, and the salt has 128 bits. -/
@[reducible] def first : Whole :=
  { whole with z := ⟨Bits (Fin 128), Unit, Long, Unit, 2 ^ 32, 1, 2 ^ 11, false, true⟩, co := .derived (), R := high (.inr 0), sa := .hashed }
theorem first_extracts : (first.system (Outer.fixed (S := first.S) _ ((), fun _ _ => ()))).Extracts Pt.law
    fun q n m => let N : ℝ := q + (n + m) * nv first.S first.R; N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256 := fun G α RG E X q n m f => by
  have := theorem1 first 121 11 (page (by decide) _ rfl rfl (card_bits 256).ge) (by decide) (.inl rfl) (card_bits _).ge
    (high_graded _) fun _ _ _ _ _ h i => sub_eq_zero.1 (h (some i))
  exact (this.2.1 (high_flat _) _ G α RG E X q n m f).trans_eq (this.2.2 (by norm_num) (by decide) _ (by positivity))

/-- All constraints are quadratic: bits with w₀ = s. -/
@[reducible] def low : Rel K W Empty := plain (St := K) (NQ := Option W) (NH := Empty)
  (fun s k x => k.elim (x w₀ - s) fun k => x k ^ 2 - x k) fun _ k => k.elim
theorem low_graded : (low (K := K) w₀).Graded 1 := ⟨fun (s : K) m k => by
  rcases k with _ | k
  · exact fun w v => ⟨C (w (.inl w₀)) + C (v (.inl w₀)) * X - C s, by compute_degree!,
      fun t => by show (_ + t * _) - s = _; simp [mul_comm t]⟩
  · exact (graded w₀).quad s m k, fun _ _ _ k => k.elim⟩
@[reducible] def two : LeanForm := { lean 136 with dm := 0, z := sizes (2 ^ 48 / 2) 64, co := .derived (), R := low (.inl 0), sa := .hashed }
theorem two_sound : two.SoundAt :=
  (theorem2 two 112 (page (by decide) _ rfl rfl (card_bits 256).ge) (grinds _ _ (by norm_num) rfl rfl) (.inr room) (card_fin _)
    (low_graded _)).2 (9, 112, 17) (by decide +kernel) ⟨rfl, card_bits _, by decide⟩
end Vrf.Vole.Real
