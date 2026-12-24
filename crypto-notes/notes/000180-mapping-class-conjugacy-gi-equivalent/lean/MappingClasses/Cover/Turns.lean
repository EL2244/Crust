import MappingClasses.Cover.Lifts

/-!
# Turning about a puncture

A lift that fixes a cusp commutes with the loop there, so it is a map of the line of all other cusps. The angle by which
it turns is its translation number on that line, and the rules for angles are those of `Circle/Translation`.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {g φ : Perm Cusp} {p x : Cusp} {θ θ' : ℚ}

theorem IsLift.isLineMap (hg : IsLift T T g) (fixed : g p = p) : IsLineMap (Ccw p) {x | x ≠ p} (T.loop p) g :=
  ⟨T.isLine_loop p, hg.preservesOrder.keepsLine fixed, mul_inv_eq_iff_eq_mul.1 (by rw [← hg.loop_apply, fixed])⟩

namespace Triangulation.Turns

theorem of_translates (hg : IsLift T T g) (fixed : g p = p) (hx : x ≠ p) (t : Translates (Ccw p) (T.loop p) g x θ) :
    T.Turns g p θ :=
  ⟨fixed, fun _ hy => (hg.isLineMap fixed).translates_of_mem hx t hy⟩

/-- If `n` steps of `g` carry some cusp exactly `k` times around `p`, then `g` turns by `k / n`. -/
theorem of_pow_apply (hg : IsLift T T g) (fixed : g p = p) (hx : x ≠ p) {n : ℕ} (pos : 0 < n) {k : ℤ}
    (eq : (g ^ n) x = (T.loop p ^ k) x) : T.Turns g p (k / n) :=
  of_translates hg fixed hx ((hg.isLineMap fixed).translates_of_pow_apply hx pos eq)

theorem unique (t : T.Turns g p θ) (t' : T.Turns g p θ') : θ = θ' :=
  let ⟨x, e⟩ := exists_farey p
  (t.translates x e.ne.symm).unique Ccw.asymm (t'.translates x e.ne.symm)

theorem zpow (t : T.Turns g p θ) (hg : IsLift T T g) (n : ℤ) : T.Turns (g ^ n) p (n * θ) :=
  ⟨Perm.zpow_apply_eq_self_of_apply_eq_self t.apply_eq n,
    fun x hx => (hg.isLineMap t.apply_eq).translates_zpow hx (t.translates x hx) n⟩

theorem pow (t : T.Turns g p θ) (n : ℕ) : T.Turns (g ^ n) p (n * θ) :=
  ⟨Perm.pow_apply_eq_self_of_apply_eq_self t.apply_eq n, fun x hx => (t.translates x hx).pow n⟩

/-- Another lift of the same class turns by a whole number of turns more. -/
theorem loop_mul (t : T.Turns g p θ) (hg : IsLift T T g) (k : ℤ) : T.Turns (T.loop p ^ k * g) p (θ + k) :=
  ⟨by simp [t.apply_eq], fun x hx => ((hg.isLineMap t.apply_eq).translates_shift_mul_iff hx k).2 (t.translates x hx)⟩

/-- The angle is invariant under conjugation. -/
theorem conj (t : T.Turns g p θ) (hφ : IsLift T T' φ) : T'.Turns (φ * g * φ⁻¹) (φ p) θ :=
  ⟨by simp [t.apply_eq], fun x hx =>
    Translates.comap (s := Set.univ) (c := (φ⁻¹ : Perm Cusp)) (t.translates _ fun eq => hx (by simp [← eq])) trivial
      (fun _ => .rfl) (fun _ => id) (by simp [hφ.loop_apply]) (by simp) fun _ _ _ _ k => by simpa using hφ.ccw k⟩

end Triangulation.Turns

end MappingClasses
