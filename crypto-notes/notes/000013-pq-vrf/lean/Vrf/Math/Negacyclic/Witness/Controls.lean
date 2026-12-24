import Vrf.Math.Negacyclic.Proof.Two
/-! # The premises hold somewhere and fail somewhere -/
namespace Vrf.Math.Negacyclic
open Digest Vrf.Math.Ring Finset

/-- The same places in every row form a window, if they lie in one. -/
theorem window_grid {d w : ℕ} [NeZero d] {ρ τ : Type} {f : τ → Fin d} (hf : f.Injective) (s : Fin d) (h : ∀ t, (f t - s).val < w) :
    Window w fun p : ρ × τ => (p.1, f p.2) :=
  ⟨Function.injective_id.prodMap hf, fun _ => ⟨s, fun p _ => h p.2⟩⟩
/-- A window may wrap round, and two places at distance 128 fit no window of width 128. -/
theorem window_controls : Window 64 (fun i : Fin 64 => ((), (250 + i.castLE (by omega) : Fin 256))) ∧
    ¬ Window 128 (![((), 0), ((), 128)] : Fin 2 → Unit × Fin 256) := by
  refine ⟨⟨fun i j e => Fin.castLE_injective _ (add_left_cancel (congrArg Prod.snd e)), fun _ => ⟨250, fun i _ => by simp⟩⟩,
    fun h => ?_⟩
  obtain ⟨s, hs⟩ := h.2 ()
  have h0 := hs 0 rfl; have h1 := hs 1 rfl
  revert s; decide +kernel
/-- The zero vector is deep and reaches nothing, the vector 1 is not deep, and the ideal of 2 is not onto modulo 4. -/
theorem onto_controls : Deep 4 (0 : Fin 36 → Poly 256 ℤ) ∧ ¬ Deep 4 (1 : Fin 36 → Poly 256 ℤ) ∧
    ¬ Onto 1 (red q1 (0 : Fin 9 → Poly 256 ℤ)) ∧ ¬ Onto 1 (red 4 (2 : Fin 1 → Poly 256 ℤ)) := by
  refine ⟨fun l => by simp, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have u := (isUnit_of_dvd_one (by simpa using h 0) : IsUnit ((1 + X : Poly 256 (ZMod 2)) ^ 253)).map
      (ev (RingHom.id (ZMod 2)) 1 (by rw [one_pow]; rfl))
    rw [map_pow, map_add, map_one, ev_X, show (1 + 1 : ZMod 2) = 0 from rfl, zero_pow (by omega)] at u
    exact not_isUnit_zero u
  · obtain ⟨a, ha⟩ := h 0 1
    have := ha 0 (by simp)
    rw [sum_eq_zero (f := fun l => a l * red q1 0 l) fun l _ => (congrArg (a l * ·) (map_zero _)).trans (mul_zero _)] at this
    exact absurd (this : (0 : ZMod q1) = 1) (by decide)
  · obtain ⟨a, ha⟩ := h 0 1
    have := ha 0 (by simp)
    rw [Fintype.sum_unique, show red 4 (2 : Fin 1 → Poly 256 ℤ) default = ((2 : ℕ) : Poly 256 (ZMod 4)) from map_natCast _ 2,
      mul_comm, Poly.natCast_mul_apply, show (1 : Poly 256 (ZMod 4)) 0 = 1 from rfl] at this
    generalize a default 0 = b at this; revert b; decide
end Vrf.Math.Negacyclic
