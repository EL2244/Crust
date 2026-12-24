import RandomWiring.Depth
import RandomWiring.Algorithms.Defs
import RandomWiring.Fault.Defs
import RandomWiring.Network.Locality

/-!
# Steering the side wires

Each side wire of a gadget is a bijective function of the word that is added at its control. An attacker who has guessed
these few functions can give the side wires any values. So it can test the target on any state that it reaches without
disturbing them.
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Function Network

variable {F : Type} [Words F] {a h : ℕ}

/-- A control, `t` levels below the gadget, for each side wire. -/
structure Controls (W : Wiring a h) (t : ℕ) (U : Bottom a h) where
  control : U.sides → Position a h
  isControl : ∀ v : U.sides, W.IsControl t U.wires (control v) v

namespace Controls
variable {N : Network F a h} {W : Wiring a h} {t : ℕ} {U : Bottom a h}

theorem eq_of_below (C : Controls W t U) {v v' : U.sides} (below : W.Below t (C.control v) v') : v' = v :=
  Subtype.ext ((C.isControl v).2 v' (Finset.mem_of_mem_erase v'.2) below)

theorem control_injective (C : Controls W t U) : Injective C.control :=
  fun v _ same => C.eq_of_below (same ▸ (C.isControl v).1.below)

/-- A control of the target is below no side wire. -/
theorem _root_.RandomWiring.Wiring.IsControl.not_below_side {u : Position a h}
    (control : W.IsControl t U.wires u U.target) {v : Position a h} (side : v ∈ U.sides) : ¬W.Below t u v :=
  fun below => Finset.ne_of_mem_erase side (control.2 v (Finset.mem_of_mem_erase side) below)

/-- For each side wire and each value, the word to add at its control if the state at level `ℓ` is `s`. -/
def table (C : Controls N.W t U) (κ : RoundKeys F a h) (ℓ : ℕ) (s : State F a h) (v : U.sides) : F → F :=
  invFun fun δ => N.rounds κ ℓ t (s + Pi.single (C.control v) δ) v

/-- The difference at the controls that gives the side wires the values `Y`, according to a table. -/
def steer (C : Controls W t U) (table : U.sides → F → F) (Y : State F a h) : State F a h :=
  Function.extend C.control (fun v => table v (Y v)) 0

variable {κ : RoundKeys F a h} {ℓ : ℕ} {s s' Y : State F a h} {tb : U.sides → F → F}

theorem exists_of_steer_ne_zero (C : Controls W t U) {u : Position a h} (ne : C.steer tb Y u ≠ 0) :
    ∃ v, C.control v = u :=
  by_contra fun missed => ne (extend_apply' _ _ _ missed)

theorem steer_control (C : Controls W t U) (v : U.sides) : C.steer tb Y (C.control v) = tb v (Y v) :=
  C.control_injective.extend_apply _ _ v

/-- Steering does not affect the target. -/
theorem rounds_steer_target (C : Controls N.W t U) :
    N.rounds κ ℓ t (s + C.steer tb Y) U.target = N.rounds κ ℓ t s U.target := by
  refine rounds_congr fun u below => ?_
  suffices C.steer tb Y u = 0 by simp [this]
  by_contra ne
  obtain ⟨v, rfl⟩ := C.exists_of_steer_ne_zero ne
  exact Finset.ne_of_mem_erase v.2 ((C.isControl v).2 _ U.target_mem below).symm

/-- The table for `s` steers every state `s'` that agrees with `s` below the side wires. -/
theorem rounds_steer_side (C : Controls N.W t U) (mds : IsMDS N.M) {v : Position a h} (side : v ∈ U.sides)
    (same : ∀ u, N.W.Below t u v → s' u = s u) : N.rounds κ ℓ t (s' + C.steer (C.table κ ℓ s) Y) v = Y v := by
  refine (rounds_congr fun u below => ?_).trans
    (invFun_eq ((bijective_of_onePath mds (C.isControl ⟨v, side⟩).1 κ ℓ s).2 (Y v)))
  rw [Pi.add_apply, Pi.add_apply, same u below]
  congr 1
  by_cases own : u = C.control ⟨v, side⟩
  · rw [own, C.steer_control, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne own]
    by_contra ne
    obtain ⟨v', rfl⟩ := C.exists_of_steer_ne_zero ne
    exact own (congrArg _ (C.eq_of_below (v' := ⟨v, side⟩) below).symm)

end Controls

/-! ## Steered plaintexts test the target -/

variable {N : Network F a h}

/-- For fixed round keys, each round adds a constant to the depth. -/
theorem Network.hasDepth_rounds {X : Type} [Bits X] {s : X → State F a h} {e : ℕ}
    (shallow : ∀ u i, HasDepth e fun p => bit i (s p u)) (κ : RoundKeys F a h) (ℓ t : ℕ)
    (v : Position a h) (i : Idx F) :
    HasDepth (e + 2 * (a * width F) * t) fun p => bit i (N.rounds κ ℓ t (s p) v) := by
  induction t generalizing v i with
  | zero => exact shallow v i
  | succ t ih =>
    refine (HasDepth.of_bits (fun z : Fin a → F => bit i (∑ j, N.M v.2 j * N.S (z j) + κ (ℓ + t + 1) v))
      (f := fun p j => N.rounds κ ℓ t (s p) (N.W (v.1, j))) fun (b : Σ _ : Fin a, Idx F) => ih _ b.2).mono (le_of_eq ?_)
    simp only [len_pi, len_word, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- A fault does not depend on the round keys above its gadget. -/
theorem Faults.congr_low {r ℓ H μ e : ℕ} {U : Bottom a h} (faults : Faults N r ℓ H μ e U) {κ κ' : RoundKeys F a h}
    (low : ∀ i ≤ ℓ + H, κ' i = κ i) : faults.fault κ' = faults.fault κ :=
  faults.fault_congr _ _ fun w mem => by rw [low _ (faults.inner_level w mem).2.le]

/-- A bound on the depth of the ciphertexts below, as functions of the input of the formula. -/
def cipherDepth (F : Type) [Words F] (a r : ℕ) : ℕ := 4 + 2 * (a * width F) * r

/-- Let the states `s' q` at the level of the controls agree below the side wires with states `s q` for which the tables
are known. Then the plaintexts that steer them test the values that the target takes on them. -/
theorem Faults.tests {r ℓ₀ t ℓ H μ e : ℕ} {U : Bottom a h} (faults : Faults N r ℓ H μ e U) (mds : IsMDS N.M)
    (C : Controls N.W t U) (level : ℓ₀ + t = ℓ) (le : ℓ₀ ≤ r) {Q : Type} {κ : RoundKeys F a h}
    {s s' : Q → State F a h} (same : ∀ q, ∀ v ∈ U.sides, ∀ u, N.W.Below t u v → s' q u = s q u)
    {x : Q → F → Str μ → State F a h}
    (steered : ∀ q b p, N.encrypt κ ℓ₀ (x q b p) = s' q + C.steer (C.table κ ℓ₀ (s q)) ((faults.fault κ).side b p)) :
    Tests e (cipherDepth F a r) (N.encrypt κ r) (fun ψ => N.encrypt (κ + (faults.fault κ).Δ ψ) r) x
      fun q => N.rounds κ ℓ₀ t (s' q) U.target where
  shows q b p := by
    have shows := (faults.works κ).shows (x q b p) b p
    rw [encrypt_eq_rounds level, steered, C.rounds_steer_target] at shows
    exact shows fun v side => C.rounds_steer_side mds side (same q v side)
  shallow q b i := by
    -- At the level of the controls, each word depends on at most two bits of `p`.
    have start (u) (i : Idx F) : HasDepth 4 fun p : Str μ => bit i (N.encrypt κ ℓ₀ (x q b p) u) := by
      simp only [steered, Pi.add_apply]
      by_cases found : ∃ v, C.control v = u
      · obtain ⟨v, rfl⟩ := found
        obtain ⟨j, j', two⟩ := faults.two_bits κ b v
        refine (HasDepth.of_determined (e := 0) {j, j'} (f := fun j (p : Str μ) => p j)
          (fun j _ => .of_isProj (IsProj.apply j)) fun p p' agree => ?_).mono ?_
        · rw [C.steer_control, C.steer_control, two p p' (agree j (by simp)) (agree j' (by simp))]
        · grw [Finset.card_le_two]
      · simp only [Controls.steer, extend_apply' _ _ _ found]
        exact .const _
    simp only [encrypt_eq_rounds (Nat.add_sub_cancel' le)]
    exact (hasDepth_rounds start κ ℓ₀ (r - ℓ₀) i.1 i.2).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

end RandomWiring
