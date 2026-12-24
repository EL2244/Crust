import RandomWiring.Network.Locality

/-!
# Comparing two encryptions

Two general facts. A difference in two round keys acts like a difference in the states before and after the rounds
between them. And the nodes outside a given part of the network neither create a difference nor destroy one.
-/

namespace RandomWiring.Network
open Complexity Function

variable {F : Type} [Words F] {a h ℓ t : ℕ} {N : Network F a h} {κ Δ : RoundKeys F a h} {s s' : State F a h}

/-- The nodes in a set of columns have the same outputs in two runs if and only if they have the same inputs. -/
theorem outputs_agree_iff (mds : IsMDS N.M) (P : Fin h → Prop) :
    (∀ v, P v.1 → N.rounds κ ℓ (t + 1) s v = N.rounds κ ℓ (t + 1) s' v) ↔
      ∀ v, P (N.W.symm v).1 → N.rounds κ ℓ t s v = N.rounds κ ℓ t s' v := by
  refine ⟨fun outputs v mem => ?_, fun inputs v mem => ?_⟩
  · obtain ⟨⟨y, j⟩, rfl⟩ := N.W.surjective v
    rw [Equiv.symm_apply_apply] at mem
    have same : N.M.mulVec (fun j => N.S (N.rounds κ ℓ t s (N.W (y, j)))) =
        N.M.mulVec fun j => N.S (N.rounds κ ℓ t s' (N.W (y, j))) :=
      funext fun i => add_right_cancel (b := κ (ℓ + t + 1) (y, i)) (outputs (y, i) mem)
    exact N.S.injective (congrFun (mds.mulVec_injective same) j)
  · have same (j) := inputs (N.W (v.1, j)) (by rwa [Equiv.symm_apply_apply])
    simp only [rounds_succ_apply, same]

theorem rounds_eq_iff (mds : IsMDS N.M) : N.rounds κ ℓ t s = N.rounds κ ℓ t s' ↔ s = s' := by
  refine ⟨fun same => ?_, congrArg _⟩
  induction t with
  | zero => exact same
  | succ t ih =>
    exact ih (funext fun v => (outputs_agree_iff mds fun _ => True).1 (fun v _ => congrFun same v) v trivial)

/-- Let `Λ ρ y` be a set of nodes, given by their rounds and columns. Suppose that two runs differ at the start only on
wires that `Λ` reads, and agree on the wires that enter `Λ` later. Then they agree at the end on the wires that `Λ` does
not write if and only if they agree on the wires that leave `Λ` on the way. -/
theorem agree_outside_iff (mds : IsMDS N.M) (Λ : ℕ → Fin h → Prop) (start : ∀ v, ¬Λ 1 (N.W.symm v).1 → s v = s' v)
    (entering : ∀ ρ v, Λ (ρ + 2) (N.W.symm v).1 → ¬Λ (ρ + 1) v.1 → N.rounds κ ℓ (ρ + 1) s v = N.rounds κ ℓ (ρ + 1) s' v)
    (n : ℕ) : (∀ v, ¬Λ (n + 1) v.1 → N.rounds κ ℓ (n + 1) s v = N.rounds κ ℓ (n + 1) s' v) ↔
      ∀ ρ < n, ∀ v, Λ (ρ + 1) v.1 → ¬Λ (ρ + 2) (N.W.symm v).1 →
        N.rounds κ ℓ (ρ + 1) s v = N.rounds κ ℓ (ρ + 1) s' v := by
  induction n with
  | zero => exact iff_of_true ((outputs_agree_iff mds fun y => ¬Λ 1 y).2 start) (by omega)
  | succ n ih =>
    rw [outputs_agree_iff mds fun y => ¬Λ (n + 1 + 1) y, Nat.forall_lt_succ_right, ← ih]
    refine ⟨fun unread => ⟨fun v unwritten => ?_, fun v _ => unread v⟩, fun ⟨outside, leaving⟩ v unread => ?_⟩
    · exact (em _).elim (fun read => entering n v read unwritten) (unread v)
    · exact (em _).elim (fun written => leaving v written unread) (outside v)

/-! ## A difference in the round keys -/

theorem encrypt_add_keys (zero : ∀ i < ℓ, Δ i = 0) (x : State F a h) :
    N.encrypt (κ + Δ) ℓ x = N.encrypt κ ℓ x + Δ ℓ := by
  induction ℓ with
  | zero => exact (add_assoc ..).symm
  | succ ℓ ih =>
    rw [encrypt, encrypt]
    rw [ih fun i lt => zero i (by omega), zero ℓ ℓ.lt_succ_self, add_zero, Pi.add_apply, add_assoc]

theorem rounds_add_keys (zero : ∀ i, ℓ < i → i ≤ ℓ + t → Δ i = 0) (s : State F a h) :
    N.rounds (κ + Δ) ℓ t s = N.rounds κ ℓ t s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rounds, rounds, ih fun i lt le => zero i lt (by omega), Pi.add_apply, zero _ (by omega) (by omega), add_zero]

/-- A fault at the two end levels of a window changes the states just before and just after the window. -/
theorem encrypt_add_fault {H : ℕ} (pos : 0 < H) (zero : ∀ i, i ≠ ℓ → i ≠ ℓ + H → Δ i = 0) (x : State F a h) :
    N.encrypt (κ + Δ) (ℓ + H + t) x =
      N.rounds κ (ℓ + H) t (N.rounds κ ℓ H (N.encrypt κ ℓ x + Δ ℓ) + Δ (ℓ + H)) := by
  rw [encrypt_eq_rounds (ℓ := ℓ + H) (t := t) rfl, rounds_add_keys fun i _ _ => zero i (by omega) (by omega),
    encrypt_eq_rounds (ℓ := ℓ) (t := H) rfl, encrypt_add_keys fun i _ => zero i (by omega) (by omega)]
  obtain ⟨H, rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  congr 1
  rw [rounds, rounds, rounds_add_keys fun i _ _ => zero i (by omega) (by omega)]
  exact (add_assoc ..).symm

end RandomWiring.Network
