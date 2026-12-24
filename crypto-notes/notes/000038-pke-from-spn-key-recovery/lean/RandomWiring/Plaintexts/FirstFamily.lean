import RandomWiring.Plaintexts.SecondFamily

/-!
# The plaintexts for the lower gadget

Section 13.1. The values of the lower target on these plaintexts give the key words below the injection wires. The paper
varies one plaintext word below each input of an observable node. We simply vary any two words below an injection wire,
which is all that the collision argument uses.
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Network Finset

/-- For one node of the first round: one of its two injection wires, two paths from there down to the plaintext, and the
words at their ends. -/
abbrev Probe (F : Type) (a L : ℕ) : Type := (Bool × (Fin L → Fin a) × (Fin L → Fin a)) × F × F

namespace Layout
variable {F : Type} [Words F] {a h μ : ℕ} {N : Network F a h} {P : Windows} {U₁ U₂ : Bottom a h}
  {C : Controls N.W P.ℓ₁ U₁} (Y : Layout N.W P U₁ U₂ (univ.image C.control))

/-- The plaintext with the two words of a probe. -/
def probe (q : Fin h × Probe F a P.L) : State F a h :=
  let (ν, (b, ω, ω'), δ, δ') := q
  if ν ∈ Y.unusable then 0 else
    Pi.single (N.W.down (Y.injection ν b) (List.ofFn ω)) δ + Pi.single (N.W.down (Y.injection ν b) (List.ofFn ω')) δ'

/-- The values `V₁` of the lower target. -/
def lowerValues (κ : RoundKeys F a h) (q : Fin h × Probe F a P.L) : F := N.rounds κ 0 P.ℓ₁ (κ 0 + Y.probe q) U₁.target

/-- The first family `x₁` of plaintexts. -/
def firstFamily (table : U₁.sides → F → F) (fault : Fault F a h μ) (q : Fin h × Probe F a P.L) (b : F) (p : Str μ) :
    State F a h :=
  Y.probe q + C.steer table (fault.side b p)

/-- The tables that steer the lower side wires of the base plaintexts. -/
def lowerTables (κ : RoundKeys F a h) (β : BaseIndex F a P) : U₁.sides → F → F := C.table κ 0 (κ 0 + Y.raw β)

/-- The base plaintexts of the second family, steered so that the lower gadget is idle. -/
def idleBase (tables : BaseIndex F a P → U₁.sides → F → F) (fault : Fault F a h μ) (β : BaseIndex F a P) :
    State F a h :=
  Y.raw β + C.steer (tables β) fault.idle

/-- Any round keys that agree with the advice and explain the values of the lower target for the node `ν`. -/
def recoveredKeys (advice : RoundKeys F a h) (ν : Fin h) (values : Probe F a P.L → F) : RoundKeys F a h :=
  Classical.epsilon fun κ => AgreeOn Y.guessedWires κ advice ∧ ∀ q, Y.lowerValues κ (ν, q) = values q

variable {r e : ℕ} {κ κ' : RoundKeys F a h}

theorem isBase_idleBase (tables : BaseIndex F a P → U₁.sides → F → F) (fault : Fault F a h μ) :
    Y.IsBase (Y.idleBase tables fault) := fun β v free => by
  suffices C.steer (tables β) fault.idle v = 0 by simp [idleBase, this]
  by_contra ne
  obtain ⟨s, rfl⟩ := C.exists_of_steer_ne_zero ne
  exact free (mem_image_of_mem _ (mem_univ s))

/-- The first family tests the values of the lower target, whatever happens to the round keys above the lower gadget. -/
theorem firstFamily_tests (mds : IsMDS N.M) (L_pos : 0 < P.L) (faults : Faults N r P.ℓ₁ P.H₁ μ e U₁)
    (low : ∀ i ≤ P.ℓ₁ + P.H₁, κ' i = κ i) :
    Tests e (cipherDepth F a r) (N.encrypt κ' r) (fun ψ => N.encrypt (κ' + (faults.fault κ).Δ ψ) r)
      (Y.firstFamily (C.table κ 0 (κ 0)) (faults.fault κ)) (Y.lowerValues κ) := by
  have same_fault := faults.congr_low low
  have same_rounds (s) : N.rounds κ' 0 P.ℓ₁ s = N.rounds κ 0 P.ℓ₁ s := rounds_congr_keys fun i le => low i (by omega)
  have tests := faults.tests (ℓ₀ := 0) (κ := κ') mds C (zero_add _) (Nat.zero_le _) (s := fun _ => κ 0)
    (s' := fun q => κ 0 + Y.probe q) (x := Y.firstFamily (C.table κ 0 (κ 0)) (faults.fault κ)) ?_ ?_
  · simp only [same_fault, same_rounds] at tests
    exact tests
  · rintro ⟨ν, ⟨b, ω, ω'⟩, δ, δ'⟩ v side u below
    obtain unusable | usable := em (ν ∈ Y.unusable)
    · simp [probe, unusable]
    have misses (ω : Fin P.L → Fin a) : u ≠ N.W.down (Y.injection ν b) (List.ofFn ω) := fun same =>
      (Y.isControl_of_below L_pos usable ⟨_, List.length_ofFn, same.symm⟩).not_below_side side below
    simp [probe, usable, misses]
  · intro q b p
    have same_table : C.table κ' 0 (κ 0) = C.table κ 0 (κ 0) :=
      funext fun v => by simp only [Controls.table, same_rounds]
    rw [encrypt_zero, low 0 (Nat.zero_le _), same_table, same_fault, firstFamily, add_assoc]

/-- The lower fault has no effect on the second family. -/
theorem secondFamily_idle (mds : IsMDS N.M) (L_pos : 0 < P.L) (faults : Faults N r P.ℓ₁ P.H₁ μ e U₁)
    (low : ∀ i ≤ P.ℓ₁ + P.H₁, κ' i = κ i) {μ' : ℕ} (keys : RoundKeys F a h)
    (tables : BaseIndex F a P → U₂.sides → F → F) (fault : Fault F a h μ') (q : Fin h × Query F a) (b : F) (p : Str μ')
    {ψ : Str μ → F2} (shallow : HasDepth e ψ) :
    let x := Y.secondFamily keys (Y.idleBase (Y.lowerTables κ) (faults.fault κ)) tables fault q b p
    N.encrypt (κ' + (faults.fault κ).Δ ψ) r x = N.encrypt κ' r x := by
  intro x
  have idle := (faults.works κ').idle x
  rw [faults.congr_low low] at idle
  refine idle (fun v side => ?_) ψ shallow
  rw [encrypt_eq_rounds (zero_add _), encrypt_zero, low 0 (Nat.zero_le _),
    rounds_congr_keys (κ' := κ) fun i le => low i (by omega)]
  refine (rounds_congr fun u below => ?_).trans
    (C.rounds_steer_side (s := κ 0 + Y.raw (Y.baseIndex q)) mds side fun _ _ => rfl)
  exact (congrArg (κ 0 u + ·) (Y.secondFamily_apply mds side below L_pos b p)).trans (add_assoc _ _ _).symm

/-- The values of the lower target give the key words below the injection wires. -/
theorem recoveredKeys_agree (adm : Admissible N.S N.M) (ordered : P.Ordered r) (κ : RoundKeys F a h) (ν : Fin h) :
    let κ' := Y.recoveredKeys κ ν fun q => Y.lowerValues κ (ν, q)
    AgreeOn Y.guessedWires κ' κ ∧ (ν ∉ Y.unusable → ∀ b, AgreeOn (N.W.cone P.L (Y.injection ν b)) κ' κ) := by
  intro κ'
  obtain ⟨guessed, same⟩ : AgreeOn Y.guessedWires κ' κ ∧ ∀ q, Y.lowerValues κ' (ν, q) = Y.lowerValues κ (ν, q) :=
    Classical.epsilon_spec
      (p := fun κ' => AgreeOn Y.guessedWires κ' κ ∧ ∀ q, Y.lowerValues κ' (ν, q) = Y.lowerValues κ (ν, q))
      ⟨κ, fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨guessed, fun usable b => ?_⟩
  obtain ⟨L_pos, L_le, J_le, -, -⟩ := ordered
  obtain ⟨i, stem, controls⟩ := (Y.isInjection ν usable b).2
  rw [N.W.cone_congr_column P.L (Y.injection ν b) i]
  refine agreeOn_cone_of_target (ℓ := P.ℓ₁) adm (by omega) stem (fun u below => (controls u below).1)
    fun u u' below below' => funext fun δ => ?_
  obtain ⟨ω, rfl⟩ := (below.of_same_column (w := Y.injection ν b) L_pos rfl).exists_ofFn
  obtain ⟨ω', rfl⟩ := (below'.of_same_column (w := Y.injection ν b) L_pos rfl).exists_ofFn
  simpa only [lowerValues, probe, ite_eq_right usable, response, add_assoc] using same ((b, ω, ω'), δ.1, δ.2)

theorem recoveredKeys_congr (guessed : AgreeOn Y.guessedWires κ κ') : Y.recoveredKeys κ = Y.recoveredKeys κ' := by
  have same (κ'') : AgreeOn Y.guessedWires κ'' κ ↔ AgreeOn Y.guessedWires κ'' κ' :=
    forall₂_congr fun w mem => by rw [guessed w mem]
  funext ν values
  simp only [recoveredKeys, same]

end Layout
end RandomWiring
