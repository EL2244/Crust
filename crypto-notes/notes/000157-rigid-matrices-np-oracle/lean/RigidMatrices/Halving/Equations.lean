import RigidMatrices.Halving.System
import RigidMatrices.System

/-!
# What an invariant system can express

Sums, products, translates and known sparse families are terms. A system can also say that terms form codewords, and,
by a dense equation, that a term has a known value.
-/

noncomputable section

namespace RigidMatrices

variable {Γ K : Type} [Context Γ] [Field K] [Finite K] {φ : Format} {n j W V slack w v : Γ → ℕ}
  {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)}
  {t t' : ∀ γ, (ℕ → Family K (logOrder γ) (n γ) (j γ)) → Family K (logOrder γ) (n γ) (j γ)}

@[checkable] theorem KnownMatrix.listed {ν : Γ → ℕ} {G : ∀ γ, KnownMatrix (ν γ) (Fin (n γ) → K)} (hG : Accessible G)
    (hτ : Accessible fun γ => 2 ^ (ν γ / 16)) (hN : Accessible fun γ => 2 ^ ν γ) (hn : Accessible n) (few : Polylog n) :
    Listed (fun γ => ν γ / 16) fun γ => (G γ).toMatrix :=
  .of_support (S := fun γ => (G γ).rows) (fun γ u v zero => by simp [toMatrix, zero]) .two_pow hτ (by checkable)
    (by checkable) hN hn few

local notation "𝓛" => fun γ => System.language (T γ) (j γ) (W γ) (V γ) (slack γ)

/-- The verifier looks for one equation of the system that states what is wanted. -/
theorem Expressible.of_states {P : ∀ γ, (ℕ → Family K (logOrder γ) (n γ) (j γ)) → Prop}
    (states : ∀ γ, Equations K φ (logOrder γ) (n γ) (j γ) (W γ) → (ℕ → ℕ) → Prop)
    (checks : Checkable (Γ := Σ γ, System K φ (logOrder γ) (n γ) (j γ) (W γ) (V γ) × (ℕ → Fin (2 ^ logOrder γ)))
      (fun x => j x.1 + 19 * logOrder x.1 / 10) fun x => ∃ i, states x.1 (x.2.1.equations i) fun k => x.2.2 k)
    (sound : ∀ γ e names (X : ℕ → _), states γ e names → e.Hold (T γ) (fun i => X i) → P γ fun k => X (names k))
    (complete : ∀ γ y, P γ y → ∃ f : System.Fact (T γ) (j γ), (f matches .boundary _) = false ∧
      ∀ e name, e.State name f → states γ e fun k => name (y k)) : Expressible 𝓛 w v P :=
  .of_equation (fun γ s names => ∃ i, states γ (s.equations i) names) checks
    (fun γ _ names X ⟨i, h⟩ solves => sound γ _ names X h (System.Solves.equations solves i)) fun γ y p =>
    let ⟨f, light, ensures⟩ := complete γ y p
    ⟨f, (by cases f <;> exact light), fun _ name contains => contains.1.imp fun _ => ensures _ name⟩

namespace IsTerm

variable (hW : Accessible W)
include hW

theorem add (ht : IsTerm 𝓛 t) (ht' : IsTerm 𝓛 t') : IsTerm 𝓛 fun γ y => t γ y + t' γ y :=
  operation (fun _ x y => x + y) ht ht' fun a b c =>
    .of_states (fun _ e names => e.sum 0 = names a ∧ e.sum 1 = names b ∧ e.sum 2 = names c) (by checkable)
      (fun _ _ _ _ states holds => by simpa only [states.1, states.2.1, states.2.2] using holds.sum.symm)
      fun _ y same => ⟨.sum (y a) (y b), rfl, fun _ _ states => by simpa only [same, Equations.State] using states⟩

theorem mul (ht : IsTerm 𝓛 t) (ht' : IsTerm 𝓛 t') : IsTerm 𝓛 fun γ y => t γ y * t' γ y :=
  operation (fun _ x y => x * y) ht ht' fun a b c =>
    .of_states (fun _ e names => e.product 0 = names a ∧ e.product 1 = names b ∧ e.product 2 = names c) (by checkable)
      (fun _ _ _ _ states holds => by simpa only [states.1, states.2.1, states.2.2] using holds.product.symm)
      fun _ y same =>
        ⟨.product (y a) (y b), rfl, fun _ _ states => by simpa only [same, Equations.State] using states⟩

theorem mul_apply (ht : IsTerm 𝓛 t) (ht' : IsTerm 𝓛 t') : IsTerm 𝓛 fun γ y ℓ => t γ y ℓ * t' γ y ℓ := mul hW ht ht'

theorem translate {c : ∀ γ, BitVec (j γ)} (hc : Accessible c) (ht : IsTerm 𝓛 t) :
    IsTerm 𝓛 fun γ y ℓ => t γ y (ℓ ^^^ c γ) :=
  operation (fun γ x _ ℓ => x (ℓ ^^^ c γ)) ht ht fun a _ b =>
    .of_states (fun γ e names => e.original = names a ∧ e.offset = c γ ∧ e.translate = names b) (by checkable)
      (fun _ _ _ _ states holds => funext fun ℓ => by
        simpa only [states.1, states.2.1, states.2.2] using holds.translate ℓ)
      fun γ y same =>
        ⟨.translate (y a) (c γ), rfl, fun _ _ states => by simpa only [same, Equations.State] using states⟩

/-- A sparse family that the verifier can list. -/
theorem sparse {G : ∀ γ, Family K (logOrder γ) (n γ) (j γ)} (sparse : ∀ γ ℓ, Sparse (2 ^ (logOrder γ / 16)) (G γ ℓ))
    (listed : Listed (fun x => logOrder x.1 / 4) (fun x : Σ γ, BitVec (j γ) => G x.1 x.2) := by checkable)
    (hn : Accessible n := by checkable) (few : Polylog n := by checkable) (hj : Accessible j := by checkable)
    (short : Polylog j := by checkable) : IsTerm 𝓛 fun γ _ => G γ :=
  Expressible.of_states (fun γ e names => e.known = names 1 ∧ ∀ ℓ, (e.value ℓ).toMatrix = G γ ℓ) (by checkable)
    (fun _ _ _ _ states holds => funext fun ℓ => by simpa only [states.1, states.2] using holds.known ℓ)
    fun γ _ same =>
      ⟨.known (G γ) (sparse γ), rfl, fun _ name states => ⟨states.1.trans (congrArg name same.symm), states.2⟩⟩

theorem zero (hn : Accessible n := by checkable) (few : Polylog n := by checkable) (hj : Accessible j := by checkable)
    (short : Polylog j := by checkable) : IsTerm 𝓛 fun _ _ => 0 :=
  sparse (G := fun _ _ => 0) hW fun _ _ => .zero

/-- A sum with a fixed number of terms. -/
theorem sum {ι : Type} (I : Finset ι)
    {t : ι → ∀ γ, (ℕ → Family K (logOrder γ) (n γ) (j γ)) → Family K (logOrder γ) (n γ) (j γ)}
    (zero : IsTerm 𝓛 fun _ _ => 0) (ht : ∀ i, IsTerm 𝓛 (t i)) : IsTerm 𝓛 fun γ y => ∑ i ∈ I, t i γ y := by
  classical
  induction I using Finset.induction_on with
  | empty => exact zero
  | insert i I out ih => exact (add hW (ht i) ih).congr fun _ _ => Finset.sum_insert out

end IsTerm

/-- The entries of some terms form codewords. -/
theorem Expressible.member (hW : Accessible W) (c : CodeName)
    {t : Fin φ.length → ∀ γ, (ℕ → Family K (logOrder γ) (n γ) (j γ)) → Family K (logOrder γ) (n γ) (j γ)}
    (ht : ∀ k, IsTerm 𝓛 (t k)) : Expressible 𝓛 w v fun γ y => ∀ ℓ, (T γ).Member c fun k => t k γ y ℓ := by
  refine (exists_array (ι := fun _ => Fin φ.length)
    (P := fun γ y z => (∀ k, z k = t k γ y) ∧ ∀ ℓ, (T γ).Member c fun k => z k ℓ)
    ((finite fun k => eq (.unknown (a := fun _ => fresh k) .const) (ht k).weaken).and ?_)).congr
      fun γ y => ⟨fun h => ⟨_, fun _ => rfl, h⟩, fun ⟨z, same, h⟩ => by simpa only [same] using h⟩
  exact of_states (fun _ e names => ∀ k, e.member c k = names (fresh k)) (by checkable)
    (fun _ _ _ _ states holds => by simpa only [states] using holds.member c)
    fun _ y holds => ⟨.member c (fun k => y (fresh k)) holds, rfl, fun _ _ states => states⟩

/-- One dense equation prescribes the value of an unknown. -/
theorem ExpressibleBy.boundary {G : ∀ γ, Family K (logOrder γ) (n γ) (j γ)} (a : ℕ) (hG : Accessible G := by checkable)
    (hV : Accessible V := by checkable) (hn : Accessible n := by checkable) (few : Polylog n := by checkable)
    (hj : Accessible j := by checkable) (short : Polylog j := by checkable) :
    ExpressibleBy 𝓛 (fun _ => 1) (fun _ => 1) fun γ y => y a = G γ := by
  refine ⟨fun γ s names => ∃ i, (s.boundary i).1 = names a ∧ (s.boundary i).2 = G γ, ?_, ?_, fun {γ y} same => ?_⟩
  · exact Checks.of_le (T' := fun x => 2 ^ (j x.1 + 2 * logOrder x.1)) (by checkable)
      fun _ => by simp [Language.budget, System.language]
  · rintro γ s names X ⟨i, name, value⟩ solves
    simpa only [name, value] using System.Solves.boundary solves i
  · refine ⟨[System.Fact.boundary (G γ)], le_rfl, le_rfl, fun s name _ contains => ?_⟩
    simpa only [show y a = G γ from same] using (contains _ (List.mem_singleton_self _)).2 _ rfl

/-- The same for a term. The number of dense equations is still exactly one. -/
theorem IsTerm.boundary {G : ∀ γ, Family K (logOrder γ) (n γ) (j γ)} (ht : IsTerm 𝓛 t)
    (prescribed : ExpressibleBy 𝓛 (fun _ => 1) (fun _ => 1) fun γ y => y 1 = G γ) :
    ∃ c : ℕ, ExpressibleBy 𝓛 (fun γ => (slack γ + 2) ^ c) (fun _ => 1) fun γ y => t γ y = G γ := by
  obtain ⟨c, named⟩ := ht
  have both := ExpressibleBy.exists_unknowns (P := fun γ y z => z 0 = t γ y ∧ z 0 = G γ) (named.and prescribed)
  refine ⟨c + 1, (both.congr fun γ y => ?_).mono (fun γ => ?_) (by simp)⟩
  · exact ⟨fun same => ⟨fun _ => G γ, same.symm, rfl⟩, fun ⟨_, h, h'⟩ => h.symm.trans h'⟩
  · rw [Nat.zero_add, Nat.mul_one]
    exact Nat.pow_lt_pow_right (a := slack γ + 2) (by omega) c.lt_succ_self

/-- The same, up to ignored factors. -/
theorem Expressible.boundary {G : ∀ γ, Family K (logOrder γ) (n γ) (j γ)} (ht : IsTerm 𝓛 t)
    (hG : Accessible G := by checkable) (hV : Accessible V := by checkable) (hn : Accessible n := by checkable)
    (few : Polylog n := by checkable) (hj : Accessible j := by checkable) (short : Polylog j := by checkable) :
    Expressible 𝓛 (fun _ => 0) (fun _ => 1) fun γ y => t γ y = G γ :=
  (ht.boundary (.boundary 1 hG hV hn few hj short)).imp fun _ h =>
    h.mono (fun _ => (Nat.mul_one _).ge) fun _ => Nat.mul_pos (Nat.pow_pos (by omega)) Nat.one_pos

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible_and_instances first
  | apply IsTerm.add
  | apply IsTerm.mul
  | apply IsTerm.mul_apply)

end RigidMatrices
