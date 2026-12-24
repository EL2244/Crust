import RigidMatrices.Round.Terms

/-!
# Counting the equations of the new system

A claim has to be written out, which takes `O(k)` equations for each batch. All other work is done on packed factors,
and takes polylog(`k`) equations for each batch. The constant in the first count must not depend on the size of a batch,
so we keep it in view. This is the paper's distinction between `O(·)` and `O_t(·)`.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {Γ K : Type} [Context Γ] [Field K] [Fintype K] {φ : Format} {S : Stages K φ Γ} {n w v : Γ → ℕ}
  {ι ι' : Γ → Type} [∀ γ, Data (ι γ)] [∀ γ, Data (ι' γ)] {H : ∀ γ, (S γ).Unknowns → ι γ → Register (S γ)}

local notation "𝓛" => fun γ => Stage.language (S γ)

/-! ## Arrays of registers -/

variable (S) in
/-- The verifier knows the sparse parts of these registers, and their factors are unknowns of the new system. -/
def IsArray (H : ∀ γ, (S γ).Unknowns → ι γ → Register (S γ)) : Prop :=
  ∃ (G : ∀ γ, ι γ → (S γ).SparsePart) (a b : ∀ γ, ι γ → ℕ),
    Accessible G ∧ Accessible a ∧ Accessible b ∧ H = fun γ y i => ⟨G γ i, y (a γ i), y (b γ i)⟩

/-- Registers with the sparse parts `G`, whose factors are the newest unknowns. -/
abbrev newRegisters {ν : ℕ} {S : Stage K φ ν} {ι : Type} [Data ι] (G : ι → S.SparsePart) (y : S.Unknowns) (i : ι) :
    Register S := ⟨G i, y (fresh (i, true)), y (fresh (i, false))⟩

/-- An array remains one when the verifier is told more. -/
theorem IsArray.fst {D : Γ → Type} [∀ γ, Data (D γ)] (h : IsArray S H) :
    IsArray (fun x : Σ γ, D γ => S x.1) fun x => H x.1 := by
  obtain ⟨G, a, b, hG, ha, hb, rfl⟩ := h
  exact ⟨(G ·.1), (a ·.1), (b ·.1), by checkable, by checkable, by checkable, rfl⟩

variable [∀ γ, Word (ι γ)] [∀ γ, Word (ι' γ)]

/-- It remains one when unknowns are added. -/
theorem IsArray.weaken (h : IsArray S H) (hι : Guessable .polylog ι := by checkable) :
    IsArray S fun γ y => H γ fun k => y (previous k) := by
  obtain ⟨G, a, b, hG, ha, hb, rfl⟩ := h
  exact ⟨G, fun γ i => previous (a γ i), fun γ i => previous (b γ i), hG, by checkable, by checkable, rfl⟩

/-- Registers can be picked from an array by any rule that the verifier knows. -/
theorem IsArray.reindex (h : IsArray S H) (f : ∀ γ, ι' γ → ι γ) (hf : Accessible f := by checkable)
    (hι : Guessable .polylog ι' := by checkable) : IsArray S fun γ y i => H γ y (f γ i) := by
  obtain ⟨G, a, b, hG, ha, hb, rfl⟩ := h
  exact ⟨fun γ i => G γ (f γ i), fun γ i => a γ (f γ i), fun γ i => b γ (f γ i), by checkable, by checkable,
    by checkable, rfl⟩

variable (S ι) in
theorem isArray_new (hι : Guessable .polylog ι := by checkable) :
    IsArray (fun x : Σ γ, ι γ → (S γ).SparsePart => S x.1) fun x => newRegisters x.2 :=
  ⟨(·.2), fun _ i => fresh (i, true), fun _ i => fresh (i, false), by checkable, by checkable, by checkable, rfl⟩

/-- New registers are free: the verifier is told their sparse parts, and their factors are new unknowns. -/
theorem expressibleBy_registers {P : ∀ γ, (S γ).Unknowns → (ι γ → Register (S γ)) → Prop}
    (guess : Guessable .polylog fun γ => ι γ → (S γ).SparsePart)
    (h : ExpressibleBy (Γ := Σ γ, ι γ → (S γ).SparsePart) (fun x => (S x.1).language) (w ·.1) (v ·.1) fun x y =>
      P x.1 (fun k => y (previous k)) (newRegisters x.2 y)) : ExpressibleBy 𝓛 w v fun γ y => ∃ Z, P γ y Z := by
  let Q (x : Σ γ, ι γ → (S γ).SparsePart) (y z : (S x.1).Unknowns) :=
    P x.1 y fun i => ⟨x.2 i, z (Data.key (i, true)), z (Data.key (i, false))⟩
  refine (ExpressibleBy.exists_known (L := 𝓛) (P := fun γ G y => ∃ z, Q ⟨γ, G⟩ y z) guess
    (.exists_unknowns (P := Q) h)).congr fun γ y => ⟨fun ⟨Z, p⟩ => ?_, fun ⟨_, _, p⟩ => ⟨_, p⟩⟩
  refine ⟨fun i => (Z i).sparse,
    Function.extend Data.key (fun a : ι γ × Bool => cond a.2 (Z a.1).left (Z a.1).right) y, ?_⟩
  simpa only [Q, Word.key_injective.extend_apply, Bool.cond_true, Bool.cond_false] using p

theorem expressible_registers {P : ∀ γ, (S γ).Unknowns → (ι γ → Register (S γ)) → Prop}
    (guess : Guessable .polylog fun γ => ι γ → (S γ).SparsePart)
    (h : Expressible (Γ := Σ γ, ι γ → (S γ).SparsePart) (fun x => (S x.1).language) (w ·.1) (v ·.1) fun x y =>
      P x.1 (fun k => y (previous k)) (newRegisters x.2 y)) : Expressible 𝓛 w v fun γ y => ∃ Z, P γ y Z :=
  Exists.imp (fun _ h => expressibleBy_registers guess h) h

theorem forall_bits {κ : ℕ} {P : BitVec κ → Prop} : (∀ σ, P σ) ↔ ∀ i : Fin (2 ^ κ), P (BitVec.ofNat κ i) :=
  ⟨fun h _ => h _, fun h σ => by simpa using h σ.toFin⟩

/-- It takes `k` dense equations to say that a register holds a known family. -/
theorem expressibleBy_values {H : ∀ γ, (S γ).Unknowns → Fin (n γ) → Register (S γ)} (hH : IsArray S H)
    (D : ∀ γ, Fin (n γ) → (S γ).OldFamily) (hS : Accessible S := by checkable) (hn : Accessible n := by checkable)
    (hD : Accessible D := by checkable) :
    ∃ c : ℕ, ExpressibleBy 𝓛 (fun γ => ((S γ).κ + 2) ^ c * (2 ^ (S γ).κ * n γ)) (fun γ => 2 ^ (S γ).κ * n γ)
      fun γ y => ∀ i σ, (H γ y i).value σ = D γ i σ := by
  obtain ⟨G, a, b, hG, ha, hb, rfl⟩ := hH
  have part := isTerm_value (S := fun x : Σ x : Σ γ, Fin (n γ), Fin (2 ^ (S x.1).κ) => S x.1.1)
    (slack := fun x => (S x.1.1).κ) (fun x => G x.1.1 x.1.2) (fun x => a x.1.1 x.1.2) (fun x => b x.1.1 x.1.2)
    fun x => BitVec.ofNat _ x.2
  obtain ⟨c, one⟩ := part.boundary (G := fun x => D x.1.1 x.1.2 (BitVec.ofNat _ x.2)) (by exact .boundary 1)
  have parts := ExpressibleBy.all (L := fun x : Σ γ, Fin (n γ) => (S x.1).language) (n := fun x => 2 ^ (S x.1).κ)
    (w := fun x => ((S x.1).κ + 2) ^ c) (v := fun _ => 1) (P := fun x i y =>
      Register.value ⟨G x.1 x.2, y (a x.1 x.2), y (b x.1 x.2)⟩ (BitVec.ofNat _ i) = D x.1 x.2 (BitVec.ofNat _ i))
    (by checkable) (fun _ => by positivity) one
  have all := ExpressibleBy.all (L := 𝓛) (w := fun γ => 2 ^ (S γ).κ * ((S γ).κ + 2) ^ c) (v := fun γ => 2 ^ (S γ).κ * 1)
    (P := fun γ i y => ∀ σ, Register.value ⟨G γ i, y (a γ i), y (b γ i)⟩ σ = D γ i σ) hn (fun _ => by positivity)
    (parts.congr fun _ _ => forall_bits)
  exact ⟨c, all.mono (fun _ => le_of_eq (by ring)) fun _ => le_of_eq (by ring)⟩

/-! ## The two budgets -/

variable (S) in
/-- `P` needs only work on packed factors: polylog(`k`) equations for each step of a program, and `k` times as many
dense ones for each of its few inputs. -/
abbrev Cheap (P : ∀ γ, (S γ).Unknowns → Prop) : Prop :=
  Expressible 𝓛 (fun γ => (S γ).steps) (fun γ => 2 ^ (S γ).κ * (S γ).inputs) P

variable (S) in
/-- Besides such work, `P` needs `C k` equations for each batch. -/
def Affordable (C : ℕ) (P : ∀ γ, (S γ).Unknowns → Prop) : Prop :=
  ∃ c : ℕ, ExpressibleBy 𝓛 (fun γ => C * (2 ^ (S γ).κ * (S γ).batches) + ((S γ).κ + 2) ^ c * ((S γ).steps + 1))
    (fun γ => ((S γ).κ + 2) ^ c * (2 ^ (S γ).κ * (S γ).inputs)) P

theorem pow_add_pow_le (κ c d x : ℕ) : (κ + 2) ^ c * x + (κ + 2) ^ d * x ≤ (κ + 2) ^ (c + d + 1) * x := by
  have := Nat.pow_le_pow_right (n := κ + 2) (by omega) (Nat.le_add_right c d)
  have := Nat.pow_le_pow_right (n := κ + 2) (by omega) (Nat.le_add_left d c)
  rw [← Nat.add_mul, Nat.pow_succ, Nat.mul_add]
  exact Nat.mul_le_mul_right x (by omega)

namespace Affordable

variable {C C' : ℕ} {P Q : ∀ γ, (S γ).Unknowns → Prop}

theorem of_cheap (h : Cheap S P) : Affordable S 0 P :=
  Exists.imp (fun _ h => h.mono (fun _ => Nat.le_add_left ..) fun _ => le_rfl) h

theorem mono (h : Affordable S C P) (le : C ≤ C') : Affordable S C' P :=
  Exists.imp (fun _ h => h.mono (fun _ => by gcongr) fun _ => le_rfl) h

theorem and : Affordable S C P → Affordable S C' Q → Affordable S (C + C') fun γ y => P γ y ∧ Q γ y := by
  refine fun ⟨c, hP⟩ ⟨d, hQ⟩ => ⟨c + d + 1, (hP.and hQ).mono (fun γ => ?_) fun _ => pow_add_pow_le ..⟩
  have := pow_add_pow_le (S γ).κ c d ((S γ).steps + 1)
  rw [Nat.add_mul C]
  omega

end Affordable

end RigidMatrices.Round
