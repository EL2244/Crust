import RandomizedEncodings.Calls.Rules

/-! # Lookups from labels (Lemma 7.4)

We remove the address bits one at a time, by Yao's point-and-permute table. This gives `4 ^ ℓ` labels where the paper
has `2 ^ (ℓ + 1)`, which makes no difference at logarithmic arity. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

/-- Point and permute. The two halves of the table are looked up in a random order, each under a pad. One label of `ψ`
points to the right half, and another gives its pad. -/
theorem Encodes.pointAndPermute {Y α : Type} (address : Y → α) (ψ : Y → F2) :
    Encodes (calls fun _ : Unit => lookup fun y => (address y, ψ y))
      (calls (Sum.elim (fun _ : F2 => lookup address) fun _ : Bool => label ψ)) 3 3 := by
  let T (a : Y → Unit → F2) := table (fun y => (address y, ψ y)) (a · ())
  let E : Encoder Y Unit (Option F2) (F2 ⊕ Bool) := fun a r y => fun
    | .inl b => T a (address y, b + r none) + r (some b)
    | .inr false => ψ y + r none
    | .inr true => r (some (ψ y + r none))
  refine ⟨Option F2, inferInstance, E, fun w _ => w (.inl (w (.inr false))) + w (.inr true),
    ⟨by simp, ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
  · rintro a - r (b | _ | _) y y' h <;> simp only [E, h]
  · intro a ha r y
    funext ()
    simp only [E, add_add_cancel_right]
    exact table_apply (ha ()) y
  · intro a _ y r r' e
    have order : r none = r' none := add_left_cancel (congrFun e (.inr false))
    refine funext (Option.rec order fun b => ?_)
    simpa [E, order] using congrFun e (.inl b)
  · rintro y (b | _ | _)
    · exact (HasDepth.select_bit (d := 0) (.coin none) fun μ =>
        .table (fun y => (address y, ψ y)) (fun y => .argument y ()) (address y, b + μ)).add (.coin (some b))
    · exact (HasDepth.const (ψ y)).add (.coin none)
    · exact HasDepth.select_bit (d := 1) (.coin none) fun μ => .coin (some (ψ y + μ))
  · exact (HasDepth.select_bit (d := 0) (.coord (Sum.inr false)) fun b => .coord (Sum.inl b)).add
      (.coord (Sum.inr true))

/-- **Lemma 7.4.** A lookup of arity `ℓ` has an encoding by `2 ^ O(ℓ)` labels of its address bits, in depth `O(ℓ)`. -/
theorem lookup_from_labels {Y : Type} {S : Set (Y → F2)} (hS : S.Nonempty) {ℓ : ℕ} {C : Call Y}
    (hC : C ∈ lookupsOf ℓ S) :
    EncodedBy (calls fun _ : Unit => C) (labelsOf S) (2 ^ (2 * ℓ + 2)) (10 * ℓ + 10) (10 * ℓ + 10) := by
  classical
  obtain ⟨P, _, ψ, hP, hψ, rfl⟩ := hC
  have := Fintype.ofFinite P
  have one_label {φ : Y → F2} (hφ : φ ∈ S) (n : ℕ) : EncodedBy (key Unit φ) (labelsOf S) (4 ^ n) (3 * n) (3 * n) :=
    (EncodedBy.refl (𝒞 := labelsOf S) fun _ : Unit => ⟨φ, hφ, rfl⟩).mono
      (by simpa using Nat.one_le_pow n 4 (by omega)) le_rfl le_rfl
  have some_bits (s : Finset P) : EncodedBy (calls fun _ : Unit => lookup fun y (l : s) => ψ l y) (labelsOf S)
      (4 ^ #s) (3 * #s) (3 * #s) := by
    induction s using Finset.induction_on with
    | empty =>
      exact (one_label hS.some_mem _).rename (Equiv.refl _) fun a ha i y y' _ =>
        ha i (funext fun l => absurd l.2 (notMem_empty _))
    | insert l s hl ih =>
      have step := (Encodes.pointAndPermute (fun y (l : s) => ψ l y) (ψ l)).encodedBy
        (EncodedBy.each (𝒞 := labelsOf S) (n := 4 ^ #s) (T := 3 * #s) (D := 3 * #s)
          fun | .inl _ => ih | .inr _ => one_label (hψ l) _)
      rw [card_insert_of_notMem hl]
      refine (step.mono (by simp [pow_succ, mul_comm]) (by omega) (by omega)).rename (Equiv.refl _)
        fun a ha i y y' e => ha i (funext fun ⟨l', hl'⟩ => ?_)
      rcases mem_insert.1 hl' with rfl | hl'
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨l', hl'⟩]
  rw [Nat.card_eq_fintype_card, ← card_univ] at hP
  refine ((some_bits univ).mono ?_ (by omega) (by omega)).rename (Equiv.refl _) fun a ha i y y' e =>
    ha i (funext fun l => congrFun e ⟨l, mem_univ l⟩)
  exact (pow_mul 2 2 _).ge.trans (Nat.pow_le_pow_right two_pos (by omega))

end RandomizedEncodings
