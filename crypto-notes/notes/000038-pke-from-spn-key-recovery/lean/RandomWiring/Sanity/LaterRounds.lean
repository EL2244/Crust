import RandomWiring.Obstruction.LargeBlocks

/-! # The rounds of the network can serve as the later rounds after a random matrix -/

noncomputable section
namespace RandomWiring.Sanity
open Complexity Function

variable {F : Type} [Words F] {a h : ℕ} (N : Network F a h)

/-- The inverse of a round. -/
def undoRound (y : State F a h) : State F a h :=
  fun u => N.S.symm (N.M⁻¹.mulVec (fun i => y ((N.W.symm u).1, i)) (N.W.symm u).2)

/-- Decryption of `r` rounds. -/
def decrypt (κ : RoundKeys F a h) : ℕ → State F a h → State F a h
  | 0, y => y + κ 0
  | r + 1, y => decrypt κ r (undoRound N (y + κ (r + 1)))

theorem decrypt_encrypt (mds : IsMDS N.M) (κ : RoundKeys F a h) (r : ℕ) (x : State F a h) :
    decrypt N κ r (N.encrypt κ r x) = x := by
  have undo (x) : undoRound N (N.round x) = x := funext fun u => by
    have column (y) : (fun i => N.round x (y, i)) = N.M.mulVec fun j => N.S (x (N.W (y, j))) := rfl
    simp [undoRound, column, N.M.nonsing_inv_mul mds.isUnit_det]
  induction r with
  | zero => exact LinearBits.add_add_cancel_right _ _
  | succ r ih => rw [decrypt, Network.encrypt, LinearBits.add_add_cancel_right, undo, ih]

theorem hasCirc_decrypt (c : RoundKeys F a h) (r : ℕ) :
    HasCirc (fun p : State F a h × State F a h => decrypt N (fun ℓ => p.1 + c ℓ) r p.2)
      ((r + 1) * (h * a * tableSize F (Fin a) + 2 * blockLength F a h)) := by
  have round : HasCirc (undoRound N) (h * a * tableSize F (Fin a)) :=
    hasCirc_tables (fun u z => N.S.symm (N.M⁻¹.mulVec z (N.W.symm u).2)) fun u i => ((N.W.symm u).1, i)
  have key := (IsProj.id (α := State F a h × State F a h)).fst.hasCirc (s := 0)
  have addKey (ℓ) := (IsProj.id.snd.hasCirc (s := 0)).add (key.add ((IsProj.const (c ℓ)).hasCirc (s := 0)))
  induction r with
  | zero => exact (addKey 0).mono (by rw [len_state]; omega)
  | succ r ih =>
    exact (ih.comp (key.prodMk (round.comp (addKey (r + 1))))).mono (by rw [len_state, add_mul (r + 1)]; omega)

/-- Logarithmically many rounds of the network are shallow and easy to invert. -/
theorem rounds_are_shallow_and_invertible (F : Type) [Words F] (a C : ℕ) : ∃ d, ∀ (h r : ℕ) (N : Network F a h) c,
    IsMDS N.M → 2 ≤ blockLength F a h → r ≤ C * Nat.log 2 (blockLength F a h) →
    ∃ G : State F a h → Equiv.Perm (State F a h),
      (∀ k, ⇑(G k) = N.cipher r (fun _ k => k) c k) ∧ Shallow G d ∧ EasyToInvert G d := by
  refine ⟨1 + 2 * (a * width F) * C + (C + tableSize F (Fin a) + 6), fun h r N c mds two_le rounds => ?_⟩
  have inverse (k : State F a h) : LeftInverse (decrypt N (fun ℓ => k + c ℓ) r) (N.cipher r (fun _ k => k) c k) :=
    decrypt_encrypt N mds _ r
  refine ⟨fun k => ⟨_, _, inverse k, (inverse k).rightInverse_of_surjective (Network.encrypt_bijective mds _ r).2⟩,
    fun _ => rfl, fun k i => ?_, (hasCirc_decrypt N c r).mono ?_⟩
  · have start (u) (b : Idx F) : HasDepth 1 fun x : State F a h => bit b (x u + (k + c 0) u) :=
      ((HasDepth.of_isProj ((IsProj.apply u).bit b)).add (.const _)).congr fun _ => LinearBits.bit_add _ _ _
    refine ((Network.hasDepth_rounds (N := N) start (fun ℓ => k + c ℓ) 0 r i.1 i.2).congr fun x =>
      congrArg (bit i) (Network.encrypt_eq_rounds (zero_add r))).mono ?_
    have := Nat.log_pos one_lt_two two_le
    have := Nat.mul_le_mul_left (2 * (a * width F)) rounds
    rw [len_state, add_mul, add_mul, mul_assoc _ C]
    omega
  · have small {x} (le : x ≤ blockLength F a h) : AtMostPow (blockLength F a h) 1 x := .of_le_base two_le le
    have const (x) : AtMostPow (blockLength F a h) x x := ⟨two_le, (Nat.lt_pow_self two_le).le⟩
    have count := (((const C).mul (small (Nat.log_le_self 2 _))).of_le rounds).add (const 1)
    rw [len_state]
    exact (count.mul (((small (Nat.le_mul_of_pos_right (h * a) width_pos)).mul (const _)).add
      ((small two_le).mul (small le_rfl)))).le (by omega)

/-- They stay so if the words are numbered from `0` to `m - 1`, as they are in Theorem 1.2. -/
theorem rounds_are_later_rounds (F : Type) [Words F] (a C : ℕ) :
    ∃ d, ∀ (h r m : ℕ) (N : Network F a h) c (number : Fin m ≃ Position a h),
      IsMDS N.M → 2 ≤ blockLength F a h → r ≤ C * Nat.log 2 (blockLength F a h) →
      ∃ G : (Fin m → F) → Equiv.Perm (Fin m → F), Shallow G d ∧ EasyToInvert G d ∧
        ∀ k x, G (k ∘ number) (x ∘ number) = N.cipher r (fun _ k => k) c k x ∘ number := by
  obtain ⟨d, rounds⟩ := rounds_are_shallow_and_invertible F a C
  refine ⟨d, fun h r m N c number mds two_le few => ?_⟩
  obtain ⟨G, cipher, shallow, invert⟩ := rounds h r N c mds two_le few
  let toState : (Fin m → F) ≃ State F a h := number.arrowCongr (.refl F)
  have forth : IsProj toState := .pi fun u => .apply (number.symm u)
  have back : IsProj toState.symm := .pi fun j => .apply (number j)
  have length : len (Fin m → F) = len (State F a h) := by rw [len_fun, len_fun, Fintype.card_congr number]
  refine ⟨fun k => toState.symm.permCongr (G (toState k)), fun k i => ?_, ?_, fun k x => ?_⟩
  · exact length ▸ (shallow (toState k) ⟨number i.1, i.2⟩).comp_proj forth
  · rw [EasyToInvert, length]
    exact back.comp_circ (HasCirc.comp_proj invert ((forth.comp IsProj.id.fst).prodMk (forth.comp IsProj.id.snd)))
  · show toState.symm (G (toState (toState.symm k)) (toState (toState.symm x))) = toState.symm _
    rw [toState.apply_symm_apply, toState.apply_symm_apply, cipher]
    rfl

end RandomWiring.Sanity
