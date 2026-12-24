import Agree.Fips203.Arithmetic

/-! The incremental XOF and Algorithm 7. -/
namespace Agree.Fips203
open Standards Standards.Fips203 Spec.SHA3 Spec.SHA3.Incremental

section
variable {f : Vector Bool b → Vector Bool b} {r d : Nat} (hr : 0 < r ∧ r < b)

theorem squeeze_step {m m'} (Z : Vector Bool m) (S) (Z' : Vector Bool m')
    (e : Z'.toList = Z.toList ++ (Trunc r S (by omega)).toList) :
    SPONGE.squeeze (d := d) f r Z S hr = SPONGE.squeeze f r Z' (f S) hr := by
  obtain rfl : m' = m + r := by simpa using congrArg List.length e
  obtain rfl : Z' = Vector.append Z (Trunc r S (by omega)) := Vector.toList_inj.1 (e.trans Vector.toList_append.symm)
  rw [SPONGE.squeeze]
  split
  next h =>
    rw [SPONGE.squeeze, dif_pos (by omega)]
    ext i hi
    simp only [Spec.SHA3.Trunc, Spec.slice, Vector.getElem_ofFn]
    exact (Vector.getElem_append_left _).symm
  next => rfl

/-- The state of the incremental sponge continues the output from `S₀`. -/
def Continues (S₀ : Vector Bool b) (s : sponge.state r) : Prop :=
  ∀ d, SPONGE.squeeze (d := d) f r s.Z.toVector s.S hr = SPONGE.squeeze f r #v[] S₀ hr

theorem squeeze1_eq {S₀} (s : sponge.state r) (h : Continues (f := f) hr S₀ s) :
    Continues (f := f) hr S₀ (sponge.squeeze1 f r hr s d).1 ∧ (sponge.squeeze1 f r hr s d).1.x = s.x + d ∧
      ∀ i (hi : i < d), (sponge.squeeze1 f r hr s d).2[i] = (SPONGE.squeeze (d := s.x + d) f r #v[] S₀ hr)[s.x + i] := by
  fun_induction sponge.squeeze1 f r hr s d with
  | case1 s hd ih =>
    exact ih fun d => (squeeze_step hr _ _ _ (by simp [sponge.squeeze_r, SPONGE.squeeze_step]; rfl)).symm.trans (h d)
  | case2 s hd A D hx =>
    refine ⟨h, rfl, fun i hi => ?_⟩
    rw [← h, squeeze_step hr _ _ A.toVector (by simp [A]; rfl), SPONGE.squeeze, dif_pos (by simp [A]; omega)]
    simp [D, Spec.SHA3.Trunc, Spec.slice]
end

/-- The outside context `s` has absorbed `B` and given out `t` bytes. -/
def Stands {n} (B : 𝔹 n) (t : Nat) (s : sponge.state (b - 256)) : Prop :=
  s.x = 8 * t ∧ Continues (f := KECCAK_f) (by decide) (Spec.MLKEM.XOF.Absorb Spec.MLKEM.XOF.Init B).S s

/-- For one call of `Absorb` after `Init`. -/
theorem Absorb_agrees {n} (B : 𝔹 n) : Stands B 0 (Spec.MLKEM.XOF.Absorb Spec.MLKEM.XOF.Init B) := ⟨rfl, fun _ => rfl⟩

/-- For any number of calls of `Squeeze` after that. -/
theorem Squeeze_agrees {n} {B : 𝔹 n} {t s} (h : Stands B t s) (ℓ : Nat) :
    Stands B (t + ℓ) (Spec.MLKEM.XOF.Squeeze s ℓ).1 ∧
      (Spec.MLKEM.XOF.Squeeze s ℓ).2 = (XOF.Squeeze ⟨⟨B⟩, t⟩ ℓ).2 := by
  obtain ⟨h₁, h₂, h₃⟩ := squeeze1_eq (d := 8 * ℓ) _ s h.2
  refine ⟨⟨h₂.trans (by rw [h.1]; omega), h₁⟩, (Agree.Fips202.bitsToBytes _).trans ?_⟩
  ext i hi j hj
  have e (d) : SPONGE.squeeze (d := d) KECCAK_f (b - 256) #v[] (Spec.MLKEM.XOF.Absorb Spec.MLKEM.XOF.Init B).S (by decide) =
      Standards.Fips202.SHAKE128 (bitsOfBytesLsb B) d := by
    rw [← Agree.Fips202.bytesToBits, ← Agree.Fips202.SHAKE128]; rfl
  rw [getElem_bytesOfBitsLsb, h₃, e]
  simp only [XOF.Squeeze, Squeeze_eq, Vector.getElem_ofFn, stream, Standards.Fips203.SHAKE128, getElem_bytesOfBitsLsb,
    Vector.getElem_cast, Standards.Fips202.Functions.text_SHAKE128, Standards.Fips202.SHAKE128,
    Standards.Fips202.KECCAK, Standards.Fips202.getElem_SPONGE, h.1,
    Nat.mul_add, Nat.add_assoc]

/-- Steps 6 to 15 of Algorithm 7. -/
def turn (C : 𝔹 3) (â : Tq) (j : Nat) (hj : j < 256) : Tq × Nat :=
  let d₁ := C[0].toNat + 256 * (C[1].toNat % 16)
  let d₂ := C[1].toNat / 16 + 16 * C[2].toNat
  let (â, j) := if h : d₁ < q then (â.set j ⟨d₁, h⟩, j + 1) else (â, j)
  if h : d₂ < q ∧ j < 256 then (â.set j ⟨d₂, h.1⟩ h.2, j + 1) else (â, j)

/-- For every input on which the loop ends. -/
theorem SampleNTT_agrees (B : 𝔹 34) (â : Tq) (h : SampleNTT B = some â) : Spec.MLKEM.SampleNTT B = â := by
  simp only [Spec.MLKEM.SampleNTT, forIn, bind_pure_comp]
  refine (?_ : ∀ F : Unit → sponge.state (b - 256) × Tq × Nat → Id (ForInStep _),
    (∀ s a j, F () (s, a, j) = if hj : j < 256 then pure (.yield ((Spec.MLKEM.XOF.Squeeze s 3).1,
      turn (Spec.MLKEM.XOF.Squeeze s 3).2 a j hj)) else pure (.done (s, a, j))) →
    (Lean.Loop.forIn {} (_, (0 : Tq), 0) F).run.2.1 = â) _ fun s a j => ?_
  · intro F hF
    refine SampleNTT.while.partial_correctness (fun ctx a j r => ∀ t s, ctx = ⟨⟨B⟩, t⟩ → Stands B t s →
      (Lean.Loop.forIn {} (s, a, j) F).run.2.1 = r) ?_ _ _ _ _ h 0 _ rfl (Absorb_agrees B)
    rintro next ih _ a j r h t s rfl hs
    rw [Lean.Loop.forIn_eq_of_monadTail, hF]
    split at h
    next hj =>
      rw [dif_pos hj, pure_bind, (Squeeze_agrees hs 3).2]
      exact ih _ _ _ _ h (t + 3) _ rfl (Squeeze_agrees hs 3).1
    next hj => rw [dif_neg hj]; exact Option.some.inj h
  · have cast (x : Nat) (h : x < q) : (x : ZMod 3329) = (⟨x, h⟩ : Z q) := Fin.ext (ZMod.val_cast_of_lt h)
    simp only [turn]
    split
    · generalize (Spec.MLKEM.XOF.Squeeze s 3).2 = C
      split <;> split <;> simp_all [Byte.val] <;> rfl
    · rfl

end Agree.Fips203
