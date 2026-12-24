import Agree.Fips203.Arithmetic
import Agree.Fips202.Stream

/-! The incremental XOF and Algorithm 7. -/
namespace Agree.Fips203
open Standards Standards.Fips203 Wychelean.KEM Agree.Fips202

/-- 4.1: their context follows ours through any calls of `Absorb`, their padding, and any calls of `Squeeze`. -/
theorem Init_agrees : AbsorbedBytes 256 XOF.Init.str MLKEM.XOF.Init := SHAKE128.init
theorem Absorb_agrees {ctx : Absorbing} {s n} (h : AbsorbedBytes 256 ctx.str s) (B : Vector UInt8 n) :
    AbsorbedBytes 256 (XOF.Absorb ctx (bytes B)).str (MLKEM.XOF.Absorb s B) := SHAKE128.absorb h B
theorem Finalize_agrees {ctx : Absorbing} {s} (h : AbsorbedBytes 256 ctx.str s) :
    SqueezedBytes 256 ctx.str (ctx : Squeezing).extracted (MLKEM.XOF.Finalize s) := SHAKE128.finalize h
theorem Squeeze_agrees {ctx : Squeezing} {s} (h : SqueezedBytes 256 ctx.str ctx.extracted s) (ℓ : Nat) :
    SqueezedBytes 256 (XOF.Squeeze ctx ℓ).1.str (XOF.Squeeze ctx ℓ).1.extracted (MLKEM.XOF.Squeeze s ℓ).1 ∧
      bytes (MLKEM.XOF.Squeeze s ℓ).2 = (XOF.Squeeze ctx ℓ).2 := by
  refine ⟨(SHAKE128.squeeze h ℓ).1, Vector.toList_inj.1 ((SHAKE128.squeeze h ℓ).2.trans ?_)⟩
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [XOF.Squeeze, Squeeze_eq, List.getElem_drop, Vector.getElem_toList, Vector.getElem_ofFn]
  exact getElem_SHAKE128 _ _ _ rfl ..

/-- Steps 6 to 15 of Algorithm 7. -/
def turn (C : 𝔹 3) (â : Tq) (j : Nat) (hj : j < 256) : Tq × Nat :=
  let d₁ := C[0].toNat + 256 * (C[1].toNat % 16)
  let d₂ := C[1].toNat / 16 + 16 * C[2].toNat
  let (â, j) := if h : d₁ < q then (â.set j ⟨d₁, h⟩, j + 1) else (â, j)
  if h : d₂ < q ∧ j < 256 then (â.set j ⟨d₂, h.1⟩ h.2, j + 1) else (â, j)

/-- Algorithm 7, for every input on which the loop ends. -/
theorem SampleNTT_agrees (B : Vector UInt8 34) (â : Tq) (h : SampleNTT (bytes B) = some â) :
    tq (MLKEM.SampleNTT B) = â := by
  simp only [tq, MLKEM.SampleNTT, bind_pure_comp]
  refine (?_ : ∀ F : Unit → _ × Tq × Nat → Id (ForInStep _),
    (∀ s a j, F () (s, a, j) = if hj : j < 256 then pure (.yield ((MLKEM.XOF.Squeeze s 3).1,
      turn (bytes (MLKEM.XOF.Squeeze s 3).2) a j hj)) else pure (.done (s, a, j))) →
    (forIn Lean.Loop.mk (_, (0 : Tq), 0) F).run.2.1 = â) _ fun s a j => ?_
  · intro F hF
    refine SampleNTT.while.partial_correctness (fun ctx a j r => ∀ s, SqueezedBytes 256 ctx.str ctx.extracted s →
      (forIn Lean.Loop.mk (s, a, j) F).run.2.1 = r) ?_ _ _ _ _ h _ (Finalize_agrees (Absorb_agrees Init_agrees B))
    rintro next ih ctx a j r h s hs
    split at h
    next hj =>
      rw [while_yield ((hF ..).trans (dif_yes hj ..)), (Squeeze_agrees hs 3).2]
      exact ih _ _ _ _ h _ (Squeeze_agrees hs 3).1
    next hj => rw [while_done ((hF ..).trans (dif_no hj ..))]; exact Option.some.inj h
  · have cast (x : Nat) (h : x < q) : (x : ZMod 3329) = (⟨x, h⟩ : Z q) := Fin.ext (ZMod.val_cast_of_lt h)
    simp only [turn, getElem_bytes, UInt8.toNat_toBitVec]
    split
    · generalize (MLKEM.XOF.Squeeze s 3).2 = C
      split <;> split <;> simp_all <;> rfl
    · rfl

end Agree.Fips203
