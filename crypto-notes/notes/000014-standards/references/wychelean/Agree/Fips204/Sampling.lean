import Agree.Fips204.Encoding
import Agree.Fips202.Stream
import Wychelean.Signatures.MLDSA.Sample

/-! FIPS 204, 3.7 and 7.3. Where the text does not bound a loop, the theorem is for the inputs on which ours ends. -/
namespace Agree.Fips204
open Standards Standards.Fips204 Wychelean.Signatures
open Agree.Fips202 (AbsorbedBytes SqueezedBytes)

/-! ## H and G -/

section
variable {n : Nat}

/-- 3.7, H on all byte strings and on all bit strings. -/
theorem H_eq (s : Vector UInt8 n) (ℓ : Nat) : bytes (MLDSA.H s ℓ) = H (bytes s) ℓ := Fips202.shake256 s ℓ

theorem H_bits (s : Vector Bool n) (ℓ : Nat) : bytes (MLDSA.H.bits s ℓ) = H.bits s ℓ := by
  rw [MLDSA.H.bits, toBytesLE, Fips202.shake256_bits, ofBitsLE]; rfl

theorem Squeeze_snd (X : XOF) (ctx : Squeezing X) (ℓ : Nat) :
    (Squeeze X ctx ℓ).2.toList = (X ctx.str (ctx.extracted + ℓ)).toList.drop ctx.extracted :=
  List.ext_getElem (by simp) (by simp [Squeeze])

/-- 3.7, the incremental interface of H. Theirs pads in a call of its own before the first `Squeeze`. -/
theorem H_Init : AbsorbedBytes 512 H.Init.str MLDSA.H.Init := Fips202.SHAKE256.init

theorem H_Absorb {ctx s} (h : AbsorbedBytes 512 ctx.str s) (M : Vector UInt8 n) :
    AbsorbedBytes 512 (H.Absorb ctx (bytes M)).str (MLDSA.H.Absorb s M) := Fips202.SHAKE256.absorb h M

theorem H_Finalize {B s} (h : AbsorbedBytes 512 B s) : SqueezedBytes 512 B 0 (MLDSA.H.Finalize s) :=
  Fips202.SHAKE256.finalize h

theorem H_Squeeze {ctx s} (h : SqueezedBytes 512 ctx.str ctx.extracted s) (ℓ : Nat) :
    SqueezedBytes 512 (H.Squeeze ctx ℓ).1.str (H.Squeeze ctx ℓ).1.extracted (MLDSA.H.Squeeze s ℓ).1 ∧
      bytes (MLDSA.H.Squeeze s ℓ).2 = (H.Squeeze ctx ℓ).2 :=
  (Fips202.SHAKE256.squeeze h ℓ).imp_right fun e => Vector.toList_inj.1 (e.trans (Squeeze_snd ..).symm)

/-- 3.7, the incremental interface of G. -/
theorem G_Init : AbsorbedBytes 256 G.Init.str MLDSA.G.Init := Fips202.SHAKE128.init

theorem G_Absorb {ctx s} (h : AbsorbedBytes 256 ctx.str s) (M : Vector UInt8 n) :
    AbsorbedBytes 256 (G.Absorb ctx (bytes M)).str (MLDSA.G.Absorb s M) := Fips202.SHAKE128.absorb h M

theorem G_Finalize {B s} (h : AbsorbedBytes 256 B s) : SqueezedBytes 256 B 0 (MLDSA.G.Finalize s) :=
  Fips202.SHAKE128.finalize h

theorem G_Squeeze {ctx s} (h : SqueezedBytes 256 ctx.str ctx.extracted s) (ℓ : Nat) :
    SqueezedBytes 256 (G.Squeeze ctx ℓ).1.str (G.Squeeze ctx ℓ).1.extracted (MLDSA.G.Squeeze s ℓ).1 ∧
      bytes (MLDSA.G.Squeeze s ℓ).2 = (G.Squeeze ctx ℓ).2 :=
  (Fips202.SHAKE128.squeeze h ℓ).imp_right fun e => Vector.toList_inj.1 (e.trans (Squeeze_snd ..).symm)
end

/-! ## Algorithms 29 to 34 -/

variable (p : MLDSA.ParameterSet)

/-- Algorithm 29, for every seed on which the loops end. -/
theorem sampleInBall {ρ c} (h : SampleInBall (P := params p) (bytes ρ) = some c) :
    (MLDSA.SampleInBall p ρ).coeffs = c := by
  obtain ⟨start, signs⟩ := H_Squeeze (ctx := ⟨H.Absorb _ _, 0⟩) (H_Finalize (H_Absorb H_Init ρ)) 8
  have bits {v : Vector UInt8 8} {w} (e : bytes v = w) : Wychelean.bytesToBits v = (BytesToBits w).cast (by simp) :=
    e ▸ Vector.toList_inj.1 (bytesToBits v)
  simp only [MLDSA.SampleInBall, forIn'_between 255 rfl, bind_pure_comp, bits signs]
  obtain ⟨r, hr, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  refine And.left (forIn_follows (fun (t : R × _) (s : R × Squeezing H) =>
    t.1 = s.1 ∧ SqueezedBytes 512 s.2.str s.2.extracted t.2) _ hr ⟨rfl, start⟩ ?_)
  rintro ⟨i, hi⟩ ⟨c, s⟩ ⟨_, ctx⟩ x ⟨rfl, hs⟩ e
  obtain ⟨y, hy, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  generalize hF : (fun (_ : Unit) (_ : _ × UInt8) => _) = F
  have := SampleInBall.while.partial_correctness i (fun ctx j r => ∀ s (b : Vector UInt8 1),
    SqueezedBytes 512 ctx.str ctx.extracted s ∧ bytes b = j → ∃ s' b', forIn Lean.Loop.mk (s, b[0]) F = pure (s', b') ∧
      SqueezedBytes 512 r.1.str r.1.extracted s' ∧ b'.toNat = r.2[0].toNat) ?_ _ _ _ hy _ _ (H_Squeeze hs 1)
  · obtain ⟨s', b, e, hs, hb⟩ := this
    refine ⟨_, _, congrArg (_ <$> ·) e, rfl, ?_, hs⟩
    simp only [pure, hb]; rfl
  · rintro next ih ctx _ r h s b ⟨hs, rfl⟩
    subst hF
    split at h
    next hj => rw [while_yield (if_yes (by simpa using hj) ..)]; exact ih _ _ _ h _ _ (H_Squeeze hs 1)
    next hj => cases h; exact ⟨_, _, while_done (if_no (by simpa using hj) ..), hs, by simp⟩

/-- Algorithm 30, for every seed on which the loop ends. -/
theorem rejNTTPoly {ρ â} (h : RejNTTPoly (bytes ρ) = some â) : tq (MLDSA.RejNTTPoly ρ) = â := by
  simp only [MLDSA.RejNTTPoly, bind_pure_comp]
  generalize hF : (fun (_ : Unit) (_ : Vector MLDSA.Zq 256 × _) => _) = F
  refine RejNTTPoly.while.partial_correctness (fun ctx a j r => ∀ s, SqueezedBytes 256 ctx.str ctx.extracted s →
    (forIn Lean.Loop.mk (a, j, s) F).run.1 = r) ?_ _ _ _ _ h _ (G_Finalize (G_Absorb G_Init ρ))
  intro next ih ctx a j r h s hs
  obtain ⟨hs, e⟩ := G_Squeeze hs 3
  subst hF
  split at h
  next hj =>
    simp only [← e, getElem_bytes, ← coeffFromThreeBytes] at h
    refine .trans (congrArg Prod.fst (while_yield ((dif_yes hj ..).trans ?_))) (ih _ _ _ _ h _ hs)
    cases MLDSA.CoeffFromThreeBytes .. <;> rfl
  next hj => exact .trans (congrArg Prod.fst (while_done (dif_no hj ..))) (Option.some.inj h)

/-- Algorithm 31, for every seed on which the loop ends. -/
theorem rejBoundedPoly {ρ a} (h : RejBoundedPoly (P := params p) (bytes ρ) = some a) :
    (MLDSA.RejBoundedPoly p ρ).coeffs = a.map (·.val) := by
  simp only [MLDSA.RejBoundedPoly, bind_pure_comp]
  generalize hF : (fun (_ : Unit) (_ : Vector (MLDSA.BoundedCoeff p) 256 × _) => _) = F
  refine congrArg (Vector.map _) (RejBoundedPoly.while.partial_correctness (P := params p) (fun ctx a j r => ∀ s,
    SqueezedBytes 512 ctx.str ctx.extracted s → (forIn Lean.Loop.mk (a, j, s) F).run.1 = r) ?_ _ _ _ _ h _
    (H_Finalize (H_Absorb H_Init ρ)))
  intro next ih ctx a j r h s hs
  obtain ⟨hs, e⟩ := H_Squeeze hs 1
  subst hF
  split at h
  next hj =>
    have : MLDSA.CoeffFromHalfByte p ((MLDSA.H.Squeeze s 1).2[0].toNat % 16) =
        CoeffFromHalfByte (P := params p) ((H.Squeeze ctx 1).2[0].toNat mod 16) ∧
      MLDSA.CoeffFromHalfByte p ((MLDSA.H.Squeeze s 1).2[0].toNat / 16) =
        CoeffFromHalfByte (P := params p) ⟨(H.Squeeze ctx 1).2[0].toNat / 16, by omega⟩ := by
      simp [← e, ← coeffFromHalfByte]; rfl
    dsimp only at h
    refine .trans (congrArg Prod.fst (while_yield ((dif_yes hj ..).trans ?_))) (ih _ _ _ _ h _ hs)
    simp only [this]
    cases CoeffFromHalfByte (P := params p) (_ mod 16) <;> cases CoeffFromHalfByte (P := params p) ⟨_, _⟩ <;> try rfl
    all_goals dsimp only; split <;> rfl
  next hj => exact .trans (congrArg Prod.fst (while_done (dif_no hj ..))) (Option.some.inj h)

theorem bytes_seed {n} (ρ : Vector UInt8 n) (x α : Nat) :
    bytes (ρ.append (MLDSA.IntegerToBytes x α)) = bytes ρ ++ IntegerToBytes x α :=
  (bytes_append ..).trans (congrArg _ (integerToBytes ..))

/-- Algorithm 32, for every seed on which the loops end. -/
theorem expandA {ρ Â} (h : ExpandA (P := params p) (bytes ρ) = some Â) : rows (MLDSA.ExpandA p ρ) = Â := by
  simp only [MLDSA.ExpandA, forIn_finRange, bind_pure_comp]
  simp only [ExpandA, bind_pure] at h
  refine forIn_follows (rows · = ·) _ h (by ext1; ext1; simp [rows]; rfl) fun r t s x e h => ?_
  obtain ⟨y, hy, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨_, _, rfl, rfl, forIn_follows (rows · = ·) _ hy e fun j t s x e h => ?_⟩
  obtain ⟨y, hy, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  rw [← bytes_seed, ← bytes_seed] at hy
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp [← e, ← rejNTTPoly hy, rows, Wychelean.Utils.Linear.Mat.set, Vector.setIfInBounds, Array.setIfInBounds]
  rfl

/-- Algorithm 33, for every seed on which the loops end. -/
theorem expandS {ρ s} (h : ExpandS (P := params p) (bytes ρ) = some s) :
    (MLDSA.ExpandS p ρ).map polys polys = s.map (Bounded.val (P := params p)) (Bounded.val (P := params p)) := by
  obtain ⟨h₁, h₂⟩ := (ExpandS_eq_some (P := params p) ..).1 h
  simp only [← bytes_seed] at h₁ h₂
  simp only [MLDSA.ExpandS, forIn'_finRange, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  rw [foldl_set fun _ _ => _, foldl_set fun _ _ => _]
  refine Prod.ext ?_ ?_ <;> ext1 i hi <;>
    simp only [Prod.map, getElem_polys, Vector.getElem_ofFn, Bounded.val, Vector.getElem_map]
  exacts [rejBoundedPoly p (h₁ ⟨i, hi⟩), rejBoundedPoly p (h₂ ⟨i, hi⟩)]

/-- Algorithm 34, for every seed and counter. -/
theorem expandMask (ρ) (μ : Nat) : polys (MLDSA.ExpandMask p ρ μ) = ExpandMask (P := params p) (bytes ρ) μ := by
  simp only [MLDSA.ExpandMask, forIn'_finRange, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [foldl_set fun _ _ => _]
  ext1 i hi
  simp only [getElem_polys, ExpandMask, Vector.getElem_ofFn, bitUnpack, H_eq, bytes_seed]; rfl

end Agree.Fips204
