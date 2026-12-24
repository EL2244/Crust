import Agree.Fips204.Arithmetic

/-! FIPS 204, 7.3, and `Spec/MlDsa.lean`. Their Algorithms 29 to 31 take a bound on the bytes that they draw. -/
namespace Agree.Fips204
open Standards Standards.Fips204 VG.Spec

instance : Bound MlDsa.Bounds where
  least b := min (min b.sign b.rejBounded) (min b.rejNTT b.ball)
  large t := ⟨⟨t, t, t, t⟩, by simp⟩

theorem toList_stream (X : XOF) [Extendable X] (M : Bytes) (ℓ : Nat) :
    (X M ℓ).toList = (List.range' 0 ℓ).map (stream X M) :=
  List.ext_getElem (by simp) (by simp [Extendable.getElem])

/-! ## Algorithms 30 and 31 -/

section
variable {α β : Type} (φ : α → β) (c : Nat → List (Option α))

/-- A loop `W` with `u` passes left before pass `t`, which appends the accepted candidates until it has 256. -/
theorem fill (W : (t u : Nat) → List β → Option (List β))
    (stop : ∀ t a, W t 0 a = if a.length ≥ 256 then some a else none)
    (turn : ∀ t u a, W t (u + 1) a =
      if a.length ≥ 256 then some a else W (t + 1) u ((a ++ ((c t).filterMap id).map φ).take 256)) (u t : Nat) :
    W t u (((accepted c t).map φ).take 256) =
      if (accepted c (t + u)).length ≥ 256 then some (((accepted c (t + u)).map φ).take 256) else none := by
  induction u generalizing t with
  | zero => simp [stop, show ∀ a, 256 ≤ min 256 a ↔ 256 ≤ a by omega]
  | succ u ih =>
    rw [turn]
    split
    next h =>
      obtain ⟨l, e⟩ := accepted_prefix c (Nat.le_add_right t (u + 1))
      have h : 256 ≤ (accepted c t).length := by simp at h; omega
      rw [← e, if_yes (by simp; omega), List.map_append, List.take_append_of_le_length (by simpa)]
    next h =>
      rw [List.take_of_length_le (l := List.map ..) (by simp at h ⊢; omega), ← List.map_append, ← Nat.add_assoc,
        Nat.add_right_comm t, ← ih]
      simp [accepted, List.range_succ]

variable {x : Option (Vector α 256)} (hx : ∀ a, x = some a ↔ ∃ t, a.toList <+: accepted c t)
include hx

theorem fill_eq (z : β) (t : Nat) :
    (if (accepted c t).length ≥ 256 then some (((accepted c t).map φ).take 256) else none).map
      (fun a => Vector.ofFn fun i : Fin 256 => a.getD i z) =
    (if (accepted c t).length < 256 then none else x).map (·.map φ) := by
  split
  next h =>
    rw [if_no (by omega), (hx (first 256 (accepted c t))).2 ⟨t, List.take_prefix ..⟩]
    exact congrArg some (Vector.ext fun i hi => by simp [show i < (accepted c t).length by omega])
  next h => rw [if_yes (by omega)]; rfl

theorem fill_limit {γ} (ψ : _ → γ) {s : Nat} (pos : 0 < s) :
    Limit (fun b => (if (accepted c (b / s)).length < 256 then none else x).map ψ) (x.map ψ) := by
  refine ⟨fun b y e => by dsimp only at e; split at e <;> simp_all, fun y e => ?_⟩
  obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨t, p⟩ := (hx a).1 ha
  refine ⟨t * s, fun b (hb : t * s ≤ b) => ?_⟩
  have := (p.trans (accepted_prefix c ((Nat.le_div_iff_mul_le pos).2 hb))).length_le
  simp only [if_no (Nat.not_lt.2 (by simpa using this)), e]
end

/-- Algorithm 30 with the limit of Appendix C, for every seed and bound. A pass draws three bytes. -/
theorem rejNTTPoly_bounded (b : Nat) (ρ : 𝔹 34) : MlDsa.rejNTTPoly b ρ.toList = RejNTTPoly.bounded (b / 3) ρ := by
  have := fill id (RejNTTPoly.candidates ρ)
    (fun t u a => MlDsa.rejNTTLoop a ((List.range' (3 * t) (3 * u + b % 3)).map (stream G ρ))) (fun t a => ?_)
    (fun t u a => ?_) (b / 3) 0
  · rw [Nat.div_add_mod, Nat.zero_add, ← toList_stream, ← G_eq] at this
    refine (congrArg _ this).trans ((fill_eq id _ (RejNTTPoly_eq_some ρ) 0 _).trans ?_)
    simp [RejNTTPoly.bounded_eq]
  · obtain h | h | h : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    all_goals rw [h]; rfl
  · rw [show 3 * (u + 1) + b % 3 = 3 * u + b % 3 + 1 + 1 + 1 by omega]
    simp only [List.range'_succ, List.map_cons, MlDsa.rejNTTLoop, RejNTTPoly.candidates, coeffFromThreeBytes]
    refine ite_congr rfl (fun _ => rfl) fun h => ?_
    cases CoeffFromThreeBytes .. <;> rw [List.take_of_length_le (by simp at h ⊢; omega)] <;> simp [Nat.mul_succ]

/-- Algorithm 30, for every seed. -/
theorem rejNTTPoly (ρ : 𝔹 34) : Limit (MlDsa.rejNTTPoly · ρ.toList) (RejNTTPoly ρ) := by
  simpa [rejNTTPoly_bounded, RejNTTPoly.bounded_eq] using fill_limit _ (RejNTTPoly_eq_some ρ) id (s := 3) (by decide)

variable [P : ParameterSet]

/-- Algorithm 31 with the limit of Appendix C, for every seed and bound. -/
theorem rejBoundedPoly_bounded (b : Nat) (ρ : 𝔹 66) :
    MlDsa.rejBoundedPoly η b ρ.toList = (RejBoundedPoly.bounded b ρ).map (·.map (·.val)) := by
  have := fill (·.val) (RejBoundedPoly.candidates ρ)
    (fun t u a => MlDsa.rejBoundedLoop η a ((List.range' t u).map (stream H ρ))) (fun t a => rfl)
    (fun t u a => ?_) b 0
  · rw [Nat.zero_add, ← toList_stream, ← H_eq] at this
    rw [RejBoundedPoly.bounded_eq]
    exact (congrArg _ this).trans (fill_eq _ _ (RejBoundedPoly_eq_some ρ) 0 _)
  · simp only [List.range'_succ, List.map_cons, MlDsa.rejBoundedLoop, RejBoundedPoly.candidates]
    refine ite_congr rfl (fun _ => rfl) fun h => congrArg (MlDsa.rejBoundedLoop η · _) ?_
    rw [show ∀ z : Nat, z % 16 = (z mod 16).val by simp; omega, coeffFromHalfByte,
      coeffFromHalfByte ⟨(stream H ρ t).toNat / 16, by omega⟩]
    have h : a.length < 256 := by omega
    obtain ⟨r, e⟩ : ∃ r, 256 - a.length = r + 1 := ⟨255 - a.length, by omega⟩
    cases CoeffFromHalfByte _ <;> cases CoeffFromHalfByte _ <;>
      simp [MlDsa.n, List.take_append, List.take_of_length_le (Nat.le_of_lt h), e, h]
    cases r <;> split <;> first | omega | simp

/-- Algorithm 31, for every seed. -/
theorem rejBoundedPoly (ρ : 𝔹 66) :
    Limit (MlDsa.rejBoundedPoly η · ρ.toList) ((RejBoundedPoly ρ).map (·.map (·.val))) := by
  simpa only [rejBoundedPoly_bounded, RejBoundedPoly.bounded_eq, Nat.div_one] using
    fill_limit _ (RejBoundedPoly_eq_some ρ) _ (s := 1) (by decide)

/-! ## Algorithm 29 -/

theorem foldl_place (h c i) (hi : ¬i < 256) (out : Bytes) : out.foldl (place h) (c, i) = (c, i) := by
  induction out with
  | nil => rfl
  | cons j out ih => rw [List.foldl_cons, place, dif_no (by omega), ih]

theorem ballLoop (h : Bits) (c i) (out : Bytes) : MlDsa.ballLoop τ h.toArray c i out =
    let s := out.foldl (place h) (c, i); if s.2 < 256 then none else some s.1 := by
  have sign (b : Bool) : (if b then -1 else 1 : Int) = (-1) ^ b.toNat := by cases b <;> rfl
  fun_induction MlDsa.ballLoop τ h.toArray c i out with
  | case1 c i hi => exact (if_no (Nat.not_lt.2 hi) ..).symm
  | case2 c i hi => exact (if_yes (Nat.not_le.1 hi) ..).symm
  | case3 c i j out hi => simp only [foldl_place h c i (Nat.not_lt.2 hi), if_no (Nat.not_lt.2 hi)]
  | case4 c i j out hi hj ih => rw [ih, List.foldl_cons, place, dif_no (by omega)]
  | case5 c i j out hi hj ih =>
    have hi : i < 256 := Nat.not_le.1 hi
    rw [ih, List.foldl_cons, place, dif_yes ⟨hi, by omega⟩]
    simp [set!_eq _ _ _ j.isLt, set!_eq _ _ _ hi, getElem!_pos c j.toNat j.isLt, sign]

/-- Algorithm 29 with the limit of Appendix C, for every seed and every bound that admits the eight bytes of signs. -/
theorem sampleInBall_bounded (b : Nat) (hb : 8 ≤ b) (ρ : 𝔹 (lam / 4)) :
    MlDsa.sampleInBall τ b ρ.toList = SampleInBall.bounded b ρ := by
  have : (H ρ b).toList.take 8 = (H ρ 8).toList := by
    rw [toList_stream, toList_stream, ← List.map_take, List.take_range'_of_length_ge hb]
  simp only [MlDsa.sampleInBall, H_eq, Vector.length_toList, if_no (Nat.not_lt.2 hb), this, bytesToBits,
    SampleInBall.bounded, ← ballLoop, Vector.toArray_toList]
  rfl

/-- Algorithm 29, for every seed. -/
theorem sampleInBall (ρ : 𝔹 (lam / 4)) : Limit (MlDsa.sampleInBall τ · ρ.toList) (SampleInBall ρ) := by
  refine ⟨fun b c e => ?_, fun c e => ?_⟩
  · by_cases hb : 8 ≤ b
    · exact (SampleInBall.bounded_eq ρ c).2 ⟨b, sampleInBall_bounded b hb ρ ▸ e⟩
    · simp [MlDsa.sampleInBall, H_eq, Nat.not_le.1 hb] at e
  · obtain ⟨n, e⟩ := (SampleInBall_eq_some ρ c).1 e
    refine ⟨8 + n, fun b (hb : 8 + n ≤ b) => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
    have : (H ρ (8 + n + m)).toList.drop 8 = (List.range (n + m)).map fun t => stream H ρ (8 + t) :=
      List.ext_getElem (by simp; omega) (by simp [Extendable.getElem])
    simp only [sampleInBall_bounded _ (by omega : 8 ≤ 8 + n + m), SampleInBall.bounded, this, List.range_add,
      List.map_append, List.foldl_append, e, foldl_place _ _ _ (Nat.lt_irrefl _), Nat.lt_irrefl, ↓reduceIte]

/-! ## Algorithms 32 to 34 -/

/-- Algorithm 32, for every seed. -/
theorem expandA (ρ : 𝔹 32) : Limit (MlDsa.expandA params · ρ.toList) ((ExpandA ρ).map rows) := by
  have := Limit.mapM (fun r => Limit.mapM (fun s => (rejNTTPoly (ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1)).part
    MlDsa.Bounds.rejNTT) (List.range ℓ)) (List.range k)
  simp only [Vector.toList_append, ← integerToBytes] at this
  refine _root_.cast (congrArg _ (Option.ext fun L => ?_)) this
  simp only [mapM_range, Option.map_eq_some_iff, ExpandA_eq_some]
  constructor
  · rintro ⟨h, hL⟩
    refine ⟨.ofFn fun i => .ofFn fun j => L[i.val][j.val]'(by rw [(hL ..).1]; omega), fun i j => ?_, ?_⟩
    · simpa using (hL i _).2 j _
    · exact List.ext_getElem (by simp [rows, h]) fun i _ hi =>
        List.ext_getElem (by simp [rows, (hL i hi).1]) (by simp [rows])
  · rintro ⟨A, h, rfl⟩
    refine ⟨by simp [rows], fun i hi => ⟨by simp [rows], fun j hj => ?_⟩⟩
    simpa [rows] using h ⟨i, by simpa [rows] using hi⟩ ⟨j, by simpa [rows] using hj⟩

/-- Algorithm 33, for every seed. -/
theorem expandS (ρ : 𝔹 64) : Limit (MlDsa.expandS params · ρ.toList)
    ((ExpandS ρ).map fun s => ((Bounded.val s.1).toList, (Bounded.val s.2).toList)) := by
  have part (g : Nat → Nat) (m) := Limit.mapM (fun r => (rejBoundedPoly (ρ ++ IntegerToBytes (g r) 2)).part
    MlDsa.Bounds.rejBounded) (List.range m)
  have vec (f : Nat → Option Bounded) (m L) : (List.range m).mapM (fun r => (f r).map (·.map (·.val))) = some L ↔
      ∃ s : Vector Bounded m, (∀ r : Fin m, f r = some s[r]) ∧ (Bounded.val s).toList = L := by
    simp only [mapM_range, Option.map_eq_some_iff]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨.ofFn fun i => (h i i.isLt).choose, fun i => by simpa using (h i i.isLt).choose_spec.1, ?_⟩
      exact List.ext_getElem (by simp) fun i _ hi => by simpa [Bounded.val] using (h i hi).choose_spec.2
    · rintro ⟨s, h, rfl⟩
      exact ⟨by simp, fun i hi => ⟨_, h ⟨i, by simpa using hi⟩, by simp [Bounded.val]⟩⟩
  have := (part id ℓ).bind fun s₁ _ => (part (· + ℓ) k).bind fun s₂ _ => .const (some (s₁, s₂))
  simp only [Vector.toList_append, ← integerToBytes] at this
  refine _root_.cast (congrArg _ (Option.ext fun L => ?_)) this
  simp only [Option.bind_eq_some_iff, vec, Option.map_eq_some_iff, Prod.exists, ExpandS_eq_some, Option.some.injEq]
  exact ⟨fun ⟨_, ⟨a, h, e⟩, _, ⟨b, h', e'⟩, f⟩ => ⟨a, b, ⟨h, h'⟩, e ▸ e' ▸ f⟩,
    fun ⟨a, b, h, e⟩ => ⟨_, ⟨a, h.1, rfl⟩, _, ⟨b, h.2, rfl⟩, e⟩⟩

/-- Algorithm 34, for every seed and counter. -/
theorem expandMask (ρ : 𝔹 64) (μ : Nat) : MlDsa.expandMask params ρ.toList μ = (ExpandMask ρ μ).toList :=
  List.ext_getElem (by simp [MlDsa.expandMask, params]) fun i _ _ => by
    simp only [MlDsa.expandMask, ExpandMask, List.getElem_map, List.getElem_range, Vector.getElem_toList,
      Vector.getElem_ofFn, ← bitUnpack, ← H_eq, Vector.toList_cast, ← integerToBytes, Vector.toList_append]
    rfl

end Agree.Fips204
