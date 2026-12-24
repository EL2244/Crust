import Proof.Game.Joint
import Proof.Twin.Distance
import Proof.Twin.Maps

/-! # Byte strings, the writer and the retry loop on both sides -/
namespace HashToGroup
open NistP Finset
open Standards hiding Pt IsAff coords Bytes
open HashToGroup.Proof (Consts ConstsFourth Input beNat toField ofField encode join toBytes derive deriveFourth fromBytes tv retryProb retryCount
  retryLaw)
open HashToGroup.Game (jointDist)
open scoped Classical

variable {C : HashToGroup.Proof.Curve} [C.Layout]

/-- Strings as vectors of bytes and as functions. -/
def inputEquiv (C : HashToGroup.Proof.Curve) [C.Layout] : Vector Byte (2 * C.bytes) ≃ Input C where
  toFun X i := (X[i.val]'(by omega)).toFin
  invFun b := .ofFn fun i => .ofFin (b (i.cast (two_mul _)))
  left_inv X := by ext; simp
  right_inv b := by ext; simp

theorem inputEquiv_zero : inputEquiv C 0 = fun _ => 0 := by ext; simp [inputEquiv]

theorem OS2IP_eq {m : ℕ} (X : List Byte) (h : X.length = m) (b : Fin m → Fin 256)
    (e : ∀ i : Fin m, (b i : ℕ) = (X[i.val]'(by omega)).toNat) : Rfc8017.OS2IP X = beNat b := by
  subst h
  simp only [Rfc8017.OS2IP, natOfBytesBE_eq, beNat, e, Fin.getElem_fin]

theorem beNat_halves (X : Vector Byte (2 * C.bytes)) :
    Rfc8017.OS2IP (X.toList.take C.bytes) = beNat (HashToGroup.Proof.halves (inputEquiv C X)).1 ∧
      Rfc8017.OS2IP (X.toList.drop C.bytes) = beNat (HashToGroup.Proof.halves (inputEquiv C X)).2 :=
  ⟨OS2IP_eq _ (by simp; omega) _ fun i => by simp [HashToGroup.Proof.halves, inputEquiv],
   OS2IP_eq _ (by simp; omega) _ fun i => by simp [HashToGroup.Proof.halves, inputEquiv, add_comm]⟩

theorem findSome_eq {α Ω : Type} (a : Ω → Option α) :
    ∀ (k : ℕ) (c : Fin k → Ω), (List.ofFn c).findSome? a = HashToGroup.Proof.retry a k c
  | 0, _ => rfl
  | k + 1, c => by
    rw [List.ofFn_succ, List.findSome?_cons, HashToGroup.Proof.retry, ← findSome_eq a k]
    cases a (c 0) <;> rfl

/-- The loop with failure as a result. -/
noncomputable def toBytes? {Ω : Type} (attempt : Ω → Option (C.F × C.F)) (k : ℕ)
    (coins : (Fin k → Ω) × HashToGroup.Proof.Pad C × HashToGroup.Proof.Pad C) : Option (Input C) :=
  (HashToGroup.Proof.retry attempt k coins.1).map fun h => join (encode (h, coins.2))

theorem toBytes_eq {Ω : Type} (attempt : C.Point → Ω → Option (C.F × C.F)) (k P coins) :
    toBytes attempt k P coins = (toBytes? (attempt P) k coins).getD fun _ => 0 := by
  unfold toBytes toBytes?; split <;> simp [*]

theorem inverseBias_toBytes? {Ω : Type} [Fintype Ω] [Nonempty Ω] (attempt : C.Point → Ω → Option (C.F × C.F)) (m : ℕ) :
    inverseBias (fun P => toBytes? (attempt P) m) =
      (1 / 2) * (∑ b, |retryLaw attempt m b - 1 / Fintype.card (HashToGroup.Proof.Bytes C × HashToGroup.Proof.Bytes C)|
        + ∑ P, retryProb (attempt P) m none / Fintype.card C.Point) := by
  have count (o : Option (Input C)) :
      (#{c : C.Point × _ | toBytes? (attempt c.1) m c.2 = o} : ℝ) = ∑ P, ∑ pad : HashToGroup.Proof.Pad C × HashToGroup.Proof.Pad C,
        ∑ a, if a.map (fun h => join (encode (h, pad))) = o then retryCount (attempt P) m a else 0 := by
    rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun P _ => ?_
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun pad _ => ?_
    have h (a) : (if Option.map (fun h => join (encode (h, pad))) a = o then retryCount (attempt P) m a else 0) =
        ∑ c, if HashToGroup.Proof.retry (attempt P) m c = a then
          (if Option.map (fun h => join (encode (h, pad))) a = o then 1 else 0) else 0 := by
      unfold retryCount; split_ifs
      · congr!
      · simp
    simp only [h]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ _), apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    congr!
  have hP : (Fintype.card (HashToGroup.Proof.Pad C × HashToGroup.Proof.Pad C) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (Fintype.card (C.Point × (Fin m → Ω) × HashToGroup.Proof.Pad C × HashToGroup.Proof.Pad C) : ℝ) =
      Fintype.card C.Point * (Fintype.card Ω ^ m * Fintype.card (HashToGroup.Proof.Pad C × HashToGroup.Proof.Pad C)) := by
    rw [Fintype.card_prod C.Point, Fintype.card_prod (Fin m → _), Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  let j := Equiv.ofBijective _ (HashToGroup.Proof.join_bijective (C := C))
  rw [inverseBias_eq, ← j.sum_comp, ← Fintype.card_congr j, hc]
  simp only [count, Fintype.sum_option, Option.map_none, Option.map_some, reduceCtorEq, ite_true, ite_false,
    sum_const_zero, add_zero, zero_add, Option.some.injEq, j, Equiv.ofBijective_apply,
    HashToGroup.Proof.join_bijective.1.eq_iff, retryLaw, retryProb, sum_filter]
  congr 2
  · refine sum_congr rfl fun b _ => ?_
    congr 2
    rw [Fintype.sum_prod_type_right, sum_comm, sum_div]
    refine sum_congr rfl fun pad _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun a _ => ?_
    split_ifs
    · simp only [← sum_div]; field_simp
    · simp
  · simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp

namespace Twin
variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} [E.Smooth] (T : Twin E C)

include T in
theorem bits_eq : C.bits = Sec1.clog2 p := by rw [HashToGroup.Proof.Curve.bits, T.p_eq]

theorem halves_eq (X : Vector Byte (2 * C.bytes)) : T.φ₂ (halves C.bytes X) =
    (toField (HashToGroup.Proof.halves (inputEquiv C X)).1, toField (HashToGroup.Proof.halves (inputEquiv C X)).2) := by
  have h (n : ℕ) : T.φ (.ofNat p n) = n := map_natCast T.φ n
  simp only [halves, half, φ₂_mk, h, toField, T.bits_eq, beNat_halves X]

theorem ψ_onBytes (k : Consts C) (X) : T.ψ (onBytes E C.bytes X) = derive k (inputEquiv C X) :=
  (T.ψ_onPairs k _).trans (congrArg _ (T.halves_eq X))

theorem ψ_fourthRoot_onBytes (k : ConstsFourth C) (h2 : IsSquare k.sqrt2) (X) :
    T.ψ (FourthRoot.onBytes E C.bytes X) = deriveFourth k (inputEquiv C X) :=
  (T.ψ_fourthRoot k h2 _).trans (congrArg _ (T.halves_eq X))

/-- The top bits. -/
def padEquiv : Pad p C.bytes ≃ HashToGroup.Proof.Pad C := finCongr (by rw [T.bits_eq])

/-- The coins of the loop. -/
def coinsEquiv {Ω Ω' : Type} (e : Ω ≃ Ω') (k : ℕ) :
    Coins p C.bytes k Ω ≃ (Fin k → Ω') × HashToGroup.Proof.Pad C × HashToGroup.Proof.Pad C :=
  (Equiv.piCongrRight fun _ => e).prodCongr (T.padEquiv.prodCongr T.padEquiv)

theorem I2OSP_eq (x : GF p) (pad : Pad p C.bytes) : ∃ a, Rfc8017.I2OSP (x.val + pad * 2 ^ Sec1.clog2 p) C.bytes = some a ∧
    Rfc8017.OS2IP a.toList = beNat (ofField (T.φ x) (T.padEquiv pad)) := by
  have e : x.val + pad * 2 ^ Sec1.clog2 p = beNat (ofField (T.φ x) (T.padEquiv pad)) := by
    rw [HashToGroup.Proof.beNat_ofField, T.val_φ]; exact congrArg (_ + _ * 2 ^ ·) T.bits_eq.symm
  rw [e]
  exact ⟨_, dif_neg (HashToGroup.Proof.beNat_lt _).not_ge, natOfBytesBE_bytesBE _⟩

theorem write_eq (h : GF p × GF p) (pad : Pad p C.bytes × Pad p C.bytes) :
    (write C.bytes h pad).map (inputEquiv C) = some (join (encode (T.φ₂ h, T.padEquiv pad.1, T.padEquiv pad.2))) := by
  obtain ⟨a, ha, ea⟩ := T.I2OSP_eq h.1 pad.1
  obtain ⟨b, hb, eb⟩ := T.I2OSP_eq h.2 pad.2
  have := beNat_halves ((a ++ b).cast (Nat.two_mul _).symm)
  simp only [Vector.toList_cast, Vector.toList_append, List.take_left', List.drop_left', Vector.length_toList,
    ea, eb] at this
  simp only [write, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
  refine congrArg some (HashToGroup.Proof.halves_bijective.1 ?_)
  rw [HashToGroup.Proof.halves_join]
  exact Prod.ext (HashToGroup.Proof.beNat_injective this.1.symm) (HashToGroup.Proof.beNat_injective this.2.symm)

theorem retry_eq {Ω Ω' : Type} (e : Ω ≃ Ω') {a : Ω → Option (GF p × GF p)} {a' : Ω' → Option (C.F × C.F)}
    (h : ∀ ω, (a ω).map T.φ₂ = a' (e ω)) (k coins) :
    (retry C.bytes k a coins).map (inputEquiv C) = toBytes? a' k (T.coinsEquiv e k coins) := by
  have : HashToGroup.Proof.retry a' k (T.coinsEquiv e k coins).1 = ((List.ofFn coins.1).findSome? a).map T.φ₂ := by
    rw [← findSome_eq, List.map_findSome?, show a' = (Option.map T.φ₂ ∘ a) ∘ e.symm by
      funext ω; simp [h], ← List.findSome?_map, List.map_ofFn]
    congr 2; funext i; exact e.symm_apply_apply _
  rw [toBytes?, this, retry]
  cases (List.ofFn coins.1).findSome? a
  · rfl
  · exact T.write_eq ..

/-- The coins of one try. -/
def tryCoin : Bool × GF p ≃ Bool × C.F := (Equiv.refl _).prodCongr T.φ.toEquiv
def tryCoinR : GF p × Bool ≃ C.F × Bool := T.φ.toEquiv.prodCongr (Equiv.refl _)

theorem INVERT_eq (k : Consts C) (m) (P : E.Point) (coins) :
    (INVERT E C.bytes m P.1 coins).map (inputEquiv C) =
      toBytes? (k.attempt (T.ψ P)) m (T.coinsEquiv T.tryCoin m coins) := by
  obtain ⟨_ | xy, h⟩ := P
  · have : k.attempt (T.ψ ⟨none, h⟩) = fun _ => none := by funext c; rw [ψ_none]; exact if_pos rfl
    rw [this, toBytes?, ← findSome_eq, List.findSome?_eq_none_iff.2 fun _ _ => rfl]; rfl
  · refine T.retry_eq T.tryCoin (fun ⟨c, z⟩ => ?_) m coins
    rw [Consts.attempt, if_neg (T.ψ_ne_zero xy h), Option.map_map]
    refine .trans ?_ (congrArg (Option.map _) (T.TRY_eq k xy h c z))
    rw [Option.map_map]
    congr 1; funext st; exact T.unmix_eq st

theorem fourthRoot_INVERT_eq (k : ConstsFourth C) (h2 : IsSquare k.sqrt2) (m) (P : E.Point) (coins) :
    (FourthRoot.INVERT E C.bytes m P.1 coins).map (inputEquiv C) =
      toBytes? (k.sampleFourth (T.ψ P)) m (T.coinsEquiv T.tryCoinR m coins) :=
  T.retry_eq T.tryCoinR (fun ⟨s, bit⟩ => T.fourthRoot_TRY_eq k h2 P s bit) m coins

theorem getD_eq {o : Option (Vector Byte (2 * C.bytes))} {o'} (h : o.map (inputEquiv C) = o') :
    inputEquiv C (o.getD 0) = o'.getD fun _ => 0 := by
  rw [← h, ← inputEquiv_zero, Option.getD_map]

include T
variable {L : ℕ} (hL : C.bytes = L)

omit [C.Layout] in
theorem bias_onPairs (k : Consts C) : bias (onPairs E) = tv k.mapMixed := bias_congr _ T.ψ.toEquiv (T.ψ_onPairs k)

omit [C.Layout] in
theorem bias_fourthRoot (k : ConstsFourth C) (h2 : IsSquare k.sqrt2) : bias (FourthRoot.onPairs E) = tv k.mapFourth :=
  bias_congr _ T.ψ.toEquiv (T.ψ_fourthRoot k h2)

theorem round_trip (k : Consts C) (hp : p % 8 = 7) {m} (P : E.Point) (coins X)
    (e : INVERT E C.bytes m P.1 coins = some X) : onBytes E C.bytes X = P := by
  have h := T.INVERT_eq k m P coins
  rw [k.attempt_eq (T.p_eq ▸ hp), e] at h
  obtain ⟨ab, h1, h2⟩ := Option.map_eq_some_iff.1 h.symm
  refine T.ψ.injective ((T.ψ_onBytes k X).trans ?_)
  rw [← h2, derive, HashToGroup.Proof.halves_join]
  exact k.sim_roundTrip h1 _

include hL

theorem bias_onBytes (k : Consts C) : bias (onBytes E L) = tv (fromBytes k.mapMixed) := by
  subst hL; exact (bias_congr _ T.ψ.toEquiv (T.ψ_onBytes k)).trans (HashToGroup.Proof.tv_derive k)

theorem bias_fourthRoot_onBytes (k : ConstsFourth C) (h2 : IsSquare k.sqrt2) :
    bias (FourthRoot.onBytes E L) = tv (fromBytes k.mapFourth) := by
  subst hL
  exact (bias_congr _ T.ψ.toEquiv (T.ψ_fourthRoot_onBytes k h2)).trans
    (HashToGroup.Proof.tv_comp _ HashToGroup.Proof.halves_bijective)

theorem inverseBias_INVERT (k : Consts C) (hp : p % 8 = 7) (m) :
    inverseBias (fun P : E.Point => INVERT E L m P.1) =
      (1 / 2) * (∑ b, |k.simLaw m b - 1 / Fintype.card (HashToGroup.Proof.Bytes C × HashToGroup.Proof.Bytes C)| + k.simFail m) := by
  subst hL
  exact (inverseBias_congr _ T.ψ.toEquiv (T.coinsEquiv T.tryCoin m) fun P c =>
    k.attempt_eq (T.p_eq ▸ hp) ▸ T.INVERT_eq k m P c).trans (inverseBias_toBytes? k.simTry m)

theorem inverseBias_fourthRoot_INVERT (k : ConstsFourth C) (h2 : IsSquare k.sqrt2) (m) :
    inverseBias (fun P : E.Point => FourthRoot.INVERT E L m P.1) =
      (1 / 2) * (∑ b, |retryLaw k.sampleFourth m b - 1 / Fintype.card (HashToGroup.Proof.Bytes C × HashToGroup.Proof.Bytes C)|
        + ∑ P, retryProb (k.sampleFourth P) m none / Fintype.card C.Point) := by
  subst hL
  exact (inverseBias_congr _ T.ψ.toEquiv (T.coinsEquiv T.tryCoinR m) fun P c =>
    T.fourthRoot_INVERT_eq k h2 m P c).trans (inverseBias_toBytes? k.sampleFourth m)

theorem jointDist_eq (k : Consts C) (m) :
    jointDist (onBytes E L) (fun P coins => (INVERT E L m P.1 coins).getD 0) =
      jointDist (derive k) (toBytes k.attempt m) := by
  subst hL
  exact jointDist_congr _ T.ψ.toEquiv (T.coinsEquiv T.tryCoin m) (T.ψ_onBytes k) fun P c =>
    (getD_eq (T.INVERT_eq k m P c)).trans (toBytes_eq ..).symm

theorem fourthRoot_jointDist_eq (k : ConstsFourth C) (h2 : IsSquare k.sqrt2) (m) :
    jointDist (FourthRoot.onBytes E L) (fun P coins => (FourthRoot.INVERT E L m P.1 coins).getD 0) =
      jointDist (deriveFourth k) (toBytes k.sampleFourth m) := by
  subst hL
  exact jointDist_congr _ T.ψ.toEquiv (T.coinsEquiv T.tryCoinR m) (T.ψ_fourthRoot_onBytes k h2) fun P c =>
    (getD_eq (T.fourthRoot_INVERT_eq k h2 m P c)).trans (toBytes_eq ..).symm

end Twin

theorem isSquare_sqrt2_384 : IsSquare HashToGroup.Proof.k384.sqrt2 :=
  ⟨(0xc9fa9be1478e8981f1356b605ca6d7f4850fd1ce5c5f061faeb26d6e83fd240ef8abd0b3c9c78262299ed90ddf6ac64d : ℕ),
    (HashToGroup.Proof.cast_eq_of_mod (by decide +kernel)).trans (Nat.cast_mul ..)⟩
theorem isSquare_sqrt2_521 : IsSquare HashToGroup.Proof.k521.sqrt2 :=
  ⟨(2 ^ 391 : ℕ), (HashToGroup.Proof.cast_eq_of_mod (by decide +kernel)).trans (Nat.cast_mul ..)⟩

end HashToGroup
