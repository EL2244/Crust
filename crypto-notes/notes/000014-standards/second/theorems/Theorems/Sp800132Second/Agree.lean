import Standards.Sp800132.Lemmas
import Theorems.Sp800132Second

/-! # SP 800-132: the two texts agree -/
namespace Standards.Sp800132Second.Agree
variable {B L n : Nat}

theorem Int_eq (i : Nat) (h) : Int (.ofNatLT i h) = Sp800132.Int i h := Sp800132Second.Int_eq _

theorem salt_eq (purpose : Bits) (rv : RBG n) (h) : salt purpose rv h = Sp800132.salt purpose rv h := by
  cases rv <;> rfl

variable (F : Member B L) (x : Input B)

include F in
theorem takes : Sp800132.Takes B L x.P x.S := ⟨⟨F.sizes.2.1, x.key⟩, x.text, F.sizes.2.2⟩

theorem T_eq (i : Nat) (h) : F.T x (.ofNatLT i h) = Sp800132.T (@F.H) x.P x.S F.C i ⟨takes F x, h⟩ := by
  ext b hb
  have := F.T_eq_sum x (.ofNatLT i h) (Sp800132.U (@F.H) x.P x.S i ⟨takes F x, h⟩) (by rw [Int_eq]; rfl)
    (fun _ => rfl) ⟨b, hb⟩
  have sum (C : Nat) : (if (Sp800132.T (@F.H) x.P x.S C i ⟨takes F x, h⟩)[b] then 1 else 0 : ZMod 2) =
      ∑ j ∈ Finset.Icc 1 C, if (Sp800132.U (@F.H) x.P x.S i ⟨takes F x, h⟩ j).val[b]? = some 1 then 1 else 0 := by
    induction C with
    | zero => simp [Sp800132.T_zero]
    | succ C ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, Sp800132.T_succ, getElem_xor, Sp800132.U]
      simp only [Vector.getElem?_toList, Vector.getElem?_eq_getElem hb]
      generalize (Sp800132.T (@F.H) x.P x.S C i _)[b] = t, (Fips198.HMAC _ (@F.H) _ _ _ _)[b] = u
      revert t u; decide
  rw [← sum] at this
  revert this; simp only [Fin.getElem_fin]
  generalize (F.T x _)[b] = t, (Sp800132.T (@F.H) x.P x.S F.C i _)[b] = u
  revert t u; decide

theorem PBKDF_eq [NeZero (8 * L)] (hC : 1 ≤ F.C) :
    F.PBKDF x = Sp800132.PBKDF (@F.H) F.C x.P x.S x.kLen ⟨x.enough, x.salted, hC⟩ (takes F x) := by
  have some := Sp800132.isSome_PBKDF (@F.H) x.P x.S F.C x.kLen ⟨x.enough, x.salted, hC⟩ (takes F x)
  unfold Member.PBKDF
  cases e : Sp800132.PBKDF (@F.H) F.C x.P x.S x.kLen ⟨x.enough, x.salted, hC⟩ (takes F x) with
  | none => exact dif_yes (Nat.lt_of_not_le fun h => by simpa [e] using some.2 h) ..
  | some mk =>
    have h := some.1 (by simp [e])
    refine (dif_no (Nat.not_lt.2 h) ..).trans (congrArg _ (Vector.ext fun a ha => ?_))
    have : a / (8 * L) < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    rw [Sp800132.getElem_PBKDF _ _ _ _ _ e a ha ⟨takes F x, by omega⟩, ← T_eq F x _ (by omega)]
    simp only [Vector.getElem_ofFn]

/-- Every input of the first text is an input here. -/
theorem inputs [NeZero (8 * L)] (H : Fips198.HashFunction B L) (C : Nat) (P S : Bits) (kLen : Nat) (hk h) :
    Sp800132.PBKDF (@H) C P S kLen hk h = Member.PBKDF ⟨@H, ⟨by have := NeZero.ne (8 * L); omega, h.1.1, h.2.2⟩, C⟩
      ⟨P, S, kLen, hk.1, hk.2.1, h.1.2, h.2.1⟩ := (PBKDF_eq ⟨@H, _, C⟩ ⟨P, S, kLen, _, _, _, _⟩ hk.2.2).symm

/-! ## 5.4 -/

variable {m k a b : Nat} (mk : Vector Bool m)

theorem segment_eq (s : Segment m n) : s.of mk = Sp800132.segment s.start n mk (by simpa using s.within) := by
  ext; simp [Segment.of]

def protection (means : Protection k) : Sp800132.Protection k Bits := ⟨means.protect, means.recover⟩

theorem option1_eq (s : Segment m n) (KDF : Sp800132.KDF m n) :
    (Arrangement.option1a s).DPK mk = some (Sp800132.Option1a mk s.start n s.within) ∧
    (Arrangement.option1b KDF).DPK mk = Sp800132.Option1b KDF mk :=
  ⟨congrArg some (segment_eq ..), rfl⟩

theorem key_eq (s : Segment m n) (input : Segment m a) (KDF : Sp800132.KDF a b) (portion : Segment b n) :
    (Path.direct s).key mk = some (Sp800132.Option2a mk s.start n s.within) ∧
    (Path.derived input KDF portion).key mk =
      Sp800132.Option2b KDF mk input.start portion.start n ⟨input.within, portion.within⟩ := by
  refine ⟨congrArg some (segment_eq ..), ?_⟩
  simp only [Path.key, Sp800132.Option2b, segment_eq mk]
  cases KDF _ <;> simp [segment_eq]

theorem option2_eq (path : Path m k) (means : Protection k) (stored : Bits) (DPK : RBG n) :
    (Arrangement.option2 path means stored).DPK mk =
      (path.key mk).bind (Sp800132.recoverDPK (protection means) · stored n) ∧
    Arrangement.create path means mk DPK =
      .option2 path means <$> (path.key mk).bind (Sp800132.protectDPK (protection means) · DPK) := by
  simp only [Arrangement.DPK, Arrangement.create, Sp800132.recoverDPK, Sp800132.protectDPK, protection]
  cases path.key mk <;> cases DPK <;> simp [Option.map_eq_bind]

theorem reprotect_eq (key : Vector Bool m → Option (Vector Bool k)) (means : Protection k) (old new stored) :
    reprotect key means old new stored = (key new).bind fun K' => (key old).bind fun K =>
      Sp800132.reprotect (protection means) (protection means) K K' stored := rfl

theorem prefixFound_eq (value : Vector Bool n) (part : Bits) :
    prefixFound value part = if h : _ then Sp800132.check value part h else false := by
  simp only [prefixFound, Sp800132.check, ← Vector.toList_inj, toList_first]
  split
  · simp only [List.prefix_iff_eq_take, Vector.length_toList, eq_comm (b := value.toList)]
  · exact decide_eq_false fun e => by have := e.length_le; simp at this; omega

end Standards.Sp800132Second.Agree
