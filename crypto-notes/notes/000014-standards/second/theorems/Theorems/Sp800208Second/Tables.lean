import Theorems.Sp800208
import Theorems.Sp800208Second

/-! # SP 800-208: the two texts agree on LMS and on the parameter sets -/
namespace Standards.Sp800208Second.Agree
open Rfc8391 hiding XMSS XMSSMT PrivateKey XMSS_keyGen getIdx
open Sp800208 (HashFunction Table1 Table9 Table10 Table11 Table12 Table13 Table14 Table15 Table16 Table17)

/-! ## 2, 4, 6.1 and 7.1: LMS and HSS -/

theorem T192 (X : Bytes) (h) : bytesOfBitsMsb (n := 24) (T192 (bitsOfBytesMsb X)) = Sp800208.T192 X h :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj (by
    rw [Sp800208.T192_bits, bitsOfBytesMsb_bytesOfBitsMsb]; exact toList_first ..))

/-- 2.3. -/
def function : Fn → HashFunction
  | .SHA256 => .SHA256 | .SHA256_192 => .SHA256_192 | .SHAKE256_256 => .SHAKE256_256 | .SHAKE256_192 => .SHAKE256_192

theorem function_bijective : Function.Bijective function := by
  refine ⟨fun a b h => ?_, fun H => ?_⟩
  · cases a <;> cases b <;> first | rfl | cases h
  · cases H; exacts [⟨.SHA256, rfl⟩, ⟨.SHA256_192, rfl⟩, ⟨.SHAKE256_256, rfl⟩, ⟨.SHAKE256_192, rfl⟩]

theorem hash (f : Fn) : f.toHash = (function f).hash := by
  cases f <;> simp only [Fn.toHash, Fn.hash_SHA256_192] <;> rfl

theorem tables (f : Fn) : (function f).tables =
    ((List.finRange 4).map fun e => OtsSet.rfc ⟨f, e⟩, (List.finRange 5).map fun k => LmsSet.rfc ⟨f, k⟩) := by
  cases f <;> simp only [OtsSet.rfc, LmsSet.rfc, Fn.toHash, Fn.hash_SHA256_192] <;> rfl

/-- 4. -/
@[reducible] def level (P : Lms) : Sp800208.Level (function P.lms.f) where
  lms := P.lms.rfc
  ots := P.ots.rfc
  approved := by
    rw [tables]
    exact ⟨List.mem_map.2 ⟨P.ots.e, by simp, by rw [← P.same]⟩, List.mem_map.2 ⟨P.lms.k, by simp, rfl⟩⟩

theorem level_surjective {f : Fn} (Q : Sp800208.Level (function f)) :
    ∃ P : Lms, P.lms.f = f ∧ (level P).toLevel = Q.toLevel := by
  obtain ⟨⟨lms, ots⟩, h⟩ := Q
  simp only [tables, List.mem_map] at h
  obtain ⟨⟨e, -, rfl⟩, k, -, rfl⟩ := h
  exact ⟨⟨⟨f, e⟩, ⟨f, k⟩, rfl⟩, rfl, rfl⟩

theorem level_injective {a b : Lms} (h : (level a).toLevel = (level b).toLevel) : a = b := by
  have rank {f g : Fn} (h : f.rank.val = g.rank.val) : f = g := by cases f <;> cases g <;> first | rfl | cases h
  obtain ⟨⟨_, e⟩, ⟨f, k⟩, ⟨⟩⟩ := a; obtain ⟨⟨_, e'⟩, ⟨g, k'⟩, ⟨⟩⟩ := b
  have h₁ : LmsSet.id _ = LmsSet.id _ := congrArg (·.lms.type.val) h
  have h₂ : OtsSet.id _ = OtsSet.id _ := congrArg (·.ots.type.val) h
  simp only [LmsSet.id, OtsSet.id] at h₁ h₂
  rename_i f g
  obtain rfl : f = g := rank (by omega)
  congr <;> omega

/-- 4: the trees of an instance are approved if they have the parameter sets of levels for one hash function. -/
theorem approved (trees : List (Nat × Lms)) : Hss.Approved trees ↔ ∃ (f : Fn) (P : Nat → Sp800208.Level (function f)),
    ∀ t ∈ trees, (level t.2).toLevel = (P t.1).toLevel := by
  simp only [Hss.Approved, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun ⟨f, P, h⟩ a ha b hb => ?_⟩
  · rcases trees with _ | ⟨⟨j, a⟩, trees⟩
    · exact ⟨.SHA256, fun _ => level ⟨⟨.SHA256, 0⟩, ⟨.SHA256, 0⟩, rfl⟩, nofun⟩
    have all (i) : ∃ P : Sp800208.Level (function a.lms.f),
        ∀ t ∈ (j, a) :: trees, t.1 = i → (level t.2).toLevel = P.toLevel := by
      by_cases e : ∃ t ∈ (j, a) :: trees, t.1 = i
      · obtain ⟨t, ht, rfl⟩ := e
        exact ⟨⟨(level t.2).toLevel, by
          simpa only [← show t.2.lms.f = a.lms.f from (h t ht _ List.mem_cons_self).1] using (level t.2).approved⟩,
          fun u hu e => by rw [(h u hu t ht).2 e]⟩
      · exact ⟨level a, fun t ht e' => absurd ⟨t, ht, e'⟩ e⟩
    choose P hP using all
    exact ⟨_, P, fun t ht => hP _ t ht rfl⟩
  · have same (t) (ht : t ∈ trees) : t.2.lms.f = f := by
      obtain ⟨Q, e, e'⟩ := level_surjective (P t.1)
      rw [level_injective ((h t ht).trans e'.symm), e]
    exact ⟨(same a ha).trans (same b hb).symm, fun e => level_injective ((h a ha).trans (e ▸ (h b hb).symm))⟩

open Rfc8554 in
/-- 6.1. -/
def prv {P : Lms} (K : P.Key) : HSS.Prv := ⟨(level P).toLevel, K.rfc⟩

open Rfc8554 in
theorem Lms.keyGen (P : Lms) (I SEED) : (P.keyGen I SEED).toOption.map (fun K => (prv K, K.publicKey)) =
    Sp800208.LMS.generate (level P) ⟨I.output, SEED.output⟩ := by
  let _ := P.lms.rfc; let _ := P.ots.rfc
  obtain ⟨_, _, _ | I⟩ := I
  · rfl
  obtain ⟨_, _, _ | SEED⟩ := SEED
  · have : LMS.generatePrivateKey (LMS.pseudorandom none (some I)) = none :=
      Option.eq_none_iff_forall_ne_some.2 fun sk e => by
        cases (LMS.generatePrivateKey_eq_some.1 e).2.2.2 ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.succ_pos _⟩
    exact (congrArg (· >>= _) this).symm
  · have : LMS.generatePrivateKey (LMS.pseudorandom (some SEED) (some I)) = some (Lms.Key.rfc ⟨I, SEED, 0⟩) :=
      LMS.generatePrivateKey_eq_some.2 (by simp [Lms.Key.rfc, LMS.PrivateKey.Identified, LMS.pseudorandom])
    exact (congrArg (· >>= fun key => some ((⟨(level P).toLevel, key⟩ : HSS.Prv), LMS.publicKey key)) this).symm

open Rfc8554 in
theorem Lms.sign {P : Lms} (K : P.Key) (M C) (h : M.length < limit) (source : HSS.Randomizer)
    (hC : source P.ots.f.n = C.output) :
    (K.sign M C).toOption.map (Prod.map id prv) = HSS.lms_signature M (prv K) source h := by
  let _ := P.lms.rfc; let _ := P.ots.rfc
  change _ = LMS.sign K.rfc M (source P.ots.f.n) h >>= _
  rw [Lms.Key.sign, dif_yes h, hC]
  obtain ⟨_, _, _ | C⟩ := C
  · unfold LMS.sign; split <;> rfl
  change Option.map _ (Except.toOption (match LMS.sign K.rfc M (some C) h with | some (S, next) => _ | _ => _)) = _
  rcases e : LMS.sign K.rfc M (some C) h with _ | ⟨S, next⟩
  · rfl
  · obtain ⟨_, _, -, -, rfl⟩ := LMS.sign_eq_some.1 e; rfl

theorem Hss.device : Hss.publicKey = Sp800208.HSS.External.publicKey ∧
    Hss.signature = Sp800208.HSS.External.signature := ⟨rfl, rfl⟩

theorem all_sets : OtsSet.all.map (·.rfc) = Sp800208.LMOTS.approved ∧ LmsSet.all.map (·.rfc) = Sp800208.LMS.approved :=
  ⟨OtsSet.all_eq, LmsSet.all_eq⟩

/-- 8.2. -/
theorem verify : @Lms.verify = @Sp800208.LMS.verify ∧ @Hss.verify = @Sp800208.HSS.verify := by
  unfold Lms.verify Hss.verify; rw [all_sets.1, all_sets.2]; exact ⟨rfl, rfl⟩

/-- 8.1, 8.2. -/
theorem supports (ots lms) : SupportsLms ots lms ↔ Sp800208.LMS.Conforms (ots.map (·.rfc)) (lms.map (·.rfc)) := by
  have same (l : LmsSet) (o : OtsSet) : l.rfc.hash = o.rfc.hash ↔ l.f = o.f := by
    refine ⟨fun e => ?_, congrArg Fn.toHash⟩
    obtain ⟨f, _⟩ := l; obtain ⟨g, _⟩ := o
    have := congrArg (fun H => (H.B, H.L)) e
    cases f <;> cases g <;> first | rfl | cases this
  have a (o : OtsSet) : o.rfc ∈ Sp800208.LMOTS.approved :=
    all_sets.1 ▸ List.mem_map_of_mem (by obtain ⟨f, e⟩ := o; cases f <;> revert e <;> decide)
  have b (l : LmsSet) : l.rfc ∈ Sp800208.LMS.approved :=
    all_sets.2 ▸ List.mem_map_of_mem (by obtain ⟨f, e⟩ := l; cases f <;> revert e <;> decide)
  cases ots <;> simp [SupportsLms, Sp800208.LMS.Conforms, same, a, b]

/-! ## 5: parameter sets of XMSS and XMSS^MT -/

/-- 5. -/
@[reducible] def family (f : Fn) : Sp800208.Family := {f.rfc with PRFkeygen := f.PRFkeygen}

/-- 5.1 to 5.4 in the first text. -/
@[reducible] def printed : Fn → Sp800208.Family
  | .SHA256 => Sp800208.SHA2_256 | .SHA256_192 => Sp800208.SHA2_192
  | .SHAKE256_256 => Sp800208.SHAKE256_256 | .SHAKE256_192 => Sp800208.SHAKE256_192

theorem families : family = printed := by
  funext f; cases f
  case SHA256_192 =>
    unfold family Fn.rfc Fn.PRFkeygen Fn.keyed
    rw [show Fn.SHA256_192.hash = _ from funext fun M => funext (Fn.hash_SHA256_192 M)]; rfl
  all_goals rfl

theorem table9 : Fn.all.map (fun f => (.ofNat 32 f.wotsId, (family f).toWOTS)) = Table9 := by rw [families]; rfl

/-- 5: a shape as a parameter set of XMSS, with the functions `F`. -/
@[reducible] def xmss (F : Sp800208.Family) (S : Shape) : Sp800208.XMSS :=
  {F with h := S.k, OID := S.OID, height := S.range.2.1}

theorem xmss_tables : XmssSet.all.map (fun s => xmss (family s.f) s.shape) =
    Table10 ++ Table12 ++ Table14 ++ Table16 := by
  rw [families]; rfl

/-- 5: the data of a parameter set of XMSS^MT, which give one in each text. -/
class Setting where
  f : Fn
  (h d : Nat)
  OID : BitVec 32
  layers : 0 < h ∧ h ≤ 64 ∧ d ∣ h ∧ h / d ≤ 32

@[reducible] def xmssmt [s : Setting] : Sp800208.XMSSMT :=
  {family s.f with h := s.h, d := s.d, OID := s.OID, layers := s.layers}

attribute [local instance] xmssmt
open Rfc8391.XMSSMT (h d d_range)

@[reducible] def shape [s : Setting] : Shape :=
  ⟨s.f, h / d, d, Rfc8391.XMSSMT.OID, by
    have ⟨h0, _, hd, _⟩ := s.layers
    have := d_range
    exact ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) this.1, by assumption, this.1, this.2.2.trans_le (by assumption)⟩⟩

instance [s : Setting] : Height shape.k := ⟨s.layers.2.2.2⟩

/-- 5: every shape comes from such data. -/
@[reducible] def setting (S : Shape) : Setting := ⟨S.f, S.h, S.d, S.OID, S.xmssmt.layers⟩

theorem shape_setting (S : Shape) : @shape (setting S) = S ∧ (@xmssmt (setting S)).toXMSSMT = S.xmssmt := by
  refine ⟨?_, rfl⟩
  cases S with | mk f k d OID range => simpa [shape] using ⟨rfl, Nat.mul_div_cancel_left _ range.2.2.1, rfl, rfl⟩

theorem xmssmt_tables : MtSet.all.map (@xmssmt <| setting ·.shape) = Table11 ++ Table13 ++ Table15 ++ Table17 := by
  let row (F : Sp800208.Family) (S : Shape) : Sp800208.XMSSMT :=
    {F with h := S.h, d := S.d, OID := S.OID, layers := S.xmssmt.layers}
  change MtSet.all.map (fun s => row (family s.f) s.shape) = _
  rw [families]; rfl

end Standards.Sp800208Second.Agree
