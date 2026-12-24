import Standards.Sp80056c.Lemmas
import Standards.Sp800108Second.Agree
import Standards.Sp80056cSecond.Lemmas

/-! The two texts of SP 800-56C agree, through translations of the second text's choices into the first's. -/
namespace Standards.Sp80056cSecond
open Sp800108Second
set_option exponentiation.threshold 2040

/-! ## Translations -/

abbrev SHA.first (f : SHA) : Sp80056c.ApprovedHash :=
  ⟨f.block, f.output, f.most, fun x h => f.hash x h, by cases f <;> decide⟩

def AES.cipher : (N : AES) → Fips197.Block → Vector Byte N.key → Fips197.Block
  | AES128 => Fips197.AES_128 | AES192 => Fips197.AES_192 | AES256 => Fips197.AES_256

abbrev firstMode : Mode → Sp80056c.Mode
  | .counter r => .counter r.first
  | .feedback r => .feedback (r.map Counter.first)
  | .doublePipeline r => .doublePipeline (r.map Counter.first)

def firstIV : (m : Mode) → m.IV → (firstMode m).IV
  | .counter _, IV | .feedback _, IV | .doublePipeline _, IV => IV

abbrev Request.first {m : Mode} (q : Request m) (f : Format) : Sp80056c.Expansion (firstMode m) :=
  ⟨q.L, firstIV m q.IV, f.fixed q.Label q.Context q.L, q.positive⟩

/-- `A` has the parameters of `p`, and its function with this salt. -/
structure Matches (p : OneStep) (salt : p.aux.Given) {L : Nat} (A : Sp80056c.Auxiliary L) : Prop where
  output : A.H_outputBits = p.aux.H_outputBits L
  input : A.max_H_inputBits = p.max_H_inputBits
  H : ∀ x h, (p.aux.H L salt x).map (·.toList) = some (A.H x h).toList

/-- `L` fits its encoding, if the format has it. -/
def Request.Fits {m : Mode} (q : Request m) (f : Format) : Prop := .length ∈ f.order → q.L < 2 ^ f.L₂.length

/-- The first text's condition on the lengths of inputs to a PRF with outputs of `h` bits. -/
def Request.Room (h max : Nat) [NeZero h] (f : Format) : {m : Mode} → Request m → Prop
  | .counter r, q => r.length + (f.first.fixed (q.first f).FixedInfo).length < max
  | .feedback r, q =>
    q.IV.length + Sp800108.optionalLength (r.map Counter.first) + (f.first.fixed (q.first f).FixedInfo).length < max ∧
    (ceilDiv q.L h > 1 →
      h + Sp800108.optionalLength (r.map Counter.first) + (f.first.fixed (q.first f).FixedInfo).length < max)
  | .doublePipeline r, q =>
    h + Sp800108.optionalLength (r.map Counter.first) + (f.first.fixed (q.first f).FixedInfo).length < max

namespace Agree

/-! ## Strings and tables -/

theorem hybrid : @hybrid = @Sp80056c.hybrid := rfl

theorem bits : bits = Sp80056c.bits := funext bits_eq

theorem turn' (X : Bits) : turn' X = Sp80056c.regroup X := by
  have get (X : Bits) (j) (hj : j < X.length) :
      (Sp800108Second.turn' X)[j]? = X[8 * (j / 8) + (min 8 (X.length - 8 * (j / 8)) - 1 - j % 8)]? := by
    rw [List.getElem?_eq_getElem (by simpa), List.getElem?_eq_getElem (by omega)]
    simp [Sp800108Second.turn', turn, opposite]
  have ext {X Y : Bits} (e : X.length = Y.length) (h : ∀ j < X.length, X[j]? = Y[j]?) : X = Y :=
    List.ext_getElem e fun j a b => by simpa [a, b] using h j a
  fun_induction Sp80056c.regroup X with
  | case1 a b c d e f g h X ih =>
    refine ext (by simp) fun j hj => ?_
    simp only [length_turn', List.length_cons] at hj
    rw [get _ _ (by simpa), ← ih]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
    | j + 8 =>
      simp only [List.getElem?_cons_succ, List.length_cons]
      rw [get _ _ (by omega), show ∀ n, 8 * ((j + 8) / 8) + (min 8 (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 8 * ((j + 8) / 8)) - 1 - (j + 8) % 8) =
        8 * (j / 8) + (min 8 (n - 8 * (j / 8)) - 1 - j % 8) + 8 by omega]
      rfl
  | case2 X short =>
    have : X.length < 8 := Nat.lt_of_not_le fun h => by
      match X, h with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact short _ _ _ _ _ _ _ _ _ rfl
    refine ext (by simp) fun j hj => ?_
    rw [length_turn'] at hj
    rw [get _ _ hj, List.getElem?_reverse hj]
    congr 1; omega

theorem turned {d : Nat} : @turned d = Sp80056c.regrouped := by
  funext H X
  rw [← Vector.toList_inj, Sp800108Second.turned, ← turn'_toList, turn', turn']
  simp [Sp80056c.regrouped, List.take_of_length_le]

theorem hashes : [SHA.SHA1, .SHA224, .SHA256, .SHA512_224, .SHA512_256, .SHA384, .SHA512, .SHA3_224, .SHA3_256,
      .SHA3_384, .SHA3_512].map SHA.first =
    open Sp80056c in [SHA_1, SHA_224, SHA_256, SHA_512_224, SHA_512_256, SHA_384, SHA_512, SHA3_224, SHA3_256,
      SHA3_384, SHA3_512] := by
  simp only [List.map, SHA.first, SHA.hash, turned]; rfl

theorem ciphers : Sp80056c.Extraction.CMAC AES.AES128.cipher = Sp80056c.AES_128_CMAC ∧
    Sp80056c.Extraction.CMAC AES.AES192.cipher = Sp80056c.AES_192_CMAC ∧
    Sp80056c.Extraction.CMAC AES.AES256.cipher = Sp80056c.AES_256_CMAC := ⟨rfl, rfl, rfl⟩

theorem S : S = Sp80056c.S := rfl

theorem defaultSalt (f : SHA) : f.defaultSalt = (Sp80056c.HMAC.default_salt f.first).toList := rfl

theorem kmacSalt (v : Variant) : kmacSalt v = Sp80056c.KMAC.default_salt v.first := by cases v <;> rfl

theorem cmacSalt (N : AES) (max) :
    (Extractor.cmac N).defaultSalt = (Sp80056c.Extraction.CMAC N.cipher max).default_salt.toList := rfl

theorem saltOr (d : Salt) (salt : Option Bytes) : saltOr d salt = Sp80056c.effective d (salt.getD []) := by
  match salt with | none | some [] | some (_ :: _) => rfl

theorem supports (f : SHA) (v : Variant) (N : AES) (c d s) :
    ((Auxiliary.hash f).Supports s ↔ f.first.supports s) ∧ ((Auxiliary.hmac f d).Supports s ↔ f.first.supports s) ∧
    ((Auxiliary.kmac v c d).Supports s ↔ Sp80056c.KMAC.supports v.first s) ∧
    ((Extractor.hmac f).Supports s ↔ f.first.supports s) ∧ ((Extractor.cmac N).Supports s ↔ Sp80056c.CMAC.supports s) := by
  cases v <;> simp [Auxiliary.Supports, Extractor.Supports, Sp80056c.ApprovedHash.supports, Sp80056c.KMAC.supports,
    Sp80056c.CMAC.supports, Variant.first]

theorem HMAC (f : SHA) (K) : Extends (Sp80056c.HMAC_hash f.first) K (f.HMAC K) := Sp800108Second.Agree.hmac _ _ K

theorem mostHMAC (f : SHA) : ∀ m ∈ f.mostHMAC, m + 1 = (Sp80056c.HMAC_hash f.first).max := by
  cases f <;> rintro _ ⟨⟩ <;> rfl

/-- The bounds on `max_H_inputBits`. For HMAC with SHA-3 only the first text has one. -/
theorem most (f : SHA) (v c d max) : (Auxiliary.hash f).most = f.first.limit ∧ (Auxiliary.kmac v c d).most = none ∧
    ((∀ m ∈ (Auxiliary.hmac f d).most, max ≤ m) ↔ f.first.limit = none ∨ max < (Sp80056c.HMAC_hash f.first).max) := by
  refine ⟨rfl, rfl, ?_⟩
  have := mostHMAC f
  cases f <;> simp [Auxiliary.most] at this ⊢ <;> omega

/-! ## One step -/

theorem option1 (f max valid L) : Matches ⟨.hash f, max, valid⟩ () (Sp80056c.Option1 (L := L) f.first max valid.2) :=
  ⟨rfl, rfl, fun _ h => congrArg _ (dif_yes (fun m hm => Nat.le_trans h (valid.2 m hm)) ..)⟩

theorem option2 (f d max valid salt L h) :
    Matches ⟨.hmac f d, max, valid⟩ salt (Sp80056c.Option2 (L := L) f.first max (salt.getD []) d h) :=
  ⟨rfl, rfl, fun x hx => by
    simp only [Auxiliary.H, bits, saltOr]
    rw [HMAC f ⟨Sp80056c.bits _, by simpa using h.2.1⟩ x (Nat.lt_of_le_of_lt hx h.2.2)]; rfl⟩

theorem option3 (v c d max valid salt L h) (positive : 0 < (Auxiliary.kmac v c d).H_outputBits L) :
    Matches ⟨.kmac v c d, max, valid⟩ salt
      (Sp80056c.Option3 (L := L) v.first ((Auxiliary.kmac v c d).H_outputBits L) max (salt.getD []) d h
        ⟨positive, match c with | .fixed _ listed => .inr listed | .L => .inl rfl⟩) :=
  ⟨rfl, rfl, fun x _ => by
    simp only [Auxiliary.H, bits, saltOr]
    rw [Sp800108Second.Agree.KMAC v _ _ _ _ (by simp [Sp80056cSecond.S]; omega)]
    simp only [Sp80056c.Option3, ← turned, ← turn', ← S]; rfl⟩

/-- Every length of output that the first text takes under Option 3 is a choice of the second. -/
theorem option3_onto (v) (d : Salt) (max) (positive : 0 < max) (salt : Option Bytes) (L n h allowed) :
    ∃ c, Matches ⟨.kmac v c d, max, positive, nofun⟩ salt
      (Sp80056c.Option3 (L := L) v.first n max (salt.getD []) d h allowed) := by
  obtain rfl | listed := allowed.2
  · exact ⟨.L, option3 v .L d max _ salt _ h allowed.1⟩
  · exact ⟨.fixed n listed, option3 v (.fixed n listed) d max _ salt _ h allowed.1⟩

theorem oneStep {p salt L} {A : Sp80056c.Auxiliary L} (same : Matches p salt A) (Z FixedInfo) :
    (p.KDM Z salt L FixedInfo).toOption = Sp80056c.OneStep.KDM A Z FixedInfo := by
  have length : ((Binary.bigEndian 32).digits 0 ++ Sp80056cSecond.bits Z ++ FixedInfo : Bits).length =
      32 + 8 * Z.length + FixedInfo.length := by simp [bits_eq, Binary.bigEndian]; omega
  refine Option.map_injective (fun _ _ => Vector.toList_inj.1) ?_
  rw [Sp80056c.OneStep.KDM_eq]
  simp only [OneStep.KDM, length, ← Sp800108.ceilDiv_le_iff (m := L)]
  obtain ⟨output, max, H, allowed⟩ := A
  obtain ⟨rfl, rfl, same⟩ : output = _ ∧ max = _ ∧ _ := ⟨same.output, same.input, same.H⟩
  split; · rw [dif_no (by omega)]; rfl
  split; · rw [dif_no (by dsimp only at *; omega)]; rfl
  split; · rw [dif_no (by dsimp only at *; omega)]; rfl
  rw [dif_yes (by dsimp only at *; omega)]
  have : NeZero L := ⟨‹_›⟩
  refine .trans ?_ (leftmost_of_has (B := fun i => Sp80056c.OneStep.K ⟨_, _, @H, allowed⟩ Z FixedInfo (by dsimp only; omega) i)
    (K := fun i _ => p.aux.H L salt ((Binary.bigEndian 32).digits i ++ Sp80056cSecond.bits Z ++ FixedInfo))
    fun i _ _ => by simp only [digits_bigEndian, bits]; exact same ..)
  cases leftmost (h := p.aux.H_outputBits L) L _ <;> rfl

/-! ## Two steps -/

section
variable {F : Sp800108.Family} {K_DK : F.S} {prf : PRF F.h} {K : Bits} (ext : Extends F K_DK (prf K))
  {m : Mode} (f : Format) (q : Request m) (fits : q.Fits f)
include ext fits

theorem KDF_of_room (room : q.Room F.h F.max f) :
    (KDF prf m f K q.Label q.Context q.IV q.L).toOption = Sp80056c.KDF F f.first K_DK (q.first f) := by
  obtain ⟨t, e, fills⟩ := Sp800108Second.Agree.template f q.Label q.Context q.L fits
  cases m <;> simp only [Request.Room] at room <;> refine .trans ?_ (dif_yes room ..).symm <;> simp only [KDF, e]
  · exact Sp800108Second.Agree.counterMode ext fills ..
  · exact Sp800108Second.Agree.feedbackMode ext fills ..
  · exact Sp800108Second.Agree.doublePipelineMode ext fills ..

/-- For a PRF that refuses what the first text's does not take, the condition on lengths is not needed. -/
theorem KDF (exact : ∀ x, ¬x.length < F.max → prf K x = none) :
    (KDF prf m f K q.Label q.Context q.IV q.L).toOption = Sp80056c.KDF F f.first K_DK (q.first f) := by
  refine Classical.byCases (KDF_of_room ext f q fits) fun room => ?_
  obtain ⟨t, e, fills⟩ := Sp800108Second.Agree.template f q.Label q.Context q.L fits
  have short {x y} (h : (prf K x).map (·.toList) = some y) : x.length < F.max :=
    Classical.byContradiction fun c => by simp [exact x c] at h
  have one : 1 ≤ ceilDiv q.L F.h := Nat.lt_of_not_le fun c => by
    have := Sp800108.ceilDiv_le_iff.1 c; have := q.positive; omega
  have : ∀ X, Sp800108Second.KDF prf m f K q.Label q.Context q.IV q.L ≠ .ok X := fun X ok => room <| by
    cases m <;> simp only [Sp800108Second.KDF, e, Request.Room] at ok ⊢
    · obtain ⟨B, -, has⟩ := has_of_leftmost (derive_eq_ok.1 ok).2 []
      simpa [fills _ _] using short (has 1 (by omega) one)
    · obtain ⟨B, B₀, has⟩ := has_of_leftmost (derive_eq_ok.1 ok).2 q.IV
      have next := (orbit_has ..).1 (B₀ ▸ has :)
      have a := short (next 1 (by omega) one)
      simp only [fills _ _, Sp800108Second.Agree.optional, Sp800108.Order.length_input, Vector.length_toList, B₀] at a
      refine ⟨a, fun c => ?_⟩
      have b := short (next 2 (by omega) c)
      simp only [fills _ _, Sp800108Second.Agree.optional, Sp800108.Order.length_input, Vector.length_toList,
        has.length 1 (by omega) one] at b
      exact b
    · obtain ⟨B, -, has⟩ := has_of_leftmost (derive_eq_ok.1 ok).2 []
      obtain ⟨_, a, -⟩ := Option.map_eq_some_iff.1 (has 1 (by omega) one)
      obtain ⟨A, -, a⟩ := Option.bind_eq_some_iff.1 a
      simpa [fills _ _, Sp800108Second.Agree.optional] using short (congrArg _ a)
  cases m <;> simp only [Request.Room] at room <;> refine .trans ?_ (dif_no room ..).symm <;>
    exact match e : Sp800108Second.KDF .. with | .ok X => (this X e).elim | .error _ => rfl

end

theorem mapError {α : Type} (x : Except Sp800108Second.Error α) : (x.mapError Error.expansion).toOption = x.toOption := by
  cases x <;> rfl

theorem twoStep_hmac (f m format Z) (q : Request m) (salt : (Sp80056c.Extraction.HMAC f.first).Salt)
    (fits : q.Fits format) :
    (TwoStep.KDM ⟨.hmac f, m, format⟩ Z q ⟨salt, salt.2.1⟩).toOption =
      Sp80056c.TwoStep.KDM (.HMAC f.first) format.first Z (q.first format) salt := by
  simp only [TwoStep.KDM, TwoStep.extract, TwoStep.expand, Sp80056c.TwoStep.KDM, Extractor.MAC, Extractor.PRF, bits]
  split
  · rw [HMAC f ⟨_, by simp [salt.2.2]⟩ _ (by simpa)]
    exact (mapError _).trans (KDF (HMAC f ⟨_, _⟩) _ q fits (Sp800108Second.Agree.hmac_none _ _))
  · rw [SHA.HMAC, Sp800108Second.Agree.hmac_none _ _ _ (by rwa [length_bitsOfBytesMsb])]; rfl

theorem twoStep_cmac (N : AES) (max m format Z) (q : Request m) (salt : Vector Byte N.key) (h)
    (fits : q.Fits format) (room : q.Room 128 max format) :
    (TwoStep.KDM ⟨.cmac N, m, format⟩ Z q ⟨salt.toList, h⟩).toOption =
      Sp80056c.TwoStep.KDM (.CMAC N.cipher max) format.first Z (q.first format) salt := by
  have key : bytesOfBitsMsb (first (8 * N.key) (bitsOfBytesMsb salt) (by simp)) = salt :=
    Vector.toList_inj.1 (bitsOfBytesMsb_inj (by simp [bitsOfBytesMsb_bytesOfBitsMsb, List.take_of_length_le]))
  have : N.CMAC (bitsOfBytesMsb salt) (bitsOfBytesMsb Z) = (Sp80056c.Extraction.CMAC N.cipher max).MAC salt Z := by
    simp only [AES.CMAC, PRF.cmac, length_bitsOfBytesMsb, Vector.length_toList, ↓reduceDIte, key]
    cases N <;> rfl
  simp only [TwoStep.KDM, TwoStep.extract, TwoStep.expand, Sp80056c.TwoStep.KDM, Extractor.MAC, Extractor.PRF, bits, this]
  exact (mapError _).trans (KDF_of_room (Sp800108Second.Agree.cmac _ max _) _ q fits room)

/-- Where the two texts agree on each expansion, they agree on several. -/
theorem multiple (p : TwoStep) (E : Sp80056c.Extraction) (Z) {m} (q : Fin m → Request p.mode) (salt salt' h h')
    (each : ∀ i, (p.KDM Z (q i) salt).toOption = Sp80056c.TwoStep.KDM E p.format.first Z ((q i).first p.format) salt') :
    (p.multiple Z q salt h).toOption.map (fun X => List.ofFn fun i => (X i).toList) =
      (Sp80056c.Multiple.KDM E p.format.first Z (List.ofFn fun i => (q i).first p.format) salt' h').map
        Sp80056c.Outputs.toList := by
  have all {m} {L : Fin m → Nat} (f : (i : Fin m) → Except Error (Vector Bool (L i))) :
      (all f).toOption.map (fun X => List.ofFn fun i => (X i).toList) =
        (List.ofFn fun i => (f i).toOption.map (·.toList)).mapM id := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Sp80056cSecond.all, List.ofFn_succ, List.mapM_cons, ← ih]
      cases f 0 <;> cases Sp80056cSecond.all (fun i : Fin m => f i.succ) <;>
        simp [Except.bind, Except.map, Except.toOption, List.ofFn_succ]
  have none (g : Fin m → Option Bits) (e : ∀ i, g i = none) : (List.ofFn g).mapM id = none := by
    match m, h.1 with | _ + 2, _ => simp [List.ofFn_succ, e]
  have : (Sp80056c.Multiple.KDM E p.format.first Z (List.ofFn fun i => (q i).first p.format) salt' h').map
      Sp80056c.Outputs.toList = (List.ofFn fun i => (p.KDM Z (q i) salt).toOption.map (·.toList)).mapM id := by
    simp only [each, Sp80056c.Multiple.KDM, Sp80056c.TwoStep.KDM]
    cases E.MAC salt' Z with
    | none => exact (none _ fun _ => rfl).symm
    | some K => exact (Sp80056c.Multiple.for_eq ..).trans (List.mapM_map (g := id).symm.trans (by rw [List.map_ofFn]; rfl))
  rw [this]
  simp only [TwoStep.multiple, TwoStep.KDM]
  cases p.extract Z salt with
  | error _ => exact (none _ fun _ => rfl).symm
  | ok K => exact all _

theorem fixedInfo (p : TwoStep) (q : Request p.mode) (fits : q.Fits p.format) :
    p.fixedInfo q = some (p.format.first.fixed (q.first p.format).FixedInfo) := by
  obtain ⟨t, e, fills⟩ := Sp800108Second.Agree.template p.format q.Label q.Context q.L fits
  rw [TwoStep.fixedInfo, e]
  exact congrArg some (fills ..)

end Agree
end Standards.Sp80056cSecond
