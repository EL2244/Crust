import Standards.Rfc10024.Lemmas
import Theorems.Rfc10024Second
import Theorems.Rfc9846Second.AgreeGroups

/-! The two texts of RFC 10024 agree. -/
namespace Standards.Rfc10024Second.Agree
open Fips203 Rfc9846Second Rfc9846Second.Agree
open Rfc10024 (HybridGroup Order)

/-- The group with the parameter set and the order of `F`, and with `E` for ECDHE. -/
abbrev hybrid (F : HybridGroup) (E : Group) : Hybrid := ⟨F.MLKEM, E, F.order matches .mlkemFirst⟩

theorem named : named Rfc10024.X25519MLKEM768.value.toNat =
      hybrid Rfc10024.X25519MLKEM768 (Rfc9846Second.montgomery Rfc7748.X25519 9) ∧
    named Rfc10024.SecP256r1MLKEM768.value.toNat = hybrid Rfc10024.SecP256r1MLKEM768 NistCurve.secp256r1.group ∧
    named Rfc10024.SecP384r1MLKEM1024.value.toNat = hybrid Rfc10024.SecP384r1MLKEM1024 NistCurve.secp384r1.group :=
  ⟨rfl, rfl, rfl⟩

variable (F : HybridGroup) {E : Group} {a b b' : ℕ}

theorem join (kem : Vector Byte a) {ecdhe : Vector Byte b} {ecdhe' : Vector Byte b'} (e : ecdhe.toList = ecdhe'.toList) :
    ((hybrid F E).join kem ecdhe).toList = F.order.join kem ecdhe' := by
  rw [Hybrid.join_eq, e]
  cases h : F.order <;> simp [h, Order.join, Vector.toList_cast]

theorem parts (X) : (hybrid F E).parts a b X = if h : X.length = a + b then some (F.order.split a b X h) else none := by
  split
  · exact (Hybrid.parts_eq_some _).2 ((Order.join_split _ _ ‹_›).symm.trans (join F _ rfl).symm)
  · exact dif_no ‹_› ..

variable {secret Valid} (same : Same E F.ECDHE secret Valid) (k : F.ECDHE.Key)
include same

theorem offer (valid : Valid k) (d z) :
    ((hybrid F E).offer d z (secret k)).map (·.map fun r => (r.1.toList, r.2)) =
      (ML_KEM.KeyGen (P := F.MLKEM) d z).map (·.map fun r => ((F.clientShare r.1 k).toList, r.2)) := by
  obtain ⟨X, e, hX⟩ := Option.map_eq_some_iff.1 (same.share k valid)
  simp only [Hybrid.offer, e]
  rcases ML_KEM.KeyGen (P := F.MLKEM) d z with _ | _ | _ <;> simp [HybridGroup.clientShare, join F _ hX]

theorem answer (valid : Valid k) (X m) :
    ((hybrid F E).answer X m (secret k)).map (·.toOption.map fun r => (r.1.toList, r.2.toList)) =
      (F.server k X m).map (·.map fun r => (r.1.toList, r.2.toList)) := by
  obtain ⟨Y, e, hY⟩ := Option.map_eq_some_iff.1 (same.share k valid)
  obtain ⟨Secret, n, l, share, agree⟩ := E
  obtain rfl : n = _ := same.shareLength
  simp only [Hybrid.answer, HybridGroup.server, parts, ne_eq, dite_not] at e ⊢
  by_cases h : X.length = F.ekLength + F.ECDHE.shareLength <;> simp only [h, ↓reduceDIte] <;> [skip; rfl]
  have := same.agree k _ (F.order.split F.ekLength _ X h).2 rfl
  generalize F.order.split .. = p at *
  by_cases checked : EncapsulationKeyCheck (P := F.MLKEM) p.1 = some p.1 <;>
    cases h₁ : agree (secret k) p.2 <;> cases h₂ : F.ECDHE.sharedSecret k p.2 <;>
    simp_all [throw, throwThe, MonadExceptOf.throw, Except.toOption]
  rcases ML_KEM.Encaps (P := F.MLKEM) p.1 m checked with _ | _ | _ <;> simp [orAbort, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
    HybridGroup.serverShare, HybridGroup.sharedSecret, join F _ hY, join F _ this]

/-- The first text has the check of the decapsulation key as a precondition. -/
theorem finish (dk X h) : ((hybrid F E).finish dk (secret k) X).map (·.toOption.map (·.toList)) =
    (F.client dk k X h).map (·.map (·.toList)) := by
  obtain ⟨Secret, n, l, share, agree⟩ := E
  obtain rfl : n = _ := same.shareLength
  simp only [Hybrid.finish, HybridGroup.client, parts, ne_eq, dite_not, dif_yes h]
  by_cases e : X.length = F.cLength + F.ECDHE.shareLength <;> simp only [e, ↓reduceDIte] <;> [skip; rfl]
  have := same.agree k _ (F.order.split F.cLength _ X e).2 rfl
  generalize F.order.split .. = p at *
  cases h₁ : agree (secret k) p.2 <;> cases h₂ : F.ECDHE.sharedSecret k p.2 <;>
    simp_all [throw, throwThe, MonadExceptOf.throw, Except.toOption]
  cases ML_KEM.Decaps (P := F.MLKEM) dk p.1 h <;> simp [pure, Except.pure, HybridGroup.sharedSecret, join F _ this]

end Standards.Rfc10024Second.Agree
