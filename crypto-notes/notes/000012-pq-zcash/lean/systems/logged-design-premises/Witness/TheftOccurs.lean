import PayingToy.ChainLedgerSide
/-! The toy payment has no logged approval: named with its note and policy, and with its key counted as held, it is a theft. -/
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
variable {L : Type} [Field L] (H : Str → Wd 64) (a : Lnk L)
noncomputable def solo : (par H a).File := ⟨1, 1, fun _ => a.Fk a.z, fun _ => z64, z64, fun _ => none⟩
theorem solo_kd : (o0 H a (yv H a)).kd = (solo H a).kd := rfl
theorem theft_occurs : View.Thf ⟨102, [(m H a, fun _ => q H a)], ms H a, [], [o0 H a (yv H a)], [solo H a]⟩ (· = a.Fk a.z) :=
  ⟨_, .head _, _, .head _, solo_kd H a, _, .head _, 0, ⟨two_pos, 0, by show 0 < 2 ^ 10; omega, .inl rfl⟩, fun S h => by
    show S.card < 1
    rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun p m => (h p m).2.elim (fun n => n ⟨rfl, rfl⟩) fun ⟨_, x, _⟩ => nomatch x⟩
end PayingToy
#print axioms PayingToy.theft_occurs
