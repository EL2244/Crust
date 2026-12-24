import Join.PressWorld
/-! The premises salts and keyed read h on inputs whose first 32 bytes are the salt or the key. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
variable {E B L Gc Gs Cs Sp A K K' : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {r : Row} [NeZero r.S] [NeZero r.P]
  {p : Plan E B L Gc Gs Cs Sp A r} {a : ℕ} [NeZero a] {C : Car} {σ : Ser p} {Q : p.Reading a 7 C.Hd (bytes C).Port Unit Unit C.Chal}
  {R : Kit (bytes C)} {Y : Wire (bytes C)} {Z : Circ E L (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit}
  (U : Press σ Q R Y P F wit)
/-- The first query at a digest of 60 bytes. -/
def Press.qf (c : C.Cl) (e : U.Req) (d : Wd 60) : (bytes C).Qry := .step U.id 0 (.inl (U.x e)) (Y.dg.symm (d.1, 0)) c
theorem Press.qf_inj (c e) : Function.Injective (U.qf c e) := fun _ _ h =>
  Subtype.ext (Prod.mk.inj (Y.dg.symm.injective (Qry.step.inj h).2.2.2.1)).1
theorem Setup.stale {V : Side L} {Us Gb : Type} [Fintype Us] [Fintype Gb] {rd} (T : Setup U V Us rd) (fl n δ d0 b0 o0 Ad asks)
    (c : C.Cl) {prf : ℝ} : let X := T.world (Gb := Gb) fl n δ d0 b0 o0 Ad asks
    X.Hit (fun Ys => (X.Pv Ys).kl) (fun Ys => (X.Pv Ys).first) ≤
      X.Hit (fun _ => Law.uniform (Wd 60)) (fun Ys e _ => (T.on Ys).qf c e) + prf →
    X.Pr (fun _ o => o.stopped) X.last ≤ 2 * (n * (n / 2 ^ 480) + prf) + n * (n / Fintype.card C.Link) := fun k =>
  (World.stale _ _ (fun Ys e _ => (T.on Ys).qf_inj c e) k).trans_eq (by
    rw [show Fintype.card (Wd 60) = 2 ^ 480 from (card_vector (α := Byte) 60).trans (by
      rw [Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]), Nat.cast_pow, Nat.cast_ofNat]; rfl)
end LoggedLedger.Frame
