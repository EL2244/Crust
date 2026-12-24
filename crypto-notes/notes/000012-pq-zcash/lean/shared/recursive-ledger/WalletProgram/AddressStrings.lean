import WalletProgram.CallList
import LedgerRules.ScreenEnd
/-! A shown address string is read back: its fingerprint, its owner, current in its row. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.DevicePress LedgerRules.ChainCircuits.DefaultFormat
variable (S : Setup)
/-- The calls behind pk_j, listed so that pk_j is nonzero unless a listed call gives 0. -/
def strC (au vr : W4) (j : Nat) : Cs where
  D := keyC S.o (pakV S.o au vr j)
/-- premise: keys have the version's length, a word at least, and generated keys pass the key test -/
def EkLen : Vs W4 → Prop | .inl X => 0 < X.len ∧ ∀ s, (X.ek s).length = X.len ∧ X.ok (X.ek s) = true | .inr X => 0 < X.le ∧ ∀ ik j, (X.ek S.o ik j).length = X.le
variable {S}
theorem strC_wf {au vr j} : (strC S au vr j).Wf S := ⟨by simp [strC, keyC, DomainTagNumber.ow, DomainTagNumber.nk, DomainTagNumber.pk], nofun, nofun, nofun⟩
theorem out_long : ∀ {l : List W4}, 3 < l.length → outOf l = none | _ :: _ :: _ :: _ :: _, _ => rfl
theorem put_one (la : Lawful S.o S.T) {V Z a y} (mV : V ∈ DefaultFormat.all S.T.tab) (mZ : Z ∈ DefaultFormat.all S.T.tab) (hV : V.s.has a.j = true) (hZ : Z.s.has y.j = true)
    (e : Z.s.putA S.o y = V.s.putA S.o a) : (Z, y) = (V, a) := by
  have l1 := (la.of mV).lt hV; have l2 := (la.of mZ).lt hZ
  simp only [PS.putA, cons.injEq] at e
  have w := congrArg V.s.un e.1
  rw [(la.of mV).un _ (by omega), (la.of mV).un _ (by omega)] at w
  have j : y.j = a.j := by omega
  have v : Z.s.ver = V.s.ver := by simp only [PS.has, beq_iff_eq] at hV hZ; rw [← hV, ← hZ, j]
  have k := all_eq_true.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 la.ok).2).2 Z mZ) V mV
  simp only [v, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at k
  rw [la.one Z mZ V mV (by simp only [PS.par, v, k.2])]; cases y; cases a; simp_all
theorem str_k (la : Lawful S.o S.T) {b V au vr j cs} (mb : b ∈ S.T.rows) (hv : DefaultFormat.ver b.par S.T.tab j = some V) (ln : EkLen S V.1) (g : Good S cs) (s : (strC S au vr j).Sub cs) :
    let a := V.1.adr S.o b.par au vr j; let l := V.1.s.putA S.o a
    fpOf S l = V.1.s.fp S.o a ∧ (∀ k : Key, k.au = au → k.vr = vr → owns S k l = true) ∧ DefaultFormat.getPub S.o b.par S.T.tab l = some (V.1, a) := by
  intro a l
  have mr := mem_of_find?_eq_some hv; have mV := row_all mr; have L := la.of mV
  have aj : a.j = j := by obtain ⟨V, _⟩ := V; cases V <;> rfl
  have hj : V.1.s.has a.j = true := by rw [aj]; exact find?_some (p := fun Z : Vs W4 × Bool => Z.1.s.has j) hv
  have lt := L.lt hj
  have h7 : V.1.s.has (a.j % 2 ^ 127) = true := by have := L.ver; simp only [PS.has, beq_iff_eq] at hj ⊢; omega
  have nz : a.pk ≠ zero S.o := by rw [Vs.adr_pk, PK.pk, u_on b.on]; exact g.nc.ne (s.D (.tail _ (.tail _ (.head _))))
  have one {c y} (mc : c ∈ S.T.rows) (h : DefaultFormat.getPub S.o c.par S.T.tab l = some y) : y = (V.1, a) :=
    let ⟨⟨_, m⟩, e, u, _⟩ := getPub_spec c.on h; put_one la mV (row_all m) hj u e
  have n3 : outOf l = none ∧ (DefaultFormat.getPub S.o b.par S.T.tab l).isSome = true := by
    obtain ⟨X | X, f⟩ := V
    · have e : a.ek.length = X.len + 1 := congrArg (· + 1) (ln.2 _).1
      have ok : X.ok a.ek.tail = true := (ln.2 _).2
      refine ⟨?_, findSome?_isSome_iff.2 ⟨_, mr, ?_⟩⟩
      · exact out_long (by have := ln.1; simp only [l, PS.putA, length_cons]; omega)
      · have : X.getA S.o l = some a := PS.getA_put L lt h7 e
        simp [this, Option.filter, ok, hj, nz]
    · have e : a.ek.length = X.le + 1 := congrArg (· + 1) (ln.2 _ _)
      refine ⟨?_, findSome?_isSome_iff.2 ⟨_, mr, ?_⟩⟩
      · exact out_long (by have := ln.1; simp only [l, PS.putA, length_cons]; omega)
      · have : X.getA S.o l = some a := PD.getA_put L lt h7 e
        simp [this, Option.filter, hj, nz]
  obtain ⟨y, gp⟩ := Option.isSome_iff_exists.1 n3.2
  obtain ⟨z, ad⟩ : ∃ z, adrOf S l = some z := Option.isSome_iff_exists.1 (findSome?_isSome_iff.2 ⟨b, mb, n3.2⟩ : (adrOf S l).isSome = true)
  obtain ⟨c, mc, u⟩ := exists_of_findSome?_eq_some ad
  cases one mc u
  refine ⟨by rw [fpOf, n3.1, ad]; rfl, fun k p q => ?_, one mb gp ▸ gp⟩
  have : a = V.1.adr S.o S.b0.par k.au k.vr a.j := by rw [aj, p, q]; exact adr_par b.on S.b0.on
  rw [owns, n3.1, ad]; obtain ⟨V, _⟩ := V; cases V <;> exact beq_iff_eq.2 this
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.str_k
#print axioms LedgerRules.HushGames.OnceLinks.strC_wf
