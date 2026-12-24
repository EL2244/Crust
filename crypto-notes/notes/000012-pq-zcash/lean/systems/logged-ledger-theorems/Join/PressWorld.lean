import Join.ByteDevice
import Join.RealFormatLink
/-! A World from a Press: uniform keys, honest wires, ideal words; the approval and the width classes of the kit. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
variable {E B Gc Gs Cs Sp A K K' : Type} [Field E] [Field B] [Algebra (ZMod 2) B] [Algebra E B] [CharP B 2] [Fintype E] [Fintype B]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {C : Car}
section
variable {L : Type} [Field L] [Algebra (ZMod 2) L] [Algebra B L] [IsScalarTower (ZMod 2) B L] [Algebra E L] [Fintype L]
  {r : Row} [NeZero r.S] [NeZero r.P] {p : Plan E B L Gc Gs Cs Sp A r} {a : ℕ} [NeZero a] {σ : Ser p}
def Ser.pcw (σ : Ser p) : (Fin 7 → L) ↪ Wd 112 := rep (.refl _) σ.sL
noncomputable def Ser.pc (σ : Ser p) (q : (bytes C).Port) : Fin 7 → L := parse σ.pcw q.2.1
def mu (hm : Hm L) (_ : C.Hd) (i : Fin 7) (j : Fin 3) : L := hm ⟨i + j, by omega⟩
variable {Q : p.Reading a 7 C.Hd (bytes C).Port Unit Unit C.Chal} {R : Kit (bytes C)} {Y : Wire (bytes C)}
  {Z : Circ E L (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit} (U : Press σ Q R Y P F wit) (V : Side L)
noncomputable abbrev fm (R : Kit (bytes C)) (Y : Wire (bytes C)) := Wire.fmt (S := (framed R Y).sys) Y
/-- The circuit computes the ledger's maps; requests name a key, a plan and k, and pass the device's tests good. -/
structure Setup (Us : Type) (rd : Wd 48 ≃ (Fin 3 → L)) extends Reads ((fm R Y).heads (framed_is R Y)) V.par where
  rk : Gc → ℕ
  ord : Z.Ord rk
  dj : Disjoint P.A F.A
  lays : p.Lays Q.Yf (Circ.link P F (mu V.hm) σ.pc)
  l0 : 0 < r.l
  eK : Wd 32 ≃ (K → E)
  eZ : Wd 32 ≃ (K' → E)
  hrd : V.rd = rd
  hP : ∀ k, V.Pk k = P.fn (eK k)
  hF : ∀ z, V.rd (V.Fk z) = F.fn (eZ z)
  hpc : pc = σ.pc
  ty : appr U.id
  apart : ∀ id b l, typed id b l → ¬ appr id
  who : U.Req → Us × V.par.Req
  k : U.Req → Wd 32
  good : (Us → Wd 48) → U.Req → Prop
  tests : ∀ Ys e, good Ys e → (who e).2.Ok ∧ V.par.tid (who e).2.sd = msg (U.x e)
attribute [instance] Press.fin
namespace Setup
variable {U V} {Us : Type} [Fintype Us] {rd : Wd 48 ≃ (Fin 3 → L)} (T : Setup U V Us rd)
/-- The devices with public words Ys; each computes pc itself. -/
noncomputable def on (Ys : Us → Wd 48) : Press σ Q R Y P F wit :=
  { U with Req := {e // T.good Ys e}, fin := inferInstance, x := fun e => U.x e,
           pc := fun e => σ.pcw (V.par.Lk (T.k e) (Ys (T.who e).1)) }
theorem opens (z : Us → Wd 32) (e : (T.on (V.Fk ∘ z)).Req) : ∃ v, (Circ.link P F (mu V.hm) σ.pc ((T.on _).device.x e)
    ((T.on _).device.y e)).Holds v ∧ v ∘ P.key = T.eK (T.k e.1) ∧ v ∘ F.key = T.eZ (z (T.who e.1).1) :=
  (Circ.link_iff T.ord P F _ _ _ _).2 T.dj _ _ ((parse_eq _ _).trans (by rw [← T.hP, ← T.hF]; rfl))
theorem three (p : Plan E B L Gc Gs Cs Sp A r) : Nonempty (Fin 3 ↪ L) := Function.Embedding.nonempty_of_card_le (by simp [p.hL])
variable {Gb : Type} [Fintype Gb] (fl : (framed R Y).sys.Ask → Law (Gb × (framed R Y).sys.Ans)) (n δ : ℕ)
  (d0 : (framed R Y).sys.Rec × (fm R Y).Head) (b0 : (framed R Y).sys.Body) (o0 : Out (fm R Y) V.par)
  (Ad : ∀ Ys, (T.on Ys).device.prover.Adv Gb (Out (fm R Y) V.par)) (asks : ∀ Ys, (Ad Ys).Asks n)
noncomputable def world : World (framed_is R Y) V.par where
  toReads := T.toReads
  Gb := Gb
  U := Us
  Ω0 := Us → Wd 32
  Ω1 := Us → Fin 3 ↪ L
  fl := fl
  Q := n
  δ := δ
  d0 := d0
  b0 := b0
  o0 := o0
  apart := T.apart
  Pv Ys := (T.on Ys).device.prover
  who _ e := T.who e.1
  ty _ := T.ty
  one Ys := (T.on Ys).world.1
  req Ys e := ⟨(T.tests Ys _ e.2).1, (T.tests Ys _ e.2).2, T.k e.1, (congrFun T.hpc _).trans (parse_eq _ _)⟩
  fit Ys := (T.on Ys).world.2
  μ0 := Law.uniform _
  zs := id
  coins z := (T.on _).device.coins fun e => (T.opens z e).choose
  z1 z := (T.on _).device.z1 T.lays T.l0 fun e => (T.opens z e).choose_spec.1
  μ1 := haveI := three p; Law.uniform _
  ys ω u := z47 (rd.symm (ω u))
  A := Ad
  asks := asks
/-- The premise link of loose_mean. -/
noncomputable def linked : (T.world fl n δ d0 b0 o0 Ad asks).Linked Us V.Pk (fun z => rd (V.Fk z)) (cutL rd) V.hm :=
  haveI := three p
  linked_real V (framed R Y) _ rd T.hrd (.refl _) id (unif_of_pr uniform_P) fun _ _ => rfl
end Setup
/-- Over the constants of G'', for any family of setups on one pair of maps: the last term of theft is U 2^-119. -/
theorem loose_real {Ω Us Gb : Type} [Fintype Ω] [Fintype Us] [Fintype Gb] {ν : Law Ω} {rd} {R : Ω → Kit (bytes C)}
    {Y : Ω → Wire (bytes C)} {Q : Ω → p.Reading a 7 C.Hd (bytes C).Port Unit Unit C.Chal}
    {U : ∀ o, Press σ (Q o) (R o) (Y o) P F wit} {V : Ω → Side L} (T : ∀ o, Setup (U o) (V o) Us rd) {Pk Fk}
    (hV : ∀ o, (V o).Pk = Pk ∧ (V o).Fk = Fk) (u : Unif ν fun o => (V o).hm) (hU : Fintype.card Us ≤ 2 ^ 254)
    (fl : ∀ _o, _) (n δ : Ω → ℕ) (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _) (Ad : ∀ _o, _) (asks : ∀ _o, _) :
    let X := fun o => (T o).world (Gb := Gb) (fl o) (n o) (δ o) (d0 o) (b0 o) (o0 o) (Ad o) (asks o)
    ν.E (fun o => (X o).μ1.P fun ω => (X o).Loose ((X o).ys ω)) ≤ Fintype.card Us / 2 ^ 119 :=
  loose_mean (S := fun o => (framed (R o) (Y o)).sys) (Pk := Pk) (Fk := fun z => rd (Fk z)) _
    (fun o => (hV o).1 ▸ (hV o).2 ▸ (T o).linked _ _ _ _ _ _ _ _) u p.hL card_key hU (cutL_fib rd)
/-- Byte writers exist; words of 32 and 48 bytes read as keys and as L^3. -/
theorem ser_exists (p : Plan E B L Gc Gs Cs Sp A r) (z : ℕ) : (∃ σ : Ser p, σ.z = z) ∧ Nonempty (Wd 32 ≃ (Fin 32 → E)) ∧
    Nonempty (Wd 48 ≃ (Fin 3 → L)) := by
  have c : ∀ n, Fintype.card (Wd n) = 256 ^ n := fun n => (card_vector (α := Byte) n).trans (by rw [Fintype.card_fin])
  exact ⟨⟨⟨(Fintype.equivOfCardEq (by rw [c, p.hB]; rfl)).toEmbedding, (Fintype.equivOfCardEq (by rw [c, p.hL]; norm_num)).toEmbedding,
    Fintype.equivOfCardEq (by simp [rank_16 p.hB]), finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr p.ew.symm), z⟩, rfl⟩,
    ⟨Fintype.equivOfCardEq (by simp only [c, Fintype.card_fun, p.hE, Fintype.card_fin])⟩,
    ⟨Fintype.equivOfCardEq (by rw [c, Fintype.card_fun, p.hL, Fintype.card_fin, ← pow_mul, show 256 = 2 ^ 8 from rfl, ← pow_mul])⟩⟩
end

variable [Algebra (ZMod 2) C.K] [Algebra B C.K] [IsScalarTower (ZMod 2) B C.K] [Algebra E C.K]
  {p : Plan E B C.K Gc Gs Cs Sp A rowP} {σ : Ser p} {Q : p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal}
  {R : Kit (bytes C)} {Y : Wire (bytes C)} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit}
/-- The approval of Kit.Built, at the plain set. -/
theorem Press.built (U : Press σ Q R Y P F wit) {rk} (o : Z.Ord rk) {hm} (lays : p.Lays Q.Yf (Circ.link P F (mu hm) σ.pc))
    (u : Unif (R.law U.id 0) Q.w1 ∧ Unif (R.law U.id 1) Q.w2 ∧ Unif (R.law U.id 2) Q.w3)
    (par : R.ε U.id = εA ∧ R.ℓ U.id = 1024 ∧ (R.slots U.id).card ≤ 1)
    (rel : ∀ hd q k z, σ.pc q = P.fn k + full (mu hm hd) (F.fn z) → R.Rel U.id hd q (wit k z)) :
    ∃ T : Signer (bytes C) B, (framed R Y).Appr U.id T :=
  ⟨⟨E, Gc, Gs, Cs, Sp, A, K, K', _, 7, p, Z, P, F, _, _, _, _, _, _, _, _, _, wit, mu hm, σ.pc⟩, U.kind,
    ⟨(by decide : 7 ≤ 64), rk, o⟩, u, par, lays, rel⟩
/-- Two width classes. -/
theorem std_widths (R : Kit (bytes C)) {node fill gap lM mid cgap lO lI lC lS dep plc nx g} (hn : ∀ id, node id = false ↔ R.leaf id)
    (r : NRow) {Ws} (hs : r.W r.cm ≤ Ws) (w0 : 0 < r.W r.dg ∧ 0 < r.W 64) :
    let Y := Wire.std C node fill gap lM mid cgap lO lI lC lS dep plc nx g
    (framed R Y).Widths ((fm R Y).heads (framed_is R Y)) r Ws fun k : Bool => bif k then r.W 64 else r.W r.dg :=
  ⟨hs, fun id => by
    show (if R.leaf id then _ else _) ≤ bif node id then _ else _
    cases n : node id <;> simp [← hn, n],
    fun i j a b => ((hn i).2 a).trans ((hn j).2 b).symm, fun k => by cases k; exacts [w0.1, w0.2],
    (Fintype.sum_bool _).trans_le (add_comm _ _).le⟩
end LoggedLedger.Frame
