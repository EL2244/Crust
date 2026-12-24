import Ledger.Safe
/-! On witnesses: a coin on an owner's aw leaves only under its key's signature or t seats of its policy. -/
namespace WitnessLedger.Par
variable {W : Type} {P : Par W} {Bl Pk : Type}
/-- Calls of tq, numbered by use; pk holds scheme and key, Bl blinds. -/
inductive Tq (P : Par W) (Bl Pk : Type)
  | ring (b : Bl) (kd : W) | sig (b : Bl) (pk : Pk) | shut (b : Bl) | aw (x x' : P.K)
structure Owner (P : Par W) (Bl Pk : Type) where
  pol : Option P.File
  key : Option Pk
  (b b' : Bl)
variable (tq : Tq P Bl Pk → P.K)
def Owner.x (o : Owner P Bl Pk) : Tq P Bl Pk := o.pol.elim (.shut o.b) fun φ => .ring o.b φ.kd
def Owner.x' (o : Owner P Bl Pk) : Tq P Bl Pk := o.key.elim (.shut o.b') (.sig o.b')
def Owner.aw (o : Owner P Bl Pk) : Tq P Bl Pk := .aw (tq o.x) (tq o.x')
/-- The conditions under which a coin with word a in the form f is taken; L, C, C1 list V's calls. -/
inductive Takes (Sig : Pk → P.K → Prop) (L : List (Tq P Bl Pk)) (C C1 : List P.Cl) (f : P.Form) (a : P.K) : Prop
  | ring (b kd x' θ acc rem D) : a = tq (.aw (tq (.ring b kd)) x') → [.aw (tq (.ring b kd)) x', .ring b kd] ⊆ L →
      f.sd.as[0]? = some (P.name (P.h (.B θ 0 acc rem (P.h (.Dk D kd)) f.sd.n 0))) →
      [.B θ 0 acc rem (P.h (.Dk D kd)) f.sd.n 0, .Dk D kd] ⊆ C → .nm (P.h (.B θ 0 acc rem (P.h (.Dk D kd)) f.sd.n 0)) ∈ C1 → Takes Sig L C C1 f a
  | sig (x b pk) : a = tq (.aw x (tq (.sig b pk))) → [.aw x (tq (.sig b pk)), .sig b pk] ⊆ L → Sig pk (P.tid f.sd) → Takes Sig L C C1 f a
theorem owned {n es ms C C1 L Sig} {Hon : P.Yt → Prop} {lg : Log P} (X : Ctx n es ms C C1) (nc : TapeTheorems.NoColl tq L) {o : Owner P Bl Pk}
    (own : [o.aw tq, o.x, o.x'] ⊆ L) (pol : ∀ φ ∈ o.pol, φ.calls ⊆ C) {e} (he : e ∈ es)
    (nf : ∀ g < groups e.n, g < e.x.f.sd.R → ∀ Y k, Hon Y → (e.r g).1 = P.Lk k Y → ∃ r, (Y, r) ∈ lg ∧ P.tid r.sd = P.tid e.x.f.sd)
    (h : Takes tq Sig L C C1 e.x.f (tq (o.aw tq))) : (∃ pk ∈ o.key, Sig pk (P.tid e.x.f.sd)) ∨ ∃ φ ∈ o.pol, ∃ S : Finset ℕ, φ.t ≤ S.card ∧
      ∀ p ∈ S, p < φ.N ∧ (¬ (φ.raw p = none ∧ Hon (φ.Y p)) ∨ ∃ r, (φ.Y p, r) ∈ lg ∧ P.tid r.sd = P.tid e.x.f.sd) := by
  simp only [List.cons_subset] at own
  rcases h with ⟨b, kd, x', θ, acc, rem, D, a, l, as, c, c1⟩ | ⟨x, b, pk, a, l, s⟩ <;> simp only [List.cons_subset] at l
  · have k := nc _ own.2.1 _ l.2.1 (Tq.aw.inj (nc _ own.1 _ l.1 a)).1
    obtain ⟨_ | φ, _, _, _⟩ := o <;> cases k
    have g : 0 < groups e.n := half (i := 0) (lt_of_lt_of_le two_pos (X.ok he).two)
    have p := X.planSub he g
    simp only [Plan.calls, List.cons_subset] at p c
    obtain ⟨S, t, u⟩ := X.seats he (pol φ rfl) g
      (Call.Dk.inj (X.nc.full p.2.1 c.2.1 (Call.B.inj (X.nc.full p.1 c.1 (X.port_B he g c1 as))).2.2.2.2.1)).2
    refine .inr ⟨φ, rfl, S, t, fun q hq => ⟨(u q hq).1, Classical.or_iff_not_imp_left.mpr fun y => ?_⟩⟩
    obtain ⟨r, hon⟩ := Classical.not_not.mp y
    obtain ⟨j, hj, lt, k, pc⟩ := (u q hq).2 r
    exact nf j hj lt _ k hon pc
  · have k := nc _ own.2.2.1 _ l.2.1 (Tq.aw.inj (nc _ own.1 _ l.1 a)).2
    obtain ⟨_, _ | pk', _, _⟩ := o <;> cases k
    exact .inl ⟨_, rfl, s⟩
end WitnessLedger.Par
#print axioms WitnessLedger.Par.owned
