import Join.PressWorld
/-! The honest device as a map from past rounds to digests. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.Frame.Press
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan
variable {E B L Gc Gs Cs Sp A : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {r : Row} [NeZero r.S] [NeZero r.P]
  {p : Plan E B L Gc Gs Cs Sp A r} {m a : ℕ} [NeZero a] {C : Car} {σ : Ser p} {Q : p.Reading a m C.Hd (bytes C).Port Unit Unit C.Chal}
  {R : Kit (bytes C)} {Y : Wire (bytes C)} {K K' O : Type} [Fintype O] {Z : Circ E L (Cs × Bool) Gc m} {P : Z.Block K (Fin m)} {F : Z.Block K' O} {wit}
  (U : Press σ Q R Y P F wit)
theorem honest (sz : r.S * r.P ≤ R.ℓ U.id ∧ r.P = 2 ^ R.depth U.id) (cap : ∀ (t : Fin r.S → Wd 64) k l i (j : Fin r.S),
      i / r.P = j → R.cap U.id (k, (rep (.refl _) (.refl _) t).1, l) i = t j) (more : ∀ hd τ l cl nv ρ, R.fmt U.id hd τ l cl nv ρ)
    {Zf : C.Hd → (bytes C).Port → Circ E L (Cs × Bool) Gc m} (lays : p.Lays Q.Yf Zf) (h0 : 0 < r.l) (hs : 0 < r.s) (e : U.Req) {v}
    (hv : (Zf (U.x e) ([], (U.pc e).1, some U.c0)).Holds v) : ∃ dg : List (bytes C).Step → (bytes C).Dig, ∀ st nv,
    (∀ i ≤ 2, (st i).d = dg (Rec.past (C := bytes C) ⟨U.id, U.x e, st, nv⟩ i)) →
    ∃ b, (framed R Y).sys.Check ⟨U.id, U.x e, st, nv⟩ b ∧ b.y.2.1 = (U.pc e).1 := by
  let k0 : Wd 32 := ⟨zero 32, zero_len _⟩
  obtain ⟨f, m2, m3, ac⟩ : ∃ (f : ℕ → Str) (m2 : C.Chal → V2 B L r) (m3 : C.Chal → C.Chal → p.V3), ∀ a c d,
      (σ.reading Q).Acc (U.x e) (U.device.y e) a c d f (U.device.wr2 e (m2 a)) (U.device.wr3 e (m3 a c)) :=
    ⟨_, _, _, U.device.complete lays h0 hs (z := (e, v, Classical.ofNonempty)) hv⟩
  let b := fun ρ0 ρ1 => U.body e k0 (fun i => R.h (Y.encLeaf U.id (k0, f i))) (m2 ρ0) (m3 ρ0 ρ1) f fun _ => k0
  have ck : ∀ (st : ℕ → (bytes C).Step) nv, (∀ i ≤ 2, (st i).d = Y.D R.h U.id ((b (st 0).ρ (st 1).ρ).τ i)) →
      (framed R Y).sys.Check ⟨U.id, U.x e, st, nv⟩ (b (st 0).ρ (st 1).ρ) := fun st nv d =>
    U.check sz cap (ac _ _ _) d (fun _ _ => rfl) (more _ _ _ _ _ _)
  have t0 : ∀ a a' c c', (b a c).τ 0 = (b a' c').τ 0 := fun _ _ _ _ => rfl
  have t1 : ∀ a c c', (b a c).τ 1 = (b a c').τ 1 := fun a c c' => rfl
  have t2 : ∀ a c, (b a c).y.2.1 = (U.pc e).1 := fun _ _ => rfl
  clear_value b
  refine ⟨fun l => Y.D R.h U.id ((b ((l.map (·.ρ)).getLastD default) ((l.map (·.ρ)).headD default)).τ l.length),
    fun st nv d => ⟨_, ck st nv fun i l => (d i l).trans (congrArg (Y.D R.h U.id) ?_), t2 _ _⟩⟩
  interval_cases i
  exacts [t0 _ _ _ _, t1 _ _ _, rfl]
end LoggedLedger.Frame.Press
