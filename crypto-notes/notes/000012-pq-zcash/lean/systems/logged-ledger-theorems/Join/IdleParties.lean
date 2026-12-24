import Join.RaidPremises
import Join.SheafStubBound
/-! Idle parties beside any setup and seal. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real
theorem nobrk {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Γ : Game is P) {k} (s : Γ.Stage1 k) (H w)
    (v : Γ.view1 H = ⟨0, [], [], [], [], []⟩) : s.flat.brk H w = [] := by
  show (Γ.G.only ((Γ.view1 H).all (Γ.rings1 H w))).map Γ.enc = []
  rw [v]; rfl
theorem idle1 {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Z : Reads (F.heads is) P) (ap d0 j) (G : Spec S) {ε}
    (Λ : Seals (idle Z ap d0 j G).bare.toReads G.A ε) (em) {k} (leaf cls) (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let g := ((idle Z ap d0 j G).bare.whole.reading Λ em).game
    ((idle Z ap d0 j G).bare.stage1 Λ em (k := k) leaf cls).flat.Hyp 0 n a b ∧ g.M.law.P g.ShortCol ≤ 0 := by
  have nf : ∀ {A C : Type} (g : A → C), ¬ Found g [] := fun g h => found_iff.mp h nofun
  intro g
  refine ⟨⟨g.run.budget, Nat.zero_le _, fun s => s.elim, ha, hb, le_trans (le_of_eq ?_) zero_le, le_trans (le_of_eq ?_) zero_le⟩,
    (Law.P_mono _ fun H h => nf _ h).trans (Law.P_false _).le⟩
  · refine Eq.trans (congrArg _ (funext fun H => funext fun tp => (?_ : _ = (0 : ℝ)))) (by simp [Space.MeanU])
    exact if_neg fun ⟨s, _⟩ => s.elim
  · refine Eq.trans (congrArg _ (funext fun H => funext fun tp => (?_ : _ = (0 : ℝ)))) (by simp [Space.MeanU])
    exact if_neg fun ⟨_, x⟩ => x.elim (fun ⟨_, s, _⟩ => s.elim) fun y => nf _ (nobrk g _ H _ rfl ▸ y.2)
section
variable {E B Gc Gs Cs Sp A K K' K4 K1 Cp Bs Ks Kt Yy J Bk Ω Us : Type} {C : Car} [Field E] [Field B] [Algebra F2 B] [Algebra E B] [CharP B 2]
  [Fintype E] [Fintype B] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] [Algebra F2 C.K]
  [Algebra B C.K] [IsScalarTower F2 B C.K] [Algebra E C.K] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4]
  [Field K1] [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] [Field Ks] [Fintype Ks] [Algebra F2 Ks]
  [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt] [Algebra F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J]
  [Fintype Ω] [Fintype Us] {p : Plan E B C.K Gc Gs Cs Sp A rowP} {σ : Ser p} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)}
  {F : Z.Block K' (Fin 3)} {wit} {R : Ω → Kit (bytes C)} {D : Ω → Std C} {Q : Ω → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal}
  {U : ∀ o, Press σ (Q o) (R o) (D o).w P F wit} {V : Ω → Side C.K} {rd} (T : ∀ o, Setup (U o) (V o) Us rd)
  {G : ∀ a, Spec (framed (R a) (D a).w).sys} (Θ : ∀ o, Closer Bs Ks Kt Yy J (T o).toReads (G o) Bk) (ν : Law Ω) (r : NRow) (n : ℕ)
/-- The premises of raid_bytes (prf = prp = key = 0) and of sealed_spec on the parties, met by some parties. -/
def Rests : Prop := (∃ (c : C.Cl) (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _),
    let X := fun o => (T o).world (Calls.fl _) 0 0 (d0 o) (b0 o) (o0 o) (fun _ => .done (o0 o)) fun _ => trivial
    ∃ (t : ∀ o Ys, LoggedLedger.Pw (G o) ((X o).Pv Ys) _) (costs : ∀ o Ys, (t o Ys).Costs 0 0) (idle : ∀ _o, _) (Wf : Bool → ℝ),
    let W := fun o => Closer.raid (X := X o) (Θ o) (t o) (costs o) (idle o)
    (∀ a, (framed (R a) (D a).w).Widths ((fm (R a) (D a).w).heads (framed_is (R a) (D a).w)) r (r.W r.cm) Wf) ∧
    Mean (C := bytes C) (R := fun a => framed (R a) (D a).w) r (r.W r.cm) 1 n ν (fun a => (W a).world.game) (fun _ => Wf) (fun _ => .refl Bool) ∧
    ν.E (fun a => (W a).world.salts) ≤ 0 ∧ ν.E (fun a => (W a).world.words) ≤ 0 ∧
    ν.E (fun a => (W a).world.Hit (fun Ys => ((W a).world.Pv Ys).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys).qf c e) + 0) ∧
  ∀ a, ∃ d j, let X := idle (T a).toReads (T a).apart d j (G a); let g := (X.bare.reading (Θ a).seals (Θ a).call).game
    X.Fd ≤ 8 * n ∧ (g.ledgerGame.use.Hyp X.Q n 1 (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) ∧ g.M.law.P g.ledgerGame.ShortCol ≤ 0
theorem rests (row : r ∈ srows) {R0 : Ω → Kit (bytes C)} {Zs : Sponge B C.K Cp} {Ys : ∀ a, Bytes (R0 a).sys Zs} {π ap}
    (b : ∀ a, (framed (R a) (D a).w).Built K4 K1 (Ys a) r π ap) (hn : ∀ a id, (D a).node id = false ↔ (R a).leaf id) (r0 : (bytes C).Rec) :
    Rests T Θ ν r n := by
  have s := srows_sealed r row
  have k := s.holds
  choose q _ using fun a => ok_exists (V a)
  let j : ∀ a, Job (V a).par := fun a => ⟨q a, 0, 0, [], [], [], fun _ _ => (V a).par.k0, fun _ => (V a).par.k0, fun _ => rd.symm 0⟩
  have w : ∀ a, 0 < (framed (R a) (D a).w).sys.wb := fun a => (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1).trans_eq (b a).wb.1.symm
  have w2 : ∀ c : Bool, 0 < bif c then r.W 64 else r.W r.dg := fun c => by cases c <;> exact k.W0 _
  refine ⟨⟨(r0.st 0).cl, fun a => (r0, (Θ a).d0.2.2), fun a => (Θ a).d0.1, fun a => ⟨[], [], [], [], [], j a, fun _ => False, [], False⟩, ?_⟩,
    fun a => ⟨(r0, (Θ a).d0.2.2), j a, (idle_ok _ (T a).apart (r0, (Θ a).d0.2.2) (j a) (G a) n (w a) (k.W0 _) w2).imp_right (.imp_right And.left)⟩⟩
  intro X
  refine ⟨fun a _ => .done (X a).o0, fun _ _ => trivial, fun _ => rfl, fun c : Bool => bif c then r.W 64 else r.W r.dg, ?_⟩
  intro W
  have z := fun a => Raid.rests (F := fm (R a) (D a).w) (w a) (k.W0 r.cm) w2 (W a) rfl rfl n.zero_le
  exact ⟨fun a => std_widths (R a) (hn a) r le_rfl ⟨k.W0 _, k.W0 _⟩, Mean.of (C := bytes C) s b (fun a => (z a).1.1)
    fun a => (z a).1.2.trans (by positivity), ν.E_le fun a => (z a).2.1, ν.E_le fun a => (z a).2.2.1,
    (ν.E_congr fun a => ((z a).2.2.2 _ _).trans ((z a).2.2.2 _ _).symm).trans_le (add_zero _).ge⟩
variable (σ P F wit K4 Yy) in
/-- A kit on bytes with devices and a seal. -/
structure Shop (V : Side C.K) (rd : Wd 48 ≃ (Fin 3 → C.K)) (Zs : Sponge B C.K Cp) [CharP C.K 2] where
  (R R0 : Kit (bytes C))
  D : Std C
  Y : Bytes R0.sys Zs
  Q : p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal
  U : Press σ Q R D.w P F wit
  X : Setup U V Unit rd
  Θ : Types C.K K4 C.K Yy (Fin 128) ℕ (List C.K) X.toReads
variable {Zs : Sponge B C.K Cp} [CharP C.K 2] (K1)
def Shop.Ok {V} (k : Shop K4 Yy σ P F wit V rd Zs) (π : C.Ty → C.Hd → C.Sl → ℝ) (ap : C.Ty → Prop) : Prop :=
  (framed k.R k.D.w).Built K4 K1 k.Y r π ap ∧ ∀ id, k.D.node id = false ↔ k.R.leaf id
/-- With answers of any length m. -/
def Shop.Rests (k : ∀ a, Shop K4 Yy σ P F wit (V a) rd Zs) : Prop :=
  ∃ (d0 : ∀ _a, _) (G : ∀ _a, _), ∀ m n, LoggedLedger.Rests (D := fun a => (k a).D) (fun a => (k a).X) (fun a => (k a).Θ.closer (d0 a) (G a) m) ν r n
theorem Shop.rests [Fintype C.Ty] (row : r ∈ srows) (k : ∀ a, Shop K4 Yy σ P F wit (V a) rd Zs) {π ap} (h : ∀ a, (k a).Ok K1 r π ap)
    (r0 : (bytes C).Rec) (b0 : (bytes C).Body) : Shop.Rests ν r k :=
  ⟨fun _ => (b0, b0, none, (([], 0, 0), [], []), 0, []), fun _ => @Spec.std _ ‹_› (.plain _) Unit none,
    fun _ n => LoggedLedger.rests _ _ ν r n row (fun a => (h a).1) (fun a => (h a).2) r0⟩
end
end LoggedLedger
