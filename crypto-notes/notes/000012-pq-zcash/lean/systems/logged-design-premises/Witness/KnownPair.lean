import PayingToy.PaidClosedCase
/-! A program that knows one collision of the toy hash inflates the pool with no query at all. Every premise of stage1_spec but the two on
collisions holds, so the event can occur and those two premises carry the theorem. -/
open Classical
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
def pm : ℕ := 2 ^ 254 - 245
def a1 : Wd 32 := ⟨(toyH (str (.bm 0 0))).1.take 32, by simp⟩
def a2 : Wd 32 := num 32 ((val a1.1 + (pm - 2 ^ 512 * 900 % pm)) % pm)
set_option maxRecDepth 100000 in
theorem pair0 : force (val (o0 toyH a0 (num 64 0)).ow.1) (fun w => force (val a1.1) fun x => force (val a2.1) fun y =>
    mix (key (str (.cm (num 64 w) (num 32 x) 0 100))) == mix (key (str (.cm (num 64 w) (num 32 y) 0 1000)))) = true := by decide +kernel
theorem num_val {n} (x : Wd n) : num n (val x.1) = x := Subtype.ext (by have := le_val x.1; rwa [x.2] at this)
variable {L : Type} [Field L] (a : Lnk L)
/-- A second opening of the minted note, of value 1,000 in place of 100. -/
noncomputable def fake : (par toyH a).Opening := {o0 toyH a (yv toyH a) with a := a2, v := 1000}
theorem fake_cm : (fake a).cm = (o0 toyH a (yv toyH a)).cm := by
  have y : yv toyH a = num 64 0 := congrArg (num 64) (mix_vk _)
  have p := pair0
  rw [force_eq, force_eq, force_eq, num_val, num_val, num_val, beq_iff_eq] at p
  have e : (o0 toyH a (yv toyH a)).ow = (o0 toyH a0 (num 64 0)).ow := by rw [y]; rfl
  have q : toyH (str (.cm (o0 toyH a (yv toyH a)).ow a2 0 1000)) = toyH (str (.cm (o0 toyH a (yv toyH a)).ow a1 0 100)) := by
    rw [e]; exact congrArg (num 64) p.symm
  exact congrArg (par toyH a).cut q
theorem fake_sup (lg nm fs) : View.Sup ⟨101, [], ms toyH a, lg, nm, fs⟩ [fake a] := by
  refine ⟨List.nodup_singleton _, List.forall_mem_singleton.2 ⟨0, ⟨100, by show 100 < 101; omega, by show 100 / 2 ^ 15 = 0; norm_num, ?_⟩, fun _ _ _ => nofun⟩, ?_⟩
  · rw [fake_cm]
    show _ ∈ born [] (ms toyH a) 100
    simp [born, ms_eq, mint_cm]
  · show pool [] ((ms toyH a).filter _) < ((1000 + 0 : ℕ) : ℤ)
    simp [pool, ms_eq]
end PayingToy
namespace GroupKit
open LoggedLedger TapeTheorems TapeTheorems.CompiledLine LoggedLedger.Frame WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig PayingToy
/-- The same kit, ledger and block proof, against a program that asks nothing and outputs o. -/
noncomputable def Case.quiet (a : Case) (o : Out (fm a.R {a.D with node := fun _ => false}.w) a.V.par) (δ : ℕ) :
    Told (framed_is a.R {a.D with node := fun _ => false}.w) a.V.par a.G := {a.X with p := .done o, Q := 0, Fd := 0, δ := δ, costs := trivial}
/-- The event Sup of Bad: the claims exceed the pool on the chain that these moves leave. -/
def Inflates {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) (ops : List (Op P)) (o : Out F P) : Prop :=
  let c := trail X.δ ops
  View.Sup ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => X.port X.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩ o.claims
/-- On every table the output is broken, and by Sup. -/
def Case.Broke (a : Case) : Prop := ∃ o δ, ∀ tr, (a.quiet o δ).bare.Broken tr (a.Θ.seals.v9 (tr ∘ a.Θ.call) id (a.X.toReads.whole o)) ∧
  Inflates (a.quiet o δ).bare ((a.quiet o δ).bare.moves tr (a.Θ.seals.v9 (tr ∘ a.Θ.call) id (a.X.toReads.whole o)))
    (a.Θ.seals.v9 (tr ∘ a.Θ.call) id (a.X.toReads.whole o))
theorem sup_of {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ops} {o : Out F P} {len ms z}
    (h : ((trail X.δ ops).1.len, (trail X.δ ops).2) = (len, [], ms)) (cl : o.claims = [z])
    (zs : ∀ lg nm fs, View.Sup ⟨len, [], ms, lg, nm, fs⟩ [z]) : Inflates X ops o := by
  obtain ⟨x1, x2⟩ := Prod.mk.inj h
  unfold Inflates
  simp only [x1, x2, cl, List.map_nil]
  exact zs _ _ _
theorem bad_of {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ops} {o : Out F P} {len ms z}
    (h : ((trail X.δ ops).1.len, (trail X.δ ops).2) = (len, [], ms)) (cl : o.claims = [z]) (nm : o.named = []) (lg : o.lg = []) (fs : o.files = [])
    (zr : z.Rng) (zs : ∀ lg nm fs, View.Sup ⟨len, [], ms, lg, nm, fs⟩ [z]) : X.Bad ops o := by
  obtain ⟨x1, x2⟩ := Prod.mk.inj h
  unfold Bare.Bad
  simp only [x1, x2, cl, nm, lg, fs, List.map_nil]
  exact ⟨⟨⟨.nil, nofun⟩, nofun, nofun, List.forall_mem_singleton.2 zr, nofun⟩, .inl (zs _ _ _)⟩
theorem quiet_broken {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ε} (Λ : Seals X.toReads X.X.A ε) {n len mint f e z j}
    (t : ∀ e0 e1 e : List P.Stmt → Bool, e0 [] = true → e1 [] = true → (∀ x, e x = false) →
      let t := trail X.δ (.apply [] mint e0 :: List.replicate n (.apply [] [] e1) ++ [.apply [f] [] e]); (t.1.len, t.2) = (len, [], minted 0 mint))
    (zr : z.Rng) (zs : ∀ lg nm fs, View.Sup ⟨len, [], minted 0 mint, lg, nm, fs⟩ [z]) (tr ts) :
    X.Broken tr (Λ.v9 ts id (X.toReads.whole ⟨mv n mint f e false, [], [], [z], [], j, fun _ => False, [], False⟩)) ∧
    Inflates X (X.moves tr (Λ.v9 ts id (X.toReads.whole ⟨mv n mint f e false, [], [], [z], [], j, fun _ => False, [], False⟩)))
      (Λ.v9 ts id (X.toReads.whole ⟨mv n mint f e false, [], [], [z], [], j, fun _ => False, [], False⟩)) :=
  ⟨bad_of X (ends X (mv_v9 X Λ rfl _ id) fun a b => t _ _ _ a b fun _ => decide_eq_false fun h => nomatch h.1) rfl rfl rfl rfl zr zs,
    sup_of X (ends X (mv_v9 X Λ rfl _ id) fun a b => t _ _ _ a b fun _ => decide_eq_false fun h => nomatch h.1) rfl zs⟩
theorem Case.broke (a : Case) (D : Led a.V) (z : a.V.par.Opening) (zr : z.Rng) (zs : ∀ lg nm fs, View.Sup ⟨101, [], minted 0 D.mint, lg, nm, fs⟩ [z]) :
    a.Broke := by
  have t : ∀ e0 e1 e : List a.V.par.Stmt → Bool, e0 [] = true → e1 [] = true → (∀ x, e x = false) →
      let t := trail D.δ (.apply [] D.mint e0 :: List.replicate 100 (.apply [] [] e1) ++ [.apply [D.f] [] e]); (t.1.len, t.2) = (101, [], minted 0 D.mint) :=
    fun e0 e1 e x y n => by
      have := D.trail e0 e1 e x y
      rw [if_neg (by rw [n]; nofun)] at this
      exact this
  generalize 100 = n at t
  let j : Job a.V.par := ⟨⟨0, 0, 0, 0, (0, []), [], z64, ⟨0, 0, fun _ => a.V.Fk k0, fun _ => z64, z64, fun _ => none⟩, fun _ => k0, 0, 0, 0, 0, 0, 0,
    fun _ => none, fun _ => z64, 0, fun _ => none⟩, 0, 0, [], [], [], fun _ _ => k0, fun _ => k0, fun _ => a.V.Fk k0⟩
  let o : Out (fm a.R {a.D with node := fun _ => false}.w) a.V.par := ⟨mv n D.mint D.f (.head a.X.d0.1 a.X.d0.2) false, [], [], [z], [], j, fun _ => False, [], False⟩
  exact ⟨o, D.δ, fun tr => quiet_broken (a.quiet o D.δ).bare a.Θ.seals t zr zs tr _⟩
section
open TapeTheorems.NodeRounds
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
theorem case_broke {F : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (m : ℕ) {r : NRow} (k : r.Holds) (K0 : r.K = 0) {D : Led V} (re : D.Real)
    {ek} (dv : Dev F V ek) (m7 : m ≤ 7) (c : CRow) (row : c ∈ crows) (T : ℕ) (lo : 2 ^ 102 ≤ T) (hi : (T : ℝ) ^ 10 ≤ 2 ^ c.bits)
    (z : V.par.Opening) (zr : z.Rng) (zs : ∀ lg nm fs, View.Sup ⟨101, [], minted 0 D.mint, lg, nm, fs⟩ [z]) :
    ∃ a : Case, a.c = c ∧ a.T = T ∧ a.Pays m ∧ ∃ (D : Led a.V) (z : a.V.par.Opening), z.Rng ∧ ∀ lg nm fs, View.Sup ⟨101, [], minted 0 D.mint, lg, nm, fs⟩ [z] := by
  obtain ⟨G, X, Θ, _, e, ou, pr, ac⟩ := met m r D dv m7 fun _ => rfl
  obtain ⟨p1, p2, p3⟩ := pr c row T lo
  have e1 : ∀ id b l, X.typed id b l → ¬ id = false := fun id b l t n => by rw [e] at t; exact nomatch t.symm.trans n
  have e2 : ∀ id, X.appr id → id = false := fun id t => by rw [e] at t; exact t
  have e3 : X.G = V.fm := by rw [e]; rfl
  exact ⟨{ C := car F V m, B := B, K4 := K', K1 := K1, Cp := Fin 4, Bs := K', Ks := K, K' := K, Yy := ι, J := _, L := K, Bk := K, Z := _, R := _, R0 := _, V := V
           Y := bytesB F.sy F.P.p (std F V m) {kit F V m (q' D) D.w r with h := hB F.sy F.P.p} rfl, D := std F V m, G := G, X := X, Θ := Θ
           r := r, kit := k, K0 := K0, π := _, ap := _, built := built F V m _ _ r k m7 (hd0 m D) _, pay := e1
           c := c, row := row, T := T, hT := hi, fields := p1, work := p2
           names := p3.trans (by positivity) }, rfl, rfl, ⟨Fintype.card_fin _, e2, e3, D, re, ou, ac⟩, D, z, zr, zs⟩
end
/-- In the setting of paid_120, a program with no query brings about Sup on every table. -/
theorem broke_120 : ∃ a : Case, a.T = 2 ^ 120 ∧ a.c.level = 1 / 2 ∧ a.Pays 7 ∧ a.Broke := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, F, -, -, -, -, -, dj, -⟩ := full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists F.p 12
  let l : Lnk K := ⟨fun k => F.Pk.fn (ek k), fun z => rd.symm (F.Fk.fn (ek z)), rd, 0, k0, k0⟩
  obtain ⟨a, e, t, s, D, z, zr, zs⟩ := case_broke 7 n0_60_1a_ok rfl (led_real (PayingToy.good l) 0) (ek := ek) ⟨fun _ => rfl, fun _ => rd.apply_symm_apply _, dj⟩ le_rfl _ (.head _)
    (2 ^ 120) (by norm_num) (by rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) (fake l)
    ⟨by show 1000 < _; norm_num, by show 0 < _; norm_num⟩ (fake_sup l)
  exact ⟨a, t, e ▸ rfl, s, a.broke D z zr zs⟩
/-- So for that program, whose output is broken by Sup on every table, the budgets of Hyp hold and the premises on collisions fail. -/
theorem Case.Broke.not_hyp {a : Case} (h : a.Broke) (lv : a.c.level ≤ 1) : ∃ o δ, let X := a.quiet o δ
    (∀ tr, let y := a.Θ.seals.v9 (tr ∘ a.Θ.call) id (a.X.toReads.whole o); X.bare.Broken tr y ∧ Inflates X.bare (X.bare.moves tr y) y) ∧
    (let M := (X.bare.whole.reading a.Θ.seals a.Θ.call).game.M;
      (∀ H, M.t.nq H ≤ X.Q) ∧ X.Q ≤ a.T ∧ (∀ s, (M.flds s).card ≤ a.T) ∧ 0 < a.c.W 60 ∧ 0 < a.c.W 62) ∧
    ¬ ((X.bare.stage1 a.Θ.seals a.Θ.call (k := false) (no_node (a.built.sized a.kit) a.K0) fun _ _ _ _ => rfl).flat.Hyp X.Q a.T (a.c.W 60) (a.c.W 62) ∧
      (X.bare.whole.reading a.Θ.seals a.Θ.call).game.M.law.P (X.bare.whole.reading a.Θ.seals a.Θ.call).game.ShortCol ≤ a.c.ch * a.T / 2 ^ 127) := by
  obtain ⟨o, δ, b⟩ := h
  obtain ⟨x, y⟩ := (a.quiet o δ).budgets (no_node (a.built.sized a.kit) a.K0) a.Θ.seals a.Θ.call
  refine ⟨o, δ, b, ⟨x, Nat.zero_le _, fun s => (y s).trans (Nat.zero_le _), a.work.Wd0, a.work.Ws0⟩, fun ⟨w, n⟩ => ?_⟩
  have := stage1_spec a.R a.V (a.quiet o δ) a.Θ a.kit a.K0 a.built a.pay a.row a.hT (Nat.zero_le _) w n
  have e : (a.quiet o δ).p.val (fun _ => a.G.μ) (fun tr o => ind ((a.quiet o δ).bare.Broken tr
      (a.Θ.seals.v9 (tr ∘ a.Θ.call) id ((a.quiet o δ).toReads.whole o)))) (fun _ => none) = 1 := ind_pos (b _).1
  have k := (add_le_add e.ge le_rfl).trans this
  have : (0 : ℝ) < 1 / 2 ^ 69 := by positivity
  linarith
end GroupKit
#print axioms GroupKit.broke_120
#print axioms GroupKit.Case.Broke.not_hyp
