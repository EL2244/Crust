import Join.JointObject
import Join.ApprovalIop
/-! The IOP from a plan (errors: any ε with p.Errs a ε, e.g. errs_P): its relation, completeness, Sim and zero knowledge, for one object. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open TapeTheorems

variable {E B L Gc Gs Cs Sp A Hd Port : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L]
  [Algebra B L] [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {m : ℕ}
  {r : Row} [NeZero r.S] [NeZero r.P] (p : Plan E B L Gc Gs Cs Sp A r) {a : ℕ} [NeZero a] {ε : ℕ → ℝ}
  (hm : m ≤ r.m ∧ 0 < r.l ∧ p.Errs a ε)
namespace Plan
noncomputable def iop (Yf : Hd → Port → p.LayT m) :=
  haveI : Inhabited B := ⟨0⟩
  (p.obj a Yf).iop ε (fun _ => Law.uniform _) (r.S * r.P) (p.sound a Yf _ _ _ _ _ _ _ _ hm.1 hm.2.2) (p.obj_coins a Yf)
    (show r.d < r.d + r.k + 1 by omega) hm.2.1 p.ix_ok.2
variable {Yf : Hd → Port → p.LayT m}
include hm in
/-- Column knowledge for the plan's object, with no hypothesis on soundness. -/
theorem iop_knows (X : Hd × Port) (O) : haveI : Inhabited B := ⟨0⟩; ClaimLayer.Off (ε 0) ((p.obj a Yf).KnowsRows ε X O) :=
  haveI : Inhabited B := ⟨0⟩
  (p.obj a Yf).knows_rows ε X O (p.sound a Yf _ _ _ _ _ _ _ _ hm.1 hm.2.2) (show r.d < r.d + r.k + 1 by omega)
/-- Its witnesses open c. -/
theorem iop_rel {K K' O : Type} [Fintype O] {Z : Circ E L (Cs × Bool) Gc m} {rk} (o : Z.Ord rk) (P : Z.Block K (Fin m))
    (F : Z.Block K' O) (μ : Hd → Fin m → O → L) (c : Port → Fin m → L) (hY : p.Lays Yf (Circ.link P F μ c)) :
    let I := p.iop hm Yf
    I.last = 2 ∧ I.ℓ = r.S * r.P ∧ I.ε = ε ∧ ∀ X t, I.R X t → ∃ k z, c X.2 = P.fn k + full (μ X.1) (F.fn z) :=
  ⟨rfl, rfl, rfl, fun X t h => ⟨_, _, (Circ.link_iff o P F μ c X.1 X.2).1 _ (p.rows a _ _ _ _ _ _ _ _ _ hY X.1 X.2 t h)⟩⟩
variable {Z : Hd → Port → Circ E L (Cs × Bool) Gc m} {hd : Hd} {q : Port}
theorem om_ix {b l} (c : ClaimLayer.Coin7 _ _ l) (h : b ∈ opened p.pt c) : p.om (p.ix b + p.off) = b :=
  (opens_opened p.pt c fun b => p.om (p.ix b + p.off) = b).1 (fun _ _ => congrArg (fun j => p.om (j + p.off)) (p.ix_pt _)) b h
theorem pos_iff (ρ) (i : Fin (r.S * r.P)) : i.1 ∈ (p.iop hm Yf).pos ρ ↔ p.om (i + p.off) ∈ opened p.pt (p.draw a ρ.2.2) := by
  unfold opened
  refine mem_image.trans (Iff.trans (exists_congr fun z => and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩) mem_image.symm)
  · exact congrArg (fun j => p.om (j + p.off)) ((p.ix_pt _).symm.trans e)
  · exact (p.ix_pt _).trans (congrArg Fin.val ((p.emb p.off (r.S * r.P) p.sz.2.2.2.2.2.1).injective (a₂ := i) e))
abbrev Shown := Words B L r × Words B L r × (Fin (r.S * r.P) → Option (Col B (Fin r.η) (Fin p.nr) (Fin 8)))
/-- Messages 2, 3 and the opened columns by position, as a function of the view. -/
noncomputable def enc (Y : p.LayT m) {G : Type} {T : Finset B} (u : Pre B L (Fin r.η) (Fin 8) (Cl (Fin 2) (Fr B) × Fin r.s)
    (∀ σ, Y.gates.Rs σ) G × (T → Col B (Fin r.η) (Fin p.nr) (Fin 8))) : p.Shown :=
  ((u.1.R, u.1.y, Y.tail p.o u.1.r u.1.y, 0), (0, 0, 0, u.1.W), fun i => if h : p.om (i + p.off) ∈ T then some (u.2 ⟨_, h⟩) else none)
variable (hY : p.Lays Yf Z) {v : Cs × Bool → E} (hv : (Z hd q).Holds v)
abbrev Tape := (Cl (Fin 2) (Fr B) × Fin (8 * r.s) → B) × (Fin r.η → B[X]) × (Rw (Fin p.nr) (Fin 8) → B[X])
/-- The honest prover: its table, message 2 from the first coin, message 3 from the first two. -/
noncomputable def table (z : p.Tape) (i : ℕ) : Col B (Fin r.η) (Fin p.nr) (Fin 8) :=
  (fun h => (z.2.1 h).eval (p.om (i + p.off)), fun j => (z.2.2 j).eval (p.om (i + p.off)))
noncomputable def msg2 (sp : Sp → B) (z : p.Tape) (ρ0 : p.Raw a) : Words B L r :=
  let c := (p.obj a Yf).c1 ρ0; let y := (Lay.fill (p.ok Yf hd q) (p.laid hY hv sp)).y c.2 z.1
  (honR (hankel (.refl _) p.ew) c.1 z.2.1 z.2.2, y, (p.lay Yf hd q).tail p.o c.2 y, 0)
noncomputable def msg3 (sp : Sp → B) (z : p.Tape) (ρ0 ρ1 : p.Raw a) : Words B L r :=
  (0, 0, 0, honW (p.lay Yf hd q).inner p.κ p.x (nov B (2 ^ p.ka)) ((p.obj a Yf).c1 ρ0).2 (p.msg2 hY hv sp z ρ0).2.1
    ((p.lay Yf hd q).dl ρ1.2.1) z.2.2)
abbrev Tp (sp : Sp → B) : Set p.Tape :=
  Tapes (p.lay Yf hd q).inner p.x (nov B (2 ^ p.ka)) r.d (Lay.fill (p.ok Yf hd q) (p.laid hY hv sp))
theorem iop_complete (sp) {z} (hz : z ∈ p.Tp hY hv sp) (ρ0 ρ1 ρ2) :
    (p.iop hm Yf).V (hd, q) [(ρ1, p.msg3 hY hv sp z ρ0 ρ1), (ρ0, p.msg2 hY hv sp z ρ0)] ρ2 (p.table z) :=
  Lay.sim_passes (Y := p.lay Yf hd q) p.o (ApprovalProof.complete _ p.κ (hankel (.refl _) p.ew) _ _ _ _ (opened p.pt (p.draw a ρ2.2.2))
    p.x.injective p.M_deg.le hz) _ fun b => show p.table z (p.ix b) = _ by rw [table, p.om_ix _ b.2]; rfl
variable (Yf hd q) in
/-- Sim: defined for every statement; it reads no witness. -/
noncomputable def simC (ρ0 ρ1 ρ2 : p.Raw a) (g : p.Shown → ℝ) : ℝ :=
  (p.lay Yf hd q).sim p.κ (nov B (2 ^ p.ka)) (hankel (.refl _) p.ew) r.d p.x.injective ((p.obj a Yf).c1 ρ0).1
    ((p.obj a Yf).c1 ρ0).2 ((p.lay Yf hd q).dl ρ1.2.1) (opened p.pt (p.draw a ρ2.2.2)) fun u => g (p.enc (p.lay Yf hd q) u)
/-- What Sim draws passes V, on false statements too. -/
theorem iop_sim_passes (ρ0 ρ1 ρ2 : p.Raw a) {u} (hu : u ∈ Views (p.lay Yf hd q).inner p.κ p.x (nov B (2 ^ p.ka))
      (hankel (.refl _) p.ew) r.d ((p.obj a Yf).c1 ρ0).1 ((p.obj a Yf).c1 ρ0).2 ((p.lay Yf hd q).dl ρ1.2.1)
      (opened p.pt (p.draw a ρ2.2.2))) (f : ℕ → Col B (Fin r.η) (Fin p.nr) (Fin 8))
    (e : ∀ (i : Fin (r.S * r.P)) s, (p.enc (p.lay Yf hd q) u).2.2 i = some s → f i = s) :
    (p.iop hm Yf).V (hd, q) [(ρ1, (p.enc (p.lay Yf hd q) u).2.1), (ρ0, (p.enc (p.lay Yf hd q) u).1)] ρ2 f := by
  have h := Lay.sim_passes (Y := p.lay Yf hd q) p.o hu (fun a => f (p.ix a)) fun a => by
    have k := p.om_ix _ a.2
    refine e ⟨p.ix a, (opens_opened p.pt _ fun a => p.ix a < r.S * r.P).1 (fun z _ => p.ix_ok.2 _) a a.2⟩ _ ?_
    dsimp only [enc]
    rw [dite_eq_left (k.symm ▸ a.2)]
    exact congrArg (fun b => some (u.2 b)) (Subtype.ext k)
  obtain ⟨⟨g, ρ, R, y, δ, W⟩, cs⟩ := u
  obtain ⟨rfl, rfl, rfl, -⟩ := hu
  exact h
/-- Zero knowledge in the shape of the simulator's definition: messages and columns at pos, for all challenges. -/
theorem iop_Z1 (μ : Law (Sp → B)) (ρ0 ρ1 ρ2) (g : p.Shown → ℝ) : ∃ ne : ∀ sp, (p.Tp hY hv sp).Nonempty,
    μ.E (fun sp => unifE (tapes_finite _ _) (ne sp) fun z => g (p.msg2 hY hv sp z ρ0, p.msg3 hY hv sp z ρ0 ρ1,
      fun i => if i.1 ∈ (p.iop hm Yf).pos ρ2 then some (p.table z i) else none)) = p.simC Yf hd q ρ0 ρ1 ρ2 g := by
  obtain ⟨ne, h⟩ := p.hides a hY hv hm.2.1 μ 0 ((p.obj a Yf).c1 ρ0).1 ((p.obj a Yf).c1 ρ0).2
    ((p.lay Yf hd q).dl ρ1.2.1) ρ2.2.2 fun s => g (p.enc (p.lay Yf hd q) s.1)
  refine ⟨ne, Eq.trans (μ.E_congr fun sp => ?_) h⟩
  simp only [unifE_eq]
  refine congrArg (mean (p.Tp hY hv sp)) (funext fun z => congrArg g (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  dsimp only [enc]
  by_cases e : p.om (i + p.off) ∈ opened p.pt (p.draw a ρ2.2.2)
  · rw [ite_eq_left ((p.pos_iff hm ρ2 i).2 e), dite_eq_left e]; rfl
  · rw [ite_eq_right (mt (p.pos_iff hm ρ2 i).1 e), dite_eq_right e]
end Plan
end LoggedLedger.ApprovalProof
