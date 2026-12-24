import Premises.Canon
import Premises.HeldReads
import Premises.Outs
/-! Any solver computes a built group's decoder on sure lists; the one-run searches read run data. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
/-- It returns the quotient of SOME solution, and 0 if there is none. -/
def Solves {B : Type} [Field B] (slv : ℕ → ℕ → Finset B → (B → B) → B[X]) : Prop := ∀ k b T u,
  (∃ D P, ClaimLayer.Sol k b T u D P ∧ slv k b T u = P / D) ∨ (∀ D P, ¬ ClaimLayer.Sol k b T u D P) ∧ slv k b T u = 0
section
variable {F B K : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] [Fintype B] [Fintype K] {S : Sys}
/-- Seven.dec with the solver slv; columns are looked up in the list. -/
noncomputable def Seven.decBy (Z : Seven S.toCar F B K) (slv : ℕ → ℕ → Finset B → (B → B) → B[X]) (r : S.Rec) (b : S.Body) (ps : List (ℕ × S.Sym)) : Z.Rows :=
  let c := Z.pre r.hd b.y (r.st 0) (r.st 1) (r.st 2) (r.st 3) (r.st 4) (r.st 5) (b.m 1) (b.m 2) (b.m 3) (b.m 4) (b.m 5) (b.m 6)
  let u := Z.orc fun n => (ps.lookup n).getD default
  let T := {a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1) ∧ ClaimLayer.Agr Z.x Z.y (Z.n r.hd b.y) Z.τ Z.𝓘 Z.iM c.o c.η (c.r₁, c.r₂, c.r₃) c.c c.z a (u a)}
  Z.y.pp fun i => slv (Z.μ * Z.k₀) (Z.p + (Z.e - 1) + (#T - ClaimLayer.Delta (Z.μ * Z.k₀) Z.p Z.e) / 2) T fun a => u a i
theorem look_eq {ps : List (ℕ × S.Sym)} (nd : (ps.map (·.1)).Nodup) : Six.look ps = fun n => (ps.lookup n).getD default := funext fun n => by
  rw [Six.look]
  cases e : ps.lookup n with
  | none => exact dif_neg fun ⟨_, m⟩ => by simpa using List.lookup_eq_none_iff.mp e _ m
  | some s =>
    obtain ⟨l, l', rfl, -⟩ := List.lookup_eq_some_iff.mp e
    have m : (n, s) ∈ l ++ (n, s) :: l' := by simp
    have ex : ∃ t, (n, t) ∈ l ++ (n, s) :: l' := ⟨s, m⟩
    exact (dif_pos ex).trans (Prod.mk.inj (List.inj_on_of_nodup_map nd ex.choose_spec m rfl)).2
theorem solve_congr {k b} {T : Finset B} {u u' : B → B} (h : ∀ a ∈ T, u a = u' a) : ClaimLayer.solve k b T u = ClaimLayer.solve k b T u' := by
  have : ClaimLayer.Sol k b T u = ClaimLayer.Sol k b T u' := by
    funext D P; exact propext (and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun a m => by rw [h a m]))))
  unfold ClaimLayer.solve; rw [this]
theorem solve_by {slv} (v : Solves slv) {k p e} {T T' : Finset B} {u u' : B → B} (hT : T = T') (hu : ∀ a ∈ T, u a = u' a) (big : ClaimLayer.Delta k p e ≤ #T') :
    ClaimLayer.solve k (p + (e - 1) + (#T - ClaimLayer.Delta k p e) / 2) T u = slv k (p + (e - 1) + (#T' - ClaimLayer.Delta k p e) / 2) T' u' := by
  subst hT
  rw [solve_congr hu]
  rcases v k (p + (e - 1) + (#T - ClaimLayer.Delta k p e) / 2) T u' with ⟨D, P, x, e⟩ | ⟨x, e⟩ <;> rw [e]
  exacts [solve_any (delta_room big) x, dif_neg fun ⟨_, y⟩ => x _ _ y]
theorem Seven.dec_any {Z : Seven S.toCar F B K} {wit} {r : S.Rec} (h : Z.Leaf r.id wit) (b : S.Body) {ps} (s : Sure r (b.τ (S.last r.id)) ps)
    {slv} (v : Solves slv) : S.Dec r.id r.hd (b.τ (S.last r.id)) (r.past (S.last r.id)) (r.st (S.last r.id)).cl ps = wit r.hd (Z.decBy slv r b ps) := by
  have big := Seven.sure h b s
  rw [h.Dec, h.last]
  simp only [Body.τ, Rec.past, Seven.dec, ClaimLayer.Dec, Seven.decBy, ← look_eq s.1]
  refine congrArg (fun f => wit r.hd (Z.y.pp f)) (funext fun i => solve_by v (Finset.ext fun a => ?_) (fun a m => ?_) big)
  · rw [mem_filter, mem_filter (s := Finset.map Z.pt univ) (a := a) (p := fun a => Z.ix a ∈ ps.map (·.1) ∧ _)]
    refine and_congr_right fun m => ⟨fun x => ?_, fun x => ?_⟩
    · have y := x.2
      rw [dif_pos x.1] at y
      exact ⟨(mem_filter.mp x.1 :).2, y⟩
    · have y : a ∈ ({a ∈ Finset.map Z.pt univ | Z.ix a ∈ ps.map (·.1)} : Finset B) := mem_filter.mpr ⟨m, x.1⟩
      rw [dif_pos y]
      exact ⟨y, x.2⟩
  · rw [dif_pos (mem_filter.mp m :).2.1]
end
/-- For every group type of a built kit. -/
theorem Kit.Built.dec_any {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
    [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
    [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} {R R0 : Kit C} {Y : Bytes R0.sys Z} {w : NRow} {π ap}
    (h : R.Built K4 K1 Y w π ap) (k : w.Holds) {T : Tip C NodeRounds.F2 B} {ρ} {a : R.sys.Item} (p : R.Pay w a.rc.id T ρ) (b : C.Body) {ps}
    (s : Sure (S := R.sys) a.rc (b.τ (R.sys.last a.rc.id)) ps) {slv} (v : Solves slv) :
    Main.dec a b ps = T.wit a.rc.hd (Seven.decBy (S := R.sys) T.toSeven slv a.rc b ps) := Seven.dec_any (h.pay k p).1.seven b s v
open WitnessLedger
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Γ : Game is P) (H : Γ.M.Run)
/-- Chain, mints, log and openings are the run's; ports are those of heads read, or d0's. -/
theorem Game.names_reads : ∀ x ∈ (Γ.ledgerGame.view H).items, ∀ g, ∃ r η, ((r, η) = Γ.d0 ∨ Γ.Seen H r η) ∧ x.2 g = Γ.port η.2.1.2.1 :=
  List.forall_mem_map.mpr fun z _ g => ⟨_, _, Γ.heads_seen H z.1 g, rfl⟩
theorem Game.names1_reads : ∀ x ∈ (Γ.view1 H).items, ∀ g, ∃ y, (y = default ∨ ∃ b ∈ (Γ.out H).sealed, ∃ z a, .full z a ∈ b.ents ∧ y = z.2.y) ∧
    x.2 g = Γ.port (F.pt y).1 := List.forall_mem_map.mpr fun z _ g => by
  refine ⟨_, ?_, rfl⟩
  unfold Game.port1
  cases e : LoggedLedger.pick (Γ.Has H z.1 g)
  · exact .inl rfl
  · obtain ⟨-, b, m, o, a, x, -⟩ := (pick_mem (pick_mem e).1.2).1.2.2.2 _ (pick_mem e).2.1
    exact .inr ⟨b, m, _, a, x, rfl⟩
theorem Game.split_reads {k leaf wh} : ∀ s ∈ (Γ.low k leaf wh).strs H, (∃ b ∈ (Γ.out H).sealed, ∃ z ∈ b.shown, s ∈ F.calls z.1.rc.id (z.2.τ 0)) ∨
    (∃ z ∈ (Γ.out H).held, s ∈ F.calls z.1.id (z.2.τ 0)) ∨ ∃ r η, ((r, η) = Γ.d0 ∨ Γ.Seen H r η) ∧ s ∈ F.hcalls r.id η := fun s m => by
  rcases List.mem_append.mp m with m | m <;> obtain ⟨z, hz, m⟩ := List.mem_flatMap.mp m
  · rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
      exact .inl ⟨b, hb, y, hy, m⟩
    · exact .inr (.inl ⟨z, hz, m⟩)
  · obtain ⟨η, h, m⟩ := List.mem_flatMap.mp m
    exact .inr (.inr ⟨_, η, (Γ.head_reads H).1 z hz η (Option.mem_toList.mp h), m⟩)
/-- Held openings are those that the game wrote for presses. -/
theorem World.held_reads [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] (X : World is P) (H) : ∃ Ys x hs, X.game.out H = X.fin Ys x hs ∧
    X.game.ledgerGame.use.held H ⊆ hs.map (X.opening Ys) := by
  obtain ⟨Ys, x, hs, e, -⟩ := X.ends H
  have h : X.game.ledgerGame.use.held H = (X.fin Ys x hs).held := congrArg Out.held e
  exact ⟨Ys, x, hs, e, h ▸ List.filter_sublist.subset⟩
end LoggedLedger
#print axioms LoggedLedger.Kit.Built.dec_any
#print axioms LoggedLedger.Game.names_reads
#print axioms LoggedLedger.Game.names1_reads
#print axioms LoggedLedger.Game.split_reads
#print axioms LoggedLedger.World.held_reads
