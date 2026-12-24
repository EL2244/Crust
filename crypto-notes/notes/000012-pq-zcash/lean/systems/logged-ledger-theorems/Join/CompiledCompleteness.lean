import Join.LedgerReading
import Join.RaidPremises
/-! Completeness of the compiled types, and instances that meet the premises of the tops on a ledger with branches. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.BranchTops
section
open Module TapeTheorems TapeTheorems.CompiledLine BranchLedgers Seal BlockRowFolds PolyMultLevels
open scoped NNReal
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) (x : Θ.Sh)
def Honest : Prop := ∀ E, Shuts (Θ.Sg E 0).2 fun φ => ∀ y ∉ Set.range (Θ.κ E), φ y = 0
def Met : Prop := ∀ a, ∀ i < GroupPlan.cnt _ a, ∃ v : Fin _ → _, (GroupPlan.ty Θ.pr x.1.1 a).row (GroupPlan.rc _ a i) (fun m => up K (Θ.p.io (v m))) = 0
end Types
/-- The table H holds an accepted seal of the list x; so the check holds for each of its items. -/
def Closer.Takes {G : Spec S} (Θ : Closer B K K' Yy J Z G Bk) (x : Θ.Sh) (H : Θ.seals.V.W → G.A) : Prop :=
  (∃ o rs, Θ.seals.V.Holds Θ.seals.π Θ.fmt (some ∘ H) o rs ∧ o.1 = x ∧ o.2.1) ∧ ∀ y z, Θ.At x y z → Θ.seals.V9 (some ∘ H) y
/-- **Completeness, compiled**, for a spec G and a total table H whose nonces reach every event of positive chance. -/
theorem Closer.complete {G : Spec S} (Θ : Closer B K K' Yy J Z G Bk) [Inhabited Θ.Wd] (x) (first : Θ.fmt.1 = Prod.fst) {n}
    (c : Closes n (fun o _ => o.1 = x ∧ o.2.1) ((Θ.lists Θ.d0).on 0 x) [] false) (f : Fair n G.μ _ (Θ.fmt.2 x) []) (H : Θ.seals.V.W → G.A)
    (luck : ∀ st d E, 0 < G.μ.P E → ∃ i, E (H (.round 0 0 st d i))) : Θ.Takes x H := by
  obtain ⟨k, e⟩ := Sq.ev_all (g := Θ.seals.V.gr (some ∘ H)) (fun w => ⟨_, _, rfl, rfl⟩) (Θ.tm x)
  obtain ⟨o, rs, -, u, rfl, a⟩ := Closes.holds luck (it := Θ.it) (π0 := Θ.seals.π) (f0 := Θ.fmt) _ _ _ [] _ none _ _ _ _ c f .nil .init (.sid e)
    fun s q _ => ⟨fun _ _ _ _ t => ⟨x, (congrFun first s).trans q, t⟩, fun _ _ t => ⟨x, (congrFun first s).trans q, t⟩⟩
  exact ⟨⟨o, rs, u, rfl, a⟩, fun y z h => ⟨(o, rs), u, a, z, h⟩⟩

namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) (G : Spec S) (n : ℕ)
abbrev Wd := Option (Msgs (Θ.lists d0).ver)
noncomputable abbrev wide := G.wide (Sq Θ.Sh (Θ.Wd d0) Bk S.Link) n
theorem fmts (x) : ∃ f : ((Θ.lists d0).on 0 x).Format (Option Θ.Sh × List (Θ.Wd d0)) (Θ.wide d0 G n).A, Grinds (Θ.wide d0 G n).μ _ f
    ((Θ.lists d0).bits x) ∧ ∀ m : ℕ, 2 ^ ((Θ.lists d0).bits x).sum * m < Fintype.card (Fin (n + 1)) → Fair m (Θ.wide d0 G n).μ _ f [] :=
  exists_fmt (u := Prod.snd) (fun E => (Law.E_prod _ _ _).trans ((Law.E_const _ ((TapeTheorems.Law.uniform _).P E)).trans (by
    simp only [Law.P, Law.E, TapeTheorems.Law.uniform, Pr, ← mul_sum, sum_ind]; rw [one_div_mul_eq_div]))) _
    (((Function.Embedding.sigmaMk (β := fun x => Msgs ((Θ.lists d0).on 0 x)) x).trans .inr).trans .some) _ _
/-- Any types have a closer, on an oracle with more roles and answers of any further length. -/
noncomputable def closer : Closer B K K' Yy J Z (Θ.wide d0 G n) Bk :=
  { Θ with
    Lb := Θ.Sh, Wd := Θ.Wd d0, d0 := d0, tm := .c0, it := fun _ _ => Tm3.c0.inj, role := .inr
    fmt := (Prod.fst, fun x => (Θ.fmts d0 G n x).choose), grinds := fun x => (Θ.fmts d0 G n x).choose_spec.1 }
end Types
end
section
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers.Par LoggedLedger.Frame BranchLedgers BranchLedgers.Real
open WitnessLedger.Real (z47 cutL cutL_fib card_key)
variable {B K Cp Gk Gm Rc Bd : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype Gm]
variable {ga : Gm → (Gk → K) → K} {Dom : Rc → Prop} {Good : Rc → Bd → Prop}
variable (K) in
/-- Items of a kind have some program: rows give data that pass; items in Fit have inputs that meet the rows. It serves to build instances. -/
def Typed {Yy : Type} [Fintype K] [Fintype Yy] [DecidableEq Yy] (k : Seal.Kp Yy) {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
    (Z : Reads (F.heads is) P) (bat : Bool) (kind Fit : Shown S → Prop) (s n : ℕ) : Prop :=
  ∃ (g : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) (List S.Rec)) (dec : _ → (Fin g.C → Fin 5 × Yy → F2) → Data F), g.bat = bat ∧ g.s = s ∧ g.nr = n ∧
    ∀ y, kind y → (∀ v, g.row (recs y) (fun m => Seal.up K (k.io (v m))) = 0 → Z.Passes (y.fill (dec (recs y) v))) ∧
      (Fit y → ∃ v : Fin _ → _, g.row (recs y) (fun m => Seal.up K (k.io (v m))) = 0)
end
section
open Module TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers NarrowNodeRig
variable {B K ι Ty : Type} [Field B] [Field K] [Algebra F2 K] [Algebra B K] [Fintype B] [Fintype K] [CharP K 2] [Fintype ι] [DecidableEq ι]
  {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {k : Seal.Kp ι} {Z : Reads (F.heads is) P} (s n : Ty → ℕ)
theorem Types.fills (Θ : Types K B K ι (Fin 128) ℕ (List K) Z) (ex : Θ.Ex) {x : List (Θ.Ty × List (Shown S))}
    (sm : Small (Θ.pr · |>.s) (Θ.pr · |>.nr) x) (f : ∀ a ∈ x, ∀ y ∈ a.2, Θ.kind a.1 y ∧ ∃ v : Fin _ → _,
      (Θ.pr a.1).row (Θ.key y) (fun m => Seal.up K (Θ.p.io (v m))) = 0) : ∃ z, Θ.Met z ∧ ∀ a ∈ x, ∀ y ∈ a.2, ∃ i, Θ.At z y i := by
  let x' := x.map (Prod.map id (List.map Θ.key))
  have e : ∀ z ∈ x', ∃ a ∈ x, z = (a.1, a.2.map Θ.key) := fun z m => (List.mem_map.1 m).imp fun _ => .imp_right .symm
  refine ⟨(⟨x', fun a => ?_, ?_⟩, ex), fun a => ?_, fun a m y u => ?_⟩
  · obtain ⟨z, m, q⟩ := e _ (List.getElem_mem a.2)
    show Nat.clog 2 (Θ.pr x'[a.1].1).nr + _ + Nat.clog 2 x'[a.1].2.length ≤ _
    rw [q, List.length_map, List.length_map]; exact sm.1 z m
  · refine le_of_eq_of_le ((Fin.sum_univ_fun_getElem x' fun a => a.2.length * (Θ.pr a.1).s).trans ?_) sm.2
    simp [x', Function.comp_def]
  · refine (fun z m i l => ?_ : ∀ z ∈ x', ∀ i < z.2.length, ∃ v : Fin (Θ.pr z.1).C → _,
      (Θ.pr z.1).row (z.2.getD i default) (fun m => Seal.up K (Θ.p.io (v m))) = 0) _ (List.getElem_mem a.2)
    obtain ⟨z, o, rfl⟩ := e z m
    rw [List.getD_eq_getElem _ _ l, List.getElem_map]
    exact (f z o _ (List.getElem_mem _)).2
  · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    obtain ⟨j, l', rfl⟩ := List.getElem_of_mem u
    have l2 : i < x'.length := l.trans_eq (List.length_map _).symm
    refine ⟨(⟨i, l2⟩, j), ?_⟩
    show j < (x'[i]'l2).2.length ∧ Θ.kind (x'[i]'l2).1 _ ∧ (x'[i]'l2).2.getD j default = Θ.key _
    rw [List.getElem_map]
    exact ⟨l'.trans_eq (List.length_map _).symm, (f _ m _ u).1, by simp [l']⟩
/-- Typed kinds make a seal: eq is met, and lists of items in Fit close. -/
theorem typed_types {bat : Ty → Bool} {kind Fit : Ty → _} (h : ∀ τ, Typed K k Z (bat τ) (kind τ) (Fit τ) (s τ) (n τ)) (cB : Fintype.card B = 2 ^ 32)
    (cK : Fintype.card K = 2 ^ 128) (cι : Fintype.card ι = 320) : ∃ Θ : Types K B K ι (Fin 128) ℕ (List K) Z, Θ.Honest ∧ ∀ x, Small s n x →
    (∀ a ∈ x, ∀ y ∈ a.2, kind a.1 y ∧ Fit a.1 y) → ∃ z, Θ.Met z ∧ ∀ a ∈ x, ∀ y ∈ a.2, ∃ i, Θ.At z y i := by
  choose Y _ Sg κ b c using fun E : {E // E ∈ Seal.ents} => have h := Seal.ents_hold _ E.2
    built_shuts cB cK rfl h.last h.shape.2.2.1.2.2 _ h.shape.2.2.2 h.inner
  choose g dec _ gs gn h using h
  let β := finBasisOfFinrankEq F2 K (dim7 cK)
  refine ⟨{ Ty := Ty, It := List S.Rec, Ex := Unit, pr := g, ord := fun _ => default, p := k, ι := .refl _
            em := .of (emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := emb (by simp [cι]), jb := emb (by simp), e := β, es := β.traceDual
            dual := fun j j' => by rw [β.trace_traceDual_mul]; try simp [eq_comm]
            cards := ⟨cB, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ, key := recs, kind := kind, dec := dec
            eq := fun τ y v a => (h τ y a).1 v }, fun E => c E 0, fun x sm f => Types.fills _ () ?_ fun a m y u =>
      ⟨(f a m y u).1, (h _ _ (f a m y u).1).2 (f a m y u).2⟩⟩
  rwa [← funext gs, ← funext gn] at sm
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers BranchLedgers.Par
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Ws : ℝ} {Wd : F.Kd → ℝ} (w0 : 0 < S.wb) (w1 : 0 < Ws) (w2 : ∀ k, 0 < Wd k)
theorem unsolved' {B : Heads S} {M : Main S} (Y : LedgerGame B M P) (v : ∀ H, Y.view H = ⟨0, [], [], [], [], []⟩) (x) :
    M.space.PP (Space.Ev Y.use.Solved) ≤ x := unsolved Y.use (fun H ws => by
  show Y.brk H ws = []
  unfold LedgerGame.brk; generalize Y.rings H _ ws = u; rw [v]; rfl) x
include w0 w1 w2
theorem Game.idle (Γ : Game is P) (v : ∀ H, (Γ.out H).moves = [] ∧ (Γ.out H).held = [] ∧ Γ.view H = ⟨0, [], [], [], [], []⟩)
    (nf : Γ.M.Fork → False) {n} (q : Γ.Q ≤ n) : Γ.ledgerGame.use.Hyp Γ.Q n 1 Ws Wd ∧ Γ.M.law.P Γ.ledgerGame.ShortCol ≤ 0 := by
  have tp : ∀ H o p, ¬ Placed (Γ.M.tops H) o p := fun H o p h => by
    induction h with
    | top m =>
      obtain ⟨_, b, -⟩ := List.mem_flatMap.1 (List.mem_filter.1 m).1
      exact nomatch (v H).1 ▸ (List.reduceOption_mem_iff.1 (List.mem_filter.1 b).1 : _ ∈ (Γ.out H).moves)
    | kid _ _ _ ih => exact ih
  have ne : ∀ H, Γ.M.Need H = ∅ := fun H => eq_empty_of_forall_notMem fun a h => tp H _ _ (Γ.M.need_ok H a h).2.1
  refine ⟨⟨Γ.run.budget, q, fun s => (nf s).elim, fun H => by simp [ne], by simpa using w0, w1, w2, fun _ => ?_, ?_, fun k => ?_, ?_⟩,
    (Law.P_mono _ fun H h => found_iff.mp h ?_).trans (Law.P_false _).le⟩
  · simp only [ne, sum_empty]; simp [Space.MeanU]
  · simp only [ne, sum_empty]; simp [Space.MeanU]
  · refine (Law.P_mono _ ?_).trans ((Law.P_false _).trans_le ?_)
    · rintro ω ⟨_, _, (⟨_, h, -⟩ | h | ⟨_, h, -⟩) | h, -⟩
      exacts [tp _ _ _ (.top h), (nomatch h), by simp [ne] at h, List.eq_nil_iff_forall_not_mem.1 (v ω.1).2.1 _ h]
    simp only [ne, sum_empty, Law.E_const]
    have := w2 k
    positivity
  · exact unsolved' Γ.ledgerGame (fun H => (v H).2.2) _
  · rw [show Γ.ledgerGame.view H = _ from (v H).2.2]; nofun
/-- Parties that do nothing meet all assumptions, with advantage 0. -/
theorem Raid.rests [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {X : World is P} {G} (Y : Raid X G) {j}
    (o : X.o0 = ⟨[], [], [], [], [], j, fun _ => False, [], False⟩) (e : Y.t = fun _ => .done X.o0) {n} (q : Y.Q ≤ n) :
    (Y.world.game.ledgerGame.use.Hyp Y.Q n 1 Ws Wd ∧ Y.world.game.M.law.P Y.world.game.ledgerGame.ShortCol ≤ 0) ∧ Y.world.salts ≤ 0 ∧ Y.world.words ≤ 0 ∧
    ∀ {α : ∀ Ys, (Y.world.Pv Ys).I → Type} [∀ Ys j, Fintype (α Ys j)] ν qf, Y.world.Hit (α := α) ν qf = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := X
  obtain ⟨_, _, _, _, _, _, _, _⟩ := Y
  cases o; cases e
  refine ⟨Game.idle w0 w1 w2 _ (fun _ => by exact ⟨rfl, rfl, rfl⟩) (by rintro ⟨_, ⟨⟩⟩) q, (sub_self _).le, sub_nonpos.2 (Law.E_le _ fun _ =>
    (if_neg ?_).trans_le (Law.E_nonneg _ fun _ => ind_nonneg _)), fun _ _ => (Law.E_const _ _).trans (if_neg id)⟩
  rintro (⟨-, _, h, -⟩ | h) <;> cases h
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan LoggedLedger.Frame BranchLedgers BranchLedgers.Real
open WitnessLedger.Real (z47 cutL cutL_fib card_key)
variable {E B L Gc Gs Cs Sp A K4 K1 : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [IsScalarTower E B L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A]
  [Field K4] [Algebra B K4] [Algebra K4 L] [IsScalarTower B K4 L] [Fintype K4] [Field K1] [Algebra B K1] [Algebra K1 L] [IsScalarTower B K1 L]
  [Fintype K1] (p : Plan E B L Gc Gs Cs Sp A rowP) {Z : Circ E L (Cs × Bool) Gc 7} (P : Z.Block (Fin 32) (Fin 7)) (F : Z.Block (Fin 32) (Fin 3))
theorem arows (Z : Side L) {Kk Kz : Type} (eK : Wd 32 ≃ Kk) (eZ : Wd 32 ≃ Kz) {Pf : Kk → Fin 7 → L} {Ff : Kz → Fin 3 → L}
    (hP : ∀ k, Z.Pk k = Pf (eK k)) (hF : ∀ z, Z.rd (Z.Fk z) = Ff (eZ z)) (c : Fin 7 → L) :
    Z.par.Appr c ↔ ∃ k z, c = Pf k + full (fun (i : Fin 7) (j : Fin 3) => Z.hm ⟨i + j, by omega⟩) (Ff z) :=
  ⟨fun ⟨z, k, e⟩ => ⟨eK k, eZ z, by rw [← hP, ← hF]; exact e⟩, fun ⟨k, z, e⟩ => ⟨eZ.symm z, eK.symm k, by
    show c = Z.Pk _ + hankel (.refl _) (.refl _) Z.hm (Z.rd (Z.Fk _))
    rw [hP, hF, eK.apply_symm_apply, eZ.apply_symm_apply]; exact e⟩⟩
noncomputable def side (V : Side L) (h : Byte × Str → Wd 64) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → L)) : Side L :=
  { V with H := fun s => h (31, s), Pk := fun k => P.fn (ek k), Fk := fun z => rd.symm (F.fn (ek z)), rd := rd }
/-- A request that passes the tests. -/
theorem ok_exists (V : Side L) : ∃ q : V.par.Req, q.Ok :=
  ⟨⟨0, 2, 1, 0, (0, []), [], z64, ⟨1, 1, fun _ => ⟨zero 48, zero_len _⟩, fun _ => z64, z64, fun _ => none⟩, fun _ => V.par.k0, 0, 0, 0,
    0, 0, 0, fun _ => none, fun _ => z64, 0, fun _ => none⟩, by constructor <;> simp [Par.Req.vin, Par.Req.wg]⟩
noncomputable abbrev car' : Car := { Frame.car p with Ty := Bool, NV := L, Word := Fin 1 × Fin 1 → L, finWord := inferInstance, inhWord := ⟨0⟩ }
def std' (σ : Ser p) (fill : ℕ → ℕ) : Std (car' p) := ⟨fun _ => false, fill, 0, fun _ i => if i = 0 then 32 + Ser.l2 rowP σ.z else 1648,
  fun _ _ => [], 0, 0, fun _ => 112, fun _ => 4096, fun _ => (rowP.η + p.w) * 2, 0, 0, (·.1), fun _ => (·.2)⟩
variable {rk} (o : Z.Ord rk) (dj : Disjoint P.A F.A) (σ : Ser p) (V : Side L) (h : Byte × Str → Wd 64) (ek : Wd 32 ≃ (Fin 32 → E))
  (rd : Wd 48 ≃ (Fin 3 → L)) {r : NRow} (c4 : Fintype.card K4 = 2 ^ 32) (c1 : Fintype.card K1 = 2 ^ 64)
include o dj c4 c1
/-- setup_exists, with Built. -/
theorem setup_built (k : r.Holds) : ∃ (R : Kit (bytes (car' p))) (Q : p.Reading 4096 7 _ _ Unit Unit _)
    (U : Bool → Press (C := car' p) σ Q R (std' p σ V.fill).w P F Prod.mk) (T : Setup U (side P F V h ek rd) Unit rd), (R.h = h ∧ ∀ j, (U j).id = j) ∧ (∀ Ys j, ∃ e, T.good Ys ⟨j, e⟩) ∧
    ∀ {Cp R0} [Fintype Cp] {Zs : Sponge B L Cp} (Y : Bytes (Kit.sys R0) Zs), (framed R (std' p σ V.fill).w).Built K4 K1 Y r 0 fun _ => True := by
  let Zf := Circ.link P F (mu (C := car' p) V.hm) (σ.pc (C := car' p))
  choose G ok h1 h2 h3 h4 using fun hd q => exists_forms p.hE p.hB (Zf hd q) (p.Y0 7) rfl p.hj p.hθ (fun z => .inl z.1)
    (fun z => if z.2 then 1 else p.θ + algebraMap E B (Algebra.trace E B p.θ)) (σ.pc (C := car' p) q)
  let Q : p.Reading 4096 7 (car' p).Hd (bytes (car' p)).Port Unit Unit (car' p).Chal :=
    ⟨fun hd q => (G hd q).lay (Zf hd q) (p.Y0 7), _, _, _, fun hd q => Forms.split _ _ _, 0, (·.1), (·.2.1), (·.2.2), 0, 0⟩
  have lays : p.Lays Q.Yf Zf := fun hd q w => ((ok hd q).rel p.hE w).trans (by rw [h2, h3]; rfl)
  obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := k.rd.2
  have zz : ∀ n ≤ 128, Fin n ↪ L := fun n l => NarrowNodeRig.emb (by simp [p.hL]; omega)
  let R : Kit (bytes (car' p)) :=
    { rd := fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, rl := fun _ _ _ => ⟨0, 0, _, _, _, 0, 0, 0, zz _ x1, zz _ x2, zz _ x3⟩
      sh := fun _ _ _ => (r.dN.s1, r.dN.s2, r.dN.s3)
      kind := fun _ => .inl (p.ap (S := bytes (car' p)) P F Q.Yf (σ.reading Q).col Q.w1 Q.w2 Q.w3 (σ.reading Q).mR
        (σ.reading Q).my (σ.reading Q).mT (σ.reading Q).mW Prod.mk).lf
      ℓ := fun _ => 1024, depth := fun _ => 4, slots := fun _ => {()}, types := fun _ _ _ => []
      allowed := fun _ _ => True, rule := fun _ _ _ _ => False, fmt := fun _ _ _ _ _ _ _ => True, nm := fun hd _ => hd.1
      pick := default, b := 0, law := fun _ _ => Law.uniform _, h := h, encLeaf := default, encNode := default
      cap := fun _ rt i => parse (rep (.refl (Fin 64)) (.refl _)) rt.2.1 (Fin.ofNat 64 (i / 16)), D := default
      ε := fun _ => εA, Rel := fun _ hd q w => σ.pc (C := car' p) q = P.fn w.1 + full (mu (C := car' p) V.hm hd) (F.fn w.2), w0 := 0
      emb := fun _ => id, en := id, ev := 0
      slice := fun _ _ _ _ _ _ => ⟨default, default, default, default, fun _ => V.par.k0, default⟩
      φ := fun _ _ _ _ _ _ => True, α := 0, Ψ := 0, wb := r.wb, W := r.W 64, W' := 1 }
  let W := side P F V h ek rd
  obtain ⟨q, ok⟩ := ok_exists W
  let U : Bool → Press (C := car' p) σ Q R (std' p σ V.fill).w P F Prod.mk := fun j => ⟨j, rfl, fun _ => rfl, (), fun _ => rfl, Unit, fun _ => (W.par.tid q.sd, 0),
    fun _ => ⟨zero 112, zero_len _⟩, fun _ => (), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [show p.ka = 5 from Nat.pow_right_injective le_rfl p.sz.1.symm]; rfl⟩
  have hF : ∀ z, W.rd (W.Fk z) = F.fn (ek z) := fun _ => rd.apply_symm_apply _
  let k0 := V.par.k0
  have lf : ∀ id, ¬ ¬ R.leaf id := fun _ n => n rfl
  exact ⟨R, Q, U, ⟨⟨fun c => (31, W.enc c), W.fm, (reads_real W (framed R (std' p σ V.fill).w) fun _ => rfl).1, fun _ _ => rfl,
    fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩, 0,
    fun _ => ⟨fun _ => z64, fun _ => z64, z64, z64⟩, σ.pc (C := car' p),
    fun _ => ⟨z64, k0, k0, 0, 0, 0, 0, 0, 0, z64, 0, 0, 0, fun _ => z64, 0, fun _ => ⟨false, k0, k0, k0, k0, 0, 0, 0, k0, [],
      fun _ => ⟨0, 0, 0, 0, []⟩⟩, ⟨z64, z64, 0, false, ⟨zero 48, zero_len _⟩, z64, [], k0⟩⟩, 0, fun _ _ _ => False,
    fun _ _ _ _ _ _ _ _ _ _ n => n.elim, fun _ => True, (·.1), fun _ _ => rfl,
    fun _ _ _ w _ e => (arows W ek ek (fun _ => rfl) hF _).2 ⟨w.1, w.2, e⟩, fun _ _ _ _ _ _ _ _ => rfl⟩,
    rk, o, dj, fun _ => lays, by decide, ek, ek, rfl, fun _ => rfl, hF, rfl, fun _ => trivial, fun _ _ _ n => n.elim, fun _ => ((), q), fun _ => k0,
    fun _ _ => True, fun _ _ _ => ⟨ok, rfl⟩⟩, ⟨rfl, fun _ => rfl⟩, fun _ _ => ⟨(), trivial⟩, fun _ => ⟨⟨p.hB, c4, c1, p.hL⟩, fun j => .inr (.inl ⟨trivial,
    Press.built (C := car' p) (U j) o lays ⟨unif_of_pr fun Ev => (uniform_P _).trans (Pr_left Ev),
      unif_of_pr fun Ev => (uniform_P _).trans ((Pr_right fun z : _ × Raw3 rowP 4096 => Ev z.1).trans (Pr_left Ev)),
      unif_of_pr fun Ev => (uniform_P _).trans ((Pr_right fun z : _ × Raw3 rowP 4096 => Ev z.2).trans (Pr_right Ev))⟩
      ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ e => e⟩), ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, card_key.ge,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => le_rfl, fun _ _ _ => (if_pos nofun).symm, fun _ _ _ => by simp [R], nofun,
      fun _ _ _ n => (lf true n).elim, k.wb.2.2.2.2.2.2.1⟩, fun _ _ n => (lf true n).elim, fun _ _ _ => ⟨by
      rw [if_neg nofun]; exact ⟨rfl, (mul_one _).symm, (mul_one _).symm, (mul_one _).symm⟩, (zz _ x1).injective, (zz _ x2).injective,
      (zz _ x3).injective⟩, fun _ n => (lf true n).elim, rfl, le_rfl, one_pos⟩⟩
/-- Every premise of raid_bytes, at every row, for any h, with prf = prp = key = 0: hm uniform, two approval types, any branches, devices that
take a request, a seal with no type, idle parties. -/
theorem raid_met [CharP L 2] (row : r ∈ srows) (n δ : ℕ) : let Y := (std' p σ V.fill).w; let ν := Law.uniform (Hm L)
    ∃ (R R0 : Hm L → Kit (bytes (car' p))) (Q : ∀ _o, p.Reading 4096 7 _ _ Unit Unit _) (U : ∀ o (_ : Bool), Press (C := car' p) σ (Q o) (R o) Y P F Prod.mk)
      (T : ∀ o, Setup (U o) {side P F V h ek rd with hm := o} Unit rd) (Zs : Sponge B L (Fin 4)) (Ys : ∀ a, Bytes (R0 a).sys Zs)
      (G : ∀ a, Spec (framed (R a) Y).sys) (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _),
    let X := fun o => (T o).world (Calls.fl _) 0 (V.R.least (Side.runs _) δ) (d0 o) (b0 o) (o0 o) (fun _ => .done (o0 o)) fun _ => trivial
    ∃ (Θ : ∀ o, Closer K4 L L (Fin 320) (Fin 128) (X o).toReads (G o) L) (t : ∀ o Ys, Pw (G o) ((X o).Pv Ys) _)
      (costs : ∀ o Ys, (t o Ys).Costs 0 0) (idle : ∀ _o, _) (Wf : Bool → ℝ), let W := fun o => (Θ o).raid (t o) (costs o) (idle o)
    Unif ν id ∧ (∀ a, ((R a).h = h ∧ ∀ j, (U a j).id = j) ∧ (∀ Ys j, Nonempty (((X a).Pv Ys).at j).Req) ∧ (framed (R a) Y).Built K4 K1 (Ys a) r 0 (fun _ => True) ∧
      (framed (R a) Y).Widths ((fm (R a) Y).heads (framed_is (R a) Y)) r (r.W r.cm) Wf) ∧
    Mean (C := bytes (car' p)) (R := fun a => framed (R a) Y) r (r.W r.cm) 1 n ν (fun a => (W a).world.game) (fun _ => Wf) (fun _ => .refl Bool) ∧
    ν.E (fun a => (W a).world.salts) ≤ 0 ∧ ν.E (fun a => (W a).world.words) ≤ 0 ∧
    ν.E (fun a => (W a).world.Hit (fun Ys j => (((W a).world.Pv Ys).at j).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys e.1).qf () e.2) + 0 := by
  intro Y ν
  have s := srows_sealed r row
  have k := s.holds
  choose R Q U T e g b using fun a => setup_built p P F o dj σ {V with hm := a} h ek rd c4 c1 k
  have sy : Byte × Byte ≃ B := Fintype.equivOfCardEq (by simp [p.hB])
  let b0 : (bytes (car' p)).Body := ⟨default, default, default, default, fun _ => V.par.k0, default⟩
  choose Θ _ using fun a => typed_types (Z := (T a).toReads) (k := ⟨.refl _ _, 0⟩) (Ty := Empty) 0 0 (bat := nofun) (kind := nofun) (Fit := nofun)
    nofun c4 p.hL (Fintype.card_fin 320)
  choose q _ using fun a => ok_exists {side P F V h ek rd with hm := a}
  let Ys := fun a => bytesB sy (K := L) id (std' p σ V.fill) {R a with h := hB sy (K := L) id} rfl
  refine ⟨R, _, Q, U, T, _, Ys, fun a => (Θ a).wide (b0, b0, none, (([], 0, 0), [], []), 0, [])
    (@Spec.std _ (inferInstanceAs (Fintype Bool)) (.plain _) Unit none) 0, fun _ => (⟨true, (V.par.k0, 0), fun _ => ⟨default, (), V.par.k0, (Frame.car p).inhChal.default⟩, 0⟩,
    none, (([], 0, 0), [], []), 0, []), fun _ => b0, fun a => ⟨[], [], [], [], [], ⟨q a, 0, 0, [], [], [], fun _ _ => V.par.k0, fun _ => V.par.k0,
    fun _ => rd.symm 0⟩, fun _ => False, [], False⟩, ?_⟩
  intro X
  refine ⟨fun a => (Θ a).closer _ _ _, fun a _ => .done (X a).o0, fun _ _ => trivial, fun _ => rfl, fun c : Bool => bif c then r.W 64 else r.W r.dg, ?_⟩
  intro W
  have z := fun a => Raid.rests (Wd := fun c : Bool => bif c then r.W 64 else r.W r.dg) ((b a (Ys a)).wb.1 ▸ lt_of_lt_of_le (by have := k.wb.1; positivity)
    k.wb.2.2.2.2.2.2.1 : 0 < (R a).wb) (k.W0 r.cm) (fun c => by cases c <;> exact k.W0 _) (W a) rfl rfl n.zero_le
  exact ⟨unif_of_pr uniform_P, fun a => ⟨e a, fun y j => (g a y j).elim fun x u => ⟨⟨x, u⟩⟩, b a _, std_widths (R a) (fun j => iff_of_true rfl
    ((e a).2 j ▸ (U a j).device.leaf)) r le_rfl ⟨k.W0 _, k.W0 _⟩⟩, Mean.of (C := bytes (car' p)) s (fun a => b a (Ys a)) (fun a => (z a).1.1)
    fun a => (z a).1.2.trans (by positivity), ν.E_le fun a => (z a).2.1, ν.E_le fun a => (z a).2.2.1,
    (ν.E_congr fun a => ((z a).2.2.2 _ _).trans ((z a).2.2.2 _ _).symm).trans_le (add_zero _).ge⟩
end
end LoggedLedger.BranchTops
