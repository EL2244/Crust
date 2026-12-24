import Join.LazySealOracle
import Join.SpecifiedCallPrograms
/-! The seal test and the reader on the table of G'; the premise 'reader' of the tops is proved, with κ's linear term inside the maximum. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame Prog
section
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- An item as blocks show it: no body, no head. -/
abbrev Shown (S : Sys) := (S.Occ × Option S.Occ) ⊕ S.Rec ⊕ S.Occ
/-- What a reader returns for an item. -/
abbrev Data (F : Fmt S) := S.Body × S.Body × F.Head
def Ent.bare : Ent F → Shown S
  | .full z a => .inl (z.1, a.map (·.1))
  | .head r _ => .inr (.inl r)
  | .top z => .inr (.inr z.1)
def Shown.fill : Shown S → Data F → Ent F
  | .inl z, β => .full (z.1, β.1) (z.2.map (·, β.2.1))
  | .inr (.inl r), β => .head r β.2.2
  | .inr (.inr o), β => .top (o, β.1)
theorem bare_fill (y : Shown S) (β : Data F) : (y.fill β).bare = y := by rcases y with ⟨_, _ | _⟩ | _ | _ <;> rfl
theorem placed_bare {l l' : List (S.Occ × S.Body)} (s : ∀ z ∈ l, ∃ b, (z.1, b) ∈ l') {o p} (h : Placed l o p) : ∃ p', Placed l' o p' := by
  induction h with
  | top m => exact (s _ m).elim fun _ x => ⟨_, .top x⟩
  | kid c j _ ih => exact ih.elim fun _ x => ⟨_, .kid c j x⟩
/-- The validator's tests of groups and trees with any test t of trees (Reads.Covers, Bare.Covers less the bit more). -/
def Reads.Cov (Z : Reads (F.heads is) P) (t : S.Occ → Prop) (l : List (Ent F)) (xs : List P.Stmt) : Prop :=
  (∀ z ∈ l.flatMap (·.shown), t z.1) ∧ ∀ x ∈ xs, ∀ g < groups x.f.sd.n,
    (∃ z a, .full z a ∈ l ∧ Z.Derives x g z.1.rc (a.map (·.1.rc))) ∨
    ∃ r η a, .head r η ∈ l ∧ Z.Derives x g r a ∧ ∃ o p c, Placed (l.flatMap (·.shown)) o p ∧ ¬ S.leaf o.rc.id ∧ o.content c = some (r :: a.toList)
/-- They read no body and no head. -/
theorem Reads.Cov.bare {Z : Reads (F.heads is) P} {t l l' xs} (e : l.map Ent.bare = l'.map Ent.bare) (h : Z.Cov t l xs) : Z.Cov t l' xs := by
  have k : ∀ {l l' : List (Ent F)}, l.map Ent.bare = l'.map Ent.bare → ∀ y ∈ l, ∃ y' ∈ l', y'.bare = y.bare := fun e y m =>
    List.mem_map.mp (e ▸ List.mem_map_of_mem m)
  have s : ∀ {l l' : List (Ent F)}, l.map Ent.bare = l'.map Ent.bare → ∀ z ∈ l.flatMap (·.shown), ∃ b, (z.1, b) ∈ l'.flatMap (·.shown) :=
    fun e z m => by
    obtain ⟨y, m, u⟩ := List.mem_flatMap.mp m
    obtain ⟨y', m', x⟩ := k e y m
    have : y'.shown.map (·.1) = y.shown.map (·.1) := by
      rcases y with ⟨_, _ | _⟩ | _ | _ <;> rcases y' with ⟨_, _ | _⟩ | _ | _ <;> simp_all [Ent.bare, Ent.shown]
    obtain ⟨z', v, w⟩ := List.mem_map.mp (this.symm ▸ List.mem_map_of_mem u : z.1 ∈ y'.shown.map (·.1))
    exact ⟨z'.2, List.mem_flatMap.mpr ⟨y', m', w ▸ v⟩⟩
  refine ⟨fun z m => (s e.symm z m).elim fun b x => h.1 (z.1, b) x, fun x m g lt => (h.2 x m g lt).imp ?_ ?_⟩
  · rintro ⟨z, a, u, d⟩
    obtain ⟨⟨z', a'⟩ | _ | _, u', w⟩ := k e _ u <;> simp only [Ent.bare, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at w
    exact ⟨z', a', u', by rwa [w.1, show a'.map (·.1.rc) = (a'.map (·.1)).map (·.rc) by cases a' <;> rfl, w.2, Option.map_map]⟩
  · rintro ⟨r, η, a, u, d, o, p, c, pl, v⟩
    obtain ⟨_ | ⟨r', η'⟩ | _, u', w⟩ := k e _ u <;> simp only [Ent.bare, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at w
    exact ⟨r, η', a, w ▸ u', d, o, (placed_bare (s e) pl).imp fun _ x => ⟨c, x, v⟩⟩

/-- A verifier π of seals on the calls V. has o y: the run accepts and its list holds y. rd reads the oracles. -/
structure Seals (Z : Reads (F.heads is) P) (A : Type) [Fintype A] (ε : ℝ) where
  (Pos Col Str O : Type)
  [iC : Inhabited Col]
  V : Wires A Pos Col Str
  π : PolyMultLevels.Iop Pos Col O
  fmt : π.Format Str A
  has : O → Shown S → Prop
  rd : O → List (Pos → Col) → Shown S → Data F
  safe : Safe V.ν ε (fun o => ∀ y, has o.1 y → Z.Passes (y.fill (rd o.1 o.2 y))) π fmt []
attribute [instance] Seals.iC
namespace Seals
variable {Z : Reads (F.heads is) P} {A : Type} [Fintype A] {ε : ℝ} (Λ : Seals Z A ε) (ts : Λ.V.Tab)
/-- V9: the table of G' holds an accepted seal whose list holds y. -/
def V9 (y : Shown S) : Prop := ∃ z : Λ.O × List Λ.V.Lab, Λ.V.Holds Λ.π Λ.fmt ts z.1 z.2 ∧ Λ.has z.1 y
/-- The reader: one such seal, and rd on the oracles under its roots. It tests nothing. -/
noncomputable def read (e : Ent F) : Ent F :=
  if h : Λ.V9 ts e.bare then e.bare.fill (Λ.rd h.choose.1 (h.choose.2.map (Λ.V.desc ts)) e.bare) else e
noncomputable def v9 (g : Ent F → Ent F) (o : Out F P) : Out F P := {o with moves := o.moves.map (Option.map fun b =>
  {b with more := b.more && decide (∀ e ∈ b.ents, Λ.V9 ts e.bare), ents := b.ents.map g})}
/-- All items of sealed blocks are outputs of the reader. -/
def Done (o : Out F P) : Prop := ∀ b ∈ o.sealed, ∀ e ∈ b.ents, ∃ e', Λ.V9 ts e'.bare ∧ e = Λ.read ts e'
theorem read_bare (e : Ent F) : (Λ.read ts e).bare = e.bare := by unfold read; split_ifs; exacts [bare_fill _ _, rfl]
/-- So after V9 and the reader, whatever else is tested. -/
theorem done (o o' : Out F P) (t : Blk F P → Bool)
    (e : o'.moves = (Λ.v9 ts (Λ.read ts) o).moves.map (Option.map fun b => {b with more := b.more && t b})) : Λ.Done ts o' := by
  intro b hb y hy
  obtain ⟨m, mo⟩ := List.mem_filter.mp hb
  obtain ⟨_ | b1, m1, x⟩ := List.mem_map.mp (e ▸ List.reduceOption_mem_iff.mp m) <;> cases x
  obtain ⟨_ | b0, -, x⟩ := List.mem_map.mp m1 <;> cases x
  obtain ⟨y0, m, rfl⟩ := List.mem_map.mp hy
  exact ⟨y0, of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mo).1).2 y0 m, rfl⟩
end Seals
theorem Wires.Lazy.imp {A Pos Col Str Q Md Ans Gb O : Type} [Fintype A] {V : Wires A Pos Col Str} {f f' : V.Tab → O → Prop}
    (k : ∀ ts o, f ts o → f' ts o) {p : Prog Q Md Ans Gb O} {ts n} (h : V.Lazy f p ts n) : V.Lazy f' p ts n := by
  induction h with
  | done x => exact .done (k _ _ x)
  | coin _ ih => exact .coin ih
  | ask lt _ ih => exact .ask lt ih
  | peek _ ih => exact .peek ih
  | call w x lt _ ih => exact .call w x lt ih
/-- **κ in any game**, programmed or not: T bounds the calls to G and G' together. -/
theorem Game.kappa (Γ : Game is P) {A : Type} [Fintype A] {ε m : ℝ} (Λ : Seals Γ.toReads A ε) (e0 : 0 ≤ ε) (m0 : 0 ≤ m) {T : ℕ}
    (lazy : Λ.V.Lazy Λ.Done Γ.p (fun _ => none) T) :
    Γ.M.law.P Γ.Misread + m * Γ.M.law.E (fun H => Γ.M.t.nq H) ≤ T * max m ε + 2 * (T + 1) ^ 2 / Fintype.card Λ.V.Lab :=
  Wires.Lazy.bound S.oracle Γ.fl (K := fun o : Out F P => ∃ b ∈ o.sealed, ∃ e ∈ b.ents, ¬ Γ.Passes e) e0 m0 Λ.safe (lazy.imp fun ts o d ⟨b, hb, e, he, n⟩ => by
    obtain ⟨e', v, rfl⟩ := d b hb e he
    rw [Seals.read, dif_pos v] at n
    exact ⟨_, _, v.choose_spec.1, fun g => n (g _ v.choose_spec.2)⟩) fun _ => none

/-- The program keeps a copy of the table, for its last step. -/
noncomputable def Wp.track {W A O O' : Type} (g : (W → Option A) → O → O') : Wp W A O → (W → Option A) → Wp W A O'
  | .done o, tr => .done (g tr o)
  | .coin n ν nx, tr => .coin n ν fun i => track g (nx i) tr
  | .ask w nx, tr => .ask w fun a => track g (nx a) (Function.update tr w (some a))
theorem Wp.val_track {W A O O' : Type} [Fintype A] (μ : W → Law A) (g : (W → Option A) → O → O') (k) (p : Wp W A O) :
    ∀ tr, (p.track g tr).val μ k tr = p.val μ (fun tb o => k tb (g tb o)) tr := by
  induction p with
  | done => exact fun _ => rfl
  | coin _ ν _ ih => exact fun _ => ν.E_congr fun i => ih i _
  | ask w nx ih =>
    intro tr
    rw [track, val, val]
    cases e : tr w with
    | none => exact Law.E_congr _ fun a => ih a _
    | some a => rw [Option.elim_some, Option.elim_some, ← e, Function.update_eq_self]; exact ih a _
theorem Wp.costs_track {W A O O' : Type} (g : (W → Option A) → O → O') {c} (p : Wp W A O) :
    ∀ tr n m, p.Costs c n m → (p.track g tr).Costs c n m := by
  induction p with
  | done => exact fun _ _ _ _ => trivial
  | coin _ _ _ ih => exact fun _ _ _ h i => ih i _ _ _ (h i)
  | ask _ _ ih => exact fun _ _ _ h => ⟨h.1, h.2.1, fun a => ih a _ _ _ (h.2.2 a)⟩
/-- G' is G on calls that the verifier's other tests never make. -/
structure Calls.Beside (X : Calls S) {Pos Col Str : Type} (V : Wires X.A Pos Col Str) (em : V.W → X.W) : Prop where
  inj : Function.Injective em
  law : ∀ w, X.μ (em w) = V.ν
  apart : ∀ g w q, ¬ X.Means g (em w) q
theorem Calls.Beside.lazy {X : Calls S} {Pos Col Str O O' O'' : Type} [Inhabited Col] {V : Wires X.A Pos Col Str} {em} (h : X.Beside V em)
    {g : X.Tab → O → O'} {fin : X.Tab → O' → O''} {D} (d : ∀ tr o, D (tr ∘ em) (fin tr (g tr o))) {c} (p : Wp X.W X.A O) :
    ∀ tr tm n m, p.Costs c n m → V.Lazy D (X.lift fin (p.track g tr) tr tm) (tr ∘ em) n := by
  induction p with
  | done => exact fun _ _ _ _ _ => .done (d _ _)
  | coin _ _ _ ih => exact fun _ _ _ _ x => .coin fun i => ih i _ _ _ _ (x i)
  | ask w nx ih =>
    intro tr tm n m ⟨n0, _, x⟩
    rw [Wp.track, Calls.lift]
    cases e : tr w with
    | some a => rw [Option.elim_some, ← e, Function.update_eq_self]; exact (ih a _ _ _ _ (x a)).mono (Nat.sub_le _ _)
    | none =>
      rw [Option.elim_none]
      by_cases r : ∃ u, em u = w
      · obtain ⟨u, rfl⟩ := r
        rw [dif_neg fun ⟨_, y, _⟩ => h.apart _ _ _ y, h.law]
        exact .call u e (Nat.sub_lt n0 one_pos) fun a => Function.update_comp_eq_of_injective tr h.inj u _ ▸ ih a _ _ _ _ (x a)
      · have k := fun a tm => Function.update_comp_eq_of_forall_ne tr (some a) (fun u y => r ⟨u, y⟩) ▸ ih a _ tm _ _ (x a)
        split_ifs
        exacts [.ask (Nat.sub_lt n0 one_pos) fun _ => .coin fun _ => k _ _, .coin fun _ => (k _ _).mono (Nat.sub_le _ _)]
namespace Bare
variable (Y : Bare is P) {ε : ℝ} (Λ : Seals Y.toReads Y.X.A ε) (em : Λ.V.W → Y.X.W)
/-- The same program, followed by V9 and the reader. -/
noncomputable def reading : Bare is P :=
  {Y with p := Y.p.track (fun tr => Λ.v9 (tr ∘ em) (Λ.read (tr ∘ em))) fun _ => none, costs := Wp.costs_track _ _ _ _ _ Y.costs}
theorem broken_read (tr ts o) : Y.Broken tr (Λ.v9 ts (Λ.read ts) o) = Y.Broken tr (Λ.v9 ts id o) := by
  have : Y.moves tr (Λ.v9 ts (Λ.read ts) o) = Y.moves tr (Λ.v9 ts id o) := by
    refine List.map_map.trans ((List.map_congr_left ?_).trans List.map_map.symm)
    rintro (_ | b) -
    · rfl
    have e : (b.ents.map (Λ.read ts)).map Ent.bare = (b.ents.map id).map Ent.bare := by simp [Λ.read_bare]
    exact congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr (and_congr_right' ⟨Reads.Cov.bare e, Reads.Cov.bare e.symm⟩))
  unfold Broken; rw [this]; rfl
theorem lazy (h : Y.X.Beside Λ.V em) : Λ.V.Lazy Λ.Done (Y.reading Λ em).game.p (fun _ => none) Y.Q :=
  h.lazy (fun _ _ => Λ.done _ _ _ _ rfl) Y.p _ _ _ _ Y.costs
end Bare
end

/-- A row read at level lv with κ inside the maximum: no term T 2^-133; room for 11 (T + 1)^2 2^-256. -/
structure NRow.Sealed (r : NRow) (lv : ℝ) : Prop where
  holds : r.Holds
  m : 1 / 2 ^ 133 ≤ r.m
  room : r.goal + r.ch * r.T1 / 2 ^ 127 + 11 * (r.T1 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤ lv
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp}
  {R R0 : Kit C} {F : Fmt R.sys} {is : F.Is} {P : Par R.sys.Hash} {Y : Bytes R0.sys Z}
/-- The block bound with no premise on readers; 9 (T + 1)^2 2^-256 is left for the lift from calls. -/
theorem sealed_block (Γ : Game is P) {A : Type} [Fintype A] (Λ : Seals Γ.toReads A (1 / 2 ^ 133)) (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab)
    {r : NRow} {lv} (row : r.Sealed lv) {π ap} (built : R.Built K4 K1 Y r π ap) {Ws N : ℝ} {Wd} (widths : R.Widths (F.heads is) r Ws Wd)
    {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) (hN : N ≤ 2 ^ 46) (lazy : Λ.V.Lazy Λ.Done Γ.p (fun _ => none) T)
    (work : Γ.ledgerGame.use.Hyp Γ.Q T N Ws Wd) (names : Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * T / 2 ^ 127) :
    Γ.M.law.P (fun H => Γ.ledgerGame.Acc H ∧ Γ.ledgerGame.Three H) ≤ lv - (9 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69) ∧
    Γ.M.law.P (fun H => Γ.ledgerGame.Acc H ∧ (Γ.ledgerGame.Three H ∨ Γ.ledgerGame.Thf H)) ≤
      lv - (9 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69) + Γ.M.law.P Γ.ledgerGame.Loose := by
  have k := row.holds
  have ok := built.ok k
  have a : _ ≤ Γ.M.law.P Γ.ledgerGame.ShortCol + _ + _ + _ :=
    Γ.ledgerGame.use.bound ok.sys ok.weights work (k.max ok (built.sized k) widths T.cast_nonneg hT)
  have a2 := Law.P_mono Γ.M.law (A := fun H => ¬ Γ.M.Clash H ∧ ¬ Γ.M.Read H) fun _ h => Γ.misread h.2
  have a3 := Γ.kappa Λ (by positivity) k.T1.1 lazy
  have a4 := k.flat ok (built.sized k) widths T.cast_nonneg hT (Nat.cast_le.mpr work.QT) le_rfl hN
  have le := k.le hT
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card Λ.V.Lab := by exact_mod_cast lab
  have b1 : 2 * (T + 1 : ℝ) ^ 2 / Fintype.card Λ.V.Lab ≤ 2 * (T + 1) ^ 2 / 2 ^ 256 := by gcongr
  have b2 : r.ch * (T : ℝ) / 2 ^ 127 + 11 * (T + 1) ^ 2 / 2 ^ 256 ≤ r.ch * r.T1 / 2 ^ 127 + 11 * (r.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have c := row.room
  rw [max_eq_left row.m] at a3
  have w := Γ.ledgerGame.of_win (b := lv - (9 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69)) (by linarith)
  have z : Γ.M.law.P Γ.ledgerGame.Alias = 0 := Law.P_false _
  rwa [z, add_zero] at w
/-- The bound on calls with the seal test run on G' and no premise on readers. X.Q ≤ T counts all calls, to G and to G'. -/
theorem sealed_calls (X : Bare is P) (Λ : Seals X.toReads X.X.A (1 / 2 ^ 133)) {em} (beside : X.X.Beside Λ.V em)
    (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab) {r : NRow} {lv} (row : r.Sealed lv) {π ap} (built : R.Built K4 K1 Y r π ap)
    {Ws N : ℝ} {Wd} (widths : R.Widths (F.heads is) r Ws Wd) {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) (hN : N ≤ 2 ^ 46)
    (fields : X.Fd ≤ 8 * T) (work : (X.reading Λ em).game.ledgerGame.use.Hyp X.Q T N Ws Wd)
    (names : (X.reading Λ em).game.M.law.P (X.reading Λ em).game.ledgerGame.ShortCol ≤ r.ch * T / 2 ^ 127) :
    X.p.val X.X.μ (fun tr o => ind (X.Broken tr (Λ.v9 (tr ∘ em) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ lv := by
  have a := (sealed_block (X.reading Λ em).game Λ lab row built widths hT hN ((X.lazy Λ em beside).mono work.QT) work names).1
  have b : _ ≤ _ + (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) :=
    (Wp.val_track X.X.μ _ (fun tr o => ind (X.Broken tr o)) X.p _).ge.trans (X.reading Λ em).real
  simp only [X.broken_read] at b
  have := work.QT
  have q : (X.Q : ℝ) ≤ T + 1 := by exact_mod_cast (by omega : X.Q ≤ T + 1)
  have f : ((X.Fd + X.Q : ℕ) : ℝ) ≤ 9 * (T + 1) := by exact_mod_cast (by omega : X.Fd + X.Q ≤ 9 * (T + 1))
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast built.lk
  have c : (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) ≤ (T + 1) * (9 * (T + 1) / 2 ^ 256) := by gcongr
  linarith [show (T + 1 : ℝ) * (9 * (T + 1) / 2 ^ 256) = 9 * (T + 1) ^ 2 / 2 ^ 256 by ring]
end LoggedLedger
