import MergedToy.MergedParties
import MergedToy.HonestRuns
/-! What the game outputs, which items are needed, and what is opened at each. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig GroupKit PayingToy
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
section
variable {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ε} (Λ : Seals X.toReads X.X.A ε)
  (mint : List (S.Hash × P.Hn × ℕ)) (f : P.Form) (es : List (Ent F))
/-- A block of mints, 100 empty blocks, a block of one form. -/
def mv (mo : Bool) : List (Option (Blk F P)) := some ⟨[], mint, [], true⟩ :: List.replicate 100 (some ⟨[], [], [], true⟩) ++ [some ⟨[f], [], es, mo⟩]
variable {mint f es} {mo : Bool} {o : Out F P} (h : o.moves = mv mint f es mo)
include h
theorem mv_v9 (ts g) : (Λ.v9 ts g o).moves = mv mint f (es.map g) (mo && decide (∀ e ∈ es, Λ.V9 ts e.bare)) := by simp [Seals.v9, h, mv]
theorem mv_vet (tr) : ∃ t, (X.vet tr o).moves = mv mint f es (mo && t) := ⟨_, by simp [Bare.vet, h, mv, Blk.shown]; rfl⟩
theorem mv_sealed {b} (m : b ∈ o.sealed) : b.ents = [] ∨ mo = true ∧ b.ents = es := by
  obtain ⟨m, t⟩ := List.mem_filter.mp m
  rw [List.reduceOption_mem_iff, h] at m
  simp only [mv, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, Option.some.injEq, List.not_mem_nil, or_false] at m
  rcases m with rfl | ⟨-, rfl⟩ | rfl
  exacts [.inl rfl, .inl rfl, .inr ⟨t, rfl⟩]
theorem mv_ops (C : Blk F P → List P.Stmt → Bool) : (o.moves.map fun m => m.elim .undo fun b => Op.apply b.forms b.mints (C b)) =
    .apply [] mint (C ⟨[], mint, [], true⟩) :: List.replicate 100 (.apply [] [] (C ⟨[], [], [], true⟩)) ++ [.apply [f] [] (C ⟨[f], [], es, mo⟩)] := by
  simp [h, mv]
omit h
theorem out2 {X : Calls S} {O O1 O2 : Type} (fin : X.Tab → O1 → O2) (f : X.Tab → O → O1) {A} (p : Wp X.W X.A O) :
    p.Outs A → ∀ t1 tr tm tb L o', (X.lift fin (p.track f t1) tr tm).Runs tb L o' → ∃ a c o, A o ∧ o' = fin a (f c o) := by
  induction p with
  | done o => exact fun u _ _ _ _ _ _ h => ⟨_, _, _, u, h.2⟩
  | coin n μ nx ih => exact fun u _ _ _ _ _ _ ⟨i, hh⟩ => ih i (u i) _ _ _ _ _ _ hh
  | ask w nx ih =>
    intro u t1 tr tm tb L o'
    rw [Wp.track, Calls.lift]
    cases tr w with
    | some a => exact ih _ (u _) _ _ _ _ _ _
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [fun ⟨_, _, _, ⟨_, hh⟩, _⟩ => ih _ (u _) _ _ _ _ _ _ hh, fun ⟨_, hh⟩ => ih _ (u _) _ _ _ _ _ _ hh]
theorem outs (em) {A} (h : X.p.Outs A) (H) : ∃ a b o, A o ∧ (X.reading Λ em).game.out H = X.vet a (Λ.v9 b (Λ.read b) o) := by
  obtain ⟨a, b, o, u, e⟩ := out2 _ _ X.p h _ _ _ _ _ _ (Prog.runs (X.reading Λ em).game.fl (X.reading Λ em).game.p _ H)
  exact ⟨a, b ∘ em, o, u, e⟩
/-- A node with one slot over two leaves. -/
noncomputable def nodeOcc (n g a : S.Rec) : S.Occ := .mk n (fun _ => some 2) fun _ j => if j.1 = 0 then leafOcc g else leafOcc a
theorem node_content (n g a : S.Rec) (c) : (nodeOcc n g a).content c = some [g, a] := rfl
theorem leaf_content {g : S.Rec} {c R} (e : (leafOcc g).content c = some R) : R = [] := by
  have : ∀ {n} (f : Fin n → S.Rec), n = 0 → List.ofFn f = [] := by rintro _ _ rfl; rfl
  rw [leafOcc, Occ.content, this _ (by split_ifs <;> rfl)] at e
  exact (Option.map_eq_some_iff.1 e).elim fun _ x => x.2.symm
theorem placed {l : List (S.Occ × S.Body)} {n g a b} (t : ∀ z ∈ l, z = (nodeOcc n g a, b)) {o p} (h : Placed l o p) :
    (o = nodeOcc n g a ∧ p = .inl b) ∨ (o = leafOcc g ∨ o = leafOcc a) ∧ p.isRight := by
  induction h with
  | top m => cases t _ m; exact .inl ⟨rfl, rfl⟩
  | kid c j _ ih =>
    rcases ih with ⟨e, -⟩ | ⟨e | e, -⟩ <;> cases e
    · refine .inr ⟨?_, rfl⟩; dsimp only; split_ifs; exacts [.inl rfl, .inr rfl]
    all_goals exact absurd j.2 (by dsimp only; split_ifs <;> exact Nat.not_lt_zero _)
end
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
  (hp : V.par.pb D.f.l = false)
noncomputable abbrev Z := reads D.w r dv
variable (T) in
/-- The head of the group. -/
noncomputable def eta : (F T D.w r).Head := (F T D.w r).hd .grp (bg T D.w r (hd0 T D)).y (bg T D.w r (hd0 T D)).rt
/-- What the reader of the block proof returns: the node prover's body, and the head. -/
noncomputable def dc (y : Shown (S T r D)) : Data (F T D.w r) := (y.elim (fun _ => b0 T V) (·.elim (fun _ => b0 T V)
  fun o => nb r D dv hp ((o.content 0).getD []) o.rc.hd fun i => (o.rc.st i).ρ), b0 T V, eta T r D)
variable (T) in
noncomputable def out (es : List (Ent (F T D.w r))) (mo : Bool) : Out (F T D.w r) V.par :=
  ⟨mv D.mint D.f es mo, D.lg, D.named, D.claims, [], ⟨(ok_exists V).choose, 0, 0, [], [], [], fun _ _ => k0, fun _ => k0, fun _ => V.Fk k0⟩, fun _ => False, [], False⟩
variable (T) in
noncomputable def ents (g a n : (S T r D).Rec) (b : (S T r D).Body) : List (Ent (F T D.w r)) := [.head g (eta T r D), .top (nodeOcc n g a, b)]
variable {G : Spec (S T r D)} (p : Wp G.W G.A (Out (F T D.w r) V.par)) {Q Fd : ℕ} (cs : p.Costs (fun w => (G.flds w).length) Q Fd)
noncomputable def told : Told (framed_is (SK T V D.w r) (std T V).w) V.par G :=
  {toReads := Z r D dv, p := p, Q := Q, Fd := Fd, δ := D.δ, d0 := (r0 T V D.w, eta T r D), apart := fun _ _ _ a b => (nomatch a.symm.trans b), costs := cs}
variable (Θ : Closer K' K K ι (Fin 128) (Z r D dv) G K) (hdec : ∀ τ y v, Θ.dec τ (Θ.key y) v = dc r D dv hp y)
  (sh : p.Outs fun o => o = out T r D [] false ∨ ∃ g a n, Trio r D dv hp g a n ∧ o = out T r D (ents T r D g a n (b0 T V)) true)
noncomputable abbrev gm := ((told r D dv p cs).bare.reading Θ.seals Θ.call).game
include hdec sh
theorem gm_out (H) : let o := (gm r D dv p cs Θ).out H; (o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = [] ∧ o.held = []) ∧
    ∃ es mo, o.moves = mv D.mint D.f es mo ∧ (mo = true → ∃ g a n, Trio r D dv hp g a n ∧
      es = ents T r D g a n (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ)) := by
  obtain ⟨ta, tb, _, u, e⟩ := outs (told r D dv p cs).bare Θ.seals Θ.call sh H
  intro o
  rw [show o = _ from e]
  have lg : D.lg.filter (·.2.Ok) = D.lg := List.filter_eq_self.2 fun y u => decide_eq_true (D.logok y u)
  rcases u with rfl | ⟨g, a, n, tr, rfl⟩
  · obtain ⟨t, x⟩ := mv_vet (told r D dv p cs).bare (mv_v9 (told r D dv p cs).bare Θ.seals (o := out T r D [] false) rfl tb (Θ.seals.read tb)) ta
    exact ⟨⟨lg, rfl, rfl, rfl, rfl⟩, _, _, x, nofun⟩
  obtain ⟨t, x⟩ := mv_vet (told r D dv p cs).bare (mv_v9 (told r D dv p cs).bare Θ.seals (o := out T r D (ents T r D g a n (b0 T V)) true) rfl
    tb (Θ.seals.read tb)) ta
  refine ⟨⟨lg, rfl, rfl, rfl, rfl⟩, _, _, x, fun mo => ⟨g, a, n, tr, ?_⟩⟩
  have v := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mo).1).2
  rw [ents, List.map_cons, List.map_singleton, Θ.read_eq hdec (v _ (.head _)), Θ.read_eq hdec (v _ (.tail _ (.head _)))]
  rfl
/-- Items of sealed blocks are those of one trio. -/
theorem gm_ents (H) : (∀ b ∈ ((gm r D dv p cs Θ).out H).sealed, b.ents = []) ∨ ∃ g a n, Trio r D dv hp g a n ∧
    ∀ b ∈ ((gm r D dv p cs Θ).out H).sealed, b.ents ⊆ ents T r D g a n (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) := by
  obtain ⟨-, es, mo, x, y⟩ := gm_out r D dv hp p cs Θ hdec sh H
  cases mo
  · exact .inl fun b m => (mv_sealed x m).resolve_right nofun
  obtain ⟨g, a, n, t, rfl⟩ := y rfl
  exact .inr ⟨g, a, n, t, fun b m => (mv_sealed x m).elim (fun e => e ▸ List.nil_subset _) fun e => e.2 ▸ List.Subset.refl _⟩
theorem seen {H x η} (s : (gm r D dv p cs Θ).Seen H x η) : x.id = .grp ∧ η = eta T r D := by
  obtain ⟨b, m, s⟩ := s
  rcases gm_ents r D dv hp p cs Θ hdec sh H with e | ⟨g, a, n, t, e⟩
  · simp [e b m] at s
  rcases s with s | ⟨_, _, s, -⟩ <;> have := e b m s <;> simp [ents] at this
  exact ⟨this.1 ▸ t.1.1.1.1, this.2⟩
/-- The needed items: the node at the top with its body, and the two leaves under it. -/
theorem needs (H) : (gm r D dv p cs Θ).M.Need H = ∅ ∨ ∃ g a n, Trio r D dv hp g a n ∧
    (∀ z ∈ (gm r D dv p cs Θ).M.tops H, z.1.rc = n) ∧ ∀ u ∈ (gm r D dv p cs Θ).M.Need H,
      (u.rc = n ∧ u.R = [g, a] ∧ u.par = .inl (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ)) ∨ (u.rc = g ∨ u.rc = a) ∧ u.R = [] ∧ u.par.isRight := by
  have k : ∀ z ∈ (gm r D dv p cs Θ).M.tops H, ∃ b ∈ ((gm r D dv p cs Θ).out H).sealed, ∃ e ∈ b.ents, z ∈ e.shown := fun z m => by
    obtain ⟨b, u, v⟩ := List.mem_flatMap.1 (List.mem_filter.1 m).1
    exact ⟨b, u, List.mem_flatMap.1 v⟩
  rcases gm_ents r D dv hp p cs Θ hdec sh H with e | ⟨g, a, n, t, e⟩
  · refine .inl (eq_empty_of_forall_notMem fun u m => ?_)
    have : ∀ {o q}, ¬ Placed ((gm r D dv p cs Θ).M.tops H) o q := fun x => by
      induction x with
      | top m => obtain ⟨b, u, _, v, -⟩ := k _ m; simp [e b u] at v
      | kid _ _ _ ih => exact ih
    exact this ((gm r D dv p cs Θ).M.need_ok H u m).2.1
  have tp : ∀ z ∈ (gm r D dv p cs Θ).M.tops H, z = (nodeOcc n g a, nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) := fun z m => by
    obtain ⟨b, u, y, v, w⟩ := k z m
    rcases List.mem_pair.1 (e b u v) with rfl | rfl
    exacts [(nomatch w), List.mem_singleton.1 w]
  refine .inr ⟨g, a, n, t, fun z m => tp z m ▸ rfl, fun u m => (placed tp ((gm r D dv p cs Θ).M.need_ok H u m).2.1).imp
    (fun x => ⟨congrArg Occ.rc x.1, by rw [Sys.Item.R, x.1]; rfl, x.2⟩) fun x => ⟨x.1.imp (congrArg Occ.rc) (congrArg Occ.rc), ?_, x.2⟩⟩
  have := Main.content m
  rcases x.1 with y | y <;> exact leaf_content (y ▸ this)
end MergedToy
