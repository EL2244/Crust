import PaidCells.MergedProvers
import MergedToy.MergedGame
/-! What the game outputs when the program mines only what the reader of its own table returns. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy.OnCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof
  LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open PayingToy (Led)
section
variable {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ε} (Λ : Seals X.toReads X.X.A ε)
theorem out2' {X : Calls S} {O O1 O2 : Type} (fin : X.Tab → O1 → O2) (f : X.Tab → O → O1) {A} (p : Wp X.W X.A O) :
    ∀ t tr tm tb L o', p.OutsT A t → (X.lift fin (p.track f t) tr tm).Runs tb L o' → ∃ a c o, A c o ∧ o' = fin a (f c o) := by
  induction p with
  | done o => exact fun _ _ _ _ _ _ u h => ⟨_, _, _, u, h.2⟩
  | coin n μ nx ih => exact fun _ _ _ _ _ _ u ⟨i, hh⟩ => ih i _ _ _ _ _ _ (u i) hh
  | ask w nx ih =>
    intro t tr tm tb L o' u
    rw [Wp.track, Calls.lift]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _ _ (u _)
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [fun ⟨_, _, _, ⟨_, hh⟩, _⟩ => ih _ _ _ _ _ _ _ (u _) hh, fun ⟨_, hh⟩ => ih _ _ _ _ _ _ _ (u _) hh]
theorem outs' (em) {A} (h : X.p.OutsT A fun _ => none) (H) : ∃ a b o, A b o ∧ (X.reading Λ em).game.out H = X.vet a (Λ.v9 (b ∘ em) (Λ.read (b ∘ em)) o) :=
  out2' _ _ X.p _ _ _ _ _ _ h (Prog.runs (X.reading Λ em).game.fl (X.reading Λ em).game.p _ H)
end
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
  (hp : V.par.pb D.f.l = false)
noncomputable abbrev Z := reads D.w r dv
variable (T) in
/-- The head of the group. -/
noncomputable def eta : (F T D.w r).Head := (F T D.w r).hd .grp (bg T D.w r (hd0 T D)).y (bg T D.w r (hd0 T D)).rt
variable (T) in
noncomputable def out (es : List (Ent (F T D.w r))) (mo : Bool) : Out (F T D.w r) V.par :=
  ⟨mv D.mint D.f es mo, D.lg, D.named, D.claims, [], ⟨(ok_exists V).choose, 0, 0, [], [], [], fun _ _ => k0, fun _ => k0, fun _ => V.Fk k0⟩, fun _ => False, [], False⟩
variable (T) in
noncomputable def ents (g a n : (S T r D).Rec) (b : (S T r D).Body) : List (Ent (F T D.w r)) := [.head g (eta T r D), .top (nodeOcc n g a, b)]
/-- The head of g is the group's; the body of n agrees with the node prover's wherever Check reads. -/
def Gd (g a n : (S T r D).Rec) (l : List (S T r D).Rec) (β : Data (F T D.w r)) : Prop :=
  (l = [g] → β.2.2 = eta T r D) ∧ (l = [n] → Agree n β.1 (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ))
variable {G : Spec (S T r D)} (p : Wp G.W G.A (Out (F T D.w r) V.par)) {Q Fd : ℕ} (cs : p.Costs (fun w => (G.flds w).length) Q Fd)
noncomputable def told : Told (framed_is (SK T V D.w r) (std T V).w) V.par G :=
  {toReads := Z r D dv, p := p, Q := Q, Fd := Fd, δ := D.δ, d0 := (r0 T V D.w, (blank _ _).2.2), apart := fun _ _ _ a b => (nomatch a.symm.trans b), costs := cs}
variable (Θ : Closer K' K K ι (Fin 128) (Z r D dv) G K)
  (sh : p.OutsT (fun tb o => o = out T r D [] false ∨ ∃ g a n, Trio r D dv hp g a n ∧ o = out T r D (ents T r D g a n (b0 T V)) true ∧
    ∀ e : Ent (F T D.w r), Θ.seals.V9 (tb ∘ Θ.call) e.bare → ∃ β, Gd r D dv hp g a n (recs e.bare) β ∧ Θ.seals.read (tb ∘ Θ.call) e = e.bare.fill β) fun _ => none)
noncomputable abbrev gm := ((told r D dv p cs).bare.reading Θ.seals Θ.call).game
include sh
theorem gm_out (H) : let o := (gm r D dv p cs Θ).out H; (o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = [] ∧ o.held = []) ∧
    ∃ es mo, o.moves = mv D.mint D.f es mo ∧ (mo = true → ∃ g a n, Trio r D dv hp g a n ∧ ∃ b,
      Agree n b (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) ∧ es = ents T r D g a n b) := by
  obtain ⟨ta, tb, _, u, e⟩ := outs' (told r D dv p cs).bare Θ.seals Θ.call sh H
  intro o
  rw [show o = _ from e]
  have lg : D.lg.filter (·.2.Ok) = D.lg := List.filter_eq_self.2 fun y u => decide_eq_true (D.logok y u)
  rcases u with rfl | ⟨g, a, n, tr, rfl, k⟩
  · obtain ⟨t, x⟩ := mv_vet (told r D dv p cs).bare (mv_v9 (told r D dv p cs).bare Θ.seals (o := out T r D [] false) rfl (tb ∘ Θ.call) (Θ.seals.read (tb ∘ Θ.call))) ta
    exact ⟨⟨lg, rfl, rfl, rfl, rfl⟩, _, _, x, nofun⟩
  obtain ⟨t, x⟩ := mv_vet (told r D dv p cs).bare (mv_v9 (told r D dv p cs).bare Θ.seals (o := out T r D (ents T r D g a n (b0 T V)) true) rfl
    (tb ∘ Θ.call) (Θ.seals.read (tb ∘ Θ.call))) ta
  refine ⟨⟨lg, rfl, rfl, rfl, rfl⟩, _, _, x, fun mo => ⟨g, a, n, tr, ?_⟩⟩
  have v := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mo).1).2
  obtain ⟨β, b, y⟩ := k _ (v _ (.head _))
  obtain ⟨β', b', y'⟩ := k _ (v _ (.tail _ (.head _)))
  refine ⟨β'.1, b'.2 rfl, ?_⟩
  exact congrArg₂ (fun u v => [u, v]) (y.trans (congrArg (Ent.head g) (b.1 rfl))) y'
/-- Items of sealed blocks are those of one trio. -/
theorem gm_ents (H) : (∀ b ∈ ((gm r D dv p cs Θ).out H).sealed, b.ents = []) ∨ ∃ g a n, Trio r D dv hp g a n ∧ ∃ c,
    Agree n c (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) ∧ ∀ b ∈ ((gm r D dv p cs Θ).out H).sealed, b.ents ⊆ ents T r D g a n c := by
  obtain ⟨-, es, mo, x, y⟩ := gm_out r D dv hp p cs Θ sh H
  cases mo
  · exact .inl fun b m => (mv_sealed x m).resolve_right nofun
  obtain ⟨g, a, n, t, c, ag, rfl⟩ := y rfl
  exact .inr ⟨g, a, n, t, c, ag, fun b m => (mv_sealed x m).elim (fun e => e ▸ List.nil_subset _) fun e => e.2 ▸ List.Subset.refl _⟩
theorem seen {H x η} (s : (gm r D dv p cs Θ).Seen H x η) : x.id = .grp ∧ η = eta T r D := by
  obtain ⟨b, m, s⟩ := s
  rcases gm_ents r D dv hp p cs Θ sh H with e | ⟨g, a, n, t, c, ag, e⟩
  · simp [e b m] at s
  rcases s with s | ⟨_, _, s, -⟩ <;> have := e b m s <;> simp [ents] at this
  exact ⟨this.1 ▸ t.1.1.1.1, this.2⟩
/-- The needed items: the node at the top with its body, and the two leaves under it. -/
theorem needs (H) : (gm r D dv p cs Θ).M.Need H = ∅ ∨ ∃ g a n, Trio r D dv hp g a n ∧
    (∀ z ∈ (gm r D dv p cs Θ).M.tops H, z.1.rc = n) ∧ ∀ u ∈ (gm r D dv p cs Θ).M.Need H,
      (u.rc = n ∧ u.R = [g, a] ∧ ∃ c, Agree n c (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) ∧ u.par = .inl c) ∨ (u.rc = g ∨ u.rc = a) ∧ u.R = [] ∧ u.par.isRight := by
  have k : ∀ z ∈ (gm r D dv p cs Θ).M.tops H, ∃ b ∈ ((gm r D dv p cs Θ).out H).sealed, ∃ e ∈ b.ents, z ∈ e.shown := fun z m => by
    obtain ⟨b, u, v⟩ := List.mem_flatMap.1 (List.mem_filter.1 m).1
    exact ⟨b, u, List.mem_flatMap.1 v⟩
  rcases gm_ents r D dv hp p cs Θ sh H with e | ⟨g, a, n, t, c, ag, e⟩
  · refine .inl (eq_empty_of_forall_notMem fun u m => ?_)
    have : ∀ {o q}, ¬ Placed ((gm r D dv p cs Θ).M.tops H) o q := fun x => by
      induction x with
      | top m => obtain ⟨b, u, _, v, -⟩ := k _ m; simp [e b u] at v
      | kid _ _ _ ih => exact ih
    exact this ((gm r D dv p cs Θ).M.need_ok H u m).2.1
  have tp : ∀ z ∈ (gm r D dv p cs Θ).M.tops H, z = (nodeOcc n g a, c) := fun z m => by
    obtain ⟨b, u, y, v, w⟩ := k z m
    rcases List.mem_pair.1 (e b u v) with rfl | rfl
    exacts [(nomatch w), List.mem_singleton.1 w]
  refine .inr ⟨g, a, n, t, fun z m => tp z m ▸ rfl, fun u m => (placed tp ((gm r D dv p cs Θ).M.need_ok H u m).2.1).imp
    (fun x => ⟨congrArg Occ.rc x.1, by rw [Sys.Item.R, x.1]; rfl, c, ag, x.2⟩) fun x => ⟨x.1.imp (congrArg Occ.rc) (congrArg Occ.rc), ?_, x.2⟩⟩
  have := Main.content m
  rcases x.1 with y | y <;> exact leaf_content (y ▸ this)
end MergedToy.OnCells
