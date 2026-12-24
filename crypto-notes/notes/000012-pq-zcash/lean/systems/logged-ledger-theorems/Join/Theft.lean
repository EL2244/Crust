import Join.BlockTests
import Join.Stale
/-! Theft in the real game: three hops to the block game in which honest approvals are simulated. -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par Prog Prover
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} (is : F.Is) (P : Par S.Hash)
/-- U keys that are never revealed, with public words Ys. A holds all other parties, validator's inputs and readers; it presses
with requests that pass Approve's tests. Each press has a fresh uniform tape. -/
structure World extends Reads (F.heads is) P where
  (Gb U Ω0 Ω1 : Type)
  [finGb : Fintype Gb] [fin0 : Fintype Ω0] [fin1 : Fintype Ω1]
  fl : S.Ask → Law (Gb × S.Ans)
  (Q δ : ℕ)
  d0 : S.Rec × F.Head
  b0 : S.Body
  o0 : Out F P
  apart : ∀ id b l, typed id b l → ¬ appr id
  /-- the device: type, statement on the request's m, port on the key's word, format -/
  Pv : (U → P.Yt) → Prover S
  who : ∀ Ys, (Pv Ys).Req → U × P.Req
  ty : ∀ Ys, appr (Pv Ys).id
  one : ∀ Ys nv nv', S.pick (Pv Ys).id nv = S.pick (Pv Ys).id nv'
  req : ∀ Ys e, (who Ys e).2.Ok ∧ P.tid (who Ys e).2.sd = msg ((Pv Ys).x e) ∧ ∃ k, pc ((Pv Ys).y e) = P.Lk k (Ys (who Ys e).1)
  fit : ∀ Ys e κ lv nv, F.fit (Pv Ys).id (some (S.pick (Pv Ys).id nv)) (.first ((Pv Ys).y e) ((Pv Ys).root e κ lv))
  /-- real keys z with Y = F z, the honest tapes, Z1; ideal words -/
  μ0 : Law Ω0
  zs : Ω0 → U → P.K
  coins : ∀ ω, (Pv (P.Fk ∘ zs ω)).Req → Law (Pv (P.Fk ∘ zs ω)).Rc
  z1 : ∀ ω, (Pv _).Z1 (coins ω)
  μ1 : Law Ω1
  ys : Ω1 → U → P.Yt
  A : ∀ Ys, (Pv Ys).Adv Gb (Out F P)
  asks : ∀ Ys, (A Ys).Asks Q
attribute [instance] World.finGb World.fin0 World.fin1
namespace World
variable {is P} (X : World is P)
def opening (Ys) (z : (X.Pv Ys).Req × S.Root) : S.Rec × S.Body :=
  let τ : S.T := .first ((X.Pv Ys).y z.1) z.2
  (⟨(X.Pv Ys).id, (X.Pv Ys).x z.1, fun _ => {X.d0.1.st 0 with d := S.D (X.Pv Ys).id 0 τ, cl := (X.Pv Ys).cl τ}, X.d0.1.nv⟩,
    {X.b0 with y := (X.Pv Ys).y z.1, rt := z.2})
/-- The game writes the log of presses, the honest words and the openings into the output. -/
noncomputable def fin (Ys) (x : Option (Out F P)) (hs : List ((X.Pv Ys).Req × S.Root)) : Out F P :=
  let o := x.getD X.o0
  {o with lg := hs.map (fun z => (Ys (X.who Ys z.1).1, (X.who Ys z.1).2)) ++ o.lg.filter (·.2.Ok), Hon := (· ∈ Set.range Ys),
          held := (hs.map (X.opening Ys)).filter fun z => F.fit z.1.id (grp z.1) (z.2.τ 0), stopped := x = none}
noncomputable def play (Ys) (impl : (X.Pv Ys).Impl X.Gb (Out F P)) := (X.A Ys).run (X.fin Ys) impl []
noncomputable def view (tb : Table S.Qry S.Ans X.Gb) (o : Out F P) : View P :=
  let c := trail X.δ (X.ops tb o)
  ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => X.port X.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
/-- Theft, as a test on table and output: the pruned validator's chain, Tr, formats, Thf. No reader is read. -/
def Stolen (tb : Table S.Qry S.Ans X.Gb) (o : Out F P) : Prop :=
  (Tr (X.view tb o).ch ∧ (X.view tb o).Rng X.G) ∧ (X.view tb o).Thf o.Hon
noncomputable def Pr (E : Table S.Qry S.Ans X.Gb → Out F P → Prop) (p : Pg S X.Gb (Out F P)) : ℝ :=
  val S.oracle X.fl (fun tb o => ind (E tb o)) p fun _ => none
def Test (tb : Table S.Qry S.Ans X.Gb) (o : Out F P) : Prop := X.Stolen tb o ∨ o.stopped
noncomputable def last : Pg S X.Gb (Out F P) := draw X.μ1 fun ω => X.play (X.ys ω) (X.Pv _).sim
theorem ends (H) : ∃ Ys, Ends (X.fin Ys) none [] ((X.last.tree X.fl fun _ => none).1.qlog H) ((X.last.tree X.fl fun _ => none).2 H).2 :=
  (runs X.fl X.last _ H).elim fun _ r => ⟨_, sim_ends _ _ _ _ _ _ r⟩
/-- The last game. -/
noncomputable def game : Game is P where
  toReads := X.toReads
  Gb := X.Gb
  fl := X.fl
  p := X.last
  Q := X.Q
  δ := X.δ
  d0 := X.d0
  apart := X.apart
  asks _ := sim_asks _ (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ e n => absurd ((Qry.step.inj e).1 ▸ X.ty _) n) _ _ _ (X.asks _)
  prog H := by obtain ⟨_, _, _, -, -, m⟩ := X.ends H; exact m.programs
  sim H := by
    obtain ⟨Ys, x, hs, e, -, m⟩ := X.ends H
    have g : ∀ z nv, grp (X.opening Ys z).1 = some (S.pick (X.Pv Ys).id nv) := fun z nv =>
      (if_pos (X.Pv Ys).leaf).trans (congrArg some (X.one _ _ _))
    rw [e]
    refine ⟨fun r ρ a _ h => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rcases m _ _ _ h with u | ⟨z, hz, ⟨κ, lv, t⟩, u⟩ | ⟨_, _, _, u, -⟩
      · cases u
      · have i : r.id = (X.Pv Ys).id := (Qry.step.inj u).1
        exact ⟨_, List.mem_filter.mpr ⟨List.mem_map_of_mem hz, decide_eq_true (by
          rw [g z r.nv]; exact (t ▸ X.fit Ys z.1 κ lv r.nv : F.fit _ _ (.first _ z.2)))⟩,
          Prod.ext u.symm ((g z r.nv).trans (by simp only [key, grp, i, if_pos (X.Pv Ys).leaf]))⟩
      · cases (Qry.step.inj u).2.2.1
    · rcases List.mem_append.mp hz with h | h
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp h; exact (X.req _ _).1
      · exact of_decide_eq_true (List.mem_filter.mp h).2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
      obtain ⟨-, a, k, b⟩ := X.req Ys y.1
      exact ⟨⟨of_decide_eq_true (List.mem_filter.mp hz).2, rfl⟩, _, k, _, ⟨_, rfl⟩, b, List.mem_append_left _ (List.mem_map_of_mem hy), a⟩
/-- The link opens, for an ideal word, on a key of F or on another word. -/
def Loose (Ys : X.U → P.Yt) : Prop :=
  ∃ u k k', (∃ z, P.Lk k (Ys u) = P.Lk k' (P.Fk z)) ∨ ∃ u' ≠ u, P.Lk k (Ys u) = P.Lk k' (Ys u')
theorem rest : X.game.M.law.P X.game.ledgerGame.Loose ≤ X.μ1.P fun ω => X.Loose (X.ys ω) := by
  refine le_trans (Law.P_mono _ (B := fun H => ∃ Ys : X.U → _, (X.game.out H).Hon = (· ∈ Set.range Ys) ∧ ∀ Y', Set.range Y' = Set.range Ys →
    X.Loose Y') fun H h => ?_) ((val_tree S.oracle X.fl (fun _ (o : Out F P) => ind (∃ Ys : X.U → _, o.Hon = (· ∈ Set.range Ys) ∧
      ∀ Y', Set.range Y' = Set.range Ys → X.Loose Y')) X.last _).trans_le ((val_draw _ _ _ _ _ _).trans_le (Law.E_mono _ fun ω =>
      (val_tree _ _ _ _ _).ge.trans (Law.E_le _ fun H => ind_mono fun ⟨Ys, e, l⟩ => l _ ?_))))
  · obtain ⟨Ys, x, hs, e, -⟩ := X.ends H
    have e : X.game.out H = _ := e
    have hon : X.game.ledgerGame.Hon H = (· ∈ Set.range Ys) := congrArg (·.Hon) e
    obtain ⟨y, k, k', a, h⟩ := h
    refine ⟨Ys, hon, fun Y' r => ?_⟩
    rw [hon, ← r] at a h
    obtain ⟨u, rfl⟩ := a
    exact ⟨u, k, k', h.imp_right fun ⟨_, n, ⟨u', e⟩, b⟩ => ⟨u', fun c => n (c ▸ e.symm), e ▸ b⟩⟩
  · obtain ⟨x, hs, e', -⟩ := sim_ends _ _ _ _ _ _ (runs X.fl _ _ H)
    exact (congrArg (·.Hon) e').symm.trans e
/-- Theft against real devices. salts: unopened leaves hashed under fresh salts against uniform words (prf); words: F on the
real keys against the ideal words (prp); both for the one test Test. stale: the simulator meets a query asked before. -/
theorem theft {prf prp ζ b : ℝ}
    (salts : X.μ0.E (fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) (X.Pv (P.Fk ∘ X.zs ω)).hashLeaf))) ≤
      X.μ0.E (fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) fun _ => Law.uniform _))) + prf)
    (words : X.μ0.E (fun ω => X.Pr X.Test (X.play (P.Fk ∘ X.zs ω) (X.Pv _).sim)) ≤
      X.μ1.E (fun ω => X.Pr X.Test (X.play (X.ys ω) (X.Pv _).sim)) + prp)
    (stale : X.Pr (fun _ o => o.stopped) X.last ≤ ζ)
    (sound : X.game.M.law.P (fun H => X.game.ledgerGame.Acc H ∧ (X.game.ledgerGame.Three H ∨ X.game.ledgerGame.Thf H)) ≤
      b + X.game.M.law.P X.game.ledgerGame.Loose) :
    X.μ0.E (fun ω => X.Pr X.Stolen (X.play _ ((X.Pv _).real (X.coins ω) false))) ≤
      b + prf + prp + ζ + X.μ1.P fun ω => X.Loose (X.ys ω) := by
  have h1 := X.μ0.E_mono fun ω => show X.Pr X.Stolen (X.play _ ((X.Pv _).real (X.coins ω) false)) ≤
      X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) (X.Pv (P.Fk ∘ X.zs ω)).hashLeaf)) from
    ((val_tree _ _ _ _ _).ge.trans ((Law.E_mono _ fun _ => ind_mono .inl).trans_eq (val_tree _ _ (fun tb o => ind (X.Test tb o)) _ _))).trans
      (to_mid _ (fun _ _ => ind_le_one _) (fun _ _ => ind_pos (.inr rfl)) _ _ _ _)
  have h2 := X.μ0.E_mono fun ω => show X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) fun _ => Law.uniform _)) ≤
      X.Pr X.Test (X.play _ (X.Pv _).sim) from to_sim _ (X.z1 ω) _ _ _
  have h3 : X.μ1.E (fun ω => X.Pr X.Test (X.play (X.ys ω) (X.Pv _).sim)) ≤ X.game.M.law.P (fun H => X.game.ledgerGame.Acc H ∧
      (X.game.ledgerGame.Three H ∨ X.game.ledgerGame.Thf H)) + X.Pr (fun _ o => o.stopped) X.last := by
    refine (val_draw _ _ _ _ _ _).ge.trans ((val_tree _ _ _ X.last _).ge.trans ((Law.P_or _ _ _).trans (add_le_add
      (Law.P_mono _ fun H ⟨⟨a, r⟩, t⟩ => ?_) (val_tree _ _ (fun _ (o : Out F P) => ind o.stopped) X.last _).le)))
    have e : ∀ {p : List P.Mined → Prop}, p (View.ch ⟨0, (X.game.chain H).2.1.map fun z => (z.1, fun _ => X.port X.d0.2.2.1.2.1),
      [], [], [], []⟩) → p (X.game.view H).ch := fun h => by
      simp only [View.ch, Game.view, List.map_map] at h ⊢; exact h
    obtain ⟨φ, h1, o, h2, h3, x, h4, h5⟩ := t
    exact ⟨⟨e a, e (p := fun c => ∀ x ∈ c, X.G.tx x.f.sd x.f.parts) r.forms, r.log, r.named, r.files⟩,
      .inr ⟨φ, h1, o, h2, h3, x, e (p := (x ∈ ·)) h4, h5⟩⟩
  linarith [X.rest]
/-- The chance that a query drawn from (ν, qf) at a press, and never shown, was asked before. -/
noncomputable def Hit {α : (X.U → P.Yt) → Type} [∀ Ys, Fintype (α Ys)] (ν : ∀ Ys, Law (α Ys))
    (qf : ∀ Ys, (X.Pv Ys).Req → ((X.Pv Ys).Pos → S.Hash) → α Ys → S.Qry) : ℝ := X.μ1.E fun ω =>
  val S.oracle X.fl (fun _ o => ind o)
  ((X.A (X.ys ω)).run (fun _ _ => False) ((X.Pv (X.ys ω)).shadow (ν _) (qf _)) []) fun _ => none
/-- The value of stale. keyed: first digests under a hidden key against uniform digests (prf). -/
theorem stale {Dg : Type} [Fintype Dg] [Nonempty Dg] (qf : ∀ Ys, (X.Pv Ys).Req → ((X.Pv Ys).Pos → S.Hash) → Dg → S.Qry)
    (inj : ∀ Ys e lv, Function.Injective (qf Ys e lv)) {prf : ℝ}
    (keyed : X.Hit (fun Ys => (X.Pv Ys).kl) (fun Ys => (X.Pv Ys).first) ≤ X.Hit (fun _ => Law.uniform Dg) qf + prf) :
    X.Pr (fun _ o => o.stopped) X.last ≤ 2 * (X.Q * (X.Q / Fintype.card Dg) + prf) + X.Q * (X.Q / Fintype.card S.Link) :=
  have f : Few (fun _ => none : Table S.Qry S.Ans X.Gb) 0 := ⟨∅, le_rfl, fun _ h => absurd rfl h⟩
  (val_draw _ _ _ _ _ _).trans_le ((E_rel _ fun _ => stop_le (fun _ _ => ind_le_one _) (fun _ _ _ => ind_neg nofun) _ _ _ _ _
    (X.asks _) f (zero_add _).le).trans (add_le_add (mul_le_mul_of_nonneg_left (keyed.trans (add_le_add (Law.E_le _ fun _ =>
      shadow_le (inj _) _ _ _ _ _ (X.asks _) f (zero_add _).le) le_rfl)) zero_le_two) le_rfl))
end World
end LoggedLedger
