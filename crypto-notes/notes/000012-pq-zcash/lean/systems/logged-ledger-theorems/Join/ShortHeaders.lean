import Join.BlockTests
import Join.PlainLeafSimulation
/-! Short headers. The real G reads a first query at its short header, which holds G-digests (nx, nr, ty) of the statement.
Such a run has the law of a run of the block game, and the verdicts agree unless a link clashes. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger WitnessLedger.Par Prog
variable {S : Sys}
abbrev Nm (S : Sys) := List (S.Link × (S.Sl → S.NV))
inductive Reach (roots : List S.Link) (need : List (Nm S × S.Link)) : S.Link → Prop
  | root {k} : k ∈ roots → Reach roots need k
  | down {z k} : z ∈ need → Reach roots need z.2 → k ∈ z.1.map (·.1) → Reach roots need k
/-- sh hd is what the query holds. need hd lists the digest calls (input, value) by which V gets from hd to sh hd. -/
structure Short (S : Sys) where
  sh : S.Hd → S.Hd
  full : S.Hd → Prop
  roots : S.Hd → List S.Link
  need : S.Hd → List (Nm S × S.Link)
  reach : ∀ hd, full hd → ∀ z ∈ need hd, Reach (roots (sh hd)) (need hd) z.2
  uniq : ∀ hd hd', full hd → full hd' → sh hd = sh hd' → (∀ z ∈ need hd, ∀ z' ∈ need hd', z.2 = z'.2 → z.1 = z'.1) → hd = hd'
namespace Short
variable (X : Short S) {Gb O O' : Type} [Fintype Gb]
def cut : S.Qry → S.Qry
  | .step id i (.inl hd) d cl => .step id i (.inl (X.sh hd)) d cl
  | q => q
/-- The real run: every query goes to G cut short. -/
def via : Prover.Pg S Gb O → Prover.Pg S Gb O
  | .done o => .done o
  | .coin n μ nx => .coin n μ fun i => via (nx i)
  | .ask q nx => .ask (X.cut q.1, none) fun a => via (nx a)
  | .peek q nx => .peek (X.cut q) fun b => via (nx b)
/-- The digests of the header are those of the table. -/
def True' (tr : Table S.Qry S.Ans Gb) (hd : S.Hd) : Prop := X.full hd ∧ ∀ z ∈ X.need hd, ∃ ρ, tr (.name z.1) = some (none, z.2, ρ)
def Good (tr : Table S.Qry S.Ans Gb) (q : S.Qry) : Prop := ∀ id i hd d cl, q = .step id i (.inl hd) d cl → X.True' tr hd
noncomputable def rep (tr tm : Table S.Qry S.Ans Gb) (q : S.Qry) : S.Qry :=
  if h : ∃ q', X.cut q' = X.cut q ∧ tm q' ≠ none then h.choose else if h : ∃ q', X.cut q' = X.cut q ∧ X.Good tr q' then h.choose else q
/-- The same run with headers written out as far as the table tells at the first call; it keeps copies of both tables. -/
noncomputable def lift (fin : Table S.Qry S.Ans Gb → O → O') : Prover.Pg S Gb O → (tr tm : Table S.Qry S.Ans Gb) → Prover.Pg S Gb O'
  | .done o, tr, _ => .done (fin tr o)
  | .coin n μ nx, tr, tm => .coin n μ fun i => lift fin (nx i) tr tm
  | .ask q nx, tr, tm => (tr (X.cut q.1)).elim (.ask (X.rep tr tm q.1, none) fun a => lift fin (nx a)
      (Function.update tr (X.cut q.1) (some a)) (Function.update tm (X.rep tr tm q.1) (some a))) fun a => lift fin (nx a) tr tm
  | .peek q nx, tr, tm => lift fin (nx (tr (X.cut q)).isSome) tr tm
def Sim (tr tm : Table S.Qry S.Ans Gb) : Prop :=
  (∀ q a, tm q = some a → tr (X.cut q) = some a) ∧ ∀ q a, tr (X.cut q) = some a → ∃ q', X.cut q' = X.cut q ∧ tm q' = some a
variable {X}

variable (X) in
/-- The fields of a query, the digests in a short header among them. -/
def Fd (q : S.Qry) (k : S.Link) : Prop := S.Field k q ∨ ∃ id i hd d cl, q = .step id i (.inl hd) d cl ∧ k ∈ X.roots (X.sh hd)
structure Inv (seen : S.Link → Prop) (tr tm : Table S.Qry S.Ans Gb) : Prop where
  sim : X.Sim tr tm
  old : ∀ q a, tm q = some (none, a) → seen a.1 ∧ ∀ k, X.Fd q k → seen k
  inj : ∀ l l' k ρ ρ', tr (.name l) = some (none, k, ρ) → tr (.name l') = some (none, k, ρ') → l = l'
  one : ∀ q' a q, tm q' = some (none, a) → X.cut q = X.cut q' → X.Good tr q → q = q'
variable (X) in
def AllTrue (tr : Table S.Qry S.Ans Gb) : S.Occ → Prop
  | .mk rc _ kid => X.True' tr rc.hd ∧ ∀ c j, AllTrue tr (kid c j)
/-! The headers: nx = G(x), nr_0 = G(), nr_(f+1) = G(f, nr_f, G(rec_f)); records newest first. -/
section
variable {A Xs Rc : Type} (l0 : S.Link) (cX : Xs → S.Sl → S.NV) (cR : Rc → S.Sl → S.NV) (cF : ℕ → S.Sl → S.NV)
def chain : S.Link → List (Rc × S.Link × S.Link) → List (Nm S × S.Link)
  | nr, [] => [([], nr)]
  | nr, z :: t => ([(z.2.2, cF t.length), (z.2.1, cF t.length)], nr) :: ([(l0, cR z.1)], z.2.1) :: chain z.2.2 t
end
end Short

variable {F : Fmt S} (is : F.Is) (P : Par S.Hash)
/-- Any program that never programs G, against the real G. -/
structure Plain extends Reads (F.heads is) P, Short S where
  Gb : Type
  [finGb : Fintype Gb]
  fl : S.Ask → Law (Gb × S.Ans)
  p : Prover.Pg S Gb (Out F P)
  (Q δ : ℕ)
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  asks : p.Asks (fun _ => True) Q
attribute [instance] Plain.finGb
namespace Plain
variable {is P} (Y : Plain is P)
/-- V also recomputes the digests of every header; the log keeps requests that pass Approve's tests. -/
noncomputable def vet (tr : Table S.Qry S.Ans Y.Gb) (o : Out F P) : Out F P :=
  {o with moves := o.moves.map (Option.map fun b =>
            {b with more := b.more && decide (∀ z ∈ b.shown, AccT (tr ∘ Y.cut) z.1 ∧ Y.AllTrue tr z.1)}),
          lg := o.lg.filter (·.2.Ok), held := []}
def Bad (ops : List (Op P)) (o : Out F P) : Prop :=
  let c := trail Y.δ ops
  let V : View P := ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => Y.port Y.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
  (Tr V.ch ∧ V.Rng Y.G) ∧ (V.Sup o.claims ∨ V.Dbl ∨ V.Dev)
/-- Sup, Dbl or Dev on the chain that V accepts from the real table. -/
def Broken (tr : Table S.Qry S.Ans Y.Gb) (o : Out F P) : Prop := Y.Bad (Y.ops (tr ∘ Y.cut) (Y.vet tr o)) (Y.vet tr o)
noncomputable def fin (tr : Table S.Qry S.Ans Y.Gb) (o : Out F P) : Out F P := {Y.vet tr o with stopped := Y.Broken tr o}
end Plain
end LoggedLedger
