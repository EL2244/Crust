import Ledger.LeakTableDefs
import Ledger.NeverOutputsTrue
/-! The join to the game: transcripts, and the event of ReleaseWordsAt as the adversary sees it. -/
namespace PrunedLedger
open Hide
variable (P : Params) {U : Nat}
abbrev Tape (U : Nat) := List (Move U × Reply)
def ZName.key (a : Fin U) : ZName → Option (Fin U) × Nat | .fresh i => (none, i) | .chosen z => (some a, z)
def Ask.nums (q : Ask U) := (q.ins.map (·.1), q.outs.map (·.2), q.w, q.cap, q.vb, q.id, q.eb, q.ext, q.text)
/-- the accepted Plan moves, oldest first -/
def asks : Tape U → List (Fin U × Ask U × ZName)
  | [] => [] | (.plan a q z, .words _) :: tr => asks tr ++ [(a, q, z)] | _ :: tr => asks tr
def NoteName.Below (p : Nat) : NoteName → Prop | .out i _ | .change i _ => i < p | .plain _ => True
/-- p and p' are one plan: the same move, replayed -/
def Twin (tr : Tape U) (p p' : Nat) : Prop :=
  p = p' ∨ ∃ x, (asks tr)[p]? = some x ∧ (asks tr)[p']? = some x ∧ ∀ y ∈ x.2.1.ins, y.2.Below (min p p')
/-- any plan with the z of p (a chosen z: and its account) and the same numbers is a replay of p -/
def Solo (tr : Tape U) (p : Nat) : Prop := ∀ (p' : Nat) x x', (asks tr)[p]? = some x → (asks tr)[p']? = some x' →
  (x.2.2.key x.1, x.2.1.nums) = (x'.2.2.key x'.1, x'.2.1.nums) → Twin tr p p'
/-- A outputs true only right after a look at a box B with ev tr B -/
def Adv.Only (ev : Tape U → Box → Prop) : Adv U → Tape U → Prop
  | .out b, _ => b = false
  | .ask _ k, tr => ∀ v, (k v).Only ev tr
  | .boxV _ _ _ k, tr | .boxS _ _ _ k, tr => k.Only ev tr
  | .look k, tr => ∀ B, (k B).Only ev tr ∨ ev tr B
  | .move m k, tr => ∀ r, (k r).Only ev ((m, r) :: tr)
def Released (tr : Tape U) (p : Nat) (Y : Form) (an : Nat) : Prop :=
  ∃ ch ℓ fee, (.release p ch ℓ fee, .form Y an) ∈ tr
/-- if plan p, under any of its names, has had no job and no Steal, a form Y with the node rules, records of all V_j and a
released descriptor of p has the words of a release of p, and all records of S_0 on it have one tx -/
def ReleaseWordsAt (Tw : Nat → Nat → Prop) (tr : Tape U) (B : Box) (p : Nat) : Prop := ∀ Y an X a,
  (∀ p', Tw p p' → ∀ j r, (.job p' j, r) ∉ tr ∧ (.jobS p' j, r) ∉ tr ∧ (.steal p', r) ∉ tr) →
  N1 P Y → (∀ j < Y.eff.c, Y.inst P an j ∈ B.v) → Released tr p X a → (∃ w ∈ Y.eff.A, w ∈ X.eff.A) →
  ∃ p' X a, Tw p p' ∧ Released tr p' X a ∧ Holds Y an (p, X, a) ∧ (∃ t, (X.eff.a 0, 0, t) ∈ B.s) ∧
    ∀ t t', (Y.eff.a 0, 0, t) ∈ B.s → (Y.eff.a 0, 0, t') ∈ B.s → t = t'
def ReleaseWords (tr : Tape U) (B : Box) : Prop := ∀ p, Solo tr p → ReleaseWordsAt P (Twin tr) tr B p
/-- ev is an event of the tape: its move was made, on the plan that it names -/
def Ev.Of (E : Env U T) (ps : List (Entry U T)) (tr : Tape U) : Ev U → Prop
  | .init | .plan _ => True
  | .address a k => ∃ r, (.address a k, r) ∈ tr
  | .opn N => ∃ x r h, (.opn x, r) ∈ tr ∧ h.plans <+: ps ∧ N = x.get P E h
  | .list a k N f => ∃ x r h, (.list a k x f, r) ∈ tr ∧ h.plans <+: ps ∧ N = x.get P E h
  | .release e c f fee => ∃ p ch ℓ r, (.release p ch ℓ fee, r) ∈ tr ∧ ps[p]? = some e ∧ c = ch.take ℓ ∧ f = ep P ℓ
  | .job e j => ∃ p r, (.job p j, r) ∈ tr ∧ ps[p]? = some e
  | .jobS e j => ∃ p r, (.jobS p j, r) ∈ tr ∧ ps[p]? = some e
  | .corrupt a => ∃ r, (.corrupt a, r) ∈ tr
/-- ps are the accepted plans of the tape, and each reply starts with the words of the terms that its
move shows; R x v: x has the word v -/
def Fits (E : Env U T) (R : T → Nat → Prop) : Tape U → List (Entry U T) → Prop
  | [], ps => ps = []
  | (m, r) :: tr, ps' => ∃ ps, Fits E R tr ps ∧
      (match m, r with
        | .plan a q z, .words _ => ∃ dec, ps' = ps ++ [⟨a, q.get P E ⟨ps, [], []⟩, z.get E, dec⟩]
        | _, _ => ps' = ps) ∧
      ∀ l ts eo, r = .words l → m.shows P E ⟨ps, [], []⟩ = some (ts, eo) → ∃ l', l' <+: l ∧ List.Forall₂ R ts l'
def Stolen (E : Env U T) (ps : List (Entry U T)) (tr : Tape U) (x : T) : Prop :=
  ∃ e p r, (.steal p, r) ∈ tr ∧ ps[p]? = some e ∧ x ∈ e.steal P E ++ [(e.plan P E).run.msg .h]
/-- no plan was requested under two names for one word -/
def NoAlias (E : Env U T) (n : T → T) (ps : List (Entry U T)) : Prop :=
  ∀ e ∈ ps, ∀ e' ∈ ps, Same n (e.co E 0 0) (e'.co E 0 0) → e.a = e'.a ∧ e.q = e'.q
/-- the tape and the box are those of a state of Leak off Bad -/
def Reads (S : Scheme Nat) (tr : Tape U) (B : Box) : Prop := ∃ rs ω L ans n ps log,
  Fix ω L ans n ∧ (∀ x ∈ L, (∃ ev ∈ log, x.1 ∈ ev.terms P (envT S rs)) ∨ Stolen P (envT S rs) ps tr x.1) ∧
  ((∀ p r, (.steal p, r) ∉ tr) → Pre P (envT S rs) ω L ans n ps log ∧
    ((∀ p, Solo tr p) ∨ NoAlias (envT S rs) n ps → Log P (envT S rs) ω L ans n ps log)) ∧
  (NoAlias (envT S rs) n ps → ∀ p, ReleaseWordsAt P (fun p p' => ps[p]? = ps[p']?) tr B p) ∧
  (∀ ev ∈ log, ev.Of P (envT S rs) ps tr) ∧
  Fits P (envT S rs) (fun x v => n x = .w v) tr ps ∧
  (∀ p Y an, Released tr p Y an → ∃ e, ps[p]? = some e ∧
    List.Forall₂ (fun x v => n x = .w v) (e.eff P (envT S rs)).A Y.eff.A ∧
    List.Forall₂ (fun x v => n x.1 = .w v.1 ∧ n x.2 = .w v.2) (e.pairs P (envT S rs) Y.e) Y.pairs ∧
    n (((e.change P (envT S rs) Y.fee).tri .h).cm .h) = .w Y.cms) ∧
  -- a record of V was released or holds no handle
  (∀ x ∈ B.v, (∃ p Y an, Released tr p Y an ∧ ∃ j < Y.eff.c, x = Y.inst P an j) ∨
    ∀ w ∈ x.outs, ∀ y : T, ¬ y.IsW → ¬ Opened n y → n y ≠ .w w) ∧
  -- a record of S has a descriptor and the tx of one plan, or its descriptor is no handle
  ∀ x ∈ B.s, (∃ e ∈ ps, ∃ j, n ((e.op P (envT S rs) j).desc .h) = .w x.1 ∧ n ((e.eff P (envT S rs)).tx .h) = .w x.2.2) ∨
    ∀ y : T, ¬ y.IsW → ¬ Opened n y → n y ≠ .w x.1
end PrunedLedger
