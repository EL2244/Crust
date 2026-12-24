import NodeHiding.OperationPrograms
import NodeHiding.RetryLaw
import NodeHiding.IdealGameTable
open Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv
variable {P V Rq Rq' Rq₂ Rc Ob An Out N : Type}

def seenA : Adv P V Rq' (Option An) Out → Adv P V Rq' An Out
  | .done o => .done o
  | .call x k => .call x fun y => seenA (k y)
  | .req q k => .req q fun a => seenA (k (some a))
theorem seenA_ok (p : Rq' → Rq' → Prop) (A : Adv P V Rq' (Option An) Out) :
    (∀ n, A.Reqs n → (seenA A).Reqs n) ∧ ∀ l, A.Always p l → (seenA A).Always p l := by
  induction A with
  | done o => exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | call x k ih => exact ⟨fun n h y => (ih y).1 n (h y), fun l h y => (ih y).2 l (h y)⟩
  | req q k ih => exact ⟨fun n h => ⟨h.1, fun a => (ih _).1 _ (h.2 _)⟩, fun l h => ⟨h.1, fun a => (ih _).2 _ (h.2 _)⟩⟩

def mapR (f : Rq → Rq₂) : Adv P V Rq Rc Out → Adv P V Rq₂ Rc Out
  | .done o => .done o
  | .call x k => .call x fun y => mapR f (k y)
  | .req q k => .req (f q) fun a => mapR f (k a)
theorem mapR_eval (f : Rq → Rq₂) (h : P → V) (a : Rq₂ → Rc) (A : Adv P V Rq Rc Out) :
    (mapR f A).eval h a = A.eval h (fun q => a (f q)) ∧
      (mapR f A).asked h a = (A.asked h fun q => a (f q)).map f := by
  induction A with
  | done o => exact ⟨rfl, rfl⟩
  | call x k ih => exact ih _
  | req q k ih => exact ⟨(ih _).1, congrArg _ (ih _).2⟩
theorem Runs.map {m : Rq₂ → Rq' → Prop} {sk} (f : Rq → Rq₂) {H : Adv P V Rq Rc (Option Bool)} {A}
    (r : Runs (fun q => m (f q)) sk H A) : Runs m sk (mapR f H) A := by
  induction r with
  | halt A => exact .halt _
  | done o => exact .done _
  | call x k k' _ ih => exact .call _ _ _ ih
  | req q q' k k' e _ ih => exact .req _ _ _ _ e ih
  | inner q k A s _ ih => exact .inner _ _ _ s ih
theorem Runs.reqs {m : Rq → Rq' → Prop} {H : Adv P V Rq Rc (Option Bool)} {A} (r : Runs m False H A) :
    ∀ n, A.Reqs n → H.Reqs n := by
  induction r with
  | halt A => intros; trivial
  | done o => intros; trivial
  | call x k k' _ ih => exact fun n h y => ih y n (h y)
  | req q q' k k' e _ ih => exact fun n h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
  | inner q k A s _ ih => exact s.elim

theorem runs_step {m : Rq × N → Rq' × N → Prop} {sk} (res : Rc → Option Ob) {q q'} (hm : ∀ i, m (q, i) (q', i))
    (l : List N) : ∀ (k : _ → Adv P V _ Rc _) k', (∀ o, Runs m sk (k o) (k' o)) →
      Runs m sk (stepAsk res q l k) (stepAsk res q' l k') := by
  induction l with
  | nil => exact fun k k' h => h _
  | cons i l ih =>
    refine fun k k' h => .req _ _ _ _ (hm i) fun r => ?_
    split_ifs
    exacts [ih _ _ fun o => h _, h _]
theorem runs_skip {m : Rq × N → Rq' → Prop} (res : Rc → Option Ob) (q) (A : Adv P V Rq' Rc Bool)
    (l : List N) : ∀ k, (∀ o, Runs m True (k o) A) → Runs m True (stepAsk res q l k) A := by
  induction l with
  | nil => exact fun k h => h _
  | cons i l ih =>
    refine fun k h => .inner _ _ _ trivial fun r => ?_
    split_ifs
    exacts [ih _ fun o => h _, h _]

variable (res : Rq → Rc → Option Ob) (l : List N) (op : Rq' → Prg Rq Ob)
theorem host_cut (A : Adv P V Rq' _ Bool) : Runs Eq False (host res l op (cutA A)) (host res l op A) := by
  have a : ∀ (p : Prg Rq Ob) (k : _ → Adv P V _ Rc _) k', (∀ o, Runs Eq False (k o) (k' o)) →
      Runs Eq False (p.ask res l k) (p.ask res l k') := fun p k k' h => by
    induction p with
    | last q => exact runs_step _ (fun _ => rfl) _ _ _ fun o => h _
    | inner q c ih =>
      unfold Prg.ask
      refine runs_step _ (fun _ => rfl) _ _ _ fun o => ?_
      cases o.2; exacts [h _, ih _]
    | fail => exact h _
  induction A with
  | done o => exact .done _
  | call x k ih => exact .call _ _ _ ih
  | req q k ih => exact a _ _ _ fun o => by cases o; exacts [.halt _, ih _]

theorem host_seen {m : Rq × N → Rq' × N → Prop} (res' : Rq' → Rc → Option Ob)
    (hl : ∀ q', (op q').Last fun q => res q = res' q' ∧ ∀ i, m (q, i) (q', i)) (A : Adv P V Rq' _ Bool) :
    Runs m True (host res l op (cutA A)) (steps res' l (seenA A)) := by
  induction A with
  | done o => exact .done _
  | call x k ih => exact .call _ _ _ ih
  | req q' k ih =>
    have := hl q'
    simp only [cutA, host, seenA, steps]
    generalize op q' = p at this
    induction p with
    | last q => rw [← this.1]; exact runs_step _ this.2 _ _ _ fun o => ih _
    | inner q c ih' =>
      unfold Prg.ask
      refine runs_skip _ _ _ _ _ fun o => ?_
      cases o.2; exacts [.halt _, ih' _ (this _)]
    | fail => exact .halt _

theorem Prg.Last.mono {p p' : Rq → Prop} (h : ∀ q, p q → p' q) : ∀ {o : Prg Rq Ob}, o.Last p → o.Last p'
  | .last q, a => h q a
  | .inner _ _, a => fun o => (a o).mono h
  | .fail, _ => trivial
end NodeHiding
