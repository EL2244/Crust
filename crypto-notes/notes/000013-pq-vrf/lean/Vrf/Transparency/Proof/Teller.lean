import Vrf.Transparency.Proof.Hide
/-! # The distinguisher for one generation, as one back -/
noncomputable section
namespace Vrf.Transparency.Labelling
open Classical Common Vrf.Nizk Vrf.Core Function
variable {G X U Y Key Pub Z P K S α β τ τ' ω : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K)

/-- The plan of the distinguisher, where `flag` says that the generation under test is ideal. -/
def plan (two : Bool) (t : ℕ) (flag : Prop) : Plan N where
  ideal j late := source two t j late = .ideal ∨ flag ∧ source two t j late = .oracle
  mark j late := if two then j = t ∧ !late else late
  withheld j := two ∧ j = t
  who j j' late := if two ∧ late then .inner else if late ∨ two ∧ (j = t ∨ j' = t) then .ask else .self
theorem oracle_eq {two t} {j : Fin N} {late} (h : source two t j late = .oracle) : j = t := by
  unfold source at h; split_ifs at h <;> simp_all
theorem plan_oracle {two t} {j : Fin N} {l} (flag : Prop) (o : source two t j l = .oracle) : (plan two t flag).ideal j l = flag := by
  simp [plan, o]
theorem plan_other {two t} {j : Fin N} {l} (flag : Prop) (o : ¬ source two t j l = .oracle) :
    (plan two t flag).ideal j l = (plan two t False).ideal j l := by simp [plan, o]
theorem plan_mark (two t) (flag : Prop) : (plan (N := N) two t flag).mark = (plan two t False).mark := rfl

abbrev Orc (R : G → Type) (X U Y Pub : Type) (V : Z → Type) (ω : Type) := (c : Tell ((G ⊕ X) ⊕ Z) X) → ω →
  World (Pubs R X U) V (c.Reply (Hashes R X U V) Y Pub × ω)
def realGen (j : ℕ) : Orc R X U Y Pub V (Option (Key × Pub))
  | .pass c, s => (·, s) <$> call c
  | .pub, s => (fun k => (k.2, some k)) <$> left (left (L.key j s))
  | .label x, s => do
    let k ← left (left (L.key j s)); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, some k)
def idealGen (j : ℕ) : Orc R X U Y Pub V (Option Pub × List (X × Y))
  | .pass c, s => (·, s) <$> call c
  | .pub, s => (fun p => (p, some p, s.2)) <$> left (left (L.keyless j s.1))
  | .label x, s => do
    let p ← left (left (L.keyless j s.1)); (fun r => (r.1, some p, r.2)) <$> L.draw p x s.2
theorem fresh_eq (E : Env _ (Hashes R X U V)) (j : ℕ) (D : Teller R X U Y Pub V Prop) : L.fresh E j D =
    E.Pr (Prod.fst <$> D.serve (L.realGen j) none) - E.Pr (Prod.fst <$> D.serve (L.idealGen j) (none, [])) := by
  unfold fresh
  congr 4 <;> (funext c s; cases c <;> rfl)

def up : (c : (Tell (G ⊕ X) X ⊕ S) ⊕ Z) → Trier (Outer R X U Y Pub) V S (Key × Key) P K (Two (Inner R X U Y Pub P S) V c)
  | .inl (.inl c) => call (Try.other c) | .inl (.inr s) => call (Try.simulate s) | .inr z => call (Try.hash z)
def out : (c : Tell (G ⊕ X) X ⊕ Z) → Teller R X U Y Pub V (Two (Outer R X U Y Pub) V c)
  | .inl (.pass c) => call (Tell.pass (Sum.inl c)) | .inl .pub => call Tell.pub | .inl (.label x) => call (Tell.label x)
  | .inr z => call (Tell.pass (Sum.inr z))
variable (orc : Orc R X U Y Pub V ω)
/-- The outer simulator and the oracle. -/
def base : (c : (Tell (G ⊕ X) X ⊕ S) ⊕ Z) → Γ.State × ω → World (Pubs R X U) V (Two (Inner R X U Y Pub P S) V c × Γ.State × ω)
  | .inl (.inl (.pass c)), u => (·, u) <$> call (Sum.inl c)
  | .inl (.inl .pub), u => (fun r => (r.1, u.1, r.2)) <$> orc .pub u.2
  | .inl (.inl (.label x)), u => (fun r => (r.1, u.1, r.2)) <$> orc (.label x) u.2
  | .inl (.inr s), u => (fun r => (r.1, r.2, u.2)) <$> own (simStep Γ s u.1)
  | .inr z, u => (fun r => (r.1, r.2, u.2)) <$> own (Γ.query true z u.1)
def simOn : Low V S (Key × Key) P (Γ.State × ω) where
  hash z t := (fun r => (r.1, r.2, t.2)) <$> Γ.query true z t.1
  prove σ _ t := (fun r => (r.1, r.2, t.2)) <$> simStep Γ σ t.1
variable (two : Bool) (t : ℕ)
def tpub (j : Fin N) (late : Bool) (s : Held X Y Key Pub N) (w : ω) : World (Pubs R X U) V (Pub × Held X Y Key Pub N × ω) :=
  if source two t j late = .oracle then (fun r => (r.1, s.note ((plan two t False).mark j late) r.1, r.2)) <$> orc .pub w
  else (fun r => (r.1, r.2, w)) <$> left (left (L.pubOf (plan two t False) j late s))
def tlabel (j : Fin N) (late : Bool) (x : X) (s : Held X Y Key Pub N) (w : ω) : World (Pubs R X U) V (Y × Held X Y Key Pub N × ω) :=
  if source two t j late = .oracle then (fun r => (r.1, s, r.2)) <$> orc (.label x) w
  else (fun r => (r.1, r.2, w)) <$> left (L.labelOf (plan two t False) j late x s)
def tback : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Held X Y Key Pub N × Γ.σ × Γ.State × ω →
    World (Pubs R X U) V (c.Reply (Hashes R X U V) Y Key Pub P × Held X Y Key Pub N × Γ.σ × Γ.State × ω)
  | .pub j late, u => (fun r => (r.1, r.2.1, u.2.1, u.2.2.1, r.2.2)) <$> L.tpub orc two t j late u.1 u.2.2.2
  | .label j late x, u => (fun r => (r.1, r.2.1, u.2.1, u.2.2.1, r.2.2)) <$> L.tlabel orc two t j late x u.1 u.2.2.2
  | c, u => L.uni Γ (plan two t False) (simOn Γ) c u

variable (hpass : ∀ c w, orc (.pass c) w = (·, w) <$> call c)
include hpass in
theorem own_out (p : Prog Z V α) (w : ω) : ((own p).via out).serve orc w = (·, w) <$> own p := by
  rw [own, via_via, serve_via, own, ← serve_still]; simp [out, hpass]
include hpass in
theorem layers (p : World (Inner R X U Y Pub P S) V α) (o : Γ.State) (w : ω) :
    (((p.via up).serve (Γ.idealHost true) o).via out).serve orc w =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (base Γ orc) (o, w) := by
  rw [serve_via up, via_serve, serve_serve_pair]
  congr 2; funext c u
  rcases c with ((c | _ | x) | s) | z <;> simp [up, out, base, System.idealHost, hpass, own_out orc hpass, simStep]
theorem own_base (p : Prog Z V α) (u : Γ.State × ω) : (own p).serve (base Γ orc) u = own (p.serve (simOn Γ).hash u) := by
  rw [own, serve_via, own_serve]; simp [base, simOn]
theorem under_base (p : Prog G R α) (i) (u : Γ.State × ω) :
    ((under p).serve Γ.coreHost i).serve (base Γ orc) u = (fun a => ((a, i), u)) <$> left (left p) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [under] at ih; simp [under, ih, left]
  | hc x k ih => simp only [under] at ih; simp [under, ih, System.coreHost, base]
theorem hashes_core (p : Prog Z V α) (i) : (p.via fun z => call (Try.hash z) :
    Trier (Inner R X U Y Pub P S) V S (Key × Key) P K α).serve Γ.coreHost i = (·, i) <$> own (p.via (Γ.patched i.1)) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp [ih]
  | hc x k ih => simp [ih, System.coreHost]
theorem back_base (F : Front R X U Y Key Pub V P S N α) (o : Γ.State) (w : ω) :
    (fun r => (r.1.1.1, r.1.1.2, r.1.2.1, r.2)) <$>
      ((F.serve (L.back Γ two t) Held.empty).serve Γ.coreHost (Γ.start, [], False)).serve (base Γ orc) (o, w) =
      F.serve (L.tback Γ orc two t) (Held.empty, Γ.start, o, w) := by
  rw [serve_serve_pair (L.back Γ two t), serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine serve_abs (fun u : (Held X Y Key Pub N × Γ.σ × List S × Prop) × Γ.State × ω => (u.1.1, u.1.2.1, u.2)) (fun c u => ?_) F _
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [back, tback, uni]
  · simp [System.coreHost, base]
  · simp [System.coreHost, own_base]
  · rw [tpub, pubOf]
    cases e : source two t j l <;> simp [under_base, plan, e, Held.note, System.coreHost, base]
  · rw [tlabel, labelOf]
    cases e : source two t j l <;> simp [under_base, plan, e, System.coreHost, base]
  · simp [keyOf, plan]
  · simp only [plan]
    split
    · simp [proveOf, System.coreHost, own_base]
    split
    · simp [proveOf, System.coreHost, base, simOn]
    · rw [Held.wit]
      cases u.1.1.keys j <;> cases u.1.1.keys j' <;> simp [proveOf, hashes_core, own_base]
theorem trial_eq (F : Front R X U Y Key Pub V P S N Prop) : L.trial Γ two t F = (Prod.fst <$> Γ.ideal true
    (((Prod.fst <$> Γ.ideal false (F.serve (L.back Γ two t) Held.empty)).via up) >>= fun r =>
      (fun l => (r.1, r.2.marked, l)) <$> call Try.guesses)).via out := by
  unfold trial
  congr 5
include hpass in
theorem teller_serve (read : K → Key × Key) (pubs : S → List Pub) (test : Bool) (F : Front R X U Y Key Pub V P S N Prop) (w : ω) :
    Prod.fst <$> (L.teller Γ read pubs two test t F).serve orc w =
      (fun r => if test then ∃ x ∈ r.2.2.2.1.asked.flatMap (Γ.guess r.2.2.2.1.sim), ∃ p ∈ pubs x.1, p ∈ r.2.1.marked ∧
        (L.opens p (read x.2).1 ∨ L.opens p (read x.2).2) else r.1) <$> F.serve (L.tback Γ orc two t) (Held.empty, Γ.start, Γ.first, w) := by
  have c := Γ.ideal_blind_core false (F.serve (L.back Γ two t) Held.empty)
  rw [System.ideal_false_blind] at c
  replace c := congrArg (Prod.fst <$> ·) c
  simp only [Functor.map_map] at c
  rw [teller, trial_eq, System.ideal_guesses, c, ← back_base, System.ideal_eq]
  simp only [via_map, serve_map, layers Γ orc hpass, Functor.map_map]
end Vrf.Transparency.Labelling
