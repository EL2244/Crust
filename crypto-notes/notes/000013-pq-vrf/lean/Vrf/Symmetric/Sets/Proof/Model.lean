import Vrf.Symmetric.Sets.Proof.World
import Vrf.Vole.AesHide.Proof.Defer
import Vrf.Nizk.Proof.Counts
/-! # The objects of the proof: views of the common tables, hidden cells and the simulated world -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {α : Type}

/-! ## The tables as one set reads them -/
section View
variable (a : F.I) (g : (z : Z F) → V F z)
def view (z : Cipher.Z (F.P a)) : Cipher.V (F.P a) z := reading a z (g (spot a z))
def lift (e : Σ z, Cipher.V (F.P a) z) : Σ z, V F z := ⟨spot a e.1, g (spot a e.1)⟩
theorem val_on (p : Prog _ (Cipher.V (F.P a)) α) : val g (inSet a p) = val (view a g) p := by
  rw [inSet, val_via]; rfl
theorem trace_on (p : Prog _ (Cipher.V (F.P a)) α) : trace g (inSet a p) = (trace (view a g) p).map (lift a g) := by
  induction p with
  | ret => rfl
  | draw l k ih => exact ih _
  | ask z k ih => exact (congrArg (· ++ _) (ih _)).trans (by rw [trace, List.map_append]; rfl)
theorem fixed_on (p : Prog _ (Cipher.V (F.P a)) α) : fixed g (inSet a p) = fixed (view a g) p :=
  Math.fixed_via g _ _ (fun _ => (Math.fixed_map ..).trans (PMF.pure_map ..)) p
theorem noDraw_on {p : Prog _ (Cipher.V (F.P a)) α} (h : NoDraw p) : NoDraw (inSet a p) := noDraw_via (fun _ _ => trivial) h
theorem calls_on {o : Z F → Bool} {p : Prog _ (Cipher.V (F.P a)) α} {n} (h : Law.Calls (o ∘ spot a) p n) : Law.Calls o (inSet a p) n :=
  Nizk.calls_via_one (fun _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)) h
def proj (ω : Ω F) : Cipher.Ω (F.P a) := (fun z => view a (tab ω) (.inl z), ω.2)
theorem view_tab (ω : Ω F) : view a (tab ω) = Cipher.tab (proj a ω) := funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
end View

/-! ## Simulated proofs and their hidden cells -/
abbrev One (a : F.I) := Made (F.P a) × (Fin (2 ^ 32) → Blk)
abbrev Item (F : Sets) := Σ a : F.I, One a
abbrev Lot (F : Sets) := List (Σ a : F.I, Option (One a))
def cells (x : Item F) (k : Dg) (r : Rest (F.P x.1)) : List (Cell F) := .hash (.coins x.2.1.σ x.2.1.δ) k :: .whole x.2.1.h x.2.1.plan.1 ::
  (univ.toList.map fun j => .hi k (num (caddr _ j)) (x.2.1.coin r j)) ++
  (univ.toList.map fun j => .lo (x.2.1.key j) (x.2.1.arg j) (x.2.1.ans r j)) ++ univ.toList.map fun i => .hash (.delta x.2.1.h i) (x.2.2 i)
def hidden (x : Item F) : PMF (List (Cell F)) := (unif (Dg × Rest _)).map fun y => cells x y.1 (fill x.2.1.unseen y.2)
def Beside (x y : Item F) : Prop := x.2.1.h ≠ y.2.1.h ∧ x.2.1.σ ≠ y.2.1.σ ∧
  (∀ j j', x.2.1.key j = y.2.1.key j' → x.2.1.arg j ≠ y.2.1.arg j') ∧
  ∀ p p', x.2.1.key (.inl p) = y.2.1.key (.inl p') → x.2.1.node p ≠ y.2.1.node p'
def hiddenAll : List (Item F) → PMF (List (Cell F))
  | [] => .pure [] | m :: l => (hidden m).bind fun a => (hiddenAll l).map (a ++ ·)
def plain {a : F.I} (x : One a) : Kept a := ⟨x.1.σ, x.1.π, x.1.note, x.1.v.h, x.1.plan.1, x.2⟩
def Lot.batch (l : Lot F) : F.Batch := l.map fun y => ⟨y.1, y.2.map plain⟩
def Lot.items (l : Lot F) : List (Item F) := (l.filterMap fun y => y.2.map (⟨y.1, ·⟩)).reverse
abbrev Draw (a : F.I) := Wide × Open (F.P a) × (F.P a).S.Draws
instance (a : F.I) : Fintype (Draw a) := @instFintypeProd _ _ (instFintypeProd _ _) (instFintypeProd _ _)
def Draw.cut {a : F.I} (x : Draw a) : Drawn (F.P a) := (narrow a x.1, x.2)
def fake (a : F.I) (s : F.St) (w : F.Wit) : Prog (Z F) (V F) (Option (One a)) := do
  let x ← sample (unif (Draw a))
  match (faker (F.P a)).found x.cut.1 with | none => pure none | some y => (fun m => some (m, x.1.2)) <$> inSet a (rest s w x.cut y.1 y.2)
def fakes (s : F.St) (w : F.Wit) (l : List F.I) : Prog (Z F) (V F) (Lot F) := l.mapM fun a => (⟨a, ·⟩) <$> fake a s w

/-! ## The two worlds as hosts on the common oracles -/
variable {G : Type} {RG : G → Type} (E : Env G RG) (t : ℕ)
structure Both (F : Sets) (σ : Type) where
  (e : σ) (salted proved : List F.St) (stale : Prop) (L : List (F.St × F.Wit))
def Both.served {σ} (b : Both F σ) (s : F.St) (w : F.Wit) : Both F σ :=
  { b with L := (s, w) :: b.L, proved := s :: b.proved, stale := b.stale ∨ s ∈ b.salted ∧ s ∉ b.proved }
abbrev Call (F : Sets) (G : Type) := Ask G (Z F) F.St F.Wit
abbrev Reply (F : Sets) (RG : G → Type) : Call F G → Type := Ask.Reply RG (V F) F.Proofs
def honest (g : (z : Z F) → V F z) (s : F.St) (w : F.Wit) : F.Proofs := fun a => val g (inSet a ((ops _).prove (say s) w))
abbrev Admits (L : List (F.St × F.Wit)) (s w) := (F.system 0).Admits L s w
def realStep (g : (z : Z F) → V F z) : (c : Call F G) → Both F E.σ → PMF (Reply F RG c × Both F E.σ)
  | .other x, b => (E.answer x b.e).map fun r => (r.1, { b with e := r.2 })
  | .hash z, b => .pure (g z, { b with salted := F.wary.salted z ++ b.salted })
  | .prove s w, b => .pure <| if Admits b.L s w then (some (honest g s w), b.served s w) else (none, b)
structure State (F : Sets) (σ : Type) where
  (b : Both F σ) (made : List (F.St × Lot F)) (asked : Log (V F))
abbrev check (s : F.St) (π : F.Proofs) := (F.system 0).verify s π
namespace State
variable {σ : Type} (u : State F σ)
def sim : List (F.St × F.Batch) := u.made.map fun y => (y.1, y.2.batch)
def ms : List (Item F) := u.made.flatMap (·.2.items)
def Guessed (ps : List F.Pads) : Prop := ∃ x ∈ u.b.L, (x.1, x.2 ∘ .inl) ∈ u.asked.flatMap ((F.system t).guess (u.sim, ps))
def Stuck : Prop := ∃ y ∈ u.made, ∃ x ∈ y.2, x.2 = none
def set (z : Z F) : Option (V F z) := (F.system 0).set (u.sim, []) z
def patched (z : Z F) : Prog (Z F) (V F) (V F z) := (u.set z).elim (call z) pure
def atop (g : (z : Z F) → V F z) (z : Z F) : V F z := (u.set z).getD (g z)
def add (s : F.St) (l : Lot F) : State F σ := { u with made := (s, l) :: u.made }
/-- The verifier runs on the proofs of s. -/
def audit (s : F.St) (w : F.Wit) (π : F.Proofs) : Prog (Z F) (V F) (Option F.Proofs × State F σ) :=
  (fun r => (some π, { u with b := u.b.served s w, asked := r.2 })) <$> (record (check s π) u.asked).via u.patched
end State
def step : (c : Call F G) → State F E.σ → Prog (Z F) (V F) (Reply F RG c × State F E.σ)
  | .other x, u => (fun r => (r.1, { u with b := { u.b with e := r.2 } })) <$> sample (E.answer x u.b.e)
  | .hash z, u => (fun v => (v, { u with b := { u.b with salted := F.wary.salted z ++ u.b.salted }, asked := ⟨z, v⟩ :: u.asked })) <$>
      u.patched z
  | .prove s w, u => if Admits u.b.L s w then
      match u.made.find? (·.1 = s) with
      | some y => u.audit s w y.2.batch.proofs
      | none => do let l ← fakes s w univ.toList; (u.add s l).audit s w l.batch.proofs
    else pure (none, u)
def start {σ : Type} (e : σ) : State F σ := ⟨⟨e, [], [], False, []⟩, [], []⟩
def padLaw (F : Sets) : ℕ → PMF (List F.Pads)
  | 0 => .pure [] | n + 1 => (unif F.Pads).bind fun p => (padLaw F n).map (p :: ·)
/-- The chance that the hidden cells do not fit, less the chance of a right guess. -/
def loss {σ : Type} (u : State F σ) (D : Log (V F)) : ℝ≥0∞ :=
  if u.b.stale then 0 else (if u.Stuck then 1 else mean (hiddenAll u.ms) fun l => ind (¬ Apart D l)) -
    mean (padLaw F u.made.length) fun ps => ind (u.Guessed t ps)

theorem noDraw_check (s : F.St) (π : F.Proofs) : NoDraw (check s π) :=
  noDraw_map _ (noDraw_all fun a => by cases π a; exacts [trivial, noDraw_on a (noDraw_verify (P := F.P a) s _)])
variable (g : (z : Z F) → V F z)
theorem run_audit {σ : Type} (u : State F σ) (s w π D) : run g (u.audit s w π) D = .pure ((some π,
      { u with b := u.b.served s w, asked := trace (u.atop g) (check s π) ++ u.asked }),
      trace g ((record (check s π) u.asked).via u.patched) ++ D) := by
  have n : NoDraw ((record (check s π) u.asked).via u.patched) :=
    noDraw_via (fun z => noDraw_patch _ z) (noDraw_record (noDraw_check s π) _)
  have v : (fun z => val g (u.patched z)) = u.atop g := funext fun z => val_patch g _ z
  rw [State.audit, run_noDraw g (noDraw_map _ n), val_map, trace_map, val_via, v, val_record]
theorem run_hash (u : State F E.σ) (z) (D) : run g (step E (.hash z) u) D = .pure ((u.atop g z,
    { u with b := { u.b with salted := F.wary.salted z ++ u.b.salted }, asked := ⟨z, u.atop g z⟩ :: u.asked }),
    trace g (u.patched z) ++ D) := by
  rw [step, run_noDraw g (noDraw_map _ (show NoDraw (u.patched z) from noDraw_patch _ z)), val_map, trace_map, State.patched, val_patch]; rfl
theorem mean_fake (a : F.I) (s w) (D : Log (V F)) (φ : Option (One a) × Log (V F) → ℝ≥0∞) : mean (run g (fake a s w) D) φ =
    mean (unif (Draw a)) fun x => ((faker _).found x.cut.1).elim (φ (none, D)) fun y =>
      φ (some (val (view a g) (rest s w x.cut y.1 y.2), x.1.2), trace g (inSet a (rest s w x.cut y.1 y.2)) ++ D) := by
  rw [fake]
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (mean_congr _ fun x _ => ?_)
  generalize (faker (F.P a)).found x.cut.1 = y
  rcases y with _ | y
  · exact mean_pure _ _
  · refine (congrArg (mean · φ) (run_noDraw g (noDraw_map _ (noDraw_on a (noDraw_rest s w x.cut y.1 y.2))) D)).trans ((mean_pure _ _).trans ?_)
    rw [val_map, trace_map, val_on]; rfl
end Vrf.Symmetric.Sets
