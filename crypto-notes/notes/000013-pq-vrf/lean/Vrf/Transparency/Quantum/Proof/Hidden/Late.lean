import Vrf.Transparency.Quantum.Proof.Hidden.Base
import Vrf.Transparency.Proof.Hidden.World
/-! # A late label that is asked for once is a fresh uniform value -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function Anchored
open scoped ENNReal
variable {X Key S F Sh C Sd Z P α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable (hidden : X → Prop)
def loosen (h : Host (BR X Key S F Sh C P Sd V N) ρ) : Host (BR X Key S F Sh C P Sd V N) ρ
  | .label j true a, u => if once hidden a then (unif F).map (·, u) else h (.label j true a) u
  | q, u => h q u
theorem loosen_once (h : Host (BR X Key S F Sh C P Sd V N) ρ) (j) {a} (o : once hidden a) (u) :
    loosen hidden h (.label j true a) u = (unif F).map (·, u) := if_pos o
theorem loosen_other (h : Host (BR X Key S F Sh C P Sd V N) ρ) {q} (o : ∀ j a, q ≠ .label j true a) (u) : loosen hidden h q u = h q u := by
  rcases q with _ | _ | ⟨j, _ | _, a⟩ | _ | _ <;> first | rfl | exact (o _ _ rfl).elim
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (c : Cipher Key F Sh)
  (T : Tester (Anchored.Says S F Sh) (Key × Key) P V) (keep : Bool) {ω : Type} (g : Host (All.Ans X S F C P Sd V) ω)
abbrev flat : Host (BR X Key S F Sh C P Sd V N) (Base (Arg X S F Sd) F Key (Pub S F) N T × ω) :=
  under g (base (Anchored.labelling c.E) T keep)
theorem flat_loosen {B : Below X Key S F Sh C P Sd V N α} (hB : (orderB Key V hidden).Keeps (fun _ _ => True) B ([], [])) (w φ) :
    out (flat c T keep g) B (Base.first T, w) φ = out (loosen hidden (flat c T keep g)) B (Base.first T, w) φ := by
  refine Order.Keeps.out_eq (Rel := fun m s t => Near hidden m s.1.2.1 t.1.2.1 ∧ s.1.1 = t.1.1 ∧ s.1.2.2 = t.1.2.2 ∧ s.2 = t.2) ?_ φ hB
    ⟨⟨rfl, rfl, rfl, nofun, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, rfl, rfl⟩
  rintro q m ⟨⟨l, s, i⟩, w⟩ ⟨⟨_, s', _⟩, _⟩ ok ⟨n, e₁, e₂, e₃⟩ ψ ψ' e
  dsimp only at n e₁ e₂ e₃; subst e₁ e₂ e₃
  have twin {q : BQ X S F Sh C P Sd Z N} (ψ : _ → ℝ≥0∞) (ψ' : _ → ℝ≥0∞)
      (e : ∀ a s' t', Near hidden (nextB q m) s'.1.2.1 t'.1.2.1 ∧ s'.1.1 = t'.1.1 ∧ s'.1.2.2 = t'.1.2.2 ∧ s'.2 = t'.2 → ψ (a, s') = ψ' (a, t'))
      (h : Twin (fun r r' => r.1 = r'.1 ∧ Near hidden (nextB q m) r.2.2.1 r'.2.2.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2.2 = r'.2.2.2)
        (base (Anchored.labelling (Sd := Sd) c.E) T keep q (l, s, i)) (base (Anchored.labelling (Sd := Sd) c.E) T keep q (l, s', i))) :
      mean (flat c T keep g q ((l, s, i), w)) ψ = mean (flat c T keep g q ((l, s', i), w)) ψ' := by
    simp only [flat, mean_under]
    exact h.mean_eq _ (fun r r' u h => by rw [← h.1]; exact e _ _ _ ⟨h.2.1, h.2.2.1, h.2.2.2, rfl⟩) w
  by_cases o : ∀ j a, q ≠ .label j true a
  · rw [loosen_other _ _ o]
    refine twin ψ ψ' e ?_
    rcases q with ((c | z) | ⟨j, _ | _⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', l'⟩) <;> simp only [base, ← n.keys, ← n.fakes]
    · exact .maps _ fun _ => ⟨rfl, n, rfl, rfl⟩
    · exact .maps _ fun _ => ⟨rfl, n, rfl, rfl⟩
    · exact .maps _ fun k => ⟨rfl, ⟨rfl, rfl, n.marked, n.begun, n.kept, n.new⟩, rfl, rfl⟩
    · refine .maps _ fun k => ⟨rfl, ⟨rfl, rfl, n.marked, fun i hi => ?_, n.kept, n.new⟩, rfl, rfl⟩
      by_cases e : i = j
      · simp [e]
      · simpa [e] using n.begun i ((List.mem_cons.1 hi).resolve_left e)
    · exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, n, rfl, rfl⟩
    · exact (o _ _ rfl).elim
    · exact .pure ⟨rfl, n, rfl, rfl⟩
    · cases l.find? _
      · exact .maps _ fun _ => ⟨rfl, n, rfl, rfl⟩
      · exact .pure ⟨rfl, n, rfl, rfl⟩
  simp only [not_forall, not_not] at o
  obtain ⟨j, x, rfl⟩ := o
  obtain ⟨p, hp⟩ := n.begun j ok.1
  have put (T : Fin N → List (Arg X S F Sd × F)) (y j') x' : (update T j ((x, y) :: T j) j').find? (·.1 = x') =
      if j' = j ∧ x = x' then some (x, y) else (T j').find? (·.1 = x') := by
    by_cases e : j' = j
    · subst e; by_cases e : x = x' <;> simp [e]
    · simp [e]
  by_cases o : once hidden x
  · simp only [loosen_once _ _ _ o, flat, mean_under, base, hp, Labelling.keyless_some, left_pure,
      pure_bind, Labelling.draw, n.new j x o (ok.2 o), mean_lawWith_map, mean_lawWith_sample, mean_map]
    refine mean_congr _ fun y _ => e _ _ _ ⟨⟨n.keys, n.fakes, n.marked, n.begun, fun j' x' o' => ?_, fun j' x' o' i => ?_⟩, rfl, rfl, rfl⟩
    · rw [put, if_neg (c := _ ∧ x = x') fun e => o' (e.2 ▸ o), n.kept _ _ o']
    · rw [put, if_neg fun e => i (by rw [e.1, e.2]; exact List.mem_cons_self), n.new _ _ o' fun e => i (List.mem_cons_of_mem _ e)]
  · rw [show loosen hidden (flat c T keep g) (.label j true x) _ = _ from if_neg o]
    refine twin ψ ψ' e ?_
    simp only [base, hp, ← n.fakes, Labelling.keyless_some, left_pure, pure_bind, Labelling.draw, ← n.kept j x o]
    split
    · exact .pure ⟨rfl, ⟨n.keys, rfl, n.marked, n.begun, by simpa using n.kept, fun j' x' o' i => by
        simpa using n.new _ _ o' fun e => i (List.mem_cons_of_mem _ e)⟩, rfl, rfl⟩
    · refine .draw _ fun y => .ret ⟨rfl, ⟨n.keys, rfl, n.marked, n.begun, fun j' x' o' => ?_, fun j' x' o' i => ?_⟩, rfl, rfl⟩
      · rw [put, put, n.kept _ _ o']
      · rw [put, if_neg (c := _ ∧ x = x') fun e => o (e.2 ▸ o'), n.new _ _ o' fun e => i (List.mem_cons_of_mem _ e)]
end Vrf.Transparency.Post.Entries
