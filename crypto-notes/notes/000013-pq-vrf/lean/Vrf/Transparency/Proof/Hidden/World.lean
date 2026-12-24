import Vrf.Transparency.Proof.Hidden.Once
import Vrf.Transparency.Proof.Even
import Vrf.Transparency.Proof.Rounds
/-! # The world with all late generations ideal, in the form that the steps use -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] {τ : Type} (c : Cipher Key F Sh)
  (Γ : System (c.rel (S := S)) V P K) (ν : (z : Z) → PMF (V z)) (a : Plan N) (lo : Low V (Says S F Sh) (Key × Key) P τ) (hidden : X → Prop)

abbrev St (X S F C P Sd : Type) [Field F] (V : Z → Type) := (Tab (Ora.Ans S F C P Sd) × Tab fun _ : Arg X S F Sd => F ⊕ F) × Tab V
abbrev orc : Host (All.Ans X S F C P Sd V) (St X S F C P Sd V) := Random.hashes oraLaw argLaw ν
def flat : Host (BR X Key S F Sh C P Sd V N) ((Labelling.Held (Arg X S F Sd) F Key (Pub S F) N × Γ.σ × τ) × St X S F C P Sd V) := under (orc ν) ((labelling c.E).uni Γ a lo)
def merge (w : St X S F C P Sd V) (T : Pts S F) : St X S F C P Sd V := ((fun | .inr (.inl z) => T z | x => w.1.1 x, w.1.2), w.2)
abbrev isP (x : All X S F C P Sd Z) : Bool := x matches .inl (.inl (.inr (.inl _)))
theorem merge_call {x : All X S F C P Sd Z} (h : isP x = false) (w : St X S F C P Sd V) (T) (ψ : _ → ℝ≥0∞) :
    mean (orc ν x (merge w T)) ψ = mean (orc ν x w) fun r => ψ (r.1, merge r.2 T) := by
  have key (g : Ora S F C P) (n : ∀ z, g ≠ .inr (.inl z)) : mean (orc ν (.inl (.inl g)) (merge w T)) = fun ψ =>
      mean (orc ν (.inl (.inl g)) w) fun r => ψ (r.1, merge r.2 T) := by
    have e (w : St X S F C P Sd V) : (merge w T).1.1 g = w.1.1 g := by rcases g with _ | z | _ <;> first | rfl | exact (n z rfl).elim
    funext ψ; simp only [Random.hashes, mean_map]
    rcases hg : w.1.1 g with _ | v
    · rw [ro_none _ hg, ro_none _ ((e w).trans hg)]; simp only [mean_map]
      refine mean_congr _ fun v _ => congrArg (fun K => ψ (v, (K, w.1.2), w.2)) (funext fun x => ?_)
      by_cases d : x = g
      · subst d; exact (Random.set_self ..).trans ((e ((Random.set w.1.1 x v, w.1.2), w.2)).trans (Random.set_self ..)).symm
      · refine (Random.set_ne _ _ d).trans ?_
        rcases x with _ | z | _ <;> first | rfl | exact (Random.set_ne _ _ d).symm
    · rw [ro_some _ hg, ro_some _ ((e w).trans hg)]; simp only [mean_pure]
  rcases x with (((g | z | g) | x) | z)
  · exact congrFun (key _ (by simp)) ψ
  · cases h
  · exact congrFun (key _ (by simp)) ψ
  · simp only [Random.hashes, mean_map]; rfl
  · simp only [Random.hashes, mean_map]; rfl
theorem merge_free {p : World (Pubs (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F)) V α} (h : Law.Calls isP p 0) (T) (ψ : _ → ℝ≥0∞) :
    ∀ w : St X S F C P Sd V, mean (lawWith (orc ν) p (merge w T)) ψ = mean (lawWith (orc ν) p w) fun r => ψ (r.1, merge r.2 T) := by
  induction p with
  | ret a => intro w; simp [lawWith]
  | draw l k ih => intro w; simp only [lawWith, mean_bind]; exact mean_congr _ fun b hb => ih b (h b hb) w
  | ask x k ih =>
    intro w; simp only [lawWith, mean_bind]
    rw [merge_call ν (by simpa using h.1)]
    exact mean_congr _ fun r _ => ih r.1 (by simpa using h.2 r.1) r.2
theorem merge_pt (z) (w : St X S F C P Sd V) (T) (ψ : _ → ℝ≥0∞) : mean (orc ν (.inl (.inl (.inr (.inl z)))) (merge w T)) ψ =
    mean (ro (νp F) z T) fun r => ψ (r.1, merge w r.2) := by
  simp only [Random.hashes, mean_map]
  rcases hg : T z with _ | v
  · rw [ro_none _ hg, ro_none _ (show (merge w T).1.1 (.inr (.inl z)) = none from hg)]; simp only [mean_map]
    refine mean_congr _ fun v _ => congrArg (fun K => ψ (v, (K, w.1.2), w.2)) (funext fun x => ?_)
    by_cases d : x = .inr (.inl z)
    · subst d; exact (Random.set_self ..).trans (Random.set_self T z v).symm
    · refine (Random.set_ne _ _ d).trans ?_
      rcases x with _ | z' | _ <;> first | rfl | exact (Random.set_ne T v fun e => d (by rw [e])).symm
  · rw [ro_some _ hg, ro_some _ (show (merge w T).1.1 (.inr (.inl z)) = some v from hg)]; simp only [mean_pure]
theorem uni_free {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) (u) : Law.Calls isP ((labelling (Sd := Sd) c.E).uni Γ a lo q u) 0 := by
  have key (j s) : Law.Calls isP (left (left ((labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E).key j s)) :
      World (Pubs (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F)) V _) 0 := by
    cases s; swap; trivial
    simp only [Labelling.key, Option.elim, labelling, left, via_via, via_call]
    exact calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _
  have fake (j s) : Law.Calls isP (left (left ((labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E).keyless j s)) :
      World (Pubs (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F)) V _) 0 := by
    cases s; swap; trivial
    simp only [Labelling.keyless, Option.elim, labelling, left, via_via, via_call]
    exact calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _
  rcases q with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [Labelling.uni]
  · refine calls_map _ (Hop.calls_call _ ?_)
    rcases c with (_ | z | _) | _ <;> first | exact le_rfl | exact (o z rfl).elim
  · exact calls_map _ (calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _)
  · refine calls_map _ ?_; unfold Labelling.pubOf; split <;> simp only [left_map]; exacts [calls_map _ (fake ..), calls_map _ (key ..)]
  · refine calls_map _ ?_; unfold Labelling.labelOf; split <;> simp only [left_bind, left_map, left_draw, left_call]
    · refine Hop.calls_add (n := 0) (m := 0) (fake ..) fun p => calls_map _ ?_
      unfold Labelling.draw; split; exacts [trivial, calls_map _ (Hop.calls_sample _)]
    · exact Hop.calls_add (n := 0) (m := 0) (key ..) fun p => calls_map _ (Hop.calls_call _ le_rfl)
  · trivial
  · exact calls_map _ (calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _)

/-- Two states of the back that differ only in late labels that will not be asked for again. -/
structure Near (m : Used X S F Sd N) (s s' : Labelling.Held (Arg X S F Sd) F Key (Pub S F) N) : Prop where
  (keys : s.keys = s'.keys) (fakes : s.fakes = s'.fakes) (marked : s.marked = s'.marked)
  begun : ∀ j ∈ m.1, ∃ p, s.fakes j = some p
  kept : ∀ j x, ¬ once hidden x → (s.tables j).find? (·.1 = x) = (s'.tables j).find? (·.1 = x)
  new : ∀ j x, once hidden x → (j, x) ∉ m.2 → (s.tables j).find? (·.1 = x) = none
variable (ha : ∀ j l, a.ideal j l ↔ l = true)
include ha
theorem flat_W {B : Below X Key S F Sh C P Sd V N α} (hB : (orderB Key V hidden).Keeps (fun _ _ => True) B ([], [])) (i t) (φ) :
    out (flat c Γ ν a lo) B ((Labelling.Held.empty, i, t), (fun _ => none, fun _ => none), fun _ => none) φ =
    out (W hidden (flat c Γ ν a lo)) B (((Labelling.Held.empty, i, t), (fun _ => none, fun _ => none), fun _ => none), fun _ => none) φ := by
  refine Order.Keeps.out_eq (Rel := fun m s t => Near hidden m s.1.1 t.1.1.1 ∧ s.1.2 = t.1.1.2 ∧ s.2 = merge t.1.2 t.2) ?_ φ hB
    ⟨⟨rfl, rfl, rfl, nofun, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, ?_⟩
  swap
  · simp only [merge]; congr; funext x; rcases x with _ | _ | _ <;> rfl
  rintro q m ⟨⟨s, i⟩, _⟩ ⟨⟨⟨s', _⟩, w⟩, T⟩ ok ⟨n, e₁, e₂⟩ ψ ψ' e
  dsimp only at n e₁ e₂; subst e₁ e₂
  have twin {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) (ψ : _ → ℝ≥0∞) (ψ' : _ → ℝ≥0∞)
      (e : ∀ a s' t', Near hidden (nextB q m) s'.1.1 t'.1.1.1 ∧ s'.1.2 = t'.1.1.2 ∧ s'.2 = merge t'.1.2 t'.2 → ψ (a, s') = ψ' (a, t'))
      (h : Twin (fun r r' => r.1 = r'.1 ∧ Near hidden (nextB q m) r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2)
        ((labelling (Sd := Sd) c.E).uni Γ a lo q (s, i)) ((labelling (Sd := Sd) c.E).uni Γ a lo q (s', i))) :
      mean (flat c Γ ν a lo q ((s, i), merge w T)) ψ = mean ((flat c Γ ν a lo q ((s', i), w)).map fun r => (r.1, r.2, T)) ψ' := by
    simp only [flat, mean_under, mean_map]
    rw [merge_free ν (uni_free c Γ a lo o _)]
    exact h.mean_eq _ (fun r r' u h => by rw [← h.1]; exact e _ _ _ ⟨h.2.1, h.2.2, rfl⟩) w
  induction q using cases_back with
  | h₁ z =>
    simp only [W_pt, flat, mean_under, Labelling.uni, mean_lawWith_map, lawWith_call, mean_map]
    exact (merge_pt ν z w T _).trans (mean_congr _ fun r _ => e _ ((s, i), merge w r.2) (((s', i), w), r.2) ⟨n, rfl, rfl⟩)
  | h₂ j x =>
    obtain ⟨p, hp⟩ := n.begun j ok.1
    have put (T : Fin N → List (Arg X S F Sd × F)) (y j') x' : (update T j ((x, y) :: T j) j').find? (·.1 = x') =
        if j' = j ∧ x = x' then some (x, y) else (T j').find? (·.1 = x') := by
      by_cases e : j' = j
      · subst e; by_cases e : x = x' <;> simp [e]
      · simp [e]
    by_cases o : once hidden x
    · simp only [W_once _ _ _ o, flat, mean_under, Labelling.uni, Labelling.labelOf, ha, if_true, hp, Labelling.keyless_some, left_pure,
        pure_bind, Labelling.draw, n.new j x o (ok.2 o), left_map, left_sample, mean_lawWith_map, mean_lawWith_sample, mean_map]
      refine mean_congr _ fun y _ => e _ _ _ ⟨⟨n.keys, n.fakes, n.marked, n.begun, fun j' x' o' => ?_, fun j' x' o' i => ?_⟩, rfl, rfl⟩
      · rw [put, if_neg (c := _ ∧ x = x') fun e => o' (e.2 ▸ o), n.kept _ _ o']
      · rw [put, if_neg fun e => i (by rw [e.1, e.2]; exact List.mem_cons_self), n.new _ _ o' fun e => i (List.mem_cons_of_mem _ e)]
    · rw [show W hidden (flat c Γ ν a lo) (.label j true x) _ = _ from if_neg o]
      refine twin (by simp) ψ ψ' e ?_
      simp only [Labelling.uni, Labelling.labelOf, ha, if_true, hp, ← n.fakes, Labelling.keyless_some, left_pure,
        pure_bind, Labelling.draw, ← n.kept j x o]
      split
      · exact .pure ⟨rfl, ⟨n.keys, rfl, n.marked, n.begun, by simpa using n.kept, fun j' x' o' i => by
          simpa using n.new _ _ o' fun e => i (List.mem_cons_of_mem _ e)⟩, rfl⟩
      · refine .draw _ fun y => .ret ⟨rfl, ⟨n.keys, rfl, n.marked, n.begun, fun j' x' o' => ?_, fun j' x' o' i => ?_⟩, rfl⟩
        · rw [put, put, n.kept _ _ o']
        · rw [put, if_neg (c := _ ∧ x = x') fun e => o (e.2 ▸ o'), n.new _ _ o' fun e => i (List.mem_cons_of_mem _ e)]
  | h₃ q o =>
    rw [W_other _ _ o]
    refine twin o.1 ψ ψ' e ?_
    rcases q with ((c | z) | ⟨j, l⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [Labelling.uni]
    · exact .maps _ fun _ => ⟨rfl, n, rfl⟩
    · exact .maps _ fun _ => ⟨rfl, n, rfl⟩
    · simp only [Labelling.pubOf, ha, ← n.keys, ← n.fakes]
      cases l <;> simp only [Bool.false_eq_true, if_false, if_true, left_map, Functor.map_map]
      · exact .maps _ fun k => ⟨rfl, ⟨by simp, by simp, by simp [Labelling.Held.note_marked, n.marked], by simpa [nextB] using n.begun,
          by simpa using n.kept, by simpa [nextB] using n.new⟩, rfl⟩
      · refine .maps _ fun k => ⟨rfl, ⟨by simp, by simp, by simp [Labelling.Held.note_marked, n.marked], fun i hi => ?_,
          by simpa using n.kept, by simpa [nextB] using n.new⟩, rfl⟩
        by_cases e : i = j
        · simp [e]
        · simpa [e] using n.begun i ((List.mem_cons.1 hi).resolve_left e)
    · simp only [Labelling.labelOf, ha, ← n.keys, Bool.false_eq_true, if_false, left_bind, left_map, _root_.map_bind, Functor.map_map]
      exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, n, rfl⟩
    · exact (o.2 _ _ rfl).elim
    · exact .pure ⟨by simp only [Labelling.keyOf, n.keys], n, rfl⟩
    · simp only [Labelling.Held.wit, n.keys]; exact .maps _ fun _ => ⟨rfl, n, rfl⟩
omit ha
theorem nice_loose : Nice (X := X) (C := C) (Sd := Sd) hidden (c.cut 0) (under (W hidden (flat c Γ ν a lo)) (loose c)) Prod.fst where
  lab j x u o := ext_mean fun ψ => by
    simp only [mean_under (t := u.1) (s := u.2), loose, mean_lawWith_map, lawWith_call, W_once _ _ _ o, mean_map]
  new j p y u n := ext_mean fun ψ => by
    simp only [loose, show New true true (p, y) u.1 from ⟨rfl, rfl, n⟩, if_true, rand, rnd, hashOf, back',
      firstPoint, mean_lawWith_map, mean_lawWith_seq, lawWith_call, mean_lawWith_sample, mean_lawWith_pure, under, mean_map]
  grow x u r hr := by
    replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
    rcases x with (((((_ | z | _) | _) | _) | _ | _ | _ | _) | ⟨j, late, hid, p, y⟩) <;>
      (replace hr := mem_lawWith_map.1 hr; obtain ⟨r, hr, rfl⟩ := hr; rfl)
  calm x y s ψ := by
    have f y s (ψ : BR X Key S F Sh C P Sd V N y → _ → ℝ≥0∞) : mean (flat c Γ ν a lo (.pass (.inl (.inr (.name x)))) s)
        (fun r => mean (flat c Γ ν a lo y r.2) fun r' => ψ r'.1 r'.2) =
        mean (flat c Γ ν a lo y s) fun r' => mean (flat c Γ ν a lo (.pass (.inl (.inr (.name x)))) r'.2) fun r => ψ r'.1 r.2 := by
      simp only [flat, under, mean_map, Labelling.uni, mean_lawWith_map, lawWith_call]
      exact (Random.commutes _ _ ν).swap (.inl (.inr (.name x))) ((labelling c.E).uni Γ a lo y s.1) s.2 fun _ a w => ψ a.1 (a.2, w)
    have o : Other (.pass (.inl (.inr (.name x))) : BQ X S F Sh C P Sd Z N) := by simp [Other]
    have := swap_one (h := W hidden (flat c Γ ν a lo)) (x := .pass (.inl (.inr (.name x)))) (fun y s ψ => by
      induction y using cases_back with
      | h₁ z => simp only [W_other _ _ o, W_pt, mean_map]; exact mean_comm ..
      | h₂ j z =>
        by_cases e : once hidden z
        · simp only [W_other _ _ o, W_once _ _ _ e, mean_map]; exact mean_comm ..
        · simp only [W, e, if_false, mean_map]; exact f _ _ fun a w => ψ a (w, s.2)
      | h₃ q o' => simp only [W_other _ _ o, W_other _ _ o', mean_map]; exact f _ _ fun a w => ψ a (w, s.2))
      (loose c y s.1) s.2 fun a w => ψ a.1 (a.2, w)
    simpa only [under, mean_map, loose, mean_lawWith_map, lawWith_call] using this
end Vrf.Transparency.Anchored
