import Vrf.Symmetric.Proof.OuterSteps
import Vrf.Nizk.Proof.Games
/-! # The real and the simulated world of a watched adversary, each as one host -/
noncomputable section
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask Trier Try)
open scoped ENNReal
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c)

/-- The watch, the requests that were served, the simulator's state and the queries. -/
abbrev Sim := (List F.St × List F.St × Prop) × List (F.St × W) × Γ.σ × Nizk.Log V
def sim : (c : Ask G Z F.St W) → F.Sim Γ → World RG V (c.Reply RG V P × F.Sim Γ)
  | .other c, s => (·, s) <$> call (Sum.inl c)
  | .hash z, s => (fun r => (r.1, (T.salted z ++ s.1.1, s.1.2), s.2.1, r.2)) <$> F.query Γ z s.2.2
  | .prove t w, s => if Γ.Admits s.2.1 t w then do
      let r ← own (Γ.simulate t s.2.2.1)
      r.1.elim (pure (none, s.1, (t, w) :: s.2.1, r.2, s.2.2.2)) fun π =>
        (fun a => (some π, (s.1.1, t :: s.1.2.1, s.1.2.2 ∨ t ∈ s.1.1 ∧ t ∉ s.1.2.1), (t, w) :: s.2.1, a.2)) <$>
          (T.audit t π).serve (F.query Γ) (r.2, s.2.2.2)
    else pure (none, s)
def cut (s : ((List F.St × List F.St × Prop) × List (F.St × W)) × Γ.State) : F.Sim Γ := (s.1.1, s.1.2, s.2.sim, s.2.asked)
theorem query_eq (z : Z) (t : Γ.State) : (fun r => (r.1, r.2.sim, r.2.asked)) <$> (own (Γ.query true z t) : World RG V _) =
    F.query Γ z (t.sim, t.asked) := by
  unfold Nizk.System.query query Nizk.System.patched
  cases Γ.set t.sim z
  exacts [by simp, rfl]
theorem hashes_eq (p : Prog Z V α) (L : List (F.St × W)) (t : Γ.State) : (fun r => (r.1, r.2.sim, r.2.asked)) <$>
    ((p.via fun z => call (R := Ask.Reply RG V P) (Ask.hash z)).serve Γ.forgetHost L).serve (Γ.idealHost true) t =
    (fun r => ((r.1, L), r.2)) <$> p.serve (F.query Γ) (t.sim, t.asked) := by
  induction p using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs _ l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, serve_map, _root_.map_bind, bind_map_left, ih]
  | hc z k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call, serve_map, _root_.map_bind, bind_map_left, ih, Nizk.System.forgetHost,
      Nizk.System.idealHost, ← query_eq]
theorem sim_step (c s) : (fun r => (r.1, F.cut Γ r.2)) <$> Law.nest (Law.nest T.host Γ.forgetHost) (Γ.idealHost true) c s =
    F.sim Γ T c (F.cut Γ s) := by
  obtain ⟨⟨u, L⟩, t⟩ := s
  cases c with
  | other c => simp [Law.nest, Watch.host, Nizk.System.forgetHost, Nizk.System.idealHost, sim, cut]
  | hash z => simp [Law.nest, Watch.host, Nizk.System.forgetHost, Nizk.System.idealHost, sim, cut, ← query_eq]
  | prove a w =>
    simp only [Law.nest, Watch.host, Nizk.System.forgetHost, sim, cut, serve_seq, serve_call, serve_map, Functor.map_map]
    by_cases h : Γ.Admits L a w
    · refine .trans ?_ (if_pos h).symm
      simp only [if_pos h, serve_map, serve_call, Nizk.System.idealHost, bind_map_left, _root_.map_bind]
      conv_rhs => rw [← Nizk.record_fst (Γ.simulate a t.sim) t.log, Nizk.own_map, bind_map_left]
      refine bind_congr fun r => ?_
      obtain ⟨⟨_ | π, r⟩, l⟩ := r
      · rfl
      have := F.hashes_eq Γ (T.audit a π) ((a, w) :: L) { t with sim := r, simulated := a :: t.simulated, log := l }
      replace := congrArg ((fun x => (some π, (u.1, a :: u.2.1, u.2.2 ∨ a ∈ u.1 ∧ a ∉ u.2.1), x.1.2, x.2)) <$> ·) this
      simp only [Functor.map_map] at this
      simp only [Option.elim_some, ← this, serve_seq, serve_pure, _root_.map_bind, map_pure, bind_pure_comp, serve_map, Functor.map_map]
    · refine .trans ?_ (if_neg h).symm
      simp only [if_neg h]; rfl
/-- The verdict of the simulated world. -/
def Taken (r : Prop × F.Sim Γ) : Prop :=
  (r.1 ∨ r.2.1.2.2) ∨ ∃ x ∈ r.2.2.1, (x.1, Γ.secret x.2) ∈ r.2.2.2.2.flatMap (Γ.guess r.2.2.2.1)
theorem ideal_eq (X : Asker RG V F.St W P Prop) : Prod.fst <$> Γ.ideal true (Γ.orGuessed (T.run X)) =
    F.Taken Γ <$> X.serve (F.sim Γ T) (([], [], False), [], Γ.start, []) := by
  have := serve_abs (F.cut Γ) (F.sim_step Γ T) X ((([], [], False), []), Γ.first)
  refine .trans ?_ (congrArg (F.Taken Γ <$> ·) this)
  rw [Nizk.System.orGuessed_eq, Watch.run, Nizk.System.forget_map, Nizk.System.ideal_map, Nizk.System.forget, Nizk.System.ideal_eq,
    Law.serve_serve, Law.serve_serve, serve_map]
  simp only [Functor.map_map, Taken, cut, List.mem_flatMap]
theorem real_le (X : Asker RG V F.St W P Prop) : fixed g (Γ.real X) True ≤ fixed g (Γ.real (T.run X)) True := by
  have := Qrom.Normal.run_eq (g := g) (g' := g) (h := Γ.realHost) (h' := Law.nest T.host Γ.realHost) (fun L s => L = s.2) ?_
    (f := fun r => .pure r.1) (f' := fun r => .pure r.1) (fun _ _ _ _ => rfl) X (s := []) (t := (([], [], False), [])) rfl
  · rw [Nizk.System.real, fixed_map, PMF.map, comp_def, this, Nizk.System.real, Watch.run, serve_map, Law.serve_serve]
    simp only [Functor.map_map, fixed_map, ← mean_ind_true, mean_map, mean_bind, mean_pure]
    exact mean_mono _ fun _ _ => ind_mono .inl
  rintro c L ⟨u, _⟩ rfl φ φ' H
  replace H (r L u) := H r L (u, L) rfl
  cases c with
  | other c => simpa [Law.nest, Watch.host, Nizk.System.realHost, PMF.pure_map] using H _ _ _
  | hash z => simpa [Law.nest, Watch.host, Nizk.System.realHost, PMF.pure_map] using H _ _ _
  | prove a w =>
    simp only [Law.nest, Watch.host, Nizk.System.realHost, serve_seq, serve_call, fixed_map, fixed_seq, PMF.bind_map, PMF.bind_bind]
    split_ifs
    · simp only [fixed_map, PMF.bind_map, comp_def]
      refine congrArg _ (funext fun π => ?_)
      cases π with
      | none => exact (H _ _ u).trans (PMF.pure_bind (((none, u), (a, w) :: L)) fun x => φ' (x.1.1, x.1.2, x.2)).symm
      | some π =>
        have e : ∀ L', ((T.audit a π).via fun z => call (R := Ask.Reply RG V P) (Ask.hash z)).serve Γ.realHost L' =
            (·, L') <$> own (T.audit a π) := fun L' => by
          rw [serve_via]; exact serve_still (fun z => call (Sum.inr z)) _ _
        simp only [serve_seq, e, bind_map_left, serve_pure, fixed_seq, fixed_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
        exact H _ _ _
    · exact (PMF.pure_bind ..).trans ((H _ _ u).trans ((PMF.pure_bind (none, L) _).trans (PMF.pure_bind ((none, u), L) fun x => φ' (x.1.1, x.1.2, x.2))).symm)
/-- Code of the scheme in the real world. -/
theorem up_real (p : World RG V α) (L) : (F.up p).serve Γ.realHost L = (·, L) <$> p := by
  rw [up, serve_via]
  refine .trans (congrArg (p.serve · L) ?_) ((serve_still call p L).trans (by rw [via_self]))
  funext c L; cases c <;> simp [Nizk.System.realHost]
/-- Lists of queries that stand for the same guesses. -/
def Alike (a b : Nizk.Log V) : Prop := ∀ u, a.flatMap (Γ.guess u) = b.flatMap (Γ.guess u)
/-- Code of the scheme in the simulated world, where it calls quiet points alone. -/
theorem up_sim {loud : Z → Bool} {p : World RG V α} (c : Law.Calls (Sum.elim (fun _ => false) loud) p 0) (s : F.Sim Γ)
    (q : ∀ z, ¬ loud z → Γ.set s.2.2.1 z = none ∧ T.salted z = [] ∧ ∀ u v, Γ.guess u ⟨z, v⟩ = []) {φ ψ}
    (h : ∀ a ∈ (fixed g p).support, ∀ l, F.Alike Γ l s.2.2.2 → φ (a, s.1, s.2.1, s.2.2.1, l) ≤ ψ a) :
    mean (fixed g ((F.up p).serve (F.sim Γ T) s)) φ ≤ mean (fixed g p) ψ := by
  obtain ⟨u, L, t, l⟩ := s
  induction p using Prog.induction_do generalizing l with
  | hp a => exact (mean_pure ..).trans_le ((h a (by simp) l fun _ => rfl).trans (mean_pure ..).ge)
  | hs _ d k ih =>
    simp only [up, via_bind, via_sample, serve_seq, serve_sample, bind_map_left, fixed_seq, fixed_sample, mean_bind] at h ⊢
    exact mean_mono _ fun b hb => ih b (c b hb) l q fun a ha => h a ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, ha⟩)
  | hc x k ih =>
    have c' := fun r => (c.2 r : Law.Calls _ (k r) _)
    simp only [Nat.zero_sub] at c'
    simp only [fixed_seq, fixed_call, PMF.pure_bind] at h ⊢
    cases x with
    | inl x =>
      simp only [up, via_bind, via_call, serve_seq, serve_call, sim, bind_map_left, fixed_seq, fixed_call, PMF.pure_bind]
      exact ih _ (c' _) l q h
    | inr z =>
      obtain ⟨a, b, e⟩ := q z (by simpa using c.1)
      simp only [up, via_bind, via_call, serve_seq, serve_call, sim, bind_map_left, fixed_seq, query, Nizk.System.patched, a, b,
        Option.elim_none, Nizk.own_call, fixed_call, PMF.pure_bind, List.nil_append]
      exact ih (g (.inr z)) (c' _) (⟨z, g (.inr z)⟩ :: l) q fun a ha l' j => h a ha l' fun u => by rw [j, List.flatMap_cons, e]; rfl
theorem left_sim (p : Prog G RG α) (s : F.Sim Γ) : (F.up (left p)).serve (F.sim Γ T) s = (·, s) <$> left p := by
  rw [up, left, via_via, serve_via]; simpa [sim] using serve_still (fun c => call (R := Two RG V) (Sum.inl c)) p s
end Vrf.Symmetric.Frame
