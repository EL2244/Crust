import Vrf.Vole.AesHide.Proof.Games
import Vrf.Vole.AesHide.Proof.Pads
/-! # The uniform strings may be drawn last -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype
open scoped ENNReal
attribute [local irreducible] List.finRange

theorem mean_defer {Q α σ τ : Type} {R : Q → Type} {h' : (x : Q) → σ → PMF (R x × σ)} {h : (x : Q) → τ → PMF (R x × τ)}
    (κ : τ → PMF σ) (step : ∀ x t φ, mean (κ t) (fun s => mean (h' x s) φ) = mean (h x t) fun r => mean (κ r.2) fun s => φ (r.1, s))
    (p : Prog Q R α) (t φ) :
    mean (κ t) (fun s => mean (lawWith h' p s) φ) = mean (lawWith h p t) fun r => mean (κ r.2) fun s => φ (r.1, s) := by
  induction p generalizing t with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b t
  | ask x k ih => simp only [lawWith, mean_bind]; rw [step]; exact mean_congr _ fun r _ => ih r.1 r.2
section Light
variable {G Z S W Pf K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V Pf K) (E : Env G RG)
  (g : (z : Z) → V z)
/-- The simulated world with what is read at the end. -/
def light : (c : Ask G Z S W) → List (S × W) × Γ.σ × Log V × E.σ → PMF (c.Reply RG V Pf × List (S × W) × Γ.σ × Log V × E.σ)
  | .other x, u => (E.answer x u.2.2.2).map fun r => (r.1, u.1, u.2.1, u.2.2.1, r.2)
  | .hash z, u => let v := (Γ.set u.2.1 z).getD (g z); .pure (v, u.1, u.2.1, ⟨z, v⟩ :: u.2.2.1, u.2.2.2)
  | .prove s w, u => if Γ.Admits u.1 s w then (fixed g (Γ.simulate s u.2.1)).map fun r => (r.1, (s, w) :: u.1, r.2, u.2.2)
      else .pure (none, u)
theorem light_eq (p : Asker RG V S W Pf α) (L) (T : Γ.State) (e) (φ) :
    mean (lawWith (Common.under (Common.under (outer E g) (Γ.idealHost true)) Γ.forgetHost) p (L, T, e))
      (fun r => φ (r.1, r.2.1, r.2.2.1.sim, r.2.2.1.asked, r.2.2.2)) = mean (lawWith (light Γ E g) p (L, T.sim, T.asked, e)) φ := by
  refine mean_rel (fun s u => u = (s.1, s.2.1.sim, s.2.1.asked, s.2.2)) ?_ p rfl (by rintro a s _ rfl; rfl)
  rintro (x | z | ⟨s, w⟩) ⟨L, T, e⟩ _ rfl ψ ψ' h
  · simp only [Common.under, System.forgetHost, System.idealHost, light, mean_map, mean_lawWith_map, lawWith_call, outer]
    exact mean_congr _ fun r _ => h _ _ _ rfl
  · simp only [Common.under, System.forgetHost, System.idealHost, light, mean_map, mean_lawWith_map, lawWith_call, outer_own,
      System.query, mean_pure]
    cases Γ.set T.sim z with
    | none => simp only [Math.fixed_map, Math.fixed_call, mean_map, mean_pure]; exact h _ _ _ rfl
    | some v => simp only [Math.fixed_pure, mean_pure]; exact h _ _ _ rfl
  · simp only [Common.under, System.forgetHost, light, mean_map]
    split
    · simp only [mean_lawWith_map, lawWith_call, Common.under, System.idealHost, outer_own, mean_map]
      exact mean_record g _ _ fun a _ L => h _ _ _ rfl
    · simp only [lawWith_pure, mean_pure]; exact h _ _ _ rfl
end Light
variable {P : Params} {G : Type} {RG : G → Type} (E : Env G RG) (t : ℕ) (g : (z : Z P) → V P z)
def sys₂ (P : Params) (t : ℕ) : Nizk.System (S := P.St) (W := Bits P.S.Wit) (fun s => P.R.Holds (say s)) (V P) (Proof (ops P)) Blk :=
  system₂ P t
theorem length_padLaw : ∀ n, ∀ ps ∈ (padLaw P n).support, ps.length = n
  | 0, ps, h => by obtain rfl := (PMF.mem_support_pure_iff ..).1 h; rfl
  | n + 1, ps, h => by
    obtain ⟨p, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact congrArg (· + 1) (length_padLaw n l hl)
theorem findSome_zip {α β γ δ : Type} {f : α → β → γ} {k : γ → Option δ} {k' : α → Option δ} (h : ∀ a b, k (f a b) = k' a) :
    ∀ (l : List α) (ps : List β), ps.length = l.length → (List.zipWith f l ps).findSome? k = l.findSome? k'
  | [], [], _ => rfl
  | a :: l, b :: ps, e => by
    rw [List.zipWith_cons_cons, List.findSome?_cons, List.findSome?_cons, h, findSome_zip h l ps (Nat.succ.inj e)]
theorem set_pads (z) (l) (ps : List (Pad P)) (h : ps.length = l.length) : (sys₂ P t).set (withPads l ps) z = (sys P t).set l z :=
  findSome_zip (fun a _ => by rcases a with ⟨_, _ | _⟩ <;> rfl) l ps h
theorem find_pads (s : P.St) : ∀ (l) (ps : List (Pad P)), ps.length = l.length →
    ((withPads l ps).find? fun y => decide (y.1 = s)).map (fun y => y.2.map (·.π)) =
      (l.find? fun y => decide (y.1 = s)).map fun y => y.2.map (·.π)
  | [], [], _ => rfl
  | (s', m) :: l, p :: ps, h => by
    have := find_pads s l ps (Nat.succ.inj h)
    simp only [withPads, List.zipWith_cons_cons, List.find?_cons] at this ⊢
    by_cases e : s' = s
    · simp only [e, decide_true, Option.map_some]; cases m <;> rfl
    · simp only [e, decide_false]; exact this
theorem fake_pads (parts : (ops P).Parts) (s : P.St) (φ) : mean (fixed g ((ops P).fake (padded P) (say s))) φ =
    mean (fixed g ((ops P).fake (faker P) (say s))) fun m => mean (unif (Pad P)) fun p => φ (m.map (attach p)) := by
  rw [fake_parts (faker P) parts g (say s) (sent := ()) (σ := g (.inl (.salt s))) rfl rfl,
    fake_parts (padded P) parts g (say s) (sent := ()) (σ := g (.inl (.salt s))) rfl rfl]
  refine mean_congr (faker P).plan fun p _ => ?_
  change ((faker P).found p).elim _ _ = _
  rcases (faker P).found p with _ | y
  · exact (mean_const ..).symm
  refine mean_congr ((faker P).opening y.2) fun o _ => mean_congr _ fun d _ => ?_
  simp only [tail, Math.fixed_seq, mean_bind]
  refine mean_congr _ fun sd _ => ?_
  rcases sd with _ | sd
  · simp only [Math.fixed_pure, mean_pure]; exact (mean_const ..).symm
  simp only [padded, Math.fixed_seq, mean_bind, Math.fixed_pure, mean_pure, Math.fixed_sample]
  refine (mean_bind ..).trans (mean_congr _ fun v _ => (mean_bind ..).trans ((mean_bind ..).trans (mean_congr _ fun a _ => ?_)))
  exact (mean_bind ..).trans (mean_congr _ fun p _ => (mean_pure ..).trans (mean_pure ..))
theorem ideal_eq₂ (parts : (ops P).Parts) (B : Adv P RG Prop) (e : E.σ) :
    mean (lawWith (outer E g) (Prod.fst <$> (system₂ P t).ideal true ((system₂ P t).orGuessed (wary B))) e) (fun r => ind r.1) =
      mean (run g (B.serve (step E t) (start e)) []) fun r => mean (padLaw P r.1.2.made.length) fun ps =>
        ind (r.1.1 ∨ r.1.2.b.stale ∨ r.1.2.Guessed₂ t ps) := by
  change mean (lawWith (outer E g) (Prod.fst <$> (sys₂ P t).ideal true ((sys₂ P t).orGuessed (wary B))) e) _ = _
  rw [mean_lawWith_map, System.ideal, mean_lawWith_serve, System.orGuessed, mean_lawWith_seq, System.forget, mean_lawWith_serve]
  let φ (r : Prop × List (P.St × Bits P.S.Wit) × (sys₂ P t).σ × Log (V P) × E.σ) :=
    ind (r.1 ∨ ∃ x ∈ r.2.1, (x.1, P.S.cut x.2) ∈ r.2.2.2.1.flatMap ((sys₂ P t).guess r.2.2.1))
  let κ (u : List (P.St × Bits P.S.Wit) × (sys P t).σ × Log (V P) × E.σ) : PMF (_ × (sys₂ P t).σ × _) :=
    (padLaw P u.2.1.length).map fun ps => (u.1, withPads u.2.1 ps, u.2.2)
  refine Eq.trans (mean_congr _ fun r _ => ?_) ((light_eq (sys₂ P t) E g (wary B) [] _ e φ).trans ?_)
  · simp only [mean_lawWith_call_seq, Common.under, System.idealHost, lawWith_pure, mean_map, mean_pure]; rfl
  have d := mean_defer (h' := light (sys₂ P t) E g) (h := light (sys P t) E g) κ ?_ (wary B) ([], [], [], e) φ
  · have d' : mean (κ ([], [], [], e)) (fun s => mean (lawWith (light (sys₂ P t) E g) (wary B) s) φ) =
        mean (lawWith (light (sys₂ P t) E g) (wary B) ([], [], [], e)) φ := (mean_map ..).trans (mean_pure ..)
    refine d'.symm.trans (d.trans ?_)
    refine (light_eq (sys P t) E g (wary B) [] ⟨[], [], [], [], False, False⟩ e _).symm.trans ?_
    refine (mean_congr _ fun r _ => mean_map ..).trans ((ideal_run E t g parts B e fun a L l A =>
      mean (padLaw P l.length) fun ps => φ (a, L, withPads l ps, A, e)).trans (mean_congr _ fun r _ => ?_))
    rw [State.sim, List.length_map]
    exact mean_congr _ fun ps _ => by rw [← or_assoc]; rfl
  rintro (x | z | ⟨s, w⟩) ⟨L, l, A, e⟩ ψ
  · simp only [κ, light, mean_map]; exact mean_comm ..
  · simp only [κ, light, mean_map, mean_pure]
    exact mean_congr _ fun ps hp => by rw [set_pads t z l ps (length_padLaw _ ps hp)]
  simp only [κ, light, mean_map]
  by_cases ad : (sys P t).Admits L s w
  swap
  · simp only [if_neg ad, if_neg (show ¬ (sys₂ P t).Admits L s w from ad), mean_pure]
  simp only [if_pos ad, if_pos (show (sys₂ P t).Admits L s w from ad), mean_map]
  have same {β : Type} (l : List (P.St × β)) (p) (hp : ∀ y, p y = true ↔ y.1 = s) : l.find? p = l.find? fun y => decide (y.1 = s) := by
    congr 1; funext y; exact Bool.eq_iff_iff.2 ((hp _).trans (by simp))
  rcases f : l.find? (fun y => decide (y.1 = s)) with _ | y
  · have a := simulate_none (faker P) (Outer.fixed P.R (say s).2) t s l g (a := (say s).2) rfl fun p hp => (same l p hp).trans f
    refine Eq.trans (mean_congr _ (g' := fun ps => mean (fixed g ((ops P).fake (faker P) (say s))) fun m => mean (unif (Pad P)) fun p =>
      ψ ((m.map (attach p)).map (·.π), (s, w) :: L, (s, m.map (attach p)) :: withPads l ps, A, e)) fun ps hp => ?_) (Eq.trans ?_ (a _).symm)
    · refine (simulate_none (padded P) (Outer.fixed P.R (say s).2) t s _ g (a := (say s).2) rfl (fun p hp' => (same _ p hp').trans ?_) _).trans
        (fake_pads g parts s _)
      exact Option.map_eq_none_iff.1 ((find_pads s l ps (length_padLaw _ ps hp)).trans (congrArg _ f))
    · rw [mean_comm]
      refine mean_congr _ fun m _ => ?_
      rw [mean_comm]
      refine Eq.symm ((mean_bind ..).trans (mean_congr _ fun p _ => (mean_map ..).trans ?_))
      cases m <;> rfl
  · rw [show (sys P t).simulate s l = _ from simulate_some (faker P) _ t s l fun p hp => (same l p hp).trans f]
    refine Eq.trans (mean_congr _ fun ps hp => ?_) (mean_pure (y.2.map (·.π), l) fun a : _ × (sys P t).σ =>
      mean (padLaw P (List.length a.2)) fun ps => ψ (a.1, (s, w) :: L, withPads a.2 ps, A, e)).symm
    have b := (find_pads s l ps (length_padLaw _ ps hp)).trans (congrArg _ f)
    obtain ⟨y', f', e'⟩ := Option.map_eq_some_iff.1 b
    rw [show (sys₂ P t).simulate s (withPads l ps) = _ from simulate_some (padded P) _ t s _ fun p hp => (same _ p hp).trans f', e']
    exact mean_pure ..
end Vrf.Vole.Cipher
