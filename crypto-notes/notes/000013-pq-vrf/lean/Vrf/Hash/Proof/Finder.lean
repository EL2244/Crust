import Vrf.Hash.Statement.Finder
import Vrf.Hash.Proof.Schemes
import Vrf.Hash.Proof.Cost
import Common.Tools.Law
import Common.Tools.Prog
import Common.Tools.Same
import Quantum.Lift.Proof.Serve
import Quantum.Lift.Proof.Mixture
import Quantum.Textbook.Main
import Quantum.Hybrid.Main
/-! From bounds at each fixed hash to tabled environments, and from named collisions to numbers. -/
noncomputable section
namespace Vrf.Hash
open Classical Common Vrf.Core MeasureTheory
open Quantum hiding mean mean_bind mean_map mean_mul mean_mono
open scoped ENNReal
variable {X P Q G α β : Type} {R : Q → Type} {RG : G → Type}

theorem lawWith_still {σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} (hs : Still All h) (s : σ) :
    ∃ g : (x : Q) → R x, ∀ (α : Type) (p : Prog Q R α), lawWith h p s = (fixed g p).map (·, s) := by
  choose g hg using fun x => hs x s rfl
  refine ⟨g, fun α p => ?_⟩
  induction p with
  | ret a => simp [lawWith, fixed, PMF.pure_map]
  | draw p k ih => simp [lawWith, fixed, ih, PMF.map_bind]
  | ask x k ih => simp [lawWith, fixed, hg, ih]
/-- A bound on means at each fixed hash holds in each tabled environment. -/
theorem tabled_mean {E : Env Q R} (hE : Tabled E All) {p : Prog Q R α} {p' : Prog Q R β} {φ : α → ℝ≥0∞} {φ' : β → ℝ≥0∞}
    (h : ∀ g, mean (fixed g p) φ ≤ mean (fixed g p') φ') : mean (E.law p) φ ≤ mean (E.law p') φ' := by
  obtain ⟨M⟩ := hE
  unfold Common.mean
  rw [M.mean, M.mean]
  refine lintegral_mono fun ω => ?_
  show Common.mean _ φ ≤ Common.mean _ φ'
  simp only [Env.law, mean_bind, mean_map]
  refine mean_mono _ fun s _ => ?_
  obtain ⟨g, hg⟩ := lawWith_still (M.still ω) s
  simpa only [hg, mean_map] using h g
theorem tabled_le {E : Env Q R} (hE : Tabled E All) {p p' : Prog Q R Prop}
    (h : ∀ g, fixed g p True ≤ fixed g p' True) : E.Pr p ≤ E.Pr p' := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, ← mean_ind_true]
  exact tabled_mean hE fun g => by simpa only [mean_ind_true] using h g
theorem tabled_zero {E : Env Q R} (hE : Tabled E All) {p : Prog Q R Prop} (h : ∀ g, fixed g p True = 0) : E.Pr p = 0 := by
  refine le_antisymm ((tabled_le hE (p' := pure False) fun g => (h g).le.trans zero_le).trans (le_of_eq ?_)) (E.pr_nonneg _)
  simp [Env.Pr, Env.law_pure, PMF.pure_apply]
/-- A union bound at each fixed hash holds in each tabled environment. -/
theorem tabled_le₂ {E : Env Q R} (hE : Tabled E All) {p p₁ p₂ : Prog Q R Prop}
    (h : ∀ g, fixed g p True ≤ fixed g p₁ True + fixed g p₂ True) : E.Pr p ≤ E.Pr p₁ + E.Pr p₂ := by
  let b : Prog Q R Prop := .draw (unif Bool) fun c => if c then p₁ else p₂
  have hb (l : Bool → PMF Prop) : mean ((unif Bool).bind l) (fun a => 2 * ind a) = l true True + l false True := by
    rw [mean_mul, mean_bind, mean_unif]
    simp only [mean_ind_true, Fintype.univ_bool, Fintype.card_bool]
    rw [Finset.sum_pair (by decide), Nat.cast_ofNat, ENNReal.mul_div_cancel (by simp) (by simp)]
  have := tabled_mean hE (p := p) (p' := b) (φ := ind) (φ' := fun a => 2 * ind a) fun g => by
    rw [mean_ind_true]; exact (h g).trans (hb fun c => fixed g (if c then p₁ else p₂)).ge
  rw [mean_ind_true, show E.law b = _ from E.law_sample_seq (unif Bool) _, hb] at this
  exact toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) this
theorem tabled_rom (X : Type) : Tabled (rom X) All := Lifting.tabled_random ..
/-- Verdicts on one draw. -/
theorem bind_true_le (l : PMF α) {f f' : α → PMF Prop} (h : ∀ a ∈ l.support, f a True ≤ f' a True) :
    l.bind f True ≤ l.bind f' True := by
  rw [← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  exact mean_mono _ fun a ha => by simpa only [mean_ind_true] using h a ha
theorem pure_true_le {a b : Prop} (h : a → b) : PMF.pure a True ≤ PMF.pure b True := by
  rw [← mean_ind_true, ← mean_ind_true, mean_pure, mean_pure]; exact ind_mono h

/-! ## Logs -/
/-- At a fixed oracle, the logged program appends the log of the plain function. -/
def Sim.logged (P : Type) {V : X → Type} (g : (x : X) → V x) : Sim (StateT (List P) (Prog X V)) (Log P) where
  rel p u := ∀ l, Common.fixed g (p l) = .pure (u.1, l ++ u.2)
  pure _ l := by simp; rfl
  bind := fun {_ _ p u f _} h k l => by
    show Common.fixed g (p l >>= fun r => f r.1 r.2) = _
    rw [fixed_bind, h, PMF.pure_bind, k]; simp
theorem sim_logged (e : P ↪ X) (g : X → Node) (x : P) : (Sim.logged P g).rel (logged e x) (noted (fun p => g (e p)) x) :=
  fun _ => rfl
theorem sim_oracle (e : P ↪ X) (g : X → Node) (x : P) : (Sim.fixed g).rel (oracle e x) (g (e x) : Id Node) := rfl
theorem cost_logged (e : P ↪ X) (x : P) : (Cost.state (List P) (Nodes X) All).le (logged e x) 1 :=
  fun _ => Law.calls_map.2 (calls_call ..)
theorem fixed_compare {g : X → Node} {u v : StateT (List P) (Prog X (Nodes X)) α} {u' v' : Log P α} (d : P)
    (hu : (Sim.logged P g).rel u u') (hv : (Sim.logged P g).rel v v') :
    fixed g (compare u v d) = .pure ((lastDiff u'.2 v'.2).getD (d, d)) := by
  simp only [compare, fixed_bind, hu [], hv [], PMF.pure_bind, List.nil_append]; rfl
theorem calls_compare {u v : StateT (List P) (Prog X (Nodes X)) α} {a b} (d : P)
    (hu : (Cost.state _ _ All).le u a) (hv : (Cost.state _ _ All).le v b) : Law.Calls All (compare u v d) (a + b) :=
  calls_seq (hu _) fun _ => (Cost.calls _ All).bind_pure (hv _)
theorem run_finally (last : α → Prog X (Nodes X) β) (A) : (finally' last).run A () = A () >>= last := by
  show (A ()).serve (fun x s => (·, s) <$> call x) () >>= (fun r => last r.1) = _
  rw [Lifting.serve_pass, bind_map_left]
/-- The test of a collision at a fixed hash. -/
theorem fixed_collision (e : P ↪ X) (g : X → Node) (B : Prog X (Nodes X) (P × P)) :
    fixed g (do let (x, x') ← B; pure (x ≠ x' ∧ (← oracle e x) = (← oracle e x'))) =
      (fixed g B).bind fun u => .pure (Collides (fun p => g (e p)) u) := by
  rw [fixed_bind]; rfl

/-! ## Counts -/
theorem adds_of {c : Code Unit R α Unit RG β} {o : Q → Bool} {o' : G → Bool} {n : ℕ} (pw : Law.Pointwise o o' 1 c.host)
    (msg : ∀ x s, ¬ o x → Law.Calls o' (c.host x s) 0) (first : Law.Calls o' (c.first ()) 0)
    (last : ∀ a s, Law.Calls o' (c.last a s) n) : Adds c o o' n := by
  have step (x s) : Law.Calls o' (c.host x s) (o x).toNat := by
    by_cases hx : o x
    · obtain ⟨f, hf, e⟩ := pw x s hx
      rw [e, hx]; exact Law.calls_map.2 hf.calls
    · simpa [hx] using msg x s hx
  refine ⟨fun A q h => ?_, fun A q d k h => ⟨⟨h.1, fun _ => ?_⟩, same_of_alike ?_⟩⟩
  · have (p : Prog Q R α) : ∀ s q, Law.Calls o p q → Law.Calls o' (p.serve c.host s >>= fun r => c.last r.1 r.2) (q + n) := by
      induction p with
      | ret a => exact fun s q _ => Law.calls_mono (last a s) (by omega)
      | draw p k ih => exact fun s q h b hb => ih b s q (h b hb)
      | ask x k ih =>
        intro s q h
        have := calls_seq (step x s) fun r => ih r.1 r.2 _ (h.2 r.1)
        rw [← LawfulMonad.bind_assoc] at this
        exact Law.calls_mono this (by have := h.1; omega)
    exact Law.calls_mono (calls_seq first fun y => this (A ()) y.2 q h) (by omega)
  · have {t : Tree A.S Q R α} : ∀ s q d k, t.Caps o (Law.Plain o · 1) q d k →
        (t.serve c.host c.last s).Caps o' (Law.Plain o' · 1) q d (k + n) := by
      induction t with
      | ret a => exact fun s q d k _ => caps_after.2 (Law.spends_of_calls (last a s) (by omega) fun _ _ _ => trivial)
      | draw p f ih => exact fun s q d k h b hb => ih b s q d k (h b hb)
      | ask x f ih =>
        intro s q d k h
        exact caps_after.2 (Law.spends_of_calls (step x s) (by have := h.1; omega) fun r m hm =>
          (ih r.1 r.2 q d _ (h.2 r.1)).mono (fun _ u => u) le_rfl le_rfl (by have := h.1; omega))
      | act m op f ih => exact fun s q d k h => ⟨h.1, fun i => ih i s q d k (h.2 i)⟩
      | layer l f t ih => exact fun s q d k h => ⟨fun x => plain_served pw (h.1 x) s, h.2.1, h.2.2.1, ih s _ _ k h.2.2.2⟩
    exact caps_after.2 (Law.spends_of_calls first (Nat.zero_le _) fun y m hm =>
      (this y.2 q d k (h.2 y.1)).mono (fun _ u => u) le_rfl le_rfl hm)
  · refine (congrArg (Alike _) (shadow_after (c.first ()) _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve c.last (h.2 y.1) (fun f v => stays_plain pw v) _ _
theorem plain_call (o : Q → Bool) {x : Q} (h : o x) : Law.Plain o (call x : Prog Q R _) 1 := ⟨h, Nat.one_pos, fun _ => trivial⟩
theorem adds_finally {last : α → Prog X (Nodes X) β} {n : ℕ} (h : ∀ a, Law.Calls All (last a) n) :
    Adds (finally' last) All All n :=
  adds_of (fun x _ _ => ⟨call x, plain_call _ rfl, rfl⟩) (fun _ _ h => absurd rfl h) trivial fun a _ => h a

/-! ## Numbers -/
theorem card_str (n : ℕ) : (Fintype.card (Str n) : ℝ) = 2 ^ (8 * n) := by simp [pow_mul]; norm_num
theorem collision_rom (e : P ↪ X) (B : Prog X (Nodes X) (P × P)) :
    collision (rom X) (oracle e) B = Textbook.collision (Prod.map e e <$> B) := by
  unfold collision Textbook.collision Textbook.pr Textbook.random rom Env.Pr
  rw [Env.law_random, bind_map_left, ← mean_ind, ← mean_ind_true]
  congr 4; funext u
  simp [oracle]
/-- A game that a counted reduction turns into collisions is rarely won against a random oracle. -/
theorem rare_of (e : P ↪ X) {win : (Unit → Prog Q R α) → ℝ} {c : Code Unit R α Unit (Nodes X) (P × P)} {o n}
    (h : ∀ A, win A ≤ collision (rom X) (oracle e) (c.run A ())) (a : Adds c o All n) : Rare win o (n + 2) := by
  have hc := Textbook.main.2.2.2.2.2.1 X Node
  have hM : (Fintype.card Node : ℝ) = 2 ^ 256 := card_str 32
  refine ⟨fun A q hq => (h A).trans ?_, fun A q d k hq => (h _).trans ?_⟩
  · rw [collision_rom]
    refine (hc.2 _ _ (Law.calls_map.2 (a.1 A q hq))).trans (le_of_eq ?_)
    rw [hM, birthday]; push_cast; ring
  · obtain ⟨u, same⟩ := a.2 A q d k hq
    obtain ⟨u', same'⟩ := Lifting.around_meets (A.inside c) (fun _ : Unit => pure ((), ()))
      (fun (w : P × P) (_ : Unit) => pure (Prod.map e e w)) (n₁ := 0) (n₂ := 0) u (fun _ => trivial) fun _ _ => trivial
    have key : collision (rom X) (oracle e) (c.run A.shadow ()) = Textbook.collision (((A.inside c).around
        (fun _ : Unit => pure ((), ())) fun (w : P × P) (_ : Unit) => pure (Prod.map e e w)).shadow ()) := by
      rw [collision_rom]
      unfold Textbook.collision Textbook.random
      rw [(((Prog.Same.map same (Prod.map e e)).trans (same' ())).left _).lazy_eq]
    rw [key, cubic, ← min_div_div_right (by positivity), ← hM]
    have := hc.1 _ q d _ u'
    have t := (Hybrid.main.2.2.1 X Node _ q d _ u').1
    push_cast at *
    simp only [zero_add, add_zero, add_assoc] at *
    exact le_min this t
end Vrf.Hash
