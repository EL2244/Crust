import Vrf.Ring.Quantum.Statement.Twins
import Vrf.Ring.Quantum.Proof.HonestForge
/-! # Framing under a root that may name two lists -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
open Quantum (Tabled)
open scoped ENNReal
section Lives
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
/-- Each result that can occur passes P. -/
def Lives (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a | .draw p k => ∀ b ∈ p.support, Lives P (k b) | .ask _ k => ∀ v, Lives P (k v)
theorem Lives.after {f : β → Prog Q R α} (h : ∀ b, Lives P (f b)) (p : Prog Q R β) : Lives P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem Lives.map {P' : β → Prop} {f : α → β} {p : Prog Q R α} (h : Lives P p) (e : ∀ a, P a → P' (f a)) : Lives P' (f <$> p) := by
  induction p with
  | ret a => exact e a h
  | draw d k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact fun v => ih v (h v)
theorem Lives.mono {P' : α → Prop} {p : Prog Q R α} (h : Lives P p) (e : ∀ a, P a → P' a) : Lives P' p := by
  simpa using h.map (f := id) e
theorem Lives.serve {p : Prog Q R α} (h : Lives P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : Lives (P ·.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw d f ih => exact fun b m => ih b (h b m) s
  | ask x f ih => exact Lives.after (fun r => ih r.1 (h _) r.2) (k x s)
theorem Lives.via {p : Prog Q R α} (h : Lives P p) (k : (x : Q) → Prog Q' R' (R x)) : Lives P (p.via k) := by
  induction p with
  | ret a => exact h
  | draw d f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact Lives.after (fun r => ih r (h _)) (k x)
theorem Lives.law {p : Prog Q R α} (h : Lives P p) (E : Env Q R) : ∀ a ∈ (E.law p).support, P a := fun a m => by
  obtain ⟨s, -, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, m'', rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  clear m m'
  induction p generalizing s with
  | ret a => rw [(PMF.mem_support_pure_iff ..).1 m'']; exact h
  | draw d f ih => obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m''; exact ih b (h b hb) s m
  | ask x f ih => obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m''; exact ih _ (h _) _ m
theorem serve_kept (r : σ → (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s) :
    p.serve (fun c s => (·, s) <$> r s c) s = (·, s) <$> p.via (r s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ d f ih => exact congrArg (Prog.draw d) (funext ih)
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, via_bind, via_call, _root_.map_bind, ih]
theorem Rep.le₃ {x x' x'' : Env Q R → ℝ} (r : Rep x) (r' : Rep x') (r'' : Rep x'') {c : ℝ}
    (h : ∀ g, x (.fixed g) ≤ x' (.fixed g) + x'' (.fixed g) + c) {E} (hE : Tabled E all) : x E ≤ x' E + x'' E + c := by
  obtain ⟨p, e⟩ := r; obtain ⟨p', e'⟩ := r'; obtain ⟨p'', e''⟩ := r''
  have := (Math.steady_of_tabled hE).three (p₁ := p) (p₂ := p') (p₃ := p'') (a₁ := 1) (a₂ := -1) (a₃ := -1) (c := c) fun g => by
    have := h g; rw [e, e', e''] at this; linarith
  rw [e, e', e'']; linarith
end Lives
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed) [Fintype K] [Nonempty K]
theorem noting_lives {p : Prog _ (L.Reply (Y := Y) (U := U)) α} {n} (h : Law.Calls (!Sum.isLeft ·) p n) (l) :
    Lives (·.2.length ≤ l.length + n) (p.serve L.noting l) := by
  induction p generalizing l n with
  | ret a => exact Nat.le_add_right ..
  | draw d k ih => exact fun b m => ih b (h b m) l
  | ask x k ih =>
    have a := h.1
    rcases x with x | x | x | p
    · exact fun v => ih v (h.2 v) l
    case inr.peek => exact p.elim
    · exact fun v => (ih v (h.2 v) (⟨.output x, v⟩ :: l)).mono fun r e => by simp at a e ⊢; omega
    · exact fun v => (ih v (h.2 v) (⟨.act x, v⟩ :: l)).mono fun r e => by simp at a e ⊢; omega
/-- Another list, on which a member was asked to prove, has the root of the claim's list. -/
def Twins (ω : W.Ω) (r : List V × List (List V)) : Prop :=
  ∃ l ∈ r.2, l ≠ r.1 ∧ ∃ g ∈ L.ring r.1, ∃ g' ∈ L.ring l, (S.T.root g).val ω = (S.T.root g').val ω
def proved (l : Log L Y U) : List (List V) := (Core.System.acts l).filterMap fun | (.prove _ l .., _) => some l | _ => none
variable (T : S.Told) (g : (z : S.Z) → S.RZ z) [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
theorem twins_eq (hT : T.Lifts) (A : L.Player Y U (Fin U × X × (L.vrf Y).Claim)) :
    L.twinsBy (Core.beside (.fixed g) (outerHash X V Y)) (L.twinQ T A) = across W fun ω H => mean (unif (Fin U × Option X → V)) fun f =>
      mean (story L T g ω f H (A fun i => f (i, none))) fun r => ind (Twins L ω (r.1.2.2.1, proved L r.2.1)) := by
  rw [Listed.twinsBy, by_pr]; congr 1; funext ω H
  rw [Math.fixed_map, mean_map, Listed.twinQ, Math.fixed_seq, Math.fixed_sample, mean_bind]
  refine congrArg _ (funext fun f => ?_)
  rw [mean_telling, plays_eq]
  refine ((teller_ideal g L T ω H hT f).law (L.lists A) (T.start, []) _).trans ?_
  rw [Listed.lists, mean_lawWith_map, mean_lawWith_serve]
  refine congrArg _ (funext fun r => congrArg (fun l => ind (Twins L ω (_, l))) (congrArg (List.filterMap · _) (funext fun x => ?_)))
  rcases x with ⟨_ | _, _⟩ <;> rfl
theorem frame_root (hT : T.Lifts) (c) (A : L.Player Y U _) {q d h n} (hq : ∀ pk, Counted Sum.isLeft onOut 1 q d h (A pk))
    (hn : Sends Sum.isLeft A n) {E₀} (hE : Tabled E₀ all) :
    tellIdeal (Core.beside E₀ (outerHash X V Y)) (L.teller T (L.framing A)) ≤ T.lies (outerHash X V Y) E₀ (L.forger c (·.2.2) A) +
      L.twinsBy (Core.beside E₀ (outerHash X V Y)) (L.twinQ T A) +
      (Core.work q d (h + n + 1) ^ 2 / Fintype.card Y + (n + 1) * (Fintype.card K + U) / Fintype.card V) := by
  refine (rep_by _ _).le₃ (rep_wide _ _) (rep_by _ _) (fun g => ?_) hE
  refine (tellIdeal_eq g L T _ hT).trans_le (le_trans ?_ (add_le_add (add_le_add (lies_eq L T g hT c _ A).ge (twins_eq L T g hT A).ge) le_rfl))
  have fin {φ : W.Ω → (X × V → Y) → ℝ≥0∞} (one : ∀ ω H, φ ω H ≤ 1) : (mean W.μ fun ω => mean (unif (X × V → Y)) (φ ω)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ (one _)
  have f1 := fin (φ := fun ω H => mean (unif (Fin U × Option X → V)) fun f => mean (story L T g ω f H (A fun i => f (i, none))) fun r =>
    (L.sub r.1.2.2).elim (lie T g ω r.2.2.2.2 c.1 c.2) fun u => lie T g ω r.2.2.2.2 (stm ω u) u.π)
    fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => lie_le_one ..
  have f2 := fin (φ := fun ω H => mean (unif (Fin U × Option X → V)) fun f => mean (story L T g ω f H (A fun i => f (i, none))) fun r =>
    ind (Twins L ω (r.1.2.2.1, proved L r.2.1))) fun _ _ => mean_le_one _ fun _ => mean_ind_le_one ..
  simp only [across]
  rw [← ENNReal.toReal_add f1 f2]
  refine toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨f1, f2⟩) (by positivity) ?_
  rw [← mean_add, ← mean_add_const]
  refine mean_mono _ fun ω _ => ?_
  let pt (f : Fin U × Option X → V) (a : Fin U × X × (L.vrf Y).Claim) : (X × V) × X × V :=
    ((L.sub a.2.2).elim (a.2.1, f (a.1, some a.2.1)) fun u => (u.x, u.v), a.2.1, f (a.1, some a.2.1))
  let run (H : X × V → Y) (f : Fin U × Option X → V) := lawWith (plain L (idealP g T ω) ω f H) (A fun i => f (i, none)) ([], [], T.start, [])
  have a : mean (unif (X × V → Y)) (fun H => mean (unif (Fin U × Option X → V)) fun f => mean (run H f) fun r =>
      ind ((pt f r.1).1 ≠ (pt f r.1).2 ∧ H (pt f r.1).1 = H (pt f r.1).2)) ≤ .ofReal (Core.work q d (h + n + 1) ^ 2 / Fintype.card Y) :=
    (mean_comm ..).trans_le (mean_le _ fun f _ => outer_collision L _ ω _ f _ (pt f) (hq _) (hn _))
  have b : mean (unif (X × V → Y)) (fun H => mean (unif (Fin U × Option X → V)) fun f => mean (run H f) fun r =>
      ind (f (r.1.1, some r.1.2.1) ∈ rare (S := S) ω (r.1.1, r.1.2.1) fun e => f (e.1, some e.2))) ≤ _ :=
    mean_le _ fun H _ => rare_table L T g ω H A (fun a => (a.1, a.2.1)) hn
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add a b))
  simp only [← mean_add, run, story_abs]
  refine mean_mono _ fun H _ => mean_mono _ fun f _ => ?_
  rw [yes, Listed.framing, mean_lawWith_seq, mean_lawWith_serve]
  refine mean_mono _ fun r hr => ?_
  have served := story_served L T g ω f H _ r hr
  obtain ⟨⟨i, x, cl⟩, log, s⟩ := r
  simp only [mean_lawWith_seq, law_up, mean_map, lawWith_call]
  erw [check_law]
  simp only [plain, model, mean_pure, lawWith_pure, pt]
  rcases e : L.sub cl with _ | u
  · simp [ind]
  obtain ⟨e₁, e₂, e₃⟩ := sub_eq L e
  simp only [Option.elim, mean_map, lie, ← mean_add_const]
  refine mean_mono _ fun ok _ => le_trans (ind_mono fun ⟨a, b, _, new⟩ => ?_) ((ind_or_le ..).trans (add_le_add (ind_or_le ..) (ind_or_le ..)))
  have ok' : ok = true := by by_contra n; simp [n] at a
  rw [if_pos ok'] at b
  by_cases same : (u.x, u.v) = (x, f (i, some x))
  swap; · exact .inr (.inl ⟨same, Option.some.inj b⟩)
  obtain ⟨rfl, hv⟩ := Prod.mk.inj same
  by_cases w : ∃ w, S.rel (stm ω u, (S.inst (stm ω u)).val ω) w
  · obtain ⟨w, hw⟩ := w
    exact .inr (.inr (.inl ⟨_, (S.sound ω _ w hw).2.trans hv⟩))
  by_cases m : stm ω u ∈ (s.2.2.2.map (·.2.1)).reverse
  swap; · exact .inl (.inl ⟨ok', m, w⟩)
  obtain ⟨y, hy, s⟩ := List.mem_map.1 (List.mem_reverse.1 m)
  obtain ⟨l, g', h1, h2, h3, h4⟩ := served y hy
  rw [s] at h1 h3 h4
  by_cases one : l = cl.1
  swap; · exact .inl (.inr ⟨l, List.mem_filterMap.2 ⟨_, h1, rfl⟩, one, _, e₁, _, h2, h3⟩)
  subst one
  refine .inr (.inr (.inr ⟨y.1, fun e => new e₂ () ?_, h4.symm.trans hv⟩))
  rw [← e₂, ← e₃, ← show y.1 = i from e]; exact h1
end Vrf.Ring.QHonest
namespace Vrf.Ring
open Common Classical Vrf.Qrom Scheme QHonest
theorem qFrameRoot : QFrameRoot := by
  intro W K X M V Y _ _ _ _ _ _ _ S L T E₀ U c A q d h n hT hE hn
  have short (pk) : Lives (·.2.length ≤ n) (L.lists A pk) := (noting_lives L (hn pk) []).map fun r e =>
    (List.length_filterMap_le ..).trans ((List.length_filterMap_le ..).trans (by simpa using e))
  refine ⟨fun hq => ?_, Lives.law (.after (fun f => .via (.after (fun u => .after (fun pk => .map ((short pk).serve _ _) fun _ => id) _) _) _) _),
    fun o f i w r t plain C path pl => ?_⟩
  · have a := (abs_le.1 (two_errors L T (L.framing A) hT hE)).2
    have b := frame_root L T hT c A hq hn hE
    rw [frames_eq]; unfold Scheme.side; linarith
  · have one : Played Sum.isLeft (onBase o) 1 q d (h + 0) (L.lists A) := noted_played L (fun _ => rfl) pl fun _ _ => trivial
    have two (pk) : Law.Calls (!Sum.isLeft ·) (L.lists A pk) (n + 0) := Law.calls_map.2 (Law.calls_mono (calls_serve (noting_calls L _) (hn pk) _) (by omega))
    have := Pays.counted (B := T.telling U Y) (v₀ := 0) (v := 0) (e := 0) (c := i) (w := r + t + i) ⟨C.root, path, trivial,
      fun _ _ => Hop.calls_call _ le_rfl, fun _ _ => Hop.calls_call _ le_rfl, fun _ _ _ => Hop.calls_call _ le_rfl, fun _ _ => Hop.calls_call _ le_rfl,
      teller_prove_calls T (fun _ => rfl) (fun _ => rfl) C.inst⟩ one (fun u x => by
        have := teller_reads (U := U) (Y := Y) T hT plain C.wit u x
        rcases x with c | c <;> exact this) two fun x => by split <;> simp
    have ne : ∀ c, Nonempty (S.Tells U Y c) := fun
      | .inl (.inl z) => ⟨W.g W.μ.support_nonempty.some z⟩ | .inl (.inr (.inl z)) => ⟨(S.ν z).support_nonempty.some⟩
      | .inl (.inr (.inr _)) => ‹Nonempty Y› | .inr (.inl _) => ‹Nonempty V› | .inr (.inr _) => ⟨false⟩
    let r (f : Fin U × Option X → V) : (c : _) → Prog _ (Two W.R (S.Sides Y)) (S.Tells U Y c)
      | .inl z => call z | .inr (.inl p) => pure (f p) | .inr (.inr _) => pure false
    have := around Unit Unit _ _ _ _ _ _ (fun _ => L.plays (T.telling U Y) (L.lists A)) ⟨_, fun _ => ((), ·) <$> sample (unif _),
      fun c f => (·, f) <$> r f c, fun a _ => pure a⟩ _ _ all (Sum.elim o fun _ => false) _ q d _ 1 0 (0 * 0) 0
      ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ this) (fun
        | .inl (.inl z), f, _ => ⟨_, reads_call rfl (by show (o z).toNat ≤ if o z then _ else _; cases o z <;> simp), rfl⟩
        | .inl (.inr z), f, _ => ⟨_, reads_call rfl (Nat.zero_le _), rfl⟩
        | .inr (.inr p), f, _ => ⟨pure false, trivial, rfl⟩)
      (fun _ _ _ => own_of (m := fun _ => false) (c := 0) (by
        rintro (_ | _ | _) f c
        exacts [(c rfl).elim, trivial, (c rfl).elim]) (QHonest.calls_none _) _) fun _ _ => trivial
    refine ((((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()).mono (by omega) le_rfl le_rfl (by rw [mul_comm n]; simp)).same (.of_eq ?_)
    simp only [Listed.twinQ, Quantum.Code.run, bind_map_left, serve_still, bind_pure]
    refine bind_congr fun f => ?_
    rw [serve_kept r, bind_map_left, bind_pure, telling]
    congr 1; funext c
    rcases c with _ | _ | _ <;> rfl
end Vrf.Ring
