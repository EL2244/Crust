import Vrf.Ring.Quantum.Statement.Games
import Vrf.Ring.Cipher.Statement.Suite
import Vrf.Vole.Quantum.Proof.Ideal
import Vrf.Vole.CipherSound.Proof.World
import Vrf.Core.Proof.Tables
/-! # The worlds of the soundness games, in one form -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Cipher Vrf.Nizk
open Quantum (Tabled)
open scoped ENNReal
variable {Q Q' Q'' G α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {RG : G → Type}

/-- The oracles E are those that r computes from N. -/
def Made (E : Env Q R) (N : Env Q' R') (r : (x : Q) → Prog Q' R' (R x)) : Prop :=
  ∀ p : Prog Q R Prop, E.law p True = N.law (p.via r) True
theorem Made.trans {E : Env Q R} {N : Env Q' R'} {O : Env Q'' R''} {r r'} (h : Made E N r) (h' : Made N O r') :
    Made E O fun x => (r x).via r' := fun p => by rw [h, h', via_via]
theorem Made.of_eq {E : Env Q R} {N : Env Q' R'} {r r'} (h : Made E N r) (e : ∀ x, r x = r' x) : Made E N r' := funext e ▸ h
theorem drawn_left {σ} (H : (x : G) → σ → PMF (RG x × σ)) (p : Prog Q R α) (k : α → Prog (Q ⊕ G) (Two R RG) β) (s) :
    drawn H (Core.left p >>= k) s = p >>= fun a => drawn H (k a) s := by
  induction p with
  | ret => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact congrArg _ (funext ih)
theorem drawn_lift {σ} (H : (x : G) → σ → PMF (RG x × σ)) (r : (x : Q) → Prog Q' R' (R x)) (p : Prog (Q ⊕ G) (Two R RG) α) (s) :
    drawn H (p.via (lift r)) s = (drawn H p s).via r := by
  induction p generalizing s with
  | ret => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask z f ih =>
    cases z with
    | inl z => exact (drawn_left H (r z) _ s).trans (congrArg (r z).bind (funext fun v => ih v s))
    | inr z => exact congrArg _ (funext fun v => ih _ _)
theorem Made.left {E₀ : Env Q R} {N : Env Q' R'} {r} (h : Made E₀ N r) (E : Env G RG) :
    Made (Core.beside E₀ E) (Core.beside N E) (lift r) := fun p => by
  rw [law_drawn, law_drawn, h, funext (drawn_lift E.answer r p)]; rfl
theorem made_swap (E : Env G RG) (E₀ : Env Q R) : Made (Core.beside E E₀) (Core.beside E₀ E) swap := fun p => by rw [law_swap]
/-- A table beside any two worlds is drawn first. -/
theorem law_first {U} (μ : PMF U) (t : U → Table R) (E₁ : Env Q' R') (E : Env G RG) (p : Prog _ (Two (Two R R') RG) α) :
    (Core.beside (Core.beside (Core.table μ t) E₁) E).law p = μ.bind fun u => (Core.beside E₁ E).law (p.via (fixIdeal t u)) := by
  have one (u T s) : (lawWith (Core.beside (Core.beside (Core.table μ t) E₁) E).answer p ((u, T), s)).map Prod.fst =
      (lawWith (Core.beside E₁ E).answer (p.via (fixIdeal t u)) (T, s)).map Prod.fst := by
    induction p generalizing T s with
    | ret a => simp only [lawWith, Prog.via, PMF.pure_map]
    | draw p k ih => simp only [lawWith, Prog.via, PMF.map_bind, ih]
    | ask x k ih =>
      let A := (Core.beside (Core.beside (Core.table μ t) E₁) E).answer
      rcases x with (z | z) | x
      · have : A (.inl (.inl z)) ((u, T), s) = .pure (t u z, (u, T), s) :=
          (congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)
        exact (congrArg (PMF.map Prod.fst) ((congrArg (PMF.bind · _) this).trans (PMF.pure_bind ..))).trans (ih _ T s)
      · have : A (.inl (.inr z)) ((u, T), s) = (E₁.answer z T).map fun r => (r.1, (u, r.2), s) := PMF.map_comp ..
        refine (congrArg (PMF.map Prod.fst) (congrArg (PMF.bind · _) this)).trans ?_
        refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans (PMF.bind_map ..)).symm))
        exact congrArg (E₁.answer z T).bind (funext fun r : R' z × E₁.σ => ih r.1 r.2 s)
      · refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans (PMF.bind_map ..)).symm))
        exact congrArg (E.answer x s).bind (funext fun r : RG x × E.σ => ih r.1 T r.2)
  refine ext_mean fun φ => ?_
  have two (u T s) := congrArg (mean · φ) (one u T s)
  simp only [Env.law, Core.beside, Core.table, Common.mean_bind, Common.mean_map] at two ⊢
  simp only [two]

/-- A further check only lowers the chance. -/
theorem drop_check {γ : Type} (N : Env Q R) (E : Env G RG) (p : Prog (Q ⊕ G) (Two R RG) α) (f : α → β) (v : β → Prog Q R Bool) (u : β → Prop)
    (t : α → Prog Q R γ) (c : α → γ → Bool) : (Core.beside N E).Pr (p >>= fun x => Core.left ((fun ok => ok = true ∧ u (f x)) <$>
      (v (f x) >>= fun ok => t x >>= fun y => pure (ok && c x y)))) ≤ cheats (Core.beside N E) (f <$> p) (fun x => Core.left (v x)) u := by
  rw [cheats, bind_map_left]
  refine pr_bind_mono _ _ fun x s => ?_
  simp only [left_map, left_bind, _root_.map_bind]
  simp only [bind_eq, lawWith_bind, Common.mean_bind]
  refine mean_mono _ fun y _ => mean_le _ fun t _ => ?_
  simpa [lawWith, pure, Prog.via, Core.left, Functor.map, Prog.bind] using ind_mono fun k => ⟨k.1.1, k.2⟩

namespace Scheme
variable {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) (r : (z : S.Z) → Prog Q R (S.RZ z)) (ω : W.Ω)
/-- The public oracles at ω, and the proof system's oracles from r. -/
def down : (c : (W.Z ⊕ G) ⊕ S.Z) → Prog (Q ⊕ G) (Two R RG) (Two (Two W.R RG) S.RZ c)
  | .inl (.inl z) => pure (W.g ω z)
  | .inl (.inr x) => call (R := Two R RG) (.inr x)
  | .inr z => Core.left (r z)
theorem own_down (p : Prog S.Z S.RZ α) : (own (RG := Two W.R RG) p).via (S.down r ω) = Core.left (p.via r) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c k ih => exact (congrArg (Core.left (r c)).bind (funext ih)).trans (left_bind (r c) _).symm
theorem full_down (h : ∀ s, NoDraw (S.inst s).prog) (s) : (S.full (RG := RG) s).via (S.down r ω) = pure (s, (S.inst s).val ω) := by
  have a {p : Prog W.Z W.R S.C} (n : NoDraw p) : (up (up p) : S.Wide RG _).via (S.down r ω) = pure (val (W.g ω) p) := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact n.elim
    | ask c k ih => exact ih _ (n _)
  have b : val (W.g ω) (S.inst s).prog = (S.inst s).val ω := by
    have := (S.inst s).runs ω
    rw [fixed_eq_val _ (h s)] at this
    exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  rw [full, via_map, a (h s), b]; rfl
variable {S r}
theorem wide_le {E₀ : Env S.Z S.RZ} {N : Env Q R} (m : Made E₀ N r) (E : Env G RG) (p : S.Wide RG Prop) {b : ℝ} (b0 : 0 ≤ b)
    (h : ∀ ω, (Core.beside N E).Pr (p.via (S.down r ω)) ≤ b) : (S.wide E E₀).Pr p ≤ b := by
  refine ENNReal.toReal_le_of_le_ofReal b0 ?_
  refine (congrFun (congrArg DFunLike.coe (law_first W.μ W.g E E₀ p)) True).trans_le ?_
  rw [← mean_ind_true, Common.mean_bind]
  refine mean_le _ fun ω _ => ?_
  rw [mean_ind_true, ((made_swap E E₀).trans (m.left E)) _, via_via]
  refine le_trans (le_of_eq ?_) ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) b0).2 (h ω))
  congr 3; funext c; rcases c with (z | z) | z
  · rfl
  · rfl
  · exact (bind_ret _).trans (bind_ret _)
theorem lies_down (n : ∀ s, NoDraw (S.inst s).prog) {E₀ : Env S.Z S.RZ} {N : Env Q R} (m : Made E₀ N r) (E : Env G RG) (B) {b : ℝ}
    (b0 : 0 ≤ b) (h : ∀ ω, (Core.beside N E).Pr (B.via (S.down r ω) >>= fun x => let s := (x.1, (S.inst x.1).val ω)
      Core.left ((fun ok => ok = true ∧ ¬ ∃ w, S.rel s w) <$> (S.Γ.verify s x.2).via r)) ≤ b) : S.lies E E₀ B ≤ b := by
  refine wide_le m E _ b0 fun ω => le_trans (le_of_eq (congrArg _ ?_)) (h ω)
  simp only [via_bind, Common.via_map, full_down _ _ _ n, map_pure, own_down, left_map, via_pure]
  exact bind_assoc ..
theorem routed_le {T : Type} [∀ z, Fintype (R' z)] [∀ z, Nonempty (R' z)] {run : (z : S.Z) → Prog Q' R' (S.RZ z)}
    {tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T} {r : (z : Q') → Prog Q R (R' z)} (n : ∀ s, NoDraw (S.inst s).prog) {E₀ : Env Q' R'}
    {N : Env Q R} (m : Made E₀ N r) (E : Env G RG) (B) {b : ℝ} (b0 : 0 ≤ b)
    (h : ∀ ω, cheats (Core.beside N E) ((fun x => (x.1, x.2.1)) <$> B.via ((S.routed run tag).down r ω))
      (fun x : S.St × S.Pf => Core.left ((S.Γ.verify (x.1, (S.inst x.1).val ω) x.2).via fun z => (run z).via r))
      (fun x => ¬ ∃ w, S.rel (x.1, (S.inst x.1).val ω) w) ≤ b) : (S.routed run tag).lies E E₀ B ≤ b := by
  refine lies_down (S := S.routed run tag) n m E B b0 fun ω => le_trans (le_of_eq (congrArg _ (bind_congr fun x => ?_)))
    ((drop_check N E _ (fun x : S.St × S.Pf × T => (x.1, x.2.1)) _ _
      (fun x => (tag (x.1, (S.inst x.1).val ω) x.2.1).via fun z => (run z).via r) fun x t => decide (t = x.2.2)).trans (h ω))
  simp only [via_bind, via_pure, via_via]
variable {o : Q → Bool} (hr : ∀ z, Reads Qrom.all o (r z) 1)
include hr
theorem down_each (c) : Reads (Sum.elim Qrom.all Qrom.all) (Sum.elim o fun _ => false) (S.down (RG := RG) r ω c) (if c.isRight then 1 else 0) := by
  rcases c with (z | z) | z
  · trivial
  · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact reads_left (hr z)
theorem player_down {p : S.Wide RG α} {q d h} (c : Counted Qrom.all Sum.isRight 1 q d h p) : Select.Player Qrom.all o q d h (p.via (S.down r ω)) := by
  have := c.via (down_each ω hr)
  rwa [one_mul, one_mul] at this
theorem calls_down {p : S.Wide RG α} {h} (c : Law.Calls Sum.isRight p h) :
    Law.Calls (Sum.elim o fun _ => false) (p.via (S.down r ω)) h := by
  induction p generalizing h with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    refine lawCalls_mono (lawCalls_bind (down_each ω hr x).calls fun v => ih v (c.2 v)) ?_
    have := c.1; cases e : x.isRight <;> simp [e] at this ⊢; omega
end Scheme
end Vrf.Ring
