import Vrf.Qrom.Proof.Normal.Aside
import Vrf.Qrom.Proof.Normal.Worlds
/-! # Private tables in other layouts, and points that a program calls -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Z Z₁ Z' Z₁' α β σ : Type} {R : Q → Type} {V : Z → Type} {V₁ : Z₁ → Type} {V' : Z' → Type} {V₁' : Z₁' → Type}
  {g : (x : Q) → R x} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

theorem aside_tables {e : Z → Z'} (m : (z : Z) → V' (e z) → V z) (he : Injective e) (hm : ∀ z, (ν' (e z)).map (m z) = ν z)
    {p : Prog _ (Two R V) α} {p' : Prog _ (Two R V') α}
    (h : ∀ t, fixed (Math.join g fun z => m z (t (e z))) p = fixed (Math.join g t) p') : fixed g (aside ν p) = fixed g (aside ν' p') := by
  rw [fixed_aside, fixed_aside, ← random_rename ν m he hm]
  refine mix_eq (Quantum.Lifting.tabled_random ..) fun t => ?_
  rw [fixed_via t _ (fun z => m z (t (e z))) fun z => by rw [fixed_map, fixed_call, PMF.pure_map], Math.fixed_fill, Math.fixed_fill, h]
theorem aside_same {p p' : Prog _ (Two R V) α} (h : ∀ t, fixed (Math.join g t) p = fixed (Math.join g t) p') :
    fixed g (aside ν p) = fixed g (aside ν p') := aside_tables (fun _ => id) injective_id (fun _ => PMF.map_id _) h
theorem fixed_inl (t : (z : Z) → V z) (p : Prog Q R α) : fixed (Math.join g t) (p.via fun x => call (.inl x)) = fixed g p :=
  fixed_left _ p
theorem nested_tables {ν₁ : (z : Z₁) → PMF (V₁ z)} {ν₁' : (z : Z₁') → PMF (V₁' z)} {e : Z ⊕ Z₁ → Z' ⊕ Z₁'}
    (m : (z : Z ⊕ Z₁) → Two V' V₁' (e z) → Two V V₁ z) (he : Injective e)
    (hm : ∀ z, (Quantum.both ν' ν₁' (e z)).map (m z) = Quantum.both ν ν₁ z)
    {p : Prog _ (Two (Two R V) V₁) α} {p' : Prog _ (Two (Two R V') V₁') α}
    (h : ∀ t : (c : Z' ⊕ Z₁') → Two V' V₁' c, fixed (Math.join (Math.join g fun z => m (.inl z) (t _)) fun z => m (.inr z) (t _)) p =
      fixed (Math.join (Math.join g fun z => t (.inl z)) fun z => t (.inr z)) p') :
    fixed g (aside ν (aside ν₁ p)) = fixed g (aside ν' (aside ν₁' p')) := by
  rw [(Prog.Same.of_alike (Quantum.aside_joint _ _ p)).fixed_eq, (Prog.Same.of_alike (Quantum.aside_joint _ _ p')).fixed_eq,
    thru_eq, thru_eq]
  refine aside_tables m he hm fun t => ?_
  exact (fixed_via _ _ _ (by rintro ((a | a) | a) <;> rfl) p).trans
    ((h t).trans (fixed_via _ _ _ (by rintro ((a | a) | a) <;> rfl) p').symm)
/-- A layer with no first or last step of its own, served by a host. -/
theorem layer_serve {I G τ : Type} {RG : G → Type} (L : Layer I R α I RG α) (A : I → Prog Q R α) (i : I) (s : L.σ)
    (first : L.first i = pure (i, s)) (last : ∀ a u, L.last a u = pure a) (H : (x : G) → τ → Prog Z V (RG x × τ)) (u : τ) :
    ((L.run A i).serve H u >>= fun r => pure r.1) =
      aside L.ν ((A i).serve (Law.nest L.host (beneath L.V H)) (s, u) >>= fun r => pure r.1) := by
  rw [Layer.run, first, pure_bind, aside_serve, aside_bind]
  simp only [last]
  exact congrArg _ (serve_nest ..)
/-- Each call of the program meets M. -/
def Only (M : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only M (k b)
  | .ask z k => M z ∧ ∀ v, Only M (k v)
theorem Only.bind {M : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Only M p) (h' : ∀ a, Only M (f a)) : Only M (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Only.map {M : Z → Prop} {p : Prog Z V α} (f : α → β) (h : Only M p) : Only M (f <$> p) := h.bind fun _ => trivial
theorem Only.via {M : Z → Prop} {f : (x : Q) → Prog Z V (R x)} (h : ∀ x, Only M (f x)) (p : Prog Q R α) : Only M (p.via f) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact (h z).bind ih
theorem Only.logged {M : Z → Prop} {P : α → Prop} {p : Prog Z V α} (h : Only M p) (l : Leaves P p) :
    Leaves (fun r => P r.1 ∧ ∀ z ∈ r.2, M z) (logged p) := by
  induction p with
  | ret a => exact ⟨l, fun _ u => nomatch u⟩
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask z k ih =>
    exact fun v => Hop.leaves_bind (ih v (h.2 v) (l v)) fun r u => ⟨u.1, fun y hy => (List.mem_cons.1 hy).elim (· ▸ h.1) (u.2 y)⟩
theorem bad_bind {l : PMF α} {f f' : α → PMF Prop} (B : α → Prop) (h : ∀ a, ¬ B a → f a = f' a) :
    l.bind f True ≤ l.bind f' True + l.bind (fun a => .pure (B a)) True := by
  simp only [← mean_ind_true, mean_bind, mean_pure]
  exact mean_le_add_bad _ (fun y => mean_ind_le_one _ id) fun y _ i => by rw [h y i]
theorem near_bind {l : PMF α} {f f' : α → PMF Prop} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, |(f a True).toReal - (f' a True).toReal| ≤ c) :
    |(l.bind f True).toReal - (l.bind f' True).toReal| ≤ c := by
  have key {f f' : α → PMF Prop} (h : ∀ a, (f a True).toReal ≤ (f' a True).toReal + c) :
      (l.bind f True).toReal ≤ (l.bind f' True).toReal + c := by
    refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) hc ?_
    simp only [← mean_ind_true, mean_bind]
    rw [← mean_add_const]
    refine mean_mono _ fun a _ => ?_
    rw [mean_ind_true, mean_ind_true, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (f a) _), ← ENNReal.ofReal_toReal (PMF.apply_ne_top (f' a) _),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc]
    exact ENNReal.ofReal_le_ofReal (h a)
  have a := key (f := f) (f' := f') fun a => by linarith [(abs_le.1 (h a)).2]
  have b := key (f := f') (f' := f) fun a => by linarith [(abs_le.1 (h a)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Vrf.Qrom.Normal
