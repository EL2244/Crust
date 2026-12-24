import Vrf.Vole.Statement.CipherNamed
import Vrf.Vole.Quantum.Proof.Trace
import Vrf.Select.Proof.GrindLaw
/-! # The ciphers are drawn first -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Equiv
open Quantum (Tabled Tree)
open scoped ENNReal
variable {Q Z' G X α β : Type} {R : Q → Type} {V' : Z' → Type} {RG : G → Type} {RX : X → Type}

/-- A routine for the first family of calls, beside the side world. -/
def lift (r : (c : Q) → Prog Z' V' (R c)) : (c : Q ⊕ G) → Prog (Z' ⊕ G) (Two V' RG) (Two R RG c)
  | .inl c => Core.left (r c)
  | .inr g => call (R := Two V' RG) (.inr g)
theorem left_bind (p : Prog Z' V' α) (f : α → Prog Z' V' β) :
    Core.left (R' := RG) (p >>= f) = Core.left p >>= fun a => Core.left (f a) := via_bind ..
theorem left_lift (r : (c : Q) → Prog Z' V' (R c)) (p : Prog Q R α) :
    (Core.left (R' := RG) p).via (lift r) = Core.left (p.via r) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c k ih => exact (congrArg (Core.left (r c)).bind (funext ih)).trans (left_bind (r c) _).symm
theorem then_lift (r : (c : Q) → Prog Z' V' (R c)) (p : Prog (Q ⊕ G) (Two R RG) α) (f : α → Prog Q R β) :
    (p >>= fun x => Core.left (f x)).via (lift r) = p.via (lift r) >>= fun x => Core.left ((f x).via r) := by
  rw [via_bind]; simp only [left_lift]
theorem reads_left {o' : Z' → Bool} {a : G → Bool} {f : Prog Z' V' β} {j} (u : Reads Qrom.all o' f j) :
    Reads (Sum.elim Qrom.all a) (Sum.elim o' fun _ => false) (Core.left (R' := RG) f) j := by
  induction f generalizing j with
  | ret => trivial
  | draw => exact u
  | ask x k ih => exact ⟨rfl, u.2.1, fun v => ih v (u.2.2 v)⟩
variable {o : Q → Bool} {o' : Z' → Bool} {r : (c : Q) → Prog Z' V' (R c)} (hr : ∀ c, Reads Qrom.all o' (r c) (if o c then 1 else 0))
include hr
theorem lift_each (a : G → Bool) (c : Q ⊕ G) : Law.Calls (Sum.elim o' fun _ => false) (lift (RG := RG) r c)
      (Sum.elim o (fun _ => false) c).toNat ∧ (Sum.elim Qrom.all a c = true → Reads (Sum.elim Qrom.all a)
      (Sum.elim o' fun _ => false) (lift (RG := RG) r c) (if Sum.elim o (fun _ => false) c = true then 1 else 0)) := by
  rcases c with c | g
  · refine ⟨calls_left (lawCalls_mono (hr c).calls ?_), fun _ => reads_left (hr c)⟩
    cases e : o c <;> simp [e]
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, fun u => ⟨u, by simp, fun _ => trivial⟩⟩
theorem player_lift {a q d h} {p : Prog (Q ⊕ G) (Two R RG) α} (c : Player a o q d h p) : Player a o' q d h (p.via (lift r)) := by
  obtain ⟨B, m, e⟩ := c
  have hf := lift_each (RG := RG) hr a
  have caps {t : Tree B.S _ (Two R RG) α} {q d h} (ht : t.Caps (Sum.elim o fun _ => false)
      (Reads (Sum.elim Qrom.all a) (Sum.elim o fun _ => false) · 1) q d h) :
      (t.serve (fun x (s : Unit) => (·, s) <$> lift r x) (fun y _ => .ret y) ()).Caps (Sum.elim o' fun _ => false)
        (Reads (Sum.elim Qrom.all a) (Sum.elim o' fun _ => false) · 1) q d h := by
    induction t generalizing q d h with
    | ret b => trivial
    | draw p g ih => exact fun b hb => ih b (ht b hb)
    | ask x g ih =>
      exact Quantum.caps_after.2 (Law.spends_map.2 (Law.spends_of_calls (hf x).1 ht.1 fun r m hm =>
        (ih r (ht.2 r)).mono (fun _ u => u) le_rfl le_rfl (by have := ht.1; omega)))
    | act m op g ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
    | layer l g t ih =>
      exact ⟨fun x => (Reads.served (k := 1) (fun x s u => ⟨_, (hf x).2 u, rfl⟩) (ht.1 x)).2 (), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
  refine counted_tree m.1 (caps (m.2 ())) (.trans (Prog.Same.via e _) (Quantum.same_of_alike ?_))
  refine .trans ?_ (Quantum.shadow_serve _ (m.2 ()) (fun g _ => Quantum.stays_unit g) _ _)
  rw [serve_still, Law.map_bind]
  exact (congrArg (Alike _) (bind_ret _)).mpr (.refl _)
theorem calls_via {p : Prog Q R α} {n} (c : Law.Calls o p n) : Law.Calls o' (p.via r) n := by
  induction p generalizing n with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    refine lawCalls_mono (lawCalls_bind (hr x).calls fun v => ih v (c.2 v)) ?_
    have := c.1; cases e : o x <;> simp [e] at this ⊢; omega
theorem calls_lift {p : Prog (Q ⊕ G) (Two R RG) α} {n} (c : Law.Calls (Sum.elim o fun _ => false) p n) :
    Law.Calls (Sum.elim o' fun _ => false) (p.via (lift r)) n := by
  induction p generalizing n with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    refine lawCalls_mono (lawCalls_bind (lift_each hr (fun _ => false) x).1 fun v => ih v (c.2 v)) ?_
    have := c.1; omega
omit hr

variable (P : Params) (RX)
abbrev Ciphers := (Blk → Perm Blk) × (Dg → Perm Blk)
abbrev V₀ : Z P ⊕ X → Type := Two (V P) RX
abbrev V₁ : Pt P ⊕ X → Type := Two Pt.Ans RX
variable {RX}
def law₁ (ρ : (x : X) → PMF (RX x)) : (z : Pt P ⊕ X) → PMF (V₁ RX P z) | .inl z => unif z.Ans | .inr x => ρ x
variable {P}
/-- The calls, with both ciphers fixed. -/
def fix (ω : Ciphers) : (c : Z P ⊕ X) → Prog (Pt P ⊕ X) (V₁ RX P) (V₀ RX P c)
  | .inl (.inl z) => call (R := V₁ RX P) (.inl z)
  | .inl (.inr (.inl x)) => pure (Core.both (ω.1 x.1) x.2)
  | .inl (.inr (.inr x)) => pure (Core.both (ω.2 x.1) x.2)
  | .inr x => call (R := V₁ RX P) (.inr x)
attribute [-instance] instDecidableEqSum in
theorem world_mean (ρ : (x : X) → PMF (RX x)) (E : Env G RG) (p : Prog _ (Two (V₀ RX P) RG) α) (φ : α → ℝ≥0∞) :
    mean ((Core.beside (Core.beside (ideal P) (.random ρ)) E).law p) φ = mean (unif (Blk → Perm Blk)) fun a =>
      mean (unif (Dg → Perm Blk)) fun b => mean ((Core.beside (.random (law₁ P ρ)) E).law (p.via (lift (fix (a, b))))) φ := by
  have one (ω : Ciphers) (s : E.σ) := lawWith_abs (h := fun x u => lawWith (Core.beside (.random (law₁ P ρ)) E).answer (lift (fix ω) x) u)
    (fun u => (((fun z => u.1 (.inl z), ω), fun x => u.1 (.inr x)), u.2))
    (h' := (Core.beside (Core.beside (ideal P) (.random ρ)) E).answer) (fun c u => by
      rcases c with ((z | x | x) | x) | g
      · refine (congrArg (PMF.map _) (lawWith_call (Core.beside (.random (law₁ P ρ)) E).answer (.inl (.inl z)) u)).trans ?_
        simp only [Core.beside, ideal, Env.random, PMF.map_comp]
        cases u.1 (.inl z) with
        | some v => simp only [PMF.pure_map]; rfl
        | none =>
          simp only [PMF.map_comp, law₁]
          refine congrArg (PMF.map · _) (funext fun v => ?_)
          simp only [Function.comp]
          congr 4 <;> funext y
          · by_cases h : y = z
            · subst h; simp
            · rw [Function.update_of_ne (by simpa using h), Function.update_of_ne h]
          · rw [Function.update_of_ne (by simp)]
      · simp only [Core.beside, ideal, Core.idealCipher, Core.table, PMF.pure_map]; exact PMF.pure_map ..
      · simp only [Core.beside, ideal, Core.idealCipher, Core.table, PMF.pure_map]; exact PMF.pure_map ..
      · refine (congrArg (PMF.map _) (lawWith_call (Core.beside (.random (law₁ P ρ)) E).answer (.inl (.inr x)) u)).trans ?_
        simp only [Core.beside, Env.random, PMF.map_comp]
        cases u.1 (.inr x) with
        | some v => simp only [PMF.pure_map]; rfl
        | none =>
          simp only [PMF.map_comp, law₁]
          refine congrArg (PMF.map · _) (funext fun v => ?_)
          simp only [Function.comp]
          congr 4 <;> funext y
          · rw [Function.update_of_ne (by simp)]
          · by_cases h : y = x
            · subst h; simp
            · rw [Function.update_of_ne (by simpa using h), Function.update_of_ne h]
      · refine (congrArg (PMF.map _) (lawWith_call (Core.beside (.random (law₁ P ρ)) E).answer (.inr g) u)).trans ?_
        exact PMF.map_comp ..) p (fun _ => none, s)
  simp only [Env.law, Common.mean_bind, Common.mean_map, lawWith_via]
  simp only [Core.beside, ideal, Env.random, Core.idealCipher, Core.table, Common.mean_bind, Common.mean_map, mean_pure] at one ⊢
  refine congrArg₂ _ (by congr!) (funext fun a => congrArg₂ _ (by congr!) (funext fun b => congrArg _ (funext fun s => ?_)))
  exact ((congrArg (mean · fun r => φ r.1) (one (a, b) s)).symm.trans (Common.mean_map ..))

/-! ## AES-256 from π and F -/
abbrev Ctr := Fin (2 ^ 32)
abbrev RestB := Bits (Fin 96)
abbrev V₂ (RX : X → Type) (P : Params) := WithF (V₁ RX P) Dg Ctr RestB
variable (e : Blk ≃ Ctr × RestB)
def cph (π : Dg → Perm (Ctr × RestB)) (F : Dg × Ctr → RestB) (k : Dg) : Perm Blk := e.symm.permCongr (shifted π F k)
def rt (a : Blk → Perm Blk) (π : Dg → Perm (Ctr × RestB)) : (c : Z P ⊕ X) → Prog _ (V₂ RX P) (V₀ RX P c)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret
  | .inl (.inr (.inl x)) => .ret (Core.both (a x.1) x.2)
  | .inl (.inr (.inr (k, true, x))) => .ask (.inr (k, (e x).1)) fun f => .ret (e.symm (π k ((e x).1, (e x).2 + f)))
  | .inl (.inr (.inr (k, false, y))) => let u := (π k).symm (e y); .ask (.inr (k, u.1)) fun f => .ret (e.symm (u.1, u.2 - f))
  | .inr x => .ask (.inl (.inr x)) .ret
theorem cph_back (π F k y) : Core.both (cph e π F k) (false, y) =
    e.symm (((π k).symm (e y)).1, ((π k).symm (e y)).2 - F (k, ((π k).symm (e y)).1)) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  simp [cph, shifted, Equiv.prodCongrRight]
theorem fill_rt (a π F) (p : Prog _ (Two (V₀ RX P) RG) α) :
    fillF F (p.via (lift (rt e a π))) = p.via (lift (fix (a, cph e π F))) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c k ih =>
    rcases c with ((z | x | ⟨h, _ | _, x⟩) | x) | g
    · exact congrArg (Prog.ask _) (funext ih)
    · exact ih _
    · exact (ih _).trans (congrArg (fun y => (k y).via _) (cph_back e π F h x).symm)
    · exact ih _
    · exact congrArg (Prog.ask _) (funext ih)
    · exact congrArg (Prog.ask _) (funext ih)
theorem mean_along {A B : Type} {i : Fintype A} {j : Fintype B} [Nonempty A] [Nonempty B] (e : A ≃ B) (φ : B → ℝ≥0∞) :
    mean (unif A) (fun a => φ (e a)) = mean (unif B) φ := by rw [← unif_map_equiv e, Common.mean_map]
theorem cph_mean (Φ : (Dg → Perm Blk) → ℝ≥0∞) : mean (unif (Dg → Perm (Ctr × RestB))) (fun π =>
    mean (unif (Dg × Ctr → RestB)) fun F => Φ (cph e π F)) = mean (unif (Dg → Perm Blk)) Φ := by
  rw [mean_comm]
  refine (congrArg _ (funext fun F => ?_)).trans (Common.mean_const ..)
  exact mean_along ((shiftEquiv F).trans (Equiv.piCongrRight fun _ => e.symm.permCongr)) Φ
theorem shift_mean (ρ : (x : X) → PMF (RX x)) (E : Env G RG) (p : Prog _ (Two (V₀ RX P) RG) α) (φ : α → ℝ≥0∞) (a) :
    mean (unif (Dg → Perm Blk)) (fun b => mean ((Core.beside (.random (law₁ P ρ)) E).law (p.via (lift (fix (a, b))))) φ) =
    mean (unif (Dg → Perm (Ctr × RestB))) fun π =>
      mean ((Core.beside (.random (lawF (law₁ P ρ))) E).law (p.via (lift (rt e a π)))) φ := by
  refine (cph_mean e _).symm.trans (congrArg _ (funext fun π => ?_))
  rw [fill_law, Common.mean_bind]
  exact congrArg₂ _ (congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)) (funext fun F => by rw [fill_rt])
end Vrf.Vole.Cipher
