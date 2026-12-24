import Vrf.Ring.Quantum.Statement.Ideal
import Vrf.Symmetric.Ideal.Proof.Games
/-! # Games beside a side world of tables, table by table -/
noncomputable section
namespace Vrf.Ring.QIdeal
open Common Classical Function Vrf.Ideal Vrf.Qrom Fintype Vrf.Core
open Quantum (Tabled)
open Symmetric.Ideal (join drop)
open scoped ENNReal
variable {W : Ideal.World} {Q G α β : Type} {R : Q → Type} {RG : G → Type}

theorem law_given (g : Table R) (E : Env G RG) (p : Prog (Q ⊕ G) (Two R RG) α) :
    (beside (.fixed g) E).law p = E.law (Select.given g p) := by
  rw [Proof.law_swap]
  refine (Symmetric.Ideal.law_table E (.pure ()) (fun _ => g) _).trans ?_
  rw [Env.law_sample_seq, PMF.pure_bind, via_via]
  exact congrArg (fun h => E.law (p.via h)) (funext fun c => by cases c <;> rfl)
theorem fixed_given (g : Table R) (s : Table RG) (p : Prog (Q ⊕ G) (Two R RG) α) :
    fixed s (Select.given g p) = fixed (join g s) p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => rcases x with x | x <;> exact ih _
theorem chanceBy_eq (E : Env G RG) (p : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop) :
    chanceBy W E p = E.Pr (sample W.μ >>= fun ω => Select.given (W.g ω) (p ω)) := by
  simp only [chanceBy, law_given, Env.Pr, Env.law_sample_seq]
/-- The chance on the side table s. -/
def onTable (W : Ideal.World) (s : Table RG) (p : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop) : ℝ≥0∞ :=
  mean W.μ fun ω => mean (fixed (join (W.g ω) s) (p ω)) ind
theorem onTable_ne_top (s : Table RG) (p : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop) : onTable W s p ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ ind_le_one
theorem fixed_pr (s : Table RG) (p : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop) :
    (Env.fixed s).Pr (sample W.μ >>= fun ω => Select.given (W.g ω) (p ω)) = (onTable W s p).toReal := by
  rw [Env.Pr, Env.law_fixed, ← mean_ind_true, Symmetric.Ideal.mean_fixed_sample]
  simp only [fixed_given, onTable]
theorem chance_le {E : Env G RG} (t : Tabled E all) {p : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop} {c : ℝ}
    (h : ∀ s, (onTable W s p).toReal ≤ c) : chanceBy W E p ≤ c := by
  rw [chanceBy_eq]
  simpa using Proof.linear Finset.univ (fun _ : Unit => 1) (fun _ => sample W.μ >>= fun ω => Select.given (W.g ω) (p ω)) c t fun s => by
    simpa only [fixed_pr, Finset.univ_unique, Finset.sum_singleton, one_mul] using h s
theorem chance_sub {E : Env G RG} (t : Tabled E all) {p p' : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop} {c : ℝ}
    (h : ∀ s, (onTable W s p).toReal - (onTable W s p').toReal ≤ c) : chanceBy W E p - chanceBy W E p' ≤ c := by
  rw [chanceBy_eq, chanceBy_eq]
  have := Proof.linear Finset.univ (fun b : Bool => if b then 1 else -1)
    (fun b => sample W.μ >>= fun ω => Select.given (W.g ω) (if b then p ω else p' ω)) c t fun s => by
      have := h s
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, fixed_pr]; linarith
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this; linarith
theorem chance_abs {E : Env G RG} (t : Tabled E all) {p p' : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop} {c : ℝ}
    (h : ∀ s, |(onTable W s p).toReal - (onTable W s p').toReal| ≤ c) : |chanceBy W E p - chanceBy W E p'| ≤ c :=
  abs_sub_le_iff.2 ⟨chance_sub t fun s => (abs_sub_le_iff.1 (h s)).1, chance_sub t fun s => (abs_sub_le_iff.1 (h s)).2⟩
/-- A game that leaves the side world alone. -/
theorem chance_up (E : Env G RG) (p : W.Ω → Prog W.Z W.R Prop) : chanceBy W E (fun ω => up (p ω)) = W.Pr p := by
  have (ω : W.Ω) := Proof.law_left (.fixed (W.g ω)) E (p ω)
  simp only [Env.law_fixed] at this
  simp only [chanceBy, Ideal.World.Pr, ← this]; rfl
theorem fixed_through {Q' : Type} {R' : Q' → Type} (g : Table R) (g' : Table R') (f : (x : Q) → Prog Q' R' (R x))
    (h : ∀ x, fixed g' (f x) = .pure (g x)) (p : Prog Q R α) : fixed g' (p.via f) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => exact (Ideal.fixed_bind' _ _ _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem fixed_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : Table R) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask x k ih => exact ih _ (h _)
theorem reads_less {a o o' : Q → Bool} (h : ∀ z, o' z → o z) {f : Prog Q R α} {j} (u : Reads a o f j) : Reads a o' f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih =>
    have : (o' x).toNat ≤ (o x).toNat := by have := h x; revert this; cases o' x <;> cases o x <;> simp
    exact ⟨u.1, this.trans u.2.1, fun r => (ih r (u.2.2 r)).mono (by omega)⟩
theorem counted_less {a o o' : Q → Bool} (h : ∀ z, o' z → o z) {p : Prog Q R α} {j q d n} (c : Counted a o j q d n p) :
    Counted a o' j q d n p :=
  let ⟨_, m, e⟩ := c; counted_tree m.1 ((caps_mark (m.2 ()) h).mono (fun _ => reads_less h) le_rfl le_rfl le_rfl) e
theorem calls_pass {Q' : Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {f : (x : Q) → Prog Q' R' (R x)}
    (u : ∀ x, Law.Calls o' (f x) (o x).toNat) {p : Prog Q R α} {n} (c : Law.Calls o p n) : Law.Calls o' (p.via f) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact Modes.calls_seq (u x) c.1 fun y => ih _ (c.2 _)
/-- Oracle calls are answered from oracles below, and messages by any code. -/
theorem counted_pass {Q' : Type} {R' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool} {f : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α}
    {j q d h} (c : Counted a o j q d h p) (hf : ∀ x, a x → Reads a' o' (f x) (o x).toNat) (u : ∀ x, Law.Calls o' (f x) (o x).toNat) :
    Counted a' o' j q d h (p.via f) := by
  obtain ⟨B, m, e⟩ := c
  have key {t : Quantum.Tree B.S Q R α} {q d h} (ht : t.Caps o (Reads a o · j) q d h) :
      (t.serve (fun x (s : Unit) => (·, s) <$> f x) (fun y _ => .ret y) ()).Caps o' (Reads a' o' · j) q d h := by
    induction t generalizing q d h with
    | ret b => trivial
    | draw p g ih => exact fun b hb => ih b (ht b hb)
    | ask x g ih =>
      exact Quantum.caps_after.2 (Law.spends_map.2 (Law.spends_of_calls (u x) ht.1 fun r m hm =>
        (ih r (ht.2 r)).mono (fun _ u => u) le_rfl le_rfl hm))
    | act m op g ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
    | layer l g t ih =>
      exact ⟨fun x => mul_one j ▸ (Reads.served (k := 1) (fun x s hx => ⟨f x, by cases ho : o x <;> simpa [ho] using hf x hx, rfl⟩)
        (ht.1 x)).2 (), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
  refine counted_tree m.1 (key (m.2 ())) (.trans (Prog.Same.via e f) (Quantum.same_of_alike ?_))
  refine .trans ?_ (Quantum.shadow_serve _ (m.2 ()) (fun g _ => Quantum.stays_unit g) _ _)
  rw [serve_still, Law.map_bind]
  exact (congrArg (Alike _) (bind_ret _)).mpr (.refl _)
end Vrf.Ring.QIdeal
