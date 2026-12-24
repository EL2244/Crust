import Vrf.Ring.Quantum.Proof.Hits
import Vrf.Qrom.Proof.Normal.LateTop
/-! # Keys that are shown before a coin names the input -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)
open Vrf.Qrom.Normal (Twice value)
open scoped ENNReal
section
variable {P Y B α : Type}
def place (hit : B → P → Prop) (b : B) (z : P) : P ⊕ P := if hit b z then .inr z else .inl z
theorem law_false {Q : Type} {R : Q → Type} (E : Env Q R) : E.law (pure False) True = 0 := by rw [Env.law_pure]; simp
def rd (e : P → P ⊕ P) (z : P) : Prog _ (Twice P Y) Y := value (e z) <$> call (e z)
def twice (μ : PMF Y) : (c : P ⊕ P) → PMF (Twice P Y c) | .inl _ => μ | .inr _ => μ
def lateGames (Y : Type) (β : PMF B) (hit : B → P → Prop) : Games (fun _ : P => Y) (Twice P Y) :=
  ⟨B × Unit, do pure (← sample β, ← pure ()), fun t x u => if t then (·, u) <$> rd (place hit u.1) x else
    (fun r => (r.1, u.1, r.2)) <$> ((·, u.2) <$> rd .inl x), fun u z => pure (hit u.1 z)⟩
variable (μ : PMF Y) (β : PMF B) (hit : B → P → Prop)
theorem late_ok : (lateGames Y β hit).Ok all all :=
  ⟨fun t x s _ => by cases t <;> [exact ⟨rd .inl x, fun _ => trivial, rfl⟩; exact ⟨rd (place hit s.1) x, fun _ => trivial, rfl⟩],
    fun _ _ => trivial, fun g x s hx => by
      have : place hit s.1 x = .inl x := if_neg fun u => hx.elim (fun a => a.2 rfl) fun a => (Normal.pure_inj a).mp u
      simp only [lateGames, rd, if_true, Bool.false_eq_true, if_false]; rw [this]; rfl⟩
theorem late_run (p : Prog P (fun _ => Y) α) (last : B → α → Prog P (fun _ => Y) Prop) (t : Bool) :
    (lateGames Y β hit).chance (.random (twice μ)) t p (fun a u => Core.right (last u.1 a)) = (Env.random (twice μ)).Pr
      (sample β >>= fun b => p.via (rd (if t then place hit b else .inl)) >>= fun a => Core.right (last b a)) := by
  have e (b : B) : p.serve ((lateGames Y β hit).host t) (b, ()) = (·, (b, ())) <$> p.via (rd (if t then place hit b else .inl)) := by
    induction p with
    | ret => rfl
    | draw _ _ ih => exact congrArg (Prog.draw _) (funext ih)
    | ask x k ih => cases t <;> exact congrArg (Prog.ask _) (funext fun v => ih _)
  refine congrArg (Env.random _).Pr (congrArg (Prog.draw β) (funext fun b => ?_))
  exact (congrArg (· >>= _) (e b)).trans (bind_map_left ..)
/-- A last test that reads points which a late draw names finds them nearly fresh. -/
theorem late_hit {p : Prog P (fun _ => Y) α} {q d h : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (c : Counted all all 1 q d h p) (share : ∀ z, mean β (fun b => ind (hit b z)) ≤ .ofReal ε) (last : B → α → Prog P (fun _ => Y) Prop)
    (only : ∀ b a (f f' : P → Prog _ (Twice P Y) Y), (∀ z, hit b z → f z = f' z) → (last b a).via f = (last b a).via f')
    (fresh : ∀ b a, (Env.random fun _ => μ).law (last b a) True ≤ .ofReal δ) :
    (Env.random fun _ => μ).Pr (sample β >>= fun b => p >>= last b) ≤ δ + √(Core.work q d h * ε) := by
  have hid : (lateGames Y β hit).Hidden (.random (twice μ)) all all ε := unread P _ B Unit _ _ _ β (pure ())
    (fun x u => (·, u) <$> rd .inl x) (fun x u => (·, u) <$> rd (place hit u.1) x) (fun u z => pure (hit u.1 z)) _ _ ε hε
    (Quantum.Lifting.tabled_random ..) fun g s x _ _ => le_trans (mean_mono _ fun b _ => by
      rw [← mean_ind_true]; exact (mean_pure ..).le) (share x)
  have key := (hide _ _ _ _ _ (lateGames Y β hit) _ p (fun a (u : B × Unit) => Core.right (last u.1 a)) _ _ 1 q d h ε hε
    (Quantum.Lifting.tabled_random ..) (late_ok β hit) hid c).2
  rw [Normal.event_none _ _ _ (fun _ _ e => (e rfl).elim), add_zero, Nat.cast_one, one_mul] at key
  erw [late_run μ β hit p last true, late_run μ β hit p last false] at key
  have one : (Env.random (twice μ)).Pr (sample β >>= fun b => p.via (rd (place hit b)) >>= fun a => Core.right (last b a)) =
      (Env.random fun _ => μ).Pr (sample β >>= fun b => p >>= last b) := by
    rw [Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq]
    refine congrArg (fun k => (β.bind k True).toReal) (funext fun b => ?_)
    rw [← Normal.random_rename (ν' := twice μ) (e := place hit b) _ (fun z => value _) (fun z z' e => by
      unfold place at e; split_ifs at e <;> injection e) (fun z => by cases place hit b z <;> exact PMF.map_id _), via_bind]
    refine congrArg (fun k => (Env.random _).law (p.via (rd (place hit b)) >>= k)) (funext fun a => ?_)
    exact only b a _ _ fun z u => by rw [show place hit b z = .inr z from if_pos u]; rfl
  have two : (Env.random (twice μ)).Pr (sample β >>= fun b => p.via (rd .inl) >>= fun a => Core.right (last b a)) ≤ δ := by
    refine Env.pr_le_ofReal _ hδ ?_
    rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
    refine mean_le _ fun b _ => ?_
    rw [← Normal.random_aside (fun _ => μ) (fun _ => μ) (twice μ) (fun _ => rfl) (fun _ => rfl),
      show p.via (rd .inl) = Core.left p from rfl, ← Normal.bind_aside,
      Prog.Same.env_law (Prog.Same.right p fun a => Normal.aside_right _ _), Env.mean_law]
    refine mean_le _ fun s _ => ?_
    rw [mean_lawWith_seq]
    refine mean_le _ fun r _ => ?_
    rw [mean_lawWith_sample]; exact (mean_ind_true _).trans_le (fresh ..)
  simp only [if_true, Bool.false_eq_true, if_false] at key
  linarith [(abs_le.1 key).2]
theorem fresh_any [Fintype Y] [Nonempty Y] {V : Type} (l : List V) (pt : V → P) (D : Finset Y) {p : ℝ} (hD : (D.card : ℝ) ≤ p * Fintype.card Y) :
    (Env.random fun _ => unif Y).law (Core.anyOf l fun v => (· ∈ D) <$> call (R := fun _ => Y) (pt v)) True ≤ .ofReal (l.length * p) := by
  have N : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hD) N
  induction l with
  | nil => exact (law_false _).trans_le zero_le
  | cons v l ih =>
    have one : (Env.random fun _ : P => unif Y).law ((· ∈ D) <$> call (R := fun _ => Y) (pt v)) True ≤ .ofReal p := by
      rw [Env.law_random, ← mean_ind_true]
      change mean ((unif Y).bind fun y => .pure (y ∈ D)) ind ≤ _
      have c : ∑ y : Y, ind (y ∈ D) = (D.card : ℝ≥0∞) := sum_ind _
      simp only [mean_bind, mean_pure]
      rw [mean_unif, c, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card _), ← ENNReal.ofReal_div_of_pos N]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ N).2 hD)
    refine (Normal.mix_pr (Quantum.Lifting.tabled_random ..) (c := 0) (p' := (· ∈ D) <$> call (R := fun _ => Y) (pt v))
      (p'' := Core.anyOf l fun v => (· ∈ D) <$> call (R := fun _ => Y) (pt v)) fun g => ?_).trans ?_
    · rw [Math.fixed_anyOf g _ (fun v => g (pt v) ∈ D) _ fun _ _ => rfl, Math.fixed_anyOf g _ (fun v => g (pt v) ∈ D) _ fun _ _ => rfl, add_zero]
      simp only [← mean_ind_true, mean_pure, List.mem_cons, exists_eq_or_imp]
      exact (ind_or_le ..).trans (add_le_add (mean_pure ..).ge le_rfl)
    · rw [add_zero, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (_ * p), ENNReal.ofReal_add hp (by positivity)]
      exact add_le_add one ih
end
section
variable {Q V N B α : Type} {R : Q → Type} (β : PMF B) (m : ℕ) (b₀ : B)
/-- The host that stops at the message after the first m, notes it, and answers b₀ from then on. -/
def stopping : (c : Q ⊕ List V × N) → Said V N B × Option (List V × N) → Prog Q R (Two R (fun _ => B) c × Said V N B × Option (List V × N))
  | .inl z, s => (·, s) <$> call z
  | .inr e, s => if s.2 = none ∧ s.1.length < m then (fun b => (b, (e, b) :: s.1, none)) <$> sample β else pure (b₀, s.1, some (s.2.getD e))
theorem stop_le (g : Table R) (Ψ : Said V N B → Prop) (p : Talks R V N B α) (s : Said V N B) (hs : s.length ≤ m) :
    mean (fixed g (p.serve (coining β) s)) (fun r => ind (∃ late e early, r.2 = late ++ e :: early ∧ early.length = m ∧ Ψ (e :: early))) ≤
      mean (fixed g (p.serve (stopping β m b₀) (s, none))) fun r => mean β fun b => ind (∃ e ∈ r.2.2, Ψ ((e, b) :: r.2.1)) := by
  induction p using Prog.induction_do generalizing s with
  | hp a =>
    simp only [serve_pure, Math.fixed_pure, mean_pure]
    refine (ind_neg ?_).trans_le zero_le
    rintro ⟨late, e, early, rfl, u, -⟩
    simp only [List.length_append, List.length_cons] at hs; omega
  | hs _ d k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, Math.fixed_seq, mean_bind]
    exact mean_mono _ fun b _ => ih b s hs
  | hc x k ih =>
    rcases x with x | e
    · simp only [serve_seq, serve_call, coining, stopping, bind_map_left, Math.fixed_seq, mean_bind]
      exact mean_mono _ fun b _ => ih b s hs
    by_cases lt : s.length < m
    · simp only [serve_seq, serve_call, coining, stopping, lt, and_self, if_true, bind_map_left, Math.fixed_seq, mean_bind]
      exact mean_mono _ fun b _ => ih b _ lt
    simp only [serve_seq, serve_call, coining, stopping, lt, and_false, if_false, bind_map_left, pure_bind, Option.getD_none]
    rw [Normal.fixed_stays (s := (s, some e)) (fun | .inl _ => fun _ => rfl | .inr _ => by simp only [stopping, reduceCtorEq, false_and, if_false]; rfl) g _
      fun u => mean β fun b => ind (∃ e ∈ u.2, Ψ ((e, b) :: u.1)), Math.fixed_seq, Math.fixed_sample, mean_bind]
    refine mean_mono _ fun b _ => mean_le _ fun r hr => ind_mono ?_
    obtain ⟨l, hl⟩ := Math.fixed_leaves g (Hop.leaves_serve (coining β) (Inv := fun u => ∃ l, u = l ++ (e, b) :: s) (fun
      | .inl _, _, u => fun _ => u | .inr x, _, ⟨l, u⟩ => fun c => ⟨(x, c) :: l, congrArg _ u⟩) (k b) _ ⟨[], rfl⟩) r hr
    rintro ⟨late, e', early, eq, len, w⟩
    have := (List.append_inj' (hl.symm.trans eq) (by simp only [List.length_cons]; omega)).2
    exact ⟨e, rfl, this ▸ w⟩
end
theorem qTrialSteers : QTrialSteers := by
  intro G X V Y N B RG _ _ E β m c input D p ε P q d h hE hD sp ct
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hD [])) (by exact_mod_cast Fintype.card_pos)
  let b₀ := β.support_nonempty.some
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans (sp (input b₀))
  rw [qtrial, Normal.beside_pr]
  refine Normal.pr_le_const hE (by positivity) fun g => ?_
  let shown (s : Said V N B) := (s.flatMap (·.1.1)).toFinset
  let last (b : B) (r : List (Output X V Y) × Said V N B × Option (List V × N)) : Prog (V × X) (fun _ => Y) Prop :=
    r.2.2.elim (pure False) fun e => if (shown ((e, b) :: r.2.1)).card ≤ c then Core.anyOf (shown ((e, b) :: r.2.1)).toList
      fun pk => (· ∈ D ((e, b) :: r.2.1)) <$> call (R := fun _ => Y) (pk, input b) else pure False
  have cs : Counted all second 1 q d h (P.serve (stopping β m b₀) ([], none)) := counted_serve ct
    (fun | .inl (.inl _), _ | .inl (.inr _), _ => ⟨le_rfl, fun _ => trivial⟩
         | .inr _, _ => by simp only [stopping]; split_ifs <;> [exact fun _ _ => trivial; trivial])
    (fun | .inl (.inl x), _, _ => ⟨.ask (.inl x) .ret, by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
         | .inl (.inr x), _, _ => ⟨.ask (.inr x) .ret, by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩) _
  have key := late_hit (unif Y) β (fun b z => z.2 = input b) hε (δ := c * p) (by positivity) (counted_fill g cs) (fun z => by
      have := (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hε).2 (sp z.2)
      rw [← mean_ind_eq, mean_map] at this
      exact (mean_ind_mono _ fun _ _ e => e.symm).trans this) last (fun b ⟨_, s, o⟩ f f' e => by
      rcases o with _ | o
      · rfl
      simp only [last, Option.elim]
      split_ifs
      · induction (shown ((o, b) :: s)).toList with
        | nil => rfl
        | cons v l ih =>
          simp only [Core.anyOf, List.foldr_cons, via_bind, via_map, via_call, via_pure] at ih ⊢
          rw [ih, e (v, input b) rfl]
      · rfl) fun b ⟨_, s, o⟩ => by
      rcases o with _ | o
      · exact (law_false _).trans_le zero_le
      simp only [last, Option.elim]
      split_ifs with le
      · refine (fresh_any _ (·, input b) _ (hD _)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp))
        rw [Finset.length_toList]; exact_mod_cast le
      · exact (law_false _).trans_le zero_le
  rw [Math.fixed_aside]
  refine le_trans (Normal.pr_mono (Quantum.Lifting.tabled_random ..) fun T => ?_) key
  have := stop_le β m b₀ (Math.join g T) (fun s => (shown s).card ≤ c ∧ ∃ e ∈ s.head?, ∃ pk ∈ shown s, T (pk, input e.2) ∈ D s) P [] m.zero_le
  simp only [Math.fixed_fill, Math.fixed_seq, Math.fixed_sample, fair_fixed, ← mean_ind_true, mean_bind, Math.fixed_pure, mean_pure]
  rw [mean_comm]
  refine (mean_ind_mono _ ?_).trans (this.trans (mean_mono _ fun ⟨_, s, o⟩ _ => mean_mono _ fun b _ => ?_))
  · rintro r - ⟨fair, late, e, early, eq, len, le, o, ho, sub, ox, oy⟩
    obtain ⟨pk, mem, v⟩ := not_not.1 fun n => fair ⟨o, ho, n⟩
    exact ⟨late, e, early, eq, len, le, e, rfl, pk, sub pk mem, by rw [← ox]; exact (show T (pk, o.x) = o.y from v) ▸ oy⟩
  · rcases o with _ | o
    · simp
    by_cases le : (shown ((o, b) :: s)).card ≤ c
    · simp only [last, Option.elim, if_pos le]
      rw [Math.fixed_anyOf T _ (fun pk => T (pk, input b) ∈ D ((o, b) :: s)) _ fun _ _ => rfl, mean_pure]
      refine ind_mono ?_
      rintro ⟨_, ⟨⟩, -, _, ⟨⟩, pk, mem, w⟩
      exact ⟨pk, Finset.mem_toList.2 mem, w⟩
    · refine (ind_neg ?_).trans_le zero_le
      rintro ⟨_, ⟨⟩, u, -⟩; exact le u
end Vrf.Ring.Owned
