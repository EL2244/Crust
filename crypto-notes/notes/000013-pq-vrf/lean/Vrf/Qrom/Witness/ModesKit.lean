import Vrf.Qrom.Witness.Modes
import Vrf.Qrom.Witness.Counted
/-! # Tools for the controls on the keyed modes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes.Witness
open Classical Common Vrf.Core Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open scoped ENNReal
variable {B Ky Hv Us T Z α : Type} {U : T → Type}

abbrev One (B : Type) : Unit → Type := fun _ => B
abbrev Player (B Hv Us T Z : Type) (U : T → Type) := Prog (Ask (One B) Us T Z Empty) (Ask.Reply Hv U none₀)
abbrev blank : (x : Empty) → PMF (none₀ x) := fun _ => .pure ()
/-- A classical program as an attacker. -/
theorem plays (p : Player B Hv Us T Z U α) {h} (u : Law.Calls Ask.oracle p h) :
    ∃ A : Attacker Unit _ _ α, A.Caps Ask.oracle 1 0 0 h ∧ Same p (A.shadow ()) :=
  ⟨⟨bare, fun _ => 1, fun _ => after p .ret⟩, ⟨mass_bare, fun _ => caps_after.2 ((Law.calls_iff.1 u).imp fun _ _ _ => trivial)⟩,
    .of_eq ((shadow_after p .ret _).trans (bind_ret _)).symm⟩
theorem serve_each {Q Q' Q'' σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {g' : (x : Q') → τ → Prog Q'' R'' (R' x × τ)} {s : σ} {t : τ} {n : ℕ} {f : Fin n → Prog Q R β} {v : Fin n → β}
    (h : ∀ i, ((f i).serve g s).serve g' t = pure ((v i, s), t)) : ((each n f).serve g s).serve g' t = pure ((v, s), t) := by
  induction n with
  | zero => exact congrArg (fun a => Prog.ret ((a, s), t)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ]
    simp only [serve_seq, h 0, pure_bind, ih fun i => h i.succ, serve_pure]
    exact congrArg (fun a => Prog.ret ((a, s), t)) (Fin.cons_self_tail v)

variable [Fintype Hv] [Nonempty Hv]
theorem found_zero {t} (ok : (Fin t → Z) → Prop) (hok : ∀ x, ¬ ok x) (X p) :
    found (Hv := Hv) (RG := none₀) blank ok X p = 0 := by
  rw [found, Env.Pr, ← mean_ind_true, mean_world, mean_lawWith_seq]
  refine (congrArg _ ((mean_congr _ fun x _ => ?_).trans (mean_const _ 0))).trans rfl
  refine (mean_lawWith_seq _ _ _ _ _).trans ((mean_congr _ fun v _ => ?_).trans (mean_const _ 0))
  exact (mean_pure _ _).trans (ind_neg fun u => hok _ u.1)
/-- Values at distinct fresh points are uniform. -/
theorem hashes_fresh {n : ℕ} {x : Fin n → Z} (hx : Injective x) (φ : (Fin n → Hv) → ℝ≥0∞) (t) (ht : ∀ i, t (.inl (x i)) = none) :
    mean (lawWith (ro (laws blank)) (hashes (Hv := Hv) x) t) (fun r => φ r.1) = mean (unif _) φ := by
  induction n generalizing t with
  | zero => exact (mean_pure _ _).trans ((mean_const _ _).symm.trans (congrArg _ (funext fun _ => congrArg φ (Subsingleton.elim _ _))))
  | succ n ih =>
    rw [mean_cons, hashes, each_succ, mean_lawWith_call_seq, ro_none _ (ht 0), mean_map]
    refine congrArg _ (funext fun a => ?_)
    simp only [mean_lawWith_seq, mean_lawWith_pure]
    exact ih (x := fun i => x i.succ) (hx.comp (Fin.succ_injective n)) (fun v => φ (Fin.cons a v)) _ fun i => by
      have : x i.succ ≠ x 0 := fun e => Fin.succ_ne_zero i (hx e)
      simp [this, ht]
/-- On finitely many points, equal values at two points are as rare as a union over the pairs says, for each program. -/
theorem found_equal [Fintype Z] {X : Set (Fin 2 → Hv)} (hX : ∀ v ∈ X, v 0 = v 1) (p) :
    found (Z := Z) (RG := none₀) blank Injective X p ≤ Fintype.card Z ^ 2 / Fintype.card Hv := by
  rw [found, Env.Pr, ← mean_ind_true, mean_world]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let run := p >>= fun x => hashes (Hv := Hv) (RG := none₀) x >>= fun v => pure (x, v)
  have e (t) (φ : (Fin 2 → Z) × (Fin 2 → Hv) → ℝ≥0∞) : mean (lawWith (ro (laws blank)) run t) (fun r => φ r.1) =
      mean (lawWith (ro (laws blank)) p t) fun x => mean (lawWith (ro (laws blank)) (hashes x.1) x.2) fun v => φ (x.1, v.1) := by
    simp only [run, mean_lawWith_seq, mean_lawWith_pure]
  simp only [mean_lawWith_seq, mean_lawWith_pure]
  rw [← e _ fun r => ind (Injective r.1 ∧ r.2 ∈ X)]
  refine le_trans (mean_ind_mono _ (E' := fun r => ∃ x ∈ (Finset.univ : Finset (Fin 2 → Z)), x 0 ≠ x 1 ∧ r.1.1 = x ∧ r.1.2 0 = r.1.2 1)
    fun r _ u => ⟨_, Finset.mem_univ _, fun c => absurd (u.1 c) (by decide), rfl, hX _ u.2⟩) ((mean_ind_exists_le _ _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (Fintype.card Hv : ℝ≥0∞)⁻¹ fun x _ => ?_).trans (le_of_eq ?_)
  · by_cases ne : x 0 = x 1
    · simp [ne]
    rw [ro_early _ (.inl (x 0)) _ _ rfl fun _ _ _ => rfl]
    refine mean_le _ fun a _ => ?_
    rw [ro_early _ (.inl (x 1)) _ _ (by simp [Ne.symm ne]) fun _ _ _ => rfl]
    refine le_trans (mean_mono _ (g' := fun b : Hv => ind (b = a)) fun b _ => ?_) (by rw [mean_ind_eq]; exact (unif_apply _).le)
    rw [e _ fun r => ind (x 0 ≠ x 1 ∧ r.1 = x ∧ r.2 0 = r.2 1)]
    refine mean_le _ fun y hy => mean_le _ fun v hv => ind_mono fun u => ?_
    have k (z w) (h) := keeps blank _ _ v hv z w (keeps blank _ _ y hy z w h)
    have h0 := k (.inl (x 0)) a (by simp [ne])
    have h1 := k (.inl (x 1)) b (by simp)
    rw [← u.2.1, hashes_tab blank _ _ v hv] at h0 h1
    exact (Option.some.inj h1).symm.trans (u.2.2.symm.trans (Option.some.inj h0))
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_pow (by positivity)]
    simp [div_eq_mul_inv]

variable [Fintype B] [AddCommGroup B] [Fintype Ky] [Nonempty Ky] [Fintype Us] (F : Mode (One B) Ky Hv)
/-- One batch, and then the permutation at the blocks a. -/
def sweep {n m : ℕ} (c : Fin n → Us × Z) (a : Fin m → B) : Player B Hv Us Empty Z none₀ (Fin m → B) :=
  .ask (.eval n c) fun _ => each m fun j => call (R := Ask.Reply Hv none₀ none₀) (.fwd () (a j))
theorem sweep_calls {n m : ℕ} (c : Fin n → Us × Z) (a : Fin m → B) :
    Law.Calls Ask.oracle (sweep (Hv := Hv) c a) m ∧ Law.Calls (!·.oracle) (sweep (Hv := Hv) c a) 1 :=
  have u (o : Ask (One B) Us Empty Z Empty → Bool) (k) (h : ∀ x, (o (.fwd () x)).toNat ≤ k) :
      Law.Calls o (each m fun j => call (R := Ask.Reply Hv none₀ none₀) (.fwd () (a j))) (m * k) :=
    (Prog.Calls.each (f := fun j => call (R := Ask.Reply Hv none₀ none₀) (.fwd () (a j))) fun _ => ⟨h _, fun _ => trivial⟩).law
  ⟨⟨Nat.zero_le _, fun _ => calls_le (u _ 1 fun _ => le_rfl) (by simp [Ask.oracle])⟩,
    le_rfl, fun _ => calls_le (u _ 0 fun _ => le_rfl) (by simp)⟩
theorem sweep_chance {n m Q : ℕ} {home : Us → Z} {c : Fin n → Us × Z} (go : ¬ Refused (Hv := Hv) Q home c []) (a : Fin m → B) (b V) :
    ∃ π : PMF (∀ k, Equiv.Perm (One B k)), chance F (fun _ _ => ()) blank Q home b (sweep c a) V = (mean (unif _) fun s => mean π fun P =>
      mean (lawWith (ro (laws blank)) (hashes fun i => (c i).2) fun _ => none) fun v =>
      mean (if b then .pure fun i => P () (F.z (v.1 i) (s (c i).1)) + F.lam (v.1 i) (s (c i).1) else unif (Fin n → B)) fun y =>
        ind (V (fun j => P () (a j), s, List.ofFn fun i => ⟨F.req (c i).1 (v.1 i), y i⟩))).toReal := by
  unfold chance Keyed.chance Core.mass Keyed.game
  simp only [← mean_ind, mean_world]
  simp only [mean_lawWith_sample_seq, bind_pure_comp, mean_lawWith_map, Common.serve_map]
  refine ⟨_, congrArg ENNReal.toReal (mean_congr _ fun s _ => mean_congr _ fun P _ => ?_)⟩
  have e (l t) : ((each m fun j => call (R := Ask.Reply Hv none₀ none₀) (.fwd () (a j))).serve (front (T := Empty) (Z := Z) F Q home) l).serve
      (Keyed.host (RG := Side Z Hv none₀) (fun _ (_ : Empty) => ()) b P s) t = pure ((fun j => P () (a j), l), t) := serve_each fun _ => rfl
  rw [sweep, Prog.serve, ← bind_eq, front_yes F Q home go]
  simp only [serve_seq, lifted_host, bind_map_left, mean_lawWith_seq, e, mean_lawWith_pure]
  refine mean_congr _ fun v _ => ?_
  cases b
  · exact (mean_bind _ _ _).trans (mean_congr _ fun y _ => mean_pure _ _)
  · rw [if_pos rfl, Common.mean_pure]; exact mean_pure _ _
end Vrf.Qrom.Modes.Witness
