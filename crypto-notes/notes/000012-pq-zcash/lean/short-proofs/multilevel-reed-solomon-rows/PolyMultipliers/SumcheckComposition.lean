import PolyMultipliers.LevelDefinitions
import PolyMultipliers.CompilerFacts
/-! Merging with eq, sumcheck rounds, and the composition of levels. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {F V O Q : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype F] [Fintype Q] {n : ℕ}

lemma Pr_zero {p : F[X]} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    Pr (fun ξ : F => p.eval ξ = 0) ≤ d / Fintype.card F :=
  Pr_le_of_card ((card_le_card (t := p.roots.toFinset) fun x hx => by simpa [hp] using hx).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd)))

lemma sum_cube {A : Type} [AddCommMonoid A] (f : (Fin (n + 1) → Bool) → A) :
    ∑ b, f b = ∑ b, (f (Fin.cons false b) + f (Fin.cons true b)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
  simp [Fin.consEquiv, add_comm]

lemma sum_eqw_cons (ξ : F) (η : Fin n → F) (f : (Fin (n + 1) → Bool) → V) :
    ∑ b, eqw (Fin.cons ξ η) b • f b =
      ∑ b, eqw η b • ((1 - ξ) • f (Fin.cons false b) + ξ • f (Fin.cons true b)) := by
  rw [sum_cube]
  simp [eqw, Fin.prod_univ_succ, smul_smul, mul_comm]

lemma Pr_eqw : ∀ (l : ℕ) (e : (Fin l → Bool) → F), e ≠ 0 →
    Pr (fun γ : Fin l → F => ∑ a, eqw γ a • e a = 0) ≤ l / Fintype.card F
  | 0, e, h => (Pr_false fun γ h' => h (funext fun a => by
      simpa [eqw, Fintype.sum_subsingleton _ a, - univ_unique] using h')).trans_le (by simp)
  | l + 1, e, h => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    let p : F[X] := (1 - X) * C (e (Fin.cons false (Fin.tail a))) + X * C (e (Fin.cons true (Fin.tail a)))
    have hp : p ≠ 0 := fun h0 => ha (by
      have h1 := congrArg (eval 0) h0
      have h2 := congrArg (eval 1) h0
      rw [← Fin.cons_self_tail a]
      cases a 0
      exacts [by simpa [p] using h1, by simpa [p] using h2])
    rw [← Pr_equiv (Fin.consEquiv fun _ => F)]
    refine (Pr_prod_le (Bad := fun ξ => p.eval ξ = 0) (q := l / Fintype.card F) zero_le_one
      (by positivity) (fun _ _ => Pr_le_one _) fun ξ hξ => ?_).trans ?_
    · simp only [Fin.consEquiv, Equiv.coe_fn_mk, sum_eqw_cons]
      exact Pr_eqw l _ fun h0 => hξ (by
        simpa only [p, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, smul_eq_mul,
          Pi.zero_apply] using
          congrFun h0 (Fin.tail a))
    · have := Pr_zero hp (d := 1) (by simp only [p]; compute_degree)
      push_cast at this ⊢
      rw [add_div]
      linarith

theorem cube_sound : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F V) (v : F) (f : (Fin n → Bool) → V),
    ∑ b, w b (f b) ≠ v → (cubeRounds n w v).RBR fun o => o.2.1 (∑ b, eqw o.1 b • f b) ≠ o.2.2
  | 0, w, v, f, h => by
    simpa [cubeRounds, Proto.RBR, eqw, Fintype.sum_subsingleton _ ![], - univ_unique] using h
  | n + 1, w, v, f, h => fun q => by
    let p : F[X] := ∑ b : Fin n → Bool,
      ((1 - X) * ((1 - X) * C (w (Fin.cons false b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons false b) (f (Fin.cons true b)))) +
        X * ((1 - X) * C (w (Fin.cons true b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons true b) (f (Fin.cons true b)))))
    have hp : p - q.1 ≠ 0 := fun h0 => h (by
      rw [← q.2.2, ← sub_eq_zero.1 h0, sum_cube]
      simp [p, eval_finsetSum, sum_add_distrib])
    refine ⟨fun ξ => (p - q.1).eval ξ = 0, ?_, fun ξ hξ => (Proto.rbr_bind _ _).2
      ((cube_sound n _ _ (fun b => (1 - ξ) • f (Fin.cons false b) + ξ • f (Fin.cons true b))
        fun e => hξ ?_).mono fun o ho => ?_)⟩
    · exact_mod_cast Pr_zero hp (d := 2) ((natDegree_sub_le _ _).trans (max_le
        (natDegree_sum_le_of_forall_le _ _ fun b _ => by compute_degree) q.2.1))
    · dsimp only
      rw [eval_sub, ← e, sub_eq_zero, eval_finsetSum]
      exact sum_congr rfl fun b _ => by simp; ring
    · simpa only [Proto.RBR, sum_eqw_cons] using ho

theorem cube_complete : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F V) (f : (Fin n → Bool) → V),
    (cubeRounds n w (∑ b, w b (f b))).Complete fun o => o.2.1 (∑ b, eqw o.1 b • f b) = o.2.2
  | 0, w, f => by
    simp [cubeRounds, Proto.Complete, eqw, Fintype.sum_subsingleton _ ![], - univ_unique]
  | n + 1, w, f => by
    let p : F[X] := ∑ b : Fin n → Bool,
      ((1 - X) * ((1 - X) * C (w (Fin.cons false b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons false b) (f (Fin.cons true b)))) +
        X * ((1 - X) * C (w (Fin.cons true b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons true b) (f (Fin.cons true b)))))
    refine ⟨⟨p, natDegree_sum_le_of_forall_le _ _ fun b _ => by compute_degree, ?_⟩, fun ξ =>
      (Proto.complete_bind _ _).2 ?_⟩
    · rw [sum_cube]
      simp [p, eval_finsetSum, sum_add_distrib]
    · have := cube_complete n (fun b => (1 - ξ) • w (Fin.cons false b) + ξ • w (Fin.cons true b))
        fun b => (1 - ξ) • f (Fin.cons false b) + ξ • f (Fin.cons true b)
      convert this using 2
      · simp only [Proto.Complete, sum_eqw_cons]
      · rw [eval_finsetSum]
        exact sum_congr rfl fun b _ => by simp; ring

theorem handDown_sound {l : ℕ} {εq : ℝ≥0} (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V)
    (v : Q → (Fin l → Bool) → F) (f : (Fin n → Bool) → V)
    (h : Pr (fun q => ∀ a, ∑ b, w q a b (f b) = v q a) ≤ εq) :
    (handDown εq w v).RBR fun o => o.2.1 (∑ b, eqw o.1 b • f b) ≠ o.2.2 := by
  refine ⟨fun c => ∑ a, eqw c.2 a • (∑ b, w c.1 a b (f b) - v c.1 a) = 0, ?_, fun c hc =>
    cube_sound _ _ _ _ fun e => hc ?_⟩
  · refine (Pr_prod_le (Bad := fun q => ∀ a, ∑ b, w q a b (f b) = v q a) (q := l / Fintype.card F)
      zero_le_one (by positivity) (fun _ _ => Pr_le_one _) fun q hq => ?_).trans ?_
    · dsimp only
      convert Pr_eqw l (fun a => ∑ b, w q a b (f b) - v q a) fun h0 =>
        hq fun a => sub_eq_zero.1 (congrFun h0 a)
    · push_cast
      linarith
  · simp only [smul_eq_mul, mul_sub, sum_sub_distrib, ← e, mul_sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rw [sum_comm, sub_self]

section
variable {B₀ J : Type} [Field B₀] [Algebra B₀ F] [Fintype J]
theorem handDown_tables {l H : ℕ} {εq : ℝ≥0} (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    {Rel : Table B₀ J H → Prop} (h : ∀ f, ¬ Rel f → Pr (fun q => ∀ a,
      ∑ j, w q a (idx j) ((f j : B₀[X]).map (algebraMap B₀ F)) = v q a) ≤ εq) :
    S1 Rel (handDown εq w v) (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} := by
  intro f hf
  have key : ∀ {A : Type} [AddCommMonoid A] (g : (Fin n → Bool) → F[X] →+ A),
      ∑ b, g b (∑ j with idx j = b, (f j : B₀[X]).map (algebraMap B₀ F)) =
        ∑ j, g (idx j) ((f j : B₀[X]).map (algebraMap B₀ F)) := fun g => by
    rw [← sum_fiberwise univ idx]
    exact sum_congr rfl fun b _ => by
      rw [map_sum]; exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
  refine (handDown_sound w v (fun b => ∑ j with idx j = b, (f j : B₀[X]).map (algebraMap B₀ F))
    ((Pr_congr fun q => forall_congr' fun a => ?_).trans_le (h f hf))).mono fun o ho e => ho ?_
  · exact Eq.congr_left (key fun b => (w q a b).toAddMonoidHom)
  · have := key fun b => DistribSMul.toAddMonoidHom F[X] (eqw o.1 b)
    simp only [DistribSMul.toAddMonoidHom_apply] at this
    rw [this]
    simpa only [fold, C_mul', Set.mem_ofPred_eq] using e
end

variable {P St St' Wit Wit' : Type} {Rel : St → Wit → Prop} {first : Proto P} {st : P → St}
  {valid : P → Wit' → Prop} {ext : P → Wit' → Option Wit} {next : P → Proto (Outcome St' Wit')}

theorem compose_knowledge (h : first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w)
    (h' : ∀ p, (next p).Knowledge fun _ => valid p) :
    (first.bind fun p => (next p).bind fun o =>
      .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 (h.mono fun p hp => (Proto.rbr_bind _ _).2 ((h' p).mono ?_))
  intro o ho ha
  obtain ⟨f, e, hf⟩ := ho ha
  obtain ⟨w, e', hw⟩ := hp f hf
  exact ⟨w, Option.mem_bind_iff.2 ⟨f, e, e'⟩, hw⟩

lemma Proto.All.mono {good good' : O → Prop} (h : ∀ o, good o → good' o) {π : Proto O} :
    π.All good → π.All good' := by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact fun s m => ih m (s m)
  | coin _ _ _ ih => exact fun s c => ih c (s c)

theorem compose_doomed (h : first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w)
    (h' : ∀ p, (next p).Doomed fun _ => valid p) :
    (first.bind fun p => (next p).bind fun o =>
      .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩).Doomed Rel := by
  induction first with
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih =>
    obtain ⟨bad, b1, b2⟩ := h
    exact Or.inr ((Pr_mono fun c hc => by_contra fun hb => hc (ih c (b2 c hb))).trans b1)
  | done p =>
    have := h' p
    show ((next p).bind _).Doomed Rel
    generalize next p = π at this
    induction π with
    | done o => exact this
    | send _ _ ih => exact fun m => ih m (this m)
    | coin _ _ _ ih =>
      rcases this with ⟨_, f, hf, ha⟩ | hb
      · obtain ⟨w, e, hw⟩ := h f hf
        exact Or.inl ⟨_, w, hw, fun c => (Proto.all_bind _ _).2 ((ha c).mono fun o ho =>
          ⟨rfl, Option.mem_bind_iff.2 ⟨f, ho.2, e⟩⟩)⟩
      · exact Or.inr ((Pr_mono fun c hc hd => hc (ih c hd)).trans hb)
end PolyMultLevels
