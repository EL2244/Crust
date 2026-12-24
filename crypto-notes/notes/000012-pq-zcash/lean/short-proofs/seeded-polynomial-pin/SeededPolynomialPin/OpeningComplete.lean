import SeededPolynomialPin.RowRoundCompleteness
import SeededPolynomialPin.SeededPolynomialPin
/-! Completeness of the whole opening: the verifier of opening_sound_sharp accepts an honest prover. -/
open Polynomial Finset EvaluationGadget
set_option linter.unusedSectionVars false
namespace OneTreeOpening
variable {B F ι : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

lemma glue {A : Type} (hist : List F) (a0 : A) (σ : F → List F → A) :
    ∃ τ : List F → A, τ hist = a0 ∧ ∀ ρ h, (ρ :: hist) <:+ h → τ h = σ ρ h := by
  classical
  refine ⟨fun h => if h = hist then a0 else σ (h.getD (h.length - hist.length - 1) 0) h, by simp, ?_⟩
  rintro ρ _ ⟨p, rfl⟩
  have : p ++ ρ :: hist ≠ hist := fun e => by
    have := congrArg List.length e
    simp at this
    omega
  have e : (p ++ ρ :: hist).length - hist.length - 1 = p.length := by simp; omega
  simp only [this, if_false, e]
  simp

lemma val_congr {mu : ℕ} (ν : ℕ → F) (P P' : List F → F[X]) (fin fin' : List F → (Fin mu → F) → F → ℚ) :
    ∀ l hist U y, (∀ h, hist <:+ h → P h = P' h ∧ fin h = fin' h) →
      val ν P fin l hist U y = val ν P' fin' l hist U y
  | [], hist, U, y, H => by simp only [EvaluationGadget.val, (H hist List.suffix_rfl).2]
  | R :: l, hist, U, y, H => by
    rw [EvaluationGadget.val, EvaluationGadget.val, (H hist List.suffix_rfl).1]
    split_ifs
    · congr 1
      exact sum_congr rfl fun ρ _ => val_congr ν P P' fin fin' l _ _ _ fun h hh =>
        H h ((List.suffix_cons _ _).trans hh)
    · rfl

abbrev GLoc (B F : Type) [Field B] [Field F] := F[X] × F[X] × (F → B[X])

/-- The honest prover passes the whole gadget, up to the queries. -/
lemma gadget_complete {π : Par B F ι} {lr n} (hπ : π.OK lr n) (hFo : π.Fo.Nonempty) (S : Finset ι) (V : ι → F)
    (bw : ℕ → F) {G : F[X]} (hG : G.degree < (π.mu * π.H : ℕ))
    (hV : ∀ x ∈ S, V x = G.eval (algebraMap B F (π.pt x))) :
    ∀ l, (∀ R ∈ l, Function.Injective fun i : Fin R => π.ν i) → ∀ hist U y, St π.H 1 G bw U y →
      ∃ τ : List F → GLoc B F, val π.ν (fun h => (τ h).1)
        (finQ π S V bw (fun h => (τ h).2.1) fun h => (τ h).2.2) l hist U y = qVal π S
  | [], _, hist, U, y, ⟨g, hg, hy⟩ => by
    classical
    refine ⟨fun _ => (0, comb (U ()) G, fun z => br (π.pb z) π.mu (uhat (U ()) * G)), ?_⟩
    have e : g () = comb (U ()) G := by simpa using (hg ()).2.symm
    have hy' : ip π.H (foldW bw (U ())) (comb (U ()) G) = y := by
      rw [← hy, ← e]; exact (Fintype.sum_unique (fun t : Unit => ip π.H (foldW bw (U t)) (g t))).symm
    simp only [EvaluationGadget.val, finQ]
    rw [if_pos ⟨degree_comb hπ.mu _ _ hG, hy'⟩, sum_congr rfl (g := fun _ => qVal π S)]
    · have : (#π.Fo : ℚ) ≠ 0 := by exact_mod_cast hFo.card_pos.ne'
      simp [this]
    · intro z hz
      obtain ⟨-, h2, h3, h4⟩ := final_checks_complete hπ.mu (π.pb z) (U ()) hG
      rw [hπ.pb z hz, ← (π.pb z).finrank] at h3
      rw [← (π.pb z).finrank] at h2
      rw [if_pos ⟨h2, h3⟩, filter_true_of_mem]
      intro x hx
      rw [hV x hx]; exact h4 _
  | R :: l, hν, hist, U, y, h => by
    obtain ⟨s, h1, h2, h3⟩ := fold_round_complete 1 G bw _ (hν R (by simp)) U y h
    choose σ hσ using fun ρ => gadget_complete hπ hFo S V bw hG hV l (fun R hR => hν R (by simp [hR]))
      (ρ :: hist) _ _ (h3 ρ)
    obtain ⟨τ, t0, t1⟩ := glue hist ((s, 0, 0) : GLoc B F) σ
    refine ⟨τ, ?_⟩
    rw [EvaluationGadget.val]
    have e : (τ hist).1 = s := by rw [t0]
    beta_reduce
    rw [e, if_pos ⟨h1, h2⟩, sum_congr rfl (g := fun _ => qVal π S)]
    · simp
    · intro ρ _
      rw [← hσ ρ]
      refine val_congr _ _ _ _ _ _ _ _ _ fun h hh => ⟨by rw [t1 ρ h hh], ?_⟩
      funext u y
      unfold finQ
      beta_reduce
      rw [t1 ρ h hh]

abbrev RLoc (B F : Type) [Field B] [Field F] := F[X] × F × F × F × (F → List F → GLoc B F)

def toP (τ : List F → RLoc B F) : Prover B F :=
  ⟨fun h => (τ h).1, fun h => (τ h).2.1, fun h => (τ h).2.2.1, fun h => (τ h).2.2.2.1,
    fun h b g => ((τ h).2.2.2.2 b g).1, fun h b g => ((τ h).2.2.2.2 b g).2.1,
    fun h b g => ((τ h).2.2.2.2 b g).2.2⟩

lemma valRows_congr (π : Par B F ι) (τ τ' : List F → RLoc B F) (S : Finset ι) (Vp Vm : ι → F) :
    ∀ lr hist V a l c, (∀ h, hist <:+ h → τ h = τ' h) →
      valRows π (toP τ) S Vp Vm lr hist V a l c = valRows π (toP τ') S Vp Vm lr hist V a l c
  | [], hist, V, a, l, c, H => by simp only [valRows, valMerge, toP, H hist List.suffix_rfl]
  | R :: lr, hist, V, a, l, c, H => by
    have e : (toP τ).row hist = (toP τ').row hist := by simp only [toP, H hist List.suffix_rfl]
    rw [valRows, valRows, e]
    split_ifs
    · congr 1
      exact sum_congr rfl fun ρ _ => valRows_congr π τ τ' S Vp Vm lr _ _ _ _ _ fun h hh =>
        H h ((List.suffix_cons _ _).trans hh)
    · rfl

lemma rows_complete {π : Par B F ι} {n} (hFo : π.Fo.Nonempty) (S : Finset ι) {Vp Vm : ι → F} {Np Nm : F[X]}
    (hp : ∀ x ∈ S, Vp x = Np.eval (algebraMap B F (π.pt x)))
    (hm : ∀ x ∈ S, Vm x = Nm.eval (algebraMap B F (π.pt x))) :
    ∀ lr, π.OK lr n → ∀ hist V a l c (N : Idx lr → F[X]),
      (∀ t, ∀ x ∈ S, V t x = (N t).eval (algebraMap B F (π.pt x))) →
      Alive (π.mu * π.H) 1 Np Nm N a l c →
      ∃ τ, valRows π (toP τ) S Vp Vm lr hist V a l c = (1 - 1 / Fintype.card F) * qVal π S
  | [], hπ, hist, V, a, l, c, N, hN, ⟨p, p1, p2, ⟨m, m1, m2⟩, g, hg, hy⟩ => by
    classical
    rw [one_mul] at p2 m2
    subst p2 m2
    have e : N () = g () := by simpa using (hg ()).2
    have hy' : ip (π.mu * π.H) (a ()) (N ()) + ip (π.mu * π.H) l Np = c := by
      rw [e, ← eq_sub_iff_add_eq, ← hy]
      exact (Fintype.sum_unique (fun t : Unit => ip (π.mu * π.H) (a t) (g t))).symm
    have dG : ∀ b : F, (N () + b • Np + b ^ 2 • Nm).degree < (π.mu * π.H : ℕ) := fun b =>
      mem_degreeLT.1 (add_mem (add_mem (mem_degreeLT.2 (e ▸ (hg ()).1))
        (Submodule.smul_mem _ _ (mem_degreeLT.2 p1))) (Submodule.smul_mem _ _ (mem_degreeLT.2 m1)))
    have key : ∀ b : F, ∃ τ : List F → GLoc B F, b ≠ 0 → val π.ν (fun h => (τ h).1)
        (finQ π S (fun x => V () x + b * Vp x + b ^ 2 * Vm x) (fun d => a () d + l d / b)
          (fun h => (τ h).2.1) fun h => (τ h).2.2) π.lg [] (fun t j => if π.e t = j then 1 else 0)
          (c + b * (ip (π.mu * π.H) (a ()) Np + ip (π.mu * π.H) l Nm) + ip (π.mu * π.H) l (N ()) / b
            + b ^ 2 * ip (π.mu * π.H) (a ()) Nm) = qVal π S := fun b => by
      by_cases hb : b = 0
      · exact ⟨0, fun h => absurd hb h⟩
      obtain ⟨τ, h⟩ := gadget_complete hπ hFo S (fun x => V () x + b * Vp x + b ^ 2 * Vm x)
        (fun d => a () d + l d / b) (dG b) (fun x hx => by simp [hN () x hx, hp x hx, hm x hx]) π.lg hπ.νg [] _ _
        (by
          have := (step_init (H := π.H) (D := 1) (Nm := 1) (E := 1) (N := N () + b • Np + b ^ 2 • Nm) hπ.mu
            one_ne_zero (by simp) (fun d => a () d + l d / b) π.e _).2 ⟨_, dG b, (one_mul _).symm, rfl⟩
          rwa [one_mul, complete_b _ _ _ _ _ _ hb, hy'] at this)
      exact ⟨τ, fun _ => h⟩
    choose σ hσ using key
    refine ⟨fun _ => (0, ip (π.mu * π.H) (a ()) Np + ip (π.mu * π.H) l Nm, ip (π.mu * π.H) l (N ()),
      ip (π.mu * π.H) (a ()) Nm, σ), ?_⟩
    simp only [valRows, valMerge, toP]
    rw [sum_congr rfl (g := fun b => if b ≠ 0 then qVal π S else 0) fun b _ => by
      split_ifs with hb
      · exact hσ b hb
      · rfl]
    have hc : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← sum_filter, sum_const, filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _), card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
    field_simp
    simp [mul_comm]
  | R :: lr, hπ, hist, V, a, l, c, N, hN, h => by
    obtain ⟨s, h1, h2, h3⟩ := complete_row (J := Idx lr) 1 Np Nm π.ν (hπ.νr R (by simp)) N a l c h _
      (hπ.pad R (by simp) hist l)
    choose σ hσ using fun ρ => rows_complete hFo S hp hm lr hπ.tail (ρ :: hist)
      (fun t x => ∑ i, (lw π.ν R i).eval ρ * V (i, t) x) _ _ _ _
      (fun t x hx => by
        rw [eval_finsetSum]; exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, hN (i, t) x hx]) (h3 ρ)
    obtain ⟨τ, t0, t1⟩ := glue hist ((s, 0, 0, 0, 0) : RLoc B F) σ
    refine ⟨τ, ?_⟩
    have e : (toP τ).row hist = s := by simp only [toP, t0]
    rw [valRows, e, if_pos ⟨h1, h2⟩, sum_congr rfl (g := fun _ => (1 - 1 / Fintype.card F) * qVal π S)]
    · simp
    · intro ρ _
      rw [← hσ ρ]
      exact valRows_congr _ _ _ _ _ _ _ _ _ _ _ _ (t1 ρ)

/-- If the words are polynomials of degree below k on S and the claim is true, some prover is accepted whenever
b ≠ 0 and the queries fall in S. -/
theorem opening_complete {π : Par B F ι} {lr n} (hπ : π.OK lr n) (hFo : π.Fo.Nonempty) {w : ℕ} {α : Type}
    [Fintype α] (U : Fin w → ι → B) (S : Finset ι) (θ : α → F) (rf : Idx lr → Fin w) (rp rm : α → Fin w)
    (q : Fin w → B[X]) (hq : ∀ i, (q i).degree < (π.mu * π.H : ℕ))
    (hU : ∀ i, ∀ x ∈ S, U i x = (q i).eval (π.pt x)) (a : Idx lr → ℕ → F) (c0 : F)
    (hc : ∑ t, ip (π.mu * π.H) (a t) ((q (rf t)).map (algebraMap B F)) = c0) :
    ∃ P, acc π P U S θ rf rp rm a c0 = (1 - 1 / Fintype.card F) * qVal π S := by
  have ev : ∀ i, ∀ x ∈ S, algebraMap B F (U i x) =
      ((q i).map (algebraMap B F)).eval (algebraMap B F (π.pt x)) := fun i x hx => by
    rw [hU i x hx, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have dg : ∀ rr : α → Fin w, (∑ j, θ j • (q (rr j)).map (algebraMap B F)).degree < (π.mu * π.H : ℕ) :=
    fun rr => mem_degreeLT.1 (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (mem_degreeLT.2 (by rw [degree_map]; exact hq _)))
  obtain ⟨τ, h⟩ := rows_complete hFo S (Np := ∑ j, θ j • (q (rp j)).map (algebraMap B F))
    (Nm := ∑ j, θ j • (q (rm j)).map (algebraMap B F))
    (Vp := fun x => ∑ j, θ j * algebraMap B F (U (rp j) x))
    (Vm := fun x => ∑ j, θ j * algebraMap B F (U (rm j) x))
    (fun x hx => by simp [eval_finsetSum, ev _ x hx]) (fun x hx => by simp [eval_finsetSum, ev _ x hx])
    lr hπ [] (fun t x => algebraMap B F (U (rf t) x)) a 0 c0 (fun t => (q (rf t)).map (algebraMap B F))
    (fun t => ev _) ⟨_, dg rp, (one_mul _).symm, ⟨_, dg rm, (one_mul _).symm⟩, _,
      fun t => ⟨by rw [degree_map]; exact hq _, (one_mul _).symm⟩, by simpa [ip] using hc⟩
  exact ⟨_, h⟩

/-- The honest response to the seed has degree below k + r and agrees with U_z at every point. -/
theorem pin_complete {B2 : Type} [Field B2] [Algebra B B2] [Fintype ι] (pt : ι → B) {w k r : ℕ}
    (q : Fin w → B[X]) (hq : ∀ i, (q i).degree < k) (f0 : B2[X]) (h0 : f0.degree < (k + r : ℕ))
    (s : Fin (r + 1) → B2 × B2) : ∃ g : B2[X], g.degree < (k + r : ℕ) ∧
      SeededPinCounts.agree pt (fun i x => (q i).eval (pt x)) (fun x => f0.eval (algebraMap B B2 (pt x))) s g
        = univ := by
  classical
  refine ⟨f0 + ∑ i, SeededPinCounts.zpoly s i * (q i).map (algebraMap B B2), ?_, ?_⟩
  · refine mem_degreeLT.1 (add_mem (mem_degreeLT.2 h0) (Submodule.sum_mem _ fun i _ => mem_degreeLT.2 ?_))
    refine SeededPinCounts.deg_mul_lt (d := r) (n := k) ?_ (by rw [degree_map]; exact hq i) (by omega)
    exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · refine filter_true_of_mem fun x _ => ?_
    simp [SeededPinCounts.Uz, eval_finsetSum, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
end OneTreeOpening
#print axioms OneTreeOpening.pin_complete
#print axioms OneTreeOpening.opening_complete
