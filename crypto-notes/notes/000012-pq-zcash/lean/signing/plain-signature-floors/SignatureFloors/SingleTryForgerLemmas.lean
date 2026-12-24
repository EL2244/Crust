-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.LearnerBridge
/-! The lower bound's generic forger, making one try in the plain game. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma CellLearner.law_nonempty {Ω : Type} [Fintype Ω] (L : Law Ω) : Nonempty Ω := by
  by_contra h
  have := L.sum_one
  rw [not_nonempty_iff] at h
  simp at this

/-- Ver accepted and each cell it took from the table c has that value in tb -/
def CellLearner.GoodT (tb c : X → Option Y) (r : S × Bool × List X) : Prop :=
  r.2.1 = true ∧ ∀ x ∈ r.2.2, ∀ y, c x = some y → tb x = some y

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

lemma tryT_depthR (h : sc.Hyp pa) (sk' pk ρ) : (sc.tryT sk' pk ρ).Depth pa.q :=
  (Q.Depth.bind (fun _ => Q.Depth.traceK _ (h.bd.ver _ _ _)) (h.bd.sign _ _ _)).mono h.hq
lemma tryT_VR (h : sc.Hyp pa) (sk' pk ρ g) : ((sc.tryT sk' pk ρ).run g).2.2.length ≤ pa.v := by
  simp only [tryT, Q.run_bind, Q.run_traceK]; exact (h.bd.ver _ _ _).len g

lemma goodT_ver {sk' pk ρ} {tb c : X → Option Y} {f : X → Y} (hf : ∀ x y, tb x = some y → f x = y)
    (h : GoodT tb c ((sc.tryT sk' pk ρ).run (over c f))) :
    (sc.Ver pk ρ.1 ((sc.tryT sk' pk ρ).run (over c f)).1).run f = true := by
  simp only [GoodT, tryT, Q.run_bind, Q.run_traceK] at h ⊢
  refine (Q.congr _ (f := over c f) (g := f) fun x hx => ?_).1.trans h.1
  cases hc : c x with
  | none => simp [over, hc]
  | some y => simp [over, hc, hf x y (h.2 x hx y hc)]

def valR (pk : PK) (tb : X → Option Y) (w : SK × (X → Option Y)) : ℝ :=
  sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' => ind (GoodT tb w.2 ((sc.tryT w.1 pk ρ).run (over w.2 f')))

lemma stop_setfR {B : (Om X Y M R0 R pa) → Finset X} (hB : Stop Om.f sc.infoR B) (ω : (Om X Y M R0 R pa)) (g : X → Y)
    (hg : ∀ x ∈ (sc.dom ω fun _ => True) ∪ B ω, g x = ω.f x) :
    sc.infoR (ω.setf g) = sc.infoR ω ∧ ((sc.dom (ω.setf g) fun _ => True) = sc.dom ω fun _ => True) ∧
      B (ω.setf g) = B ω ∧ tabf g (B ω) = tabf ω.f (B ω) := by
  obtain ⟨a1, a2⟩ := sc.infoR_setf ω g fun x hx => hg x (mem_union_left _ hx)
  exact ⟨a1, a2, hB ω _ a1 fun x hx => hg x (mem_union_right _ hx),
    tabf_congr fun x hx => hg x (mem_union_right _ hx)⟩

/-- real ≥ ideal on closed states -/
lemma realR (h : sc.Hyp pa) {B : (Om X Y M R0 R pa) → Finset X} (hB : Stop Om.f sc.infoR B) {e : ℝ} (he : 0 ≤ e)
    (w : Info X Y M PK S pa × (X → Option Y) → SK × (X → Option Y))
    (hw : ∀ b x, (w b).2 x = none → b.2 x = none) :
    (1 - pa.q * e) * ((sc.PO pa).E fun ω =>
      ind (Closed Om.f sc.infoR (sc.PO pa) (fun ω => sc.dom ω fun _ => True) e (sc.infoR ω)
        (tabf ω.f (B ω))) * sc.valR (sc.pkO ω) (tabf ω.f (B ω)) (w (sc.infoR ω, tabf ω.f (B ω))))
    ≤ (sc.PO pa).E fun ω => sc.rho.E fun ρ => ind (GoodT (tabf ω.f (B ω))
        (w (sc.infoR ω, tabf ω.f (B ω))).2 ((sc.tryT (w (sc.infoR ω, tabf ω.f (B ω))).1
          (sc.infoR ω).1 ρ).run (over (w (sc.infoR ω, tabf ω.f (B ω))).2 ω.f))) := by
  let F : (Om X Y M R0 R pa) → Info X Y M PK S pa × (X → Option Y) := fun ω => (sc.infoR ω, tabf ω.f (B ω))
  let ψ := fun (ρ : M × R) (f' : X → Y) (b : Info X Y M PK S pa × (X → Option Y)) =>
    ind (Closed Om.f sc.infoR (sc.PO pa) (fun ω => sc.dom ω fun _ => True) e b.1 b.2) *
      ind (GoodT b.2 (w b).2 ((sc.tryT (w b).1 b.1.1 ρ).run (over (w b).2 f')))
  let Ys := fun (ρ : M × R) (f' : X → Y) (b : Info X Y M PK S pa × (X → Option Y)) =>
    ((sc.tryT (w b).1 b.1.1 ρ).calls (over (w b).2 f')).toFinset.filter fun y => (w b).2 y = none
  calc _ = sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
          (1 - pa.q * e) * (sc.PO pa).E fun ω => ψ ρ f' (F ω) := by
        simp only [Law.E_mul]
        congr 1
        simp only [valR, ← Law.E_mul]
        rw [Law.E_comm]; congr 1; funext ρ; rw [Law.E_comm]; rfl
    _ ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' => (sc.PO pa).E fun ω =>
          ψ ρ f' (F ω) * ind (∀ y ∈ Ys ρ f' (F ω), y ∉ sc.dom ω fun _ => True) := by
        refine Law.E_mono _ fun ρ => Law.E_mono _ fun f' =>
          avoid (sc.PO pa) (fun ω => sc.dom ω fun _ => True) F (ψ ρ f') (Ys ρ f') pa.q he
          (fun b => mul_nonneg (ind_nonneg _) (ind_nonneg _))
          (fun b => (card_filter_le _ _).trans ((List.toFinset_card_le _).trans
            ((sc.tryT_depthR h _ _ _).len _))) ?_
        rintro b hb y hy ⟨ω0, rfl⟩
        have hc : Closed Om.f sc.infoR (sc.PO pa) (fun ω => sc.dom ω fun _ => True) e
            (F ω0).1 (F ω0).2 := by
          by_contra hn; exact hb (by simp only [ψ]; rw [ind_neg hn, zero_mul])
        have := (hc y (hw _ _ (mem_filter.1 hy).2)).le
        simpa only [F, hB.cls] using this
    _ = (sc.PO pa).E fun ω => (Law.pi sc.μ).E fun f' => sc.rho.E fun ρ =>
          ψ ρ f' (F ω) * ind (∀ y ∈ Ys ρ f' (F ω), y ∉ sc.dom ω fun _ => True) := by
        rw [Law.E_comm, Law.E_comm (sc.PO pa)]; congr 1; funext f'; rw [Law.E_comm]
    _ ≤ _ := by
        refine le_trans ?_ (sc.PO_stop (fun ω => (sc.dom ω fun _ => True) ∪ B ω) (fun ω g hg => by
          obtain ⟨-, a2, a3, -⟩ := sc.stop_setfR hB ω g hg
          rw [a2, a3]) _).ge
        refine Law.E_mono _ fun ω => Law.E_mono _ fun f' => Law.E_mono _ fun ρ => ?_
        obtain ⟨a1, -, a3, a4⟩ := sc.stop_setfR hB ω
          (fun x => if x ∈ (sc.dom ω fun _ => True) ∪ B ω then ω.f x else f' x) fun x hx => if_pos hx
        simp only [Om.setf_f, a1, a3, a4, ψ, ← ind_and']
        refine ind_mono fun ⟨⟨_, h2⟩, h3⟩ => ?_
        rw [(Q.congr _ (f := over (w (F ω)).2 f') fun x hx => ?_).1]
        · exact h2
        · cases hc : (w (F ω)).2 x with
          | some y => simp only [F] at hc; simp [over, F, hc]
          | none =>
            have n1 := h3 x (mem_filter.2 ⟨List.mem_toFinset.2 hx, hc⟩)
            have n2 : x ∉ B ω := tabf_none.1 (hw _ _ hc)
            simp only [F] at hc; simp [over, F, hc, n1, n2]

def ccR (O D : Finset X) (f : X → Y) (c : X → Option Y) (g : X → Y) : X → Option Y :=
  fun x => ((tabf f O x).or (c x)).or (tabf g D x)

/-- ideal value of the true strategy (private draw g on dom Z) ≥ beta(H, dom Z) -/
lemma idealR {B O : (Om X Y M R0 R pa) → Finset X} (hB : Stop Om.f sc.infoR B) (hO : ∀ ω, O ω ⊆ B ω)
    (H : (Om X Y M R0 R pa) → SK × (X → Option Y))
    (hm : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ (sc.dom ω fun _ => True) ∪ O ω, g x = ω.f x) →
      O (ω.setf g) = O ω ∧ H (ω.setf g) = H ω) :
    ((sc.PO pa).E fun ω => sc.bet (sc.pkO ω) (ω.tab (O ω)) (sc.dom ω fun _ => True) (H ω).1 (H ω).2)
    ≤ (sc.PO pa).E fun ω => (Law.pi sc.μ).E fun g => sc.valR (sc.pkO ω) (tabf ω.f (B ω))
      ((H ω).1, fun x => (ccR (O ω) (sc.dom ω fun _ => True) ω.f (H ω).2 g x).or (tabf ω.f (B ω) x)) := by
  let Ψ : (Om X Y M R0 R pa) → (X → Y) → M × R → Prop := fun ω u ρ =>
    ((sc.tryT (H ω).1 (sc.pkO ω) ρ).run u).2.1 = true ∧
      ∀ x ∈ ((sc.tryT (H ω).1 (sc.pkO ω) ρ).run u).2.2,
        ((H ω).2 x ≠ none ∨ x ∈ sc.dom ω fun _ => True) → tabf ω.f (O ω) x ≠ none
  let Φ : (Om X Y M R0 R pa) → (X → Y) → ℝ := fun ω u => (Law.pi sc.μ).E fun g => sc.rho.E fun ρ =>
    ind (Ψ ω (over (ccR (O ω) (sc.dom ω fun _ => True) ω.f (H ω).2 g) u) ρ)
  have hΦ : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ (sc.dom ω fun _ => True) ∪ O ω, g x = ω.f x) →
      Φ (ω.setf g) = Φ ω := by
    intro ω g hg
    obtain ⟨a1, a2⟩ := sc.infoR_setf ω g fun x hx => hg x (mem_union_left _ hx)
    obtain ⟨a3, a4⟩ := hm ω g hg
    have a5 : tabf g (O ω) = tabf ω.f (O ω) := tabf_congr fun x hx => hg x (mem_union_right _ hx)
    have a6 : sc.pkO (ω.setf g) = sc.pkO ω := congrArg Prod.fst a1
    funext u
    simp only [Φ, Ψ, a2, a3, a4, a6, Om.setf_f, a5]
    unfold ccR
    simp only [a5]
  refine le_trans (b := (sc.PO pa).E fun ω => Φ ω ω.f) (le_of_eq ?_) ?_
  · rw [sc.PO_stop (fun ω => (sc.dom ω fun _ => True) ∪ O ω) (fun ω g hg => by
      rw [(sc.infoR_setf ω g fun x hx => hg x (mem_union_left _ hx)).2, (hm ω g hg).1])
      fun ω => Φ ω ω.f]
    congr 1; funext ω
    have : ∀ f' : X → Y, Φ (ω.setf fun x => if x ∈ (sc.dom ω fun _ => True) ∪ O ω then ω.f x else f' x)
      = Φ ω := fun f' => hΦ ω _ fun x hx => if_pos hx
    simp only [this, Om.setf_f]
    rw [bet, Law.E_comm, pi_stop sc.μ (fun _ => sc.dom ω fun _ => True) fun _ _ _ => rfl, Law.E_comm]
    congr 1; funext f'; congr 1; funext g; congr 1; funext ρ
    have e : over (ccR (O ω) (sc.dom ω fun _ => True) ω.f (H ω).2 g)
        (fun x => if x ∈ (sc.dom ω fun _ => True) ∪ O ω then ω.f x else f' x) =
        over (ω.tab (O ω)) (over (H ω).2 fun x => if x ∈ (sc.dom ω fun _ => True) then g x else f' x) := by
      funext x
      by_cases h1 : x ∈ O ω <;> by_cases h2 : x ∈ (sc.dom ω fun _ => True) <;>
        cases h3 : (H ω).2 x <;> simp [over, ccR, tabf, Om.tab, h1, h2, h3]
    rw [e]; rfl
  · rw [sc.PO_stop (fun ω => (sc.dom ω fun _ => True) ∪ B ω) (fun ω g hg => by
      obtain ⟨-, a2, a3, -⟩ := sc.stop_setfR hB ω g hg
      rw [a2, a3]) fun ω => Φ ω ω.f]
    refine Law.E_mono _ fun ω => ?_
    have : ∀ f' : X → Y, Φ (ω.setf fun x => if x ∈ (sc.dom ω fun _ => True) ∪ B ω then ω.f x else f' x)
      = Φ ω := fun f' => hΦ ω _ fun x hx => if_pos (union_subset_union_right (hO ω) hx)
    simp only [this, Om.setf_f]
    rw [Law.E_comm]
    refine Law.E_mono _ fun g => ?_
    rw [valR, Law.E_comm]
    refine Law.E_mono _ fun ρ => Law.E_mono _ fun f' => ind_mono fun hΨ => ?_
    have e : over (ccR (O ω) (sc.dom ω fun _ => True) ω.f (H ω).2 g)
        (fun x => if x ∈ (sc.dom ω fun _ => True) ∪ B ω then ω.f x else f' x) =
        over (fun x => (ccR (O ω) (sc.dom ω fun _ => True) ω.f (H ω).2 g x).or (tabf ω.f (B ω) x)) f' := by
      funext x
      by_cases h1 : x ∈ O ω <;> by_cases h2 : x ∈ (sc.dom ω fun _ => True) <;>
        by_cases h4 : x ∈ B ω <;> cases h3 : (H ω).2 x <;> simp [over, ccR, tabf, h1, h2, h3, h4]
    rw [e] at hΨ
    refine ⟨hΨ.1, fun x hx y hy => ?_⟩
    have h5 := hΨ.2 x hx
    by_cases h1 : x ∈ O ω
    · simpa [ccR, tabf, h1, hO ω h1] using hy
    · have h6 : (H ω).2 x = none ∧ x ∉ sc.dom ω fun _ => True := by
        simpa [tabf, h1] using h5
      simpa [ccR, tabf_none.2 h1, h6.1, tabf_none.2 h6.2] using hy

/-- twin step: for H a function of the view, beta(H, dom Z) ≥ beta(H, Hv)/2 on average -/
lemma twinR (h : sc.Hyp pa) (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S) (K : View X Y M R0 R pa → PK)
    (H : View X Y M R0 R pa → SK × (X → Option Y)) :
    1 / 2 * ((sc.PO pa).E fun ω => sc.bet (K (sc.sig st s ω)) (sc.sig st s ω).2.2
      (sc.Hv st s (sc.sig st s ω)) (H (sc.sig st s ω)).1 (H (sc.sig st s ω)).2)
    ≤ (sc.PO pa).E fun ω => sc.bet (K (sc.sig st s ω)) (sc.sig st s ω).2.2
      (sc.dom ω fun _ => True) (H (sc.sig st s ω)).1 (H (sc.sig st s ω)).2 := by
  have hv : (0 : ℝ) < pa.v := by exact_mod_cast h.hv
  unfold bet
  rw [Law.E_comm, Law.E_comm (sc.PO pa), ← Law.E_mul]
  refine Law.E_mono _ fun ρ => ?_
  rw [Law.E_comm, Law.E_comm (sc.PO pa), ← Law.E_mul]
  refine Law.E_mono _ fun f' => ?_
  let r := fun b : View X Y M R0 R pa => (sc.tryT (H b).1 (K b) ρ).run (over b.2.2 (over (H b).2 f'))
  have := avoid (sc.PO pa) (fun ω => sc.dom ω fun _ => True) (sc.sig st s)
    (fun b => ind ((r b).2.1 = true ∧ ∀ x ∈ (r b).2.2, (H b).2 x ≠ none ∨ x ∈ sc.Hv st s b → b.2.2 x ≠ none))
    (fun b => (r b).2.2.toFinset.filter fun y => b.2.2 y = none) pa.v (e := 1 / (2 * pa.v))
    (by positivity) (fun _ => ind_nonneg _)
    (fun b => (card_filter_le _ _).trans ((List.toFinset_card_le _).trans (sc.tryT_VR h ..)))
    (fun b hb y hy _ => by
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      have hG : (r b).2.1 = true ∧ ∀ x ∈ (r b).2.2, (H b).2 x ≠ none ∨ x ∈ sc.Hv st s b →
        b.2.2 x ≠ none := by by_contra hn; exact hb (ind_neg hn)
      have hn : y ∉ sc.Hv st s b := fun hy => hG.2 y (List.mem_toFinset.1 y1) (Or.inr hy) y2
      simp only [Hv, mem_filter, mem_univ, true_and, y2, not_le] at hn
      rw [← (sc.PO pa).rat_mul_eq (sc.sig st s) b (h2 := fun _ => 1) (C := 1) (fun _ => ind_nonneg _)
        fun _ => by simpa using ind_le_one _]
      simp only [one_mul]
      exact mul_le_mul_of_nonneg_right hn.le (Law.E_nonneg _ fun _ => ind_nonneg _))
  rw [show 1 - pa.v * (1 / (2 * pa.v)) = (1 / 2 : ℝ) by field_simp; ring] at this
  refine this.trans (Law.E_mono _ fun ω => ?_)
  rw [← ind_and']
  refine ind_mono fun ⟨⟨g1, g2⟩, g3⟩ => ⟨g1, fun x hx hc hn => ?_⟩
  rcases hc with hc | hc
  · exact g2 x hx (Or.inl hc) hn
  · exact g3 x (mem_filter.2 ⟨List.mem_toFinset.2 hx, hn⟩) hc

end Scheme
end PlainSigFloors
