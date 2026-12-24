import Vrf.Math.Database.Proof.Run
import Vrf.Math.Database.Proof.Timed
import Quantum.Proof.BridgeTop
import Quantum.Proof.BaseTop
import Quantum.Proof.BaseLaw
/-! # The quantum bound -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Finset Compressed Common.Walk MeasureTheory
open scoped ENNReal
variable {X Y K B σ ι α : Type} [Fintype Y] [Nonempty Y] {Γ : Game X Y K B σ ι} {S : Regs} {N : ℕ} {δ η τ l : ℝ}
  {cost : σ → ℝ≥0∞} {E : σ → Entries X Y → Prop} {s : σ}

variable (Γ N E τ) in
/-- A plan on each finite set of cells, whose value at the start is at most τ. -/
def Planned : Prop := ∀ (C : Type) [Fintype C] (e : C ↪ X), ∃ t, Plan Γ N e E t ∧ ∀ s ∈ Γ.start.support, ∀ ρ : DB C Y → ℝ,
  (∀ D, 0 ≤ ρ D) → (∀ D, ρ D ≠ 0 → ent e D = ∅) → t N s ρ ≤ τ * √(whole ρ)
variable (ok : Γ.Priced N δ η cost) (P : Planned Γ N τ E) (hl : 0 < l)
include ok P hl
theorem cells_le (hs : s ∈ Γ.start.support) {C : Type} [Fintype C] (e : C ↪ X) {F : Finset X} (hF : ∀ x ∈ F, ∃ j, e j = x)
    (T : Tree S (Call X K) (Call.Reply Y B) α) (hT : TreeIn F T) {q d c : ℕ}
    (cap : T.Caps (fun c => !c matches .step _) (Law.Plain (· matches .ask _) · 1) q d c) (hr : q + c ≤ N) {ψ} (hψ : mass ψ = 1) :
    mean (seen Γ) (T.shadow ψ) (fun _ => none, s, ∅) (mark E) ≤
      .ofReal (1 + l) * mean (seen Γ) (T.shadow ψ) (fun _ => none, s, ∅) (paid cost) + .ofReal ((1 + 1 / l) * τ ^ 2) := by
  obtain ⟨t, plan, top⟩ := P C e
  have tie (φ : σ × Entries X Y → ℝ≥0∞) : Fintype.card (C → Y) * mean (seen Γ) (T.shadow ψ) (fun _ => none, s, ∅) (fun r => φ r.2.2) =
      summed Γ e T φ (start ψ) (s, ∅) := (lazy_whole Γ e hF (fun r => φ r.2) _ (inside_shadow T hT ψ) _ s ∅).trans
    (sum_congr rfl fun h _ => mean_eq_form _ _ _ cap (fun f u hf => law_still _ hf u) hψ _)
  have e0 : ent e (fun _ => none : DB C Y) = ∅ := by simp [ent, entries]
  have sup (D) (h : wts (fun _ => none : DB C Y) (start ψ) D ≠ 0) : D = fun _ => none := start_rho ψ D h
  have run := (plan.run (start ψ) (s := s) (n := 0) ok hF T hT cap hr (fun _ => none) (fun _ _ _ _ _ => nofun)
    (fun D h => by simp [sup D h, entries]) (by omega)).2 l hl
  have w0 : won Γ e s (wts (fun _ => none : DB C Y) (start ψ)) = 0 := sum_eq_zero fun D _ => by
    split_ifs with h
    · by_contra z; rw [sup D z, e0] at h; exact (ok.ok.empty s hs).1 h
    · rfl
  have all : whole (wts (fun _ => none : DB C Y) (start ψ)) = Fintype.card (C → Y) := by
    simp only [whole, wt, if_true, wts, sum_rho, Tie.nrm_eq_mass, start]
    simp [show (mass fun z => ψ z) = 1 from hψ]
  have b := pow_le_pow_left₀ (plan.nonneg ..) (top s hs _ (rho_nonneg _ _) fun D h => by rw [sup D h, e0]) 2
  rw [mul_pow, all, Real.sq_sqrt (Nat.cast_nonneg _)] at b
  rw [ok.free s hs, zero_mul, mul_zero, add_zero, w0, ENNReal.ofReal_zero, zero_add, e0, ← tie, ← tie] at run
  refine (ENNReal.mul_le_mul_iff_right (a := Fintype.card (C → Y)) (by simp) (by simp)).1 (run.trans ?_)
  rw [mul_add, mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_comm (Fintype.card (C → Y) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)
theorem tree_le (hs : s ∈ Γ.start.support) (T : Tree S (Call X K) (Call.Reply Y B) α) {q d c : ℕ}
    (cap : T.Caps (fun c => !c matches .step _) (Law.Plain (· matches .ask _) · 1) q d c) (hr : q + c ≤ N) {ψ} (hψ : mass ψ = 1) :
    mean (seen Γ) (T.shadow ψ) (fun _ => none, s, ∅) (mark E) ≤
      .ofReal (1 + l) * mean (seen Γ) (T.shadow ψ) (fun _ => none, s, ∅) (paid cost) + .ofReal ((1 + 1 / l) * τ ^ 2) := by
  refine (stop_sup T _ _ cap ψ _).trans (iSup_le fun F => (mean_mono _ _ _ fun ⟨a, u⟩ => ?_).trans
    ((cells_le ok P hl hs (Function.Embedding.subtype (· ∈ F)) (fun x h => ⟨⟨x, h⟩, rfl⟩) _ (stop_in T) (stop_caps T cap) hr hψ).trans
      (add_le_add (mul_le_mul_right (stop_paid T Γ ok.rises ..) _) le_rfl)))
  cases a
  exacts [zero_le, le_rfl]
omit hl in
theorem relay_le {Q : Type} {R : Q → Type} (A : Attacker Unit Q R α) {o} {q d h n : ℕ} (hA : A.Caps o 1 q d h) (hN : q + h + n ≤ N)
    (H : σ → Relay R (Call.Reply (X := X) (K := K) Y B))
    (hH : ∀ s, (H s).Fits o (· matches .ask _) (fun c => !c matches .step _) (A.shadow ()) 1 n) {c : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hs : spent Γ (fun s => (fun _ => ()) <$> (H s).run (A.shadow ())) cost ≤ .ofReal c) :
    chance Γ (fun s => (fun _ => ()) <$> (H s).run (A.shadow ())) E ≤ (τ + √c) ^ 2 := by
  rw [chance_eq]
  refine root_of_linear hc hτ fun l hl => le_trans ?_ (add_le_add (mul_le_mul_right hs _) le_rfl)
  rw [spent_eq, ← tsum_const Γ.start (.ofReal (_ * _)), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  simp only [mul_left_comm (ENNReal.ofReal (1 + l)), ← mul_add]
  refine weighted_le _ fun s hs => ?_
  have : Nonempty α := nonempty_of_host (seen Γ) ((H s).run (A.shadow ())) (fun _ => none, s, ∅)
  obtain ⟨Ω, _, μ, _, T, hT, hm⟩ := bridge _ _ _ _ _ A (H s) o _ _ 1 q d h (hH s).1 hA fun _ u => ⟨1, u⟩
  rw [(hm _ (seen Γ) _ _).2, (hm _ (seen Γ) _ _).2, ← lintegral_const_mul _ (hm _ (seen Γ) _ _).1]
  refine (lintegral_mono fun g => tree_le ok P hl hs (T g) (bridgeCounts.2 _ _ _ _ _ _ _ _ _ _ (((hT g).1).mono ?_ le_rfl le_rfl le_rfl)
    ((hT g).2.2 _ n (hH s))) (by omega) hA.1).trans_eq (by rw [lintegral_add_right _ measurable_const]; simp)
  rintro _ ⟨f, u, v, hf, rfl⟩
  exact bridgeCounts.1 _ _ _ _ _ (H s) o _ 1 1 f u v (hH s).1 hf
omit ok P hl
variable [Fintype ι] {ε : ℝ}
theorem lev_top (ok : Γ.Ok N δ η ε) (hs : s ∈ Γ.start.support) {C : Type} [Fintype C] (e : C ↪ X) {ρ : DB C Y → ℝ}
    (h : ∀ D, ρ D ≠ 0 → ent e D = ∅) : lev (2 * √η) (level Γ e s ρ) N Γ.top =
      √(Fintype.card ι) * (N.choose Γ.top * (2 * √η) ^ Γ.top) * √(whole ρ) := by
  rw [lev_start fun k => ?_]
  · simp only [level, whole, wt, Nat.zero_le, sum_const, card_univ, nsmul_eq_mul, if_true]
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  · refine (congrArg _ (sum_eq_zero fun i _ => sum_eq_zero fun D _ => ?_)).trans Real.sqrt_zero
    split_ifs with a
    · by_contra z; simp [h D z, (ok.empty s hs).2] at a
    · rfl
theorem quantumPays : QuantumPays := by
  intro Q α R A o q d h n J top κ δ η c hA hκ hδ hη hc N b X Y K B σ ι _ _ _ Γ H cost ok hJ ht hH P hs
  subst ht
  have two {x : ℝ} (hx : 0 ≤ x) : 2 * √x ≤ √(κ * x) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hb : √(Fintype.card ι) * (N.choose Γ.top * (2 * √η) ^ Γ.top) ≤ b := by
    have := two hη
    simp only [b]
    gcongr
  have b0 : 0 ≤ b := by positivity
  refine ⟨relay_le ok (fun C _ e => ⟨_, plan_wins ok.ok, fun s hs ρ _ h => ?_⟩) A hA le_rfl H hH hc (by positivity) hs, ?_⟩
  · rw [lev_top ok.ok hs e h, ← add_mul, ← mul_assoc]
    have := two hδ
    gcongr
  · have := relay_le (τ := b) (E := Γ.Heavy) ok.ok.mute (fun C _ e => ⟨_, plan_heavy ok.ok, fun s hs ρ _ h => by
      rw [lev_top ok.ok hs e h]; gcongr⟩) A hA le_rfl H hH le_rfl b0 (by simp [spent])
    rwa [chance_mute, Real.sqrt_zero, add_zero] at this
theorem quantum : Quantum := fun Q α R A o q d h n m J top δ η ε hA hδ hη hε _ =>
  (quantumPays Q α R A o q d h n J top 10 δ η (m * ε) hA (by norm_num) hδ hη (by positivity)).resists
theorem sharp : Sharp := fun Q α R A o q d h n m J top δ η ε hA hδ hη hε =>
  (quantumPays Q α R A o q d h n J top 4 δ η (m * ε) hA le_rfl hδ hη (by positivity)).resists
end Vrf.Database
