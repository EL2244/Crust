import Vrf.Select.Proof.Plan
import Vrf.Qrom.Proof.Plant.Core
/-! # A tree under hosts that follow a table is a process -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Vrf.Qrom Matrix
open scoped ENNReal
variable {Q X α β σ : Type} {R : Q → Type} {W : X → Type} {S : Regs}

theorem nsq_mass (ψ : S.Basis → ℂ) : nsq ψ = .ofReal (mass ψ) := by
  rw [nsq, mass, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun b _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
theorem nsq_root {B : Type} [Fintype B] (c : ℝ≥0∞) (hc : c ≠ ⊤) (ψ : Vec B) : nsq ((√c.toReal : ℂ) • ψ) = c * nsq ψ := by
  simp only [nsq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow]
  refine Finset.sum_congr rfl fun b _ => congrArg (· * _) ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
theorem Skel.Caps.weaken {T : Skel X α} {q d h q' d' h'} (c : T.Caps q d h) (hq : q ≤ q') (hd : d ≤ d') (hh : h ≤ h') :
    T.Caps q' d' h' := by
  induction T generalizing q d h q' d' h' with
  | ret a => trivial
  | node ι κ k ih =>
    cases κ with
    | free => exact fun i => ih i (c i) hq hd hh
    | ask x => exact ⟨c.1.trans hh, fun i => ih i (c.2 i) hq hd (Nat.sub_le_sub_right hh _)⟩
    | layer w => exact ⟨c.1.trans hq, c.2.1.trans hd, fun i => ih i (c.2.2 i) (Nat.sub_le_sub_right hq _) (Nat.sub_le_sub_right hd _) hh⟩

/-- Hosts H u that read the table u at the point pt x of a call alone. -/
structure Follows (H : Table W → (x : Q) → σ → PMF (R x × σ)) (pt : Q → Option X) (a o : Q → Bool) : Prop where
  still : ∀ u, Still a (H u)
  some : ∀ x k, pt x = some k → o x ∧ ∃ r : W k → R x, ∀ u s, H u x s = .pure (r (u k), s)
  none : ∀ x, pt x = none → ∀ u u' s, H u x s = H u' x s
variable {H : Table W → (x : Q) → σ → PMF (R x × σ)} {pt : Q → Option X} {a o : Q → Bool}
theorem Follows.reads [Zero β] (F : Follows H pt a o) (s : σ) {f : Prog Q R β} {j : ℕ} (u : Reads a o f j) (hj : j ≤ 1) :
    ∃ t : Finset X, t.card ≤ j ∧ ∀ g g' : Table W, (∀ k ∈ t, g k = g' k) → value (H g) s f = value (H g') s f := by
  induction f generalizing j with
  | ret b => exact ⟨∅, Nat.zero_le _, fun _ _ _ => rfl⟩
  | draw p k => exact u.elim
  | ask x f ih =>
    rcases e : pt x with _ | k
    · by_cases ne : Nonempty (Table W)
      · obtain ⟨g₀⟩ := ne
        obtain ⟨r, hr⟩ := F.still g₀ x s u.1
        obtain ⟨t, c, ht⟩ := ih r (u.2.2 r) ((Nat.sub_le _ _).trans hj)
        exact ⟨t, c.trans (Nat.sub_le _ _), fun g g' h => by
          rw [value_ask ((F.none x e g g₀ s).trans hr), value_ask ((F.none x e g' g₀ s).trans hr), ht g g' h]⟩
      · exact ⟨∅, Nat.zero_le _, fun g => (ne ⟨g⟩).elim⟩
    · obtain ⟨ho, r, hr⟩ := F.some x k e
      have j1 : 1 ≤ j := by simpa [ho] using u.2.1
      refine ⟨{k}, by simpa using j1, fun g g' h => ?_⟩
      rw [value_ask (hr g s), value_ask (hr g' s), h k (Finset.mem_singleton_self k)]
      obtain ⟨t, c, ht⟩ := ih _ (u.2.2 (r (g' k))) ((Nat.sub_le _ _).trans hj)
      have : t = ∅ := Finset.card_eq_zero.1 (by simp [ho] at c; omega)
      exact ht g g' (by simp [this])

/-- The process T has the weights of the tree t from the state s. -/
def Plays (H : Table W → (x : Q) → σ → PMF (R x × σ)) (t : Tree S Q R α) (s : σ) (q d h : ℕ) : Prop :=
  ∃ (T : Skel X α) (P : T.Ops W S.Basis), T.Caps q d h ∧ T.Ok P ∧ ∀ g ψ (φ : α → ℝ≥0∞),
    t.form (H g) (value (H g)) (fun r => φ r.1) ψ s = ∑' π, φ (T.out π) * nsq (T.fin P g π ψ)
theorem node_sum {B ι : Type} [Fintype B] (κ : Kind X) (k : ι → Skel X α) (P : Step W B ι × ∀ i, (k i).Ops W B) (g ψ) (φ : α → ℝ≥0∞) :
    ∑' π : (Skel.node ι κ k).Path, φ ((Skel.node ι κ k).out π) * nsq ((Skel.node ι κ k).fin P g π ψ) =
      ∑' i, ∑' π : (k i).Path, φ ((k i).out π) * nsq ((k i).fin (P.2 i) g π (P.1.op i g ψ)) := ENNReal.tsum_sigma' _
/-- A step that draws from p. -/
theorem plays_draw {t : Tree S Q R α} {s : σ} {q d h} (p : PMF β) (k : β → Tree S Q R α) (n : β → σ)
    (e : ∀ g ψ φ, t.form (H g) (value (H g)) φ ψ s = ∑' b, p b * (k b).form (H g) (value (H g)) φ ψ (n b))
    (ih : ∀ b ∈ p.support, Plays H (k b) (n b) q d h) : Plays H t s q d h := by
  choose T P c ok w using fun b : p.support => ih b b.2
  have all (F : β → ℝ≥0∞) : ∑' b : p.support, p b * F b = ∑' b, p b * F b :=
    tsum_subtype_eq_of_support_subset (f := fun b => p b * F b) fun b hb z => hb (by simp [z])
  refine ⟨.node _ .free T, (⟨fun b _ => (√(p b).toReal : ℂ) • .id, fun _ => ∅⟩, P), c,
    ⟨⟨fun g ψ => ?_, fun _ _ _ _ _ _ => rfl, fun _ => rfl⟩, ok⟩, fun g ψ φ => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, nsq_root _ (p.apply_ne_top _)]
    rw [all fun _ => nsq ψ, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  · rw [e, ← all]
    refine Eq.trans (tsum_congr fun b => ?_) (node_sum ..).symm
    simp only [w, LinearMap.smul_apply, LinearMap.id_apply, map_smul, nsq_root _ (p.apply_ne_top _),
      ← ENNReal.tsum_mul_left, mul_left_comm]
/-- A layer as a linear map. -/
def shiftMap (l : Finset (Fin S.K)) (v : S.X → S.V) : Vec S.Basis →ₗ[ℂ] Vec S.Basis :=
  ⟨⟨shift l v, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem plays (F : Follows H pt a o) {t : Tree S Q R α} {q d h} (c : t.Caps o (Reads a o · 1) q d h) (s : σ) :
    Plays H t s q d h := by
  induction t generalizing q d h s with
  | ret y => exact ⟨.ret y, (), trivial, trivial, fun g ψ φ => by
      rw [Tree.form, ← nsq_mass]; show _ = ∑' _ : Unit, φ y * nsq ψ; simp⟩
  | draw p k ih => exact plays_draw p k (fun _ => s) (fun _ _ _ => rfl) fun b hb => ih b (c b hb) s
  | ask x k ih =>
    rcases e : pt x with _ | z
    · by_cases ne : Nonempty (Table W)
      · obtain ⟨g₀⟩ := ne
        refine plays_draw (H g₀ x s) (fun r => k r.1) Prod.snd (fun g _ _ => by rw [Tree.form, F.none x e g g₀]) fun r _ => ?_
        obtain ⟨T, P, c', w⟩ := ih r.1 (c.2 _) r.2
        exact ⟨T, P, c'.weaken le_rfl le_rfl (Nat.sub_le _ _), w⟩
      · exact ⟨.node Empty .free Empty.elim, (⟨Empty.elim, fun _ => ∅⟩, fun i => i.elim), fun i => i.elim,
          ⟨⟨fun g => (ne ⟨g⟩).elim, fun i => i.elim, fun _ => rfl⟩, fun i => i.elim⟩, fun g => (ne ⟨g⟩).elim⟩
    · obtain ⟨ho, r, hr⟩ := F.some x z e
      choose T P c' ok w using fun v : W z => ih (r v) (c.2 _) s
      refine ⟨.node _ (.ask z) T, (⟨fun v g => if g z = v then .id else 0, fun _ => {z}⟩, P),
        ⟨by simpa [ho] using c.1, by simpa [ho] using c'⟩,
        ⟨⟨fun g ψ => ?_, fun v g y u ψ hψ => ?_, fun _ => Finset.Subset.refl _⟩, ok⟩, fun g ψ φ => ?_⟩
      · rw [tsum_eq_single (g z) fun v hv => by simp [hv.symm, nsq]]; simp
      · by_cases hy : y = z
        · have : ψ = 0 := funext fun b => hψ b (by simp [hy])
          simp [this]
        · simp only [update_of_ne (Ne.symm hy)]
      · refine Eq.trans ?_ (node_sum ..).symm
        rw [Tree.form, hr, tsum_eq_single (r (g z), s) fun v hv => by simp [PMF.pure_apply, hv],
          tsum_eq_single (g z) fun v hv => by simp [hv.symm, nsq]]
        simp [w]
  | act m op k ih =>
    choose T P c' ok w using fun i => ih i (c.2 i) s
    refine ⟨.node _ .free T, (⟨fun i _ => (op i).mulVecLin, fun _ => ∅⟩, P), c',
      ⟨⟨fun g ψ => ?_, fun _ _ _ _ _ _ => rfl, fun _ => rfl⟩, ok⟩, fun g ψ φ => ?_⟩
    · simp only [tsum_fintype, mulVecLin_apply, nsq_mass]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _, sum_mass_op c.1]
    · refine Eq.trans ?_ (node_sum ..).symm
      rw [Tree.form, tsum_fintype]; exact Finset.sum_congr rfl fun i _ => w i g _ φ
  | layer l f k ih =>
    obtain ⟨T, P, c', ok, w⟩ := ih c.2.2.2 s
    choose t ct ht using fun x => F.reads s (c.1 x) le_rfl
    refine ⟨.node Unit (.layer l.card) fun _ => T,
      (⟨fun _ g => shiftMap l fun x => value (H g) s (f x), fun b => l.biUnion fun i => t (b.1 i)⟩, fun _ => P),
      ⟨c.2.1, c.2.2.1, fun _ => c'⟩, ⟨⟨fun g ψ => ?_, fun _ g y u ψ hψ => funext fun b => ?_, fun b => ?_⟩, fun _ => ok⟩,
      fun g ψ φ => ?_⟩
    · rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, nsq_mass, nsq_mass]
      exact (congrArg _ (mass_shift ..)).le
    · show shift l (fun x => value (H (update g y u)) s (f x)) ψ b = shift l (fun x => value (H g) s (f x)) ψ b
      by_cases hb : y ∈ l.biUnion fun i => t (b.1 i)
      · have z (v) : shift l v ψ b = 0 := hψ _ hb
        rw [z, z]
      · exact shift_apply_congr _ _ ψ fun i hi => ht _ (update g y u) g fun k hk => update_of_ne
          (fun e : k = y => hb (Finset.mem_biUnion.2 ⟨i, hi, e ▸ hk⟩)) ..
    · exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ct _).trans (by simp))
    · refine Eq.trans ?_ (node_sum ..).symm
      rw [Tree.form, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]; exact w g _ φ
end Vrf.Select
