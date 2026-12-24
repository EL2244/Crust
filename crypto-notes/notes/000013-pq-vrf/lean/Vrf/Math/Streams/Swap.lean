import Vrf.Math.Streams.Statement
import Common.Tools.StatDistBind
import Common.Tools.Given
import Common.Tools.Product
/-! # Overwriting part of a uniform value by a uniform value -/
noncomputable section
namespace Vrf.Streams
open Classical Common Finset Function
open scoped ENNReal
variable {α β γ δ S A : Type}

theorem both_map (p : PMF α) (p' : PMF β) (f : α → γ) (g : β → δ) :
    (both p p').map (fun x => (f x.1, g x.2)) = both (p.map f) (p'.map g) :=
  ext_mean fun φ => by simp only [both, mean_map, mean_bind]
theorem both_swap (p : PMF α) (p' : PMF β) : (both p p').map Prod.swap = both p' p :=
  ext_mean fun φ => by simp only [both, mean_map, mean_bind, Prod.swap]; exact mean_comm ..
theorem both_fst (p : PMF α) (p' : PMF β) : (both p p').map Prod.fst = p :=
  ext_mean fun φ => by simp only [both, mean_map, mean_bind, mean_const]
theorem both_snd (p : PMF α) (p' : PMF β) : (both p p').map Prod.snd = p' :=
  ext_mean fun φ => by simp only [both, mean_map, mean_bind, mean_const]
theorem statDist_both (p p' : PMF α) (r r' : PMF β) : statDist (both p r) (both p' r') ≤ statDist p p' + statDist r r' :=
  statDist_pair ..
variable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
theorem both_unif : both (unif S) (unif A) = unif (S × A) := unif_prod.symm

namespace Swap
variable (W : Swap S A)
theorem law : (unif (S × A)).map (fun x => (W.fill x.1 x.2, W.back x.1 x.2)) = unif (S × A) :=
  unif_map_equiv (Involutive.toPerm (fun x : S × A => (W.fill x.1 x.2, W.back x.1 x.2)) fun x =>
    Prod.ext (W.fill_fill ..) (W.back_back ..))
theorem mean_fill (g : S → ℝ≥0∞) : mean (unif S) g = mean (unif S) fun s => mean (unif A) fun a => g (W.fill s a) := by
  have := congrArg (mean · fun x => g x.1) W.law
  simp only [mean_map, mean_unif_prod, mean_const] at this
  exact this.symm
/-- The overwritten value is uniform. -/
theorem fill_unif : ((unif S).bind fun s => (unif A).map (W.fill s)) = unif S :=
  ext_mean fun g => by simp only [mean_bind, mean_map]; exact (W.mean_fill g).symm
variable {draw : S → α} {φ : S → γ} {read : S → A → α} {law : PMF α} {bad : S → Prop}
/-- Off an event that `fill` keeps, what is read has the law `law` and is independent of all that `fill` keeps. -/
theorem mean_good (hφ : ∀ s a, φ (W.fill s a) = φ s) (hb : ∀ s a, bad (W.fill s a) ↔ bad s)
    (hd : ∀ s a, ¬ bad s → draw (W.fill s a) = read s a) (hl : ∀ s, (unif A).map (read s) = law) (g : α × γ → ℝ≥0∞) :
    mean (unif S) (fun s => if ¬ bad s then g (draw s, φ s) else 0) =
      mean (unif S) fun s => if ¬ bad s then mean law fun x => g (x, φ s) else 0 := by
  rw [W.mean_fill]
  refine mean_congr _ fun s _ => ?_
  by_cases h : bad s
  · simp [hb, h]
  · simp only [hb, h, not_false_eq_true, if_true, hφ, hd s _ h, ← hl s, mean_map]
theorem given_law (hφ : ∀ s a, φ (W.fill s a) = φ s) (hb : ∀ s a, bad (W.fill s a) ↔ bad s)
    (hd : ∀ s a, ¬ bad s → draw (W.fill s a) = read s a) (hl : ∀ s, (unif A).map (read s) = law)
    (h : (unif S).toOuterMeasure {s | bad s} ≠ 1) :
    ((given (unif S) (¬ bad ·)).map fun s => (draw s, φ s)) = both law ((given (unif S) (¬ bad ·)).map φ) := by
  have z : (unif S).toOuterMeasure {s | ¬ bad s} ≠ 0 := fun z => h <| by
    have := event_compl (unif S) {s | bad s}
    rwa [show {s | bad s}ᶜ = {s | ¬ bad s} from rfl, z, add_zero] at this
  refine ext_mean fun g => (ENNReal.mul_right_inj z (event_ne_top _ _)).1 ?_
  simp only [both, mean_map, mean_bind]
  rw [mean_comm law, mul_mean_given, mul_mean_given]
  convert W.mean_good hφ hb hd hl g
/-- The same within the chance of the event. -/
theorem near (hφ : ∀ s a, φ (W.fill s a) = φ s) (hd : ∀ s a, ¬ bad s → draw (W.fill s a) = read s a)
    (hl : ∀ s, (unif A).map (read s) = law) :
    statDist ((unif S).map fun s => (draw s, φ s)) (both law ((unif S).map φ)) ≤ ((unif S).toOuterMeasure {s | bad s}).toReal := by
  have e1 : ((unif S).map fun s => (draw s, φ s)) = (unif S).bind fun s => (unif A).map fun a => (draw (W.fill s a), φ s) :=
    ext_mean fun g => by simp only [mean_map, mean_bind]; rw [W.mean_fill]; simp only [hφ]
  have e2 : both law ((unif S).map φ) = (unif S).bind fun s => (unif A).map fun a => (read s a, φ s) :=
    ext_mean fun g => by
      simp only [both, mean_map, mean_bind]; rw [mean_comm]
      exact mean_congr _ fun s _ => by rw [← hl s, mean_map]
  rw [e1, e2]
  exact statDist_bind_of_bad _ _ fun s _ h => by simp only [hd s _ h]
/-- The exact case. -/
theorem exact (hφ : ∀ s a, φ (W.fill s a) = φ s) (hd : ∀ s a, draw (W.fill s a) = read s a)
    (hl : ∀ s, (unif A).map (read s) = law) : ((unif S).map fun s => (draw s, φ s)) = both law ((unif S).map φ) :=
  statDist_eq_zero.1 (le_antisymm (by simpa using W.near (bad := fun _ => False) hφ (fun s a _ => hd s a) hl)
    (statDist_nonneg _ _))
end Swap
omit [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
/-- A part that can be read and written gives a swap. -/
def Swap.ofLens (get : S → A) (set : S → A → S) (get_set : ∀ s a, get (set s a) = a) (set_get : ∀ s, set s (get s) = s)
    (set_set : ∀ s a b, set (set s a) b = set s b) : Swap S A :=
  ⟨set, fun s _ => get s, fun s a => by rw [set_set, set_get], get_set⟩
/-- The entries at distinct places of a string. -/
def Swap.places {ι κ : Type} (e : ι → κ) (he : Injective e) : Swap (κ → α) (ι → α) :=
  .ofLens (· ∘ e) (fun s u => extend e u s) (fun _ _ => extend_comp he _ _)
    (fun s => funext fun k => by
      by_cases h : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := h; exact he.extend_apply ..
      · exact extend_apply' _ _ _ h)
    fun s u v => funext fun k => by
      by_cases h : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := h; rw [he.extend_apply, he.extend_apply]
      · simp only [extend_apply' _ _ _ h]
theorem each_map {n : ℕ} (p : Fin n → PMF α) (g : Fin n → α → β) :
    each n (fun i => (p i).map (g i)) = (each n p).map fun v i => g i (v i) := by
  rw [← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map]
end Vrf.Streams
