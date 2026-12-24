import Vrf.Lattice.Proof.Rate.Guards.Shares
import Vrf.Math.Leftover.Main
/-! # Checks that fail with a known share, and their unions -/
noncomputable section
namespace Vrf.Lattice.Rate.Guards
open Classical Common Vrf.Leftover Finset
open scoped ENNReal
variable {P : Params}

/-- On `good`, `F` happens with the share `w` at most, up to an error of mean `δ` that serves all claims. -/
def Check (good : Drawn P → State P → Prop) (δ : ℝ≥0∞) (F : Drawn P → Bytes → State P → Prop) (w : (Fin P.T → ℤ) → ℝ≥0∞) : Prop :=
  ∃ E : Drawn P → ℝ≥0∞, mean (drawnLaw P) E ≤ δ ∧ ∀ u claim, ClaimOk P claim →
    mean (inside P) (fun y => ind (good u y) * ind (F u claim y)) ≤ mean (inside P) (fun y => ind (good u y) * w y.1) + E u
variable {good : Drawn P → State P → Prop} {δ δ' : ℝ≥0∞} {F F' : Drawn P → Bytes → State P → Prop} {w w' : (Fin P.T → ℤ) → ℝ≥0∞}
theorem Check.mono (h : Check good δ F w) (hδ : δ ≤ δ') (hF : ∀ u claim y, F' u claim y → F u claim y) (hw : ∀ c, w c ≤ w' c) :
    Check good δ' F' w' := by
  obtain ⟨E, a, b⟩ := h
  refine ⟨E, a.trans hδ, fun u claim k => (mean_mono _ fun y _ => ?_).trans ((b u claim k).trans (add_le_add_left (mean_mono _ fun y _ => ?_) _))⟩
  · exact mul_le_mul_right (ind_mono (hF _ _ _)) _
  · exact mul_le_mul_right (hw _) _
theorem Check.or (h : Check good δ F w) (h' : Check good δ' F' w') :
    Check good (δ + δ') (fun u k y => F u k y ∨ F' u k y) fun c => w c + w' c := by
  obtain ⟨E, a, b⟩ := h
  obtain ⟨E', a', b'⟩ := h'
  refine ⟨fun u => E u + E' u, by rw [mean_add]; exact add_le_add a a', fun u claim k => ?_⟩
  simp only [mul_add, mean_add]
  rw [add_add_add_comm]
  refine le_trans ?_ (add_le_add (b u claim k) (b' u claim k))
  rw [← mean_add]
  exact mean_mono _ fun y _ => by rw [← mul_add]; exact mul_le_mul_right (ind_or_le _ _) _
theorem Check.some {ι : Type} (s : Finset ι) {F : ι → Drawn P → Bytes → State P → Prop} {w : ι → (Fin P.T → ℤ) → ℝ≥0∞}
    (h : ∀ i ∈ s, Check good δ (F i) (w i)) : Check good (#s * δ) (fun u k y => ∃ i ∈ s, F i u k y) fun c => ∑ i ∈ s, w i c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [mean], fun u claim _ => by simp [ind]⟩
  | insert a s ha ih =>
    refine ((h a (mem_insert_self _ _)).or (ih fun i hi => h i (mem_insert_of_mem hi))).mono ?_ (fun u k y => by simp) fun c => ?_
    · rw [card_insert_of_notMem ha]; push_cast; rw [add_mul, one_mul, add_comm]
    · rw [sum_insert ha]
/-- A union over a type, with one share for all its members. -/
theorem Check.any {ι : Type} [Fintype ι] {F : ι → Drawn P → Bytes → State P → Prop} (h : ∀ i, Check good δ (F i) w) :
    Check good (Fintype.card ι * δ) (fun u k y => ∃ i, F i u k y) fun c => Fintype.card ι * w c :=
  (Check.some univ fun i _ => h i).mono le_rfl (fun u k y => by simp) fun c => by simp
theorem Check.of {G : Type} [AddCommGroup G] [Fintype G] {H : AddSubgroup G} {others : Drawn P → Drawn P} {f : Drawn P → State P → G}
    (h : Inner H δ others (fun _ => ()) f) (hg : ∀ u, good (others u) = good u) (ψ : Bytes → (Fin P.T → ℤ) → G → Prop)
    (hψ : ∀ claim, ClaimOk P claim → ∀ c g, mean (unif H) (fun k => ind (ψ claim c (g + k))) ≤ w c) :
    Check good δ (fun u claim y => ψ claim y.1 (f u y)) w := by
  refine ⟨_, h (fun u y => ind (good u y)) fun _ _ => ind_le_one _, fun u claim k => ?_⟩
  have := (tests _ _ _ H (inside P) (fun y => ind (good (others u) y)) (fun y => (y.1, ())) (f u)
    (fun z g => ind (ψ claim z.1 g)) fun _ _ => ind_le_one _).1
  rw [← hg u]
  exact this.trans (add_le_add_left (mean_mono _ fun y _ => mul_le_mul_right (hψ claim k _ _) _) _)
end Vrf.Lattice.Rate.Guards
