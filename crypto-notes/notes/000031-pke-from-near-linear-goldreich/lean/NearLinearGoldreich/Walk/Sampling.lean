import Mathlib
import NearLinearGoldreich.Walk.Chain
import NearLinearGoldreich.Walk.Notions

/-! # No step of the walk can be noticed (Lemma 8.2)

A step toward a bit is the mean of a step M times as long toward a noisy copy of that bit. If the noisy copy is replaced by a
uniform bit, then the mean of the long step is zero. -/
noncomputable section
namespace NearLinearGoldreich
open Finset Function Pke

variable {I : Type} [Fintype I] {N : ℕ} [NeZero N]

/-- For a uniform c, a bit that is 1 with probability n/N. -/
def heads (n : ℕ) (c : Fin N) : F2 := if c.1 < n then 1 else 0

theorem pr_heads {n : ℕ} (le : n ≤ N) (y : F2) :
    ((unif (Fin N)).pr fun c => heads n c = y) = if y = 1 then 1 / (N : ℝ) * n else 1 - 1 / (N : ℝ) * n := by
  have one : ((unif (Fin N)).pr fun c => heads n c = 1) = 1 / (N : ℝ) * n := by
    have same (c : Fin N) : heads n c = 1 ↔ c.1 < n := by unfold heads; split <;> simp [*]
    simp only [same]
    rw [pr_unif, Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right le]
    ring
  rcases F2.eq_zero_or_one y with rfl | rfl
  · rw [ite_eq_right (by decide), ← one, ← Law.pr_not]
    exact congrArg _ (funext fun c => propext F2.ne_one_iff.symm)
  · rw [ite_eq_left rfl, one]

/-- Independent bits that are 1 with the probabilities `n i / N`. -/
def tosses (N : ℕ) [NeZero N] (n : I → ℕ) : Law (I → F2) := law fun (c : I → Fin N) i => heads (n i) (c i)

theorem pr_tosses (n : I → ℕ) (y : I → F2) : (tosses N n).pr (· = y) = ∏ i, (unif (Fin N)).pr fun c => heads (n i) c = y i := by
  classical
  simp only [tosses, pr_law]
  simp only [Law.pr_eq]
  rw [← ex_unif_prod (Ω := fun _ : I => Fin N)]
  refine congrArg _ (funext fun c => ?_)
  rw [prod_boole]
  simp [funext_iff]

/-- If the probabilities are themselves random and independent, only their means matter. -/
theorem bind_tosses {A : Type} [Finite A] [Nonempty A] {n : I → A → ℕ} {n' : I → ℕ} (le : ∀ i a, n i a ≤ N)
    (mean : ∀ i, ((unif A).ex fun a => (n i a : ℝ)) = n' i) :
    ((unif (I → A)).bind fun a => tosses N fun i => n i (a i)) = tosses N n' := by
  have le' (i : I) : n' i ≤ N := by exact_mod_cast (mean i).ge.trans (Law.ex_le_const _ fun a => Nat.cast_le.2 (le i a))
  refine Law.ext_pr fun y => ?_
  simp only [Law.pr_bind, pr_tosses]
  rw [ex_unif_prod (Ω := fun _ : I => A) fun i a => (unif (Fin N)).pr fun c => heads (n i a) c = y i]
  refine prod_congr rfl fun i _ => ?_
  simp only [pr_heads (le i _), pr_heads (le' i), ← mean]
  split
  · exact Law.ex_const_mul ..
  · rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul]

theorem tosses_fair {D : ℕ} [NeZero (2 * D)] : tosses (2 * D) (fun _ : I => D) = unif (I → F2) := by
  classical
  have pos : 0 < D := by have := NeZero.pos (2 * D); omega
  have half : 1 / ((2 * D : ℕ) : ℝ) * D = 1 / 2 := by
    push_cast
    field_simp
  have each (y : F2) : ((unif (Fin (2 * D))).pr fun c => heads D c = y) = 1 / 2 := by
    rw [pr_heads (by omega), half]
    split <;> norm_num
  refine Law.ext_pr fun y => ?_
  rw [pr_tosses, pr_unif_eq]
  simp [each]

/-- A probabilistic circuit preserves indistinguishability. -/
theorem indist_bind_circuit {α β Ω : Type} [Bits α] [Bits β] [Finite Ω] [Nonempty Ω] {μ ν : Law α} {S S' t : ℕ} {ε : ℝ} (h : μ ≈[S, ε] ν)
    (Φ : α → Ω → β) (circuit : ∀ c, HasCirc (Φ · c) t) (size : S' + t ≤ S) : (μ.bind fun a => law (Φ a)) ≈[S', ε] ν.bind fun a => law (Φ a) :=
  Indist.bind_unif (μ := μ) (ν := ν) (f := fun a c => .pure (Φ a c)) (g := fun a c => .pure (Φ a c)) fun c => h.map (circuit c) size

namespace Chain
variable {M D h : ℕ} (C : Chain M D)

/-- The chance of heads after a step M times as long. -/
def tilt (x : C.State) (y : F2) : ℕ := if y = 1 then C.chance x - M * C.step x else C.chance x + M * C.step x

theorem tilt_le (x : C.State) (y : F2) : C.tilt x y ≤ 2 * D := by
  have := C.small x
  unfold tilt
  split <;> omega

theorem ex_tilt {A : Type} (μ : Law A) (x : C.State) (y : A → F2) :
    (μ.ex fun a => (C.tilt x (y a) : ℝ)) = C.chance x + M * C.step x - 2 * (M * C.step x) * μ.pr (y · = 1) := by
  rw [Law.pr_eq, ← Law.ex_const_mul, ← μ.ex_const (C.chance x + M * C.step x), ← Law.ex_sub]
  refine congrArg _ (funext fun a => ?_)
  unfold tilt
  split
  · rw [Nat.cast_sub (C.small x).1]; push_cast; ring
  · push_cast; ring

theorem ex_tilt_uniform (x : C.State) : ((unif F2).ex fun y => (C.tilt x y : ℝ)) = C.chance x := by
  rw [C.ex_tilt _ x fun y => y, pr_unif_eq, ZMod.card]
  push_cast
  ring

theorem ex_tilt_noisy {A : Type} {μ : Law A} {e : A → F2} (hM : 0 < M) (he : μ.pr (e · = 1) = (1 - 1 / (M : ℝ)) / 2)
    (x : C.State) (y : F2) : (μ.ex fun a => (C.tilt x (y + e a) : ℝ)) = C.chance (C.next x y) := by
  have inv : (M : ℝ) * (1 / M) * C.step x = C.step x := by rw [mul_one_div_cancel (by positivity), one_mul]
  generalize 1 / (M : ℝ) = b at *
  rw [C.ex_tilt]
  rcases F2.eq_zero_or_one y with rfl | rfl
  · simp only [zero_add, he, C.up, Nat.cast_add]
    linarith
  · have down : (C.chance (C.next x 1) : ℝ) + C.step x = C.chance x := by exact_mod_cast C.down x
    simp only [add_comm (1 : F2), F2.add_one_eq_one_iff, Law.pr_not, he]
    linarith

theorem hasProg_run (t : ℕ) (φ : C.State → F2) : HasProg (fun w : V h => φ (C.run w t)) (t * Fintype.card C.State * 2 + 1) :=
  HasProg.fold_bit (st := fun t w => C.run w t) (δ := fun _ => C.next) (b := fun t w => if ht : t < h then w ⟨t, ht⟩ else 0)
    (T := 1) (q₀ := C.start) (fun _ => rfl) (fun t _ => IsAffine.hasProg (by split <;> fun_prop)) (fun _ _ _ => rfl) φ

variable [NeZero (2 * D)] {Pub Secret : Type} [Finite Pub] [Nonempty Pub] [Bits Pub] [Finite Secret] [Nonempty Secret]
  {S S' S₁ S₂ : ℕ} {ε : ℝ}

/-- The public string p, and tosses of coins that are in the states `x p`. -/
def shown (x : Pub → I → C.State) : Law (Pub × (I → F2)) :=
  (unif Pub).bind fun p => (tosses (2 * D) fun i => C.chance (x p i)).map fun y => (p, y)

/-- One step toward a string that is hidden by noise goes unnoticed. -/
theorem one_step (hM : 0 < M) {x : Pub → I → C.State} {Λ : Pub → Secret → I → F2} (hidden : HiddenByNoise (1 / M) S ε Λ)
    (circuit : ∀ φ : I → C.State → F2 → F2, HasCirc (fun (v : Pub × (I → F2)) i => φ i (x v.1 i) (v.2 i)) S₁) (size : S' + S₁ ≤ S) :
    ((unif Secret).bind fun σ => C.shown fun p i => C.next (x p i) (Λ p σ i)) ≈[S', ε] C.shown x := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have rate : (unif (Fin (2 * M))).pr (heads (M - 1) · = 1) = (1 - 1 / (M : ℝ)) / 2 := by
    have : (M : ℝ) ≠ 0 := by positivity
    rw [pr_heads (by omega), ite_eq_left rfl, Nat.cast_sub hM]
    push_cast
    field_simp
  have main := indist_bind_circuit (S' := S') (hidden _ _ rate)
    (fun (v : Pub × (I → F2)) (c : I → Fin (2 * D)) => (v.1, fun i => heads (C.tilt (x v.1 i) (v.2 i)) (c i)))
    (fun c => (IsProj.hasCirc (s := 0) (f := fun v : Pub × (I → F2) => v.1) (by fun_prop)).prodMk
      (circuit fun i x y => heads (C.tilt x y) (c i))) (by omega)
  refine (congrArg₂ (Indist S' ε) ?_ ?_).mpr main
  · rw [law_left_comm, law_prod, Law.bind_bind]
    refine Law.bind_congr _ fun σ => ?_
    rw [law_prod, Law.bind_bind]
    refine Law.bind_congr _ fun p => ?_
    rw [← bind_tosses (fun _ _ => C.tilt_le ..) fun i => C.ex_tilt_noisy hM rate (x p i) (Λ p σ i)]
    simp only [law_bind, Law.bind_map, tosses, law_map]
  · rw [unif_prod, Law.bind_bind]
    refine Law.bind_congr _ fun p => ?_
    rw [← bind_tosses (fun _ _ => C.tilt_le ..) fun i => C.ex_tilt_uniform (x p i)]
    simp only [Law.map_bind, Law.bind_map, tosses, law_map]

/-- **Lemma 8.2.** The tosses at the end of the walk are pseudorandom. -/
theorem all_steps (hM : 0 < M) (Λ : Fin h → Pub → Secret → I → F2) (strings : ∀ t σ, HasCirc (Λ t · σ) S₁)
    (states : ∀ t ≤ h, ∀ φ : C.State → F2 → F2, HasCirc (fun v : V h × F2 => φ (C.run v.1 t) v.2) S₂)
    (hidden : ∀ t, HiddenByNoise (1 / M) S ε (Λ t)) (size : S' + h * S₁ + Fintype.card I * S₂ ≤ S) :
    Pseudorandom S' (h * ε) fun ω : Pub × (Fin h → Secret) × (I → Fin (2 * D)) =>
      (ω.1, fun i => heads (C.chance (C.run (fun t => Λ t ω.1 (ω.2.1 t) i) h)) (ω.2.2 i)) := by
  let state (t : ℕ) (σ : Fin h → Secret) (p : Pub) (i : I) := C.run (fun u => Λ u p (σ u) i) t
  let hybrid (t : ℕ) := (unif (Fin h → Secret)).bind fun σ => C.shown (state t σ)
  have step (t : ℕ) (ht : t < h) : hybrid t ≈[S', ε] hybrid (t + 1) := by
    have last (σ : Fin h → Secret) (τ : Secret) :
        state (t + 1) (update σ ⟨t, ht⟩ τ) = fun p i => C.next (state t σ p i) (Λ ⟨t, ht⟩ p τ i) := funext₂ fun p i => by
      refine (C.run_succ _ ⟨t, ht⟩).trans (congrArg₂ _ (C.run_congr fun u hu => ?_) (by rw [update_self]))
      rw [update_of_ne fun e => hu.ne (congrArg Fin.val e)]
    rw [show hybrid (t + 1) = _ from unif_bind_update (K := fun _ : Fin h => Secret) ⟨t, ht⟩ _]
    simp only [last]
    refine Indist.bind _ fun σ => (C.one_step (S₁ := Fintype.card (Fin h) * S₁ + Fintype.card I * S₂) hM (hidden _) (fun φ => ?_)
      (by rw [Fintype.card_fin]; omega)).symm
    exact HasCirc.share (f := fun (v : Pub × (I → F2)) u => Λ u v.1 (σ u))
      (g := fun (v : (Pub × (I → F2)) × (Fin h → I → F2)) i => φ i (C.run (fun u => v.2 u i) t) (v.1.2 i))
      (.pi_const fun u => (strings u (σ u)).comp_proj (f := Prod.fst) (by fun_prop))
      (.pi_const fun i => (states t ht.le (φ i)).comp_proj
        (f := fun v : (Pub × (I → F2)) × (Fin h → I → F2) => (fun u => v.2 u i, v.1.2 i)) (by fun_prop))
  have first : hybrid 0 = unif _ := by
    simp only [hybrid, state, shown, run, C.fair, tosses_fair, Law.bind_const, unif_prod]
  unfold Pseudorandom
  rw [← first, law_left_comm]
  simp only [law_prod (Ξ := Fin h → Secret), law_prod (Ξ := Pub)]
  simpa only [hybrid, shown, tosses, law_map, state] using (Indist.chain step).symm

end Chain
end NearLinearGoldreich
