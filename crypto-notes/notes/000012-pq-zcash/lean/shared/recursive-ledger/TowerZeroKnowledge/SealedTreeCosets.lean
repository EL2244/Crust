import TowerZeroKnowledge.ProverTrees
import CosetLeafHiding.SaltedChallenges
/-! One sealed tree with coset leaves, abstractly: if the view has the law of a simulator for every key and digest vector, the release is KL-close to a law that names no table. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
noncomputable def av {X : Type} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X
section av
variable {X Y O : Type} [Fintype X] [Fintype Y]
theorem av_equiv (e : X ≃ Y) (f : Y → ℝ) : av (fun x => f (e x)) = av f := by rw [av, av, Equiv.sum_comp, Fintype.card_congr e]
theorem av_prod (f : X × Y → ℝ) : av f = av fun x => av fun y => f (x, y) := by simp only [av, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]; push_cast; ring
theorem av_const [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by simp [av]
theorem av_law [Nonempty X] [Nonempty Y] {f : X → O} {g : Y → O} (o : O) (h : ∀ v ≠ o, pr (f · = v) = pr (g · = v)) (F : O → ℝ) : av (fun x => F (f x)) = av fun y => F (g y) := by
  have k : ∀ {X : Type} [Fintype X] [Nonempty X] (f : X → O) (I : Finset O), (∀ x, f x ∈ I) → av (fun x => F (f x)) = F o + ∑ v ∈ I, pr (f · = v) * (F v - F o) := fun {X} _ _ f I m => by
    have c := cardV_pos (V := X)
    have : ∑ v ∈ I, pr (f · = v) * (F v - F o) = (∑ x, (F (f x) - F o)) / Fintype.card X := by
      rw [← sum_fiberwise_of_maps_to (g := f) (t := I) fun x _ => m x, sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_congr rfl (g := fun _ => F v - F o) fun x y => by rw [(mem_filter.mp y).2], sum_const, nsmul_eq_mul, pr]; ring
    rw [this, av, sum_sub_distrib]; simp; field_simp; ring
  rw [k f (image f univ ∪ image g univ) (by simp), k g (image f univ ∪ image g univ) (by simp)]
  exact congrArg _ (sum_congr rfl fun v _ => by by_cases e : v = o; exacts [by simp [e], by rw [h v e]])
theorem av_unif [Nonempty X] {f : X → Y} (h : Unif f) (F : Y → ℝ) : av (fun x => F (f x)) = av F :=
  have : Nonempty Y := ⟨f (Classical.arbitrary _)⟩
  av_law (g := id) (Classical.arbitrary _) (fun v _ => h.pr (· = v)) F
theorem ex_av [Nonempty X] {E : X → (O → ℝ) → ℝ} (h : ∀ x, IsEx (E x)) : IsEx fun ψ => av (E · ψ) := isEx_avg E h
theorem ex_map {O' : Type} {E : (O → ℝ) → ℝ} (h : IsEx E) (g : O → O') : IsEx fun ψ : O' → ℝ => E fun o => ψ (g o) :=
  ⟨fun _ _ a => h.mono _ _ fun _ => a _, fun _ _ _ => h.aff _ _ _, fun _ a => h.pos _ fun _ => a _⟩
theorem dv_av [Nonempty X] {δ} {P Q : X → (O → ℝ) → ℝ} (hQ : ∀ x, IsEx (Q x)) (h : ∀ x, DV δ (P x) (Q x)) : DV δ (fun ψ => av (P · ψ)) fun ψ => av (Q · ψ) :=
  fun ψ => DV.nonce P Q hQ h fun o => ψ o.2
theorem dv_le {δ δ'} {P Q : (O → ℝ) → ℝ} (h : DV δ P Q) (l : δ ≤ δ') : DV δ' P Q := fun ψ => (h ψ).trans (by linarith)
/-- m adaptive requests -/
theorem many {δ} {P Q : List O → (O → ℝ) → ℝ} (hP : ∀ l, IsEx (P l)) (hQ : ∀ l, IsEx (Q l)) (h : ∀ l, DV δ (P l) (Q l)) (m : ℕ) (φ : List O → ℝ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    |seq P m [] φ - seq Q m [] φ| ≤ √(m * δ / 2) := DV.pinsker (seq_isEx _ hP m []) (seq_isEx _ hQ m []) (seq_DV _ _ hP hQ _ h m []) φ h0 h1
end av
variable {J M V K Z W Ω Θ : Type} [Fintype J] [AddCommGroup M] [Fintype M] [Fintype V] [Fintype K] [Fintype Z] [Nonempty V] [Nonempty K] [Fintype Ω] [Nonempty Ω] [Fintype Θ] [Nonempty Θ]
  (T : K → V → M) (h : J → M × V → Z) (op : K → (J → Z) → W → J → Bool) (an : K → (J → Z) → W → J → M)
/-- released: key, all leaf digests, the view, the salts of the opened points -/
abbrev Out (J V K Z W : Type) := K × (J → Z) × W × (J → Option V)
def out (leaf : J → M) (vw : (J → Z) → W) (k : K) (s : J → V) : Out J V K Z W := let d := fun j => h j (leaf j + T k (s j), s j); (k, d, vw d, mask (op k d (vw d)) s)
noncomputable def real (leaf : Ω → J → M) (vw : K → (J → Z) → Ω → W) (ψ : Out J V K Z W → ℝ) : ℝ := av fun k => av fun ω => av fun s => ψ (out T h op (leaf ω) (vw k · ω) k s)
/-- digests from their marginals, the simulator's view, opened salts from (key, column in the view, digest) -/
noncomputable def ideal (sv : K → (J → Z) → Θ → W) (ψ : Out J V K Z W → ℝ) : ℝ := av fun k => ∑ d : J → Z, (∏ j, P0 (h j) (d j)) * av fun τ =>
  ∑ s : J → V, (∏ j, cond T (h j) k (an k d (sv k d τ) j) (d j) (s j)) * ψ (k, d, sv k d τ, mask (op k d (sv k d τ)) s)
theorem real_ex (leaf : Ω → J → M) (vw) : IsEx (real T h op leaf vw) := ex_av fun _ => ex_av fun _ => ex_av fun _ => isEx_pt _
theorem ideal_ex (sv : K → (J → Z) → Θ → W) : IsEx (ideal T h op an sv) := ex_av fun k => isEx_sum (fun d : J → Z => ∏ j, P0 (h j) (d j))
  (fun _ => prod_nonneg fun _ _ => CompileCore.P0_nonneg _ _) (by rw [← Fintype.prod_sum]; simp [CompileCore.sum_P0]) _ fun d => ex_av fun τ =>
    isEx_sum (fun s : J → V => ∏ j, cond T (h j) k (an k d (sv k d τ) j) (d j) (s j)) (fun _ => prod_nonneg fun _ _ => cond_nonneg _ _ _ _ _ _)
      (sum_prod_one (fun j v => cond T (h j) k (an k d (sv k d τ) j) (d j) v) fun _ => sum_cond _ _ _ _ _) _ fun _ => isEx_pt _
/-- for s ≠ s', T k s - T k s' is uniform over k -/
def DU : Prop := DiffUniform T
variable {T h op an}
theorem one_tree (hT : DU T) {leaf : Ω → J → M} {vw} {sv : K → (J → Z) → Θ → W} (u : ∀ j, Unif (leaf · j)) (o : W) (law : ∀ k d, ∀ v ≠ o, pr (vw k d · = v) = pr (sv k d · = v))
    (ha : ∀ k d ω j, op k d (vw k d ω) j → an k d (vw k d ω) j = leaf ω j) : DV (Fintype.card J * (Fintype.card Z / Fintype.card V)) (real T h op leaf vw) (ideal T h op an sv) := fun ψ => by
  let P : Prover T (fun _ k => k) h (fun w : K × (J → Z) × W => op w.1 w.2.1 w.2.2) (fun w => an w.1 w.2.1 w.2.2) Ω :=
    { f _ r _ := leaf r, D k r s j := h j (leaf r j + T k (s j), s j), view k r d := (k, d, vw k d r), hD _ _ _ _ := funext_iff, hans k r d j := ha k d r j
      hU j g := by
        have : (av fun k => av fun r => av fun s : J → V => g k (leaf r j) (s j)) = av fun k => av fun m => av fun v => g k m v :=
          congrArg av (funext fun k => (congrArg av (funext fun r => avg_pi j (g k (leaf r j)))).trans (av_unif (u j) fun m => av (g k m)))
        simpa only [av, ← sum_div, div_div, mul_comm, mul_left_comm, mul_assoc] using this }
  have a := P.real_ideal_dv fun k d v t => ψ (k, d, v.2.2, t)
  refine le_trans (le_of_eq ?_) (a.trans (add_le_add ((sum_le_sum fun j _ => leaf_hiding_primal T hT (h j)).trans (by simp)) (le_of_eq (congrArg _ ?_))))
  · simp only [real, Prover.real, av, ← sum_div, div_div, out, P]; congr 1; ring
  · exact congrArg av (funext fun k => sum_congr rfl fun d _ => congrArg _ (av_law o (law k d) fun v =>
      ∑ s : J → V, (∏ j, cond T (h j) k (an k d v j) (d j) (s j)) * Real.exp (ψ (k, d, v, mask (op k d v) s))))
/-- Hankel keys, read through an additive bijection -/
def hank {F : Type} [Field F] {w e : ℕ} (a : Fin (w + e - 1) → F) (s : Fin e → F) (i : Fin w) : F := ∑ j : Fin e, a ⟨i + j, by have := i.2; have := j.2; omega⟩ * s j
theorem hank_du {F : Type} [Field F] [Fintype F] {w e : ℕ} (E : (Fin w → F) →+ M) (hE : Function.Surjective E) : DU fun (a : Fin (w + e - 1) → F) (s : Fin e → F) => E (hank a s) := fun s s' n δ => by
  have t : ∀ (a : Fin (w + e - 1) → F) s, hank a s = toep a fun j => s j.rev := fun a s => funext fun i =>
    (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun j _ => by simp only [Fin.revPerm_apply, Fin.val_rev]; congr 3; omega)
  have b : ∀ a : Fin (w + e - 1) → F, E (hank a s) - E (hank a s') = E (hank a (s - s')) := fun a => by
    rw [← map_sub]; congr 1; funext i; simp [hank, mul_sub, sum_sub_distrib]
  simp only [b]
  refine fiber_card _ (fun x y => by simp only [Function.comp, ← map_add]; congr 1; funext i; simp [hank, add_mul, sum_add_distrib]) (hE.comp (g := E) ?_) δ
  simp only [t]; exact toep_surj _ fun z => n (sub_eq_zero.mp (funext fun j => by simpa using congrFun z j.rev))
#print axioms one_tree
#print axioms hank_du
end TowerProofs.CosetLeafHiding
