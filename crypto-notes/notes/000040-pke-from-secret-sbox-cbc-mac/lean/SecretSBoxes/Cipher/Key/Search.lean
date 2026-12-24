import SecretSBoxes.Circuits
import Shared.Algebra.MvPolynomial.Cube
import Shared.Cryptography.Noise.Elimination

/-!
# Finding a solution that passes a test of low degree

This is Step 2 of Lemma 9.10. A circuit is told which equations of a fixed linear system to solve, and it wants a solution
that passes a test of degree `d`. Gaussian elimination projects any vector onto the solutions. If one solution passes, then
a fraction `2 ^ (-d)` of the projections do. So one short list of vectors works for every choice of equations.
-/

namespace SecretSBoxes.Cipher
open Complexity Cryptography Matrix Finset

section Cube
variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ}

theorem additive_eq_sum (f : (σ → F2) →+ F2) (u : σ → F2) : f u = ∑ j, f (Pi.single j 1) * u j := by
  conv_lhs => rw [← univ_sum_single u, map_sum]
  refine sum_congr rfl fun j _ => ?_
  obtain h | h := F2.eq_zero_or_one (u j) <;> simp [h]

/-- The minimum distance of Reed–Muller codes. -/
theorem pr_eq_one_of_degree {f : (σ → F2) → F2} (low : HasDegreeLE f d) {u : σ → F2} (one : f u = 1) :
    1 / 2 ^ d ≤ (unif (σ → F2)).pr (f · = 1) := by
  have many := low.two_pow_le_card fun zero => zero_ne_one ((congrFun zero u).symm.trans one)
  rw [Law.pr_congr _ fun x => (by decide : ∀ b : F2, b = 1 ↔ b ≠ 0) (f x), pr_unif, Fintype.card_fun, ZMod.card,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have split : 2 ^ Fintype.card σ ≤ 2 ^ (Fintype.card σ - d) * 2 ^ d := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  exact_mod_cast split.trans (Nat.mul_le_mul_right _ many)

end Cube

/-- If each of `2 ^ c` demands is met by a fraction `1 / Q` of a set, then `Q (c + 1)` of its elements meet them all. -/
theorem exists_list_meeting {D Ω : Type} [Fintype D] [Finite Ω] [Nonempty Ω] {c Q : ℕ} (few : Fintype.card D ≤ 2 ^ c)
    (pos : 0 < Q) {meets : D → Ω → Prop} (often : ∀ x, 1 / (Q : ℝ) ≤ (unif Ω).pr (meets x)) :
    ∃ list : Fin (Q * (c + 1)) → Ω, ∀ x, ∃ l, meets x (list l) := by
  have missed (x : D) : ((unif (Fin (Q * (c + 1)) → Ω)).pr fun list => ∀ l, ¬meets x (list l)) ≤ 1 / 2 ^ (c + 1) := by
    rw [pr_unif_forall (¬meets x ·), Fintype.card_fin]
    refine (pow_le_pow_left₀ (Law.pr_nonneg _ _) ?_ _).trans (never_happens_le pos (mul_comm _ _).le)
    rw [Law.pr_not]
    exact sub_le_sub_left (often x) 1
  obtain ⟨list, never⟩ := Law.exists_forall_not _ <| (sum_le_sum fun x _ => missed x).trans_lt <|
    calc ∑ _x : D, (1 / 2 ^ (c + 1) : ℝ) ≤ 2 ^ c * (1 / 2 ^ (c + 1)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; exact pow_lt_pow_right₀ one_lt_two c.lt_succ_self
  exact ⟨list, fun x => not_forall_not.1 (never x)⟩

variable {V E : Type} [AddCommGroup V] [Bits V] [LinearBits V] [Fintype E] (form : E → V →+ F2)

/-- `v` solves the chosen equations. -/
def Solves (chosen : E → F2) (v : V) : Prop := ∀ e, chosen e = 1 → form e v = 0

/-- The cost of Gaussian elimination on `m` equations in `n` unknowns. -/
abbrev eliminationSize (m n : ℕ) : ℕ := 21 * (m + n) ^ 5 + 4 * m * n + n

theorem exists_projection : ∃ π : (E → F2) → V →+ V, (∀ v, HasCirc (π · v) (eliminationSize (Fintype.card E) (len V))) ∧
    ∀ chosen v, Solves form chosen (π chosen v) ∧ (Solves form chosen v → π chosen v = v) := by
  classical
  let coords := bitsEquiv V
  let Γ (chosen : E → F2) : Matrix E (Idx V) F2 := of fun e j => form e (coords.symm (Pi.single j 1)) * chosen e
  have solves (chosen v) : Solves form chosen v ↔ Γ chosen *ᵥ coords v = 0 := by
    refine (forall_congr' fun e => ?_).trans funext_iff.symm
    have row := additive_eq_sum ((form e).comp coords.symm.toAddMonoidHom) (coords v)
    replace row : form e v = ∑ j, form e (coords.symm (Pi.single j 1)) * coords v j :=
      (congrArg (form e) (coords.symm_apply_apply v)).symm.trans row
    obtain h | h := F2.eq_zero_or_one (chosen e) <;> simp [Γ, mulVec, dotProduct, h, ← row]
  let π (chosen : E → F2) : V →+ V :=
    .mk' (fun v => coords.symm (coords v - Noise.generalizedInverse (Γ chosen) *ᵥ Γ chosen *ᵥ coords v)) fun u v => by
      rw [← map_add, map_add coords, mulVec_add, mulVec_add, add_sub_add_comm]
  refine ⟨π, fun v => ?_, fun chosen v => ⟨(solves _ _).2 ?_, fun solution => ?_⟩⟩
  · have system : HasCirc Γ 0 := (Noise.isProj_matrix fun e _ => (IsProj.apply e).const_mul _).hasCirc
    have inverse := Noise.hasCirc_generalizedInverse (ι := E) (κ := Idx V) (n := Fintype.card E + len V) ringCirc_F2
      (IsProj.id.hasCirc.congr fun b => by obtain rfl | rfl := F2.eq_zero_or_one b <;> simp)
      (by omega) (by rw [card_idx]; omega)
    have back : IsProj coords.symm := fun j =>
      .inl ⟨⟨j, ()⟩, funext fun u => (congrFun (coords.apply_symm_apply u) j).symm⟩
    have vector := wires fun _ : E → F2 => coords v
    exact (back.comp_circ (ringCirc_F2.subVec vector (ringCirc_F2.mulVec (inverse.comp system)
      (ringCirc_F2.mulVec system vector)))).mono (le_of_eq (by rw [card_idx, eliminationSize]; ring))
  · change _ *ᵥ coords (coords.symm _) = 0
    rw [coords.apply_symm_apply, mulVec_sub, mulVec_mulVec, mulVec_mulVec, Noise.mul_generalizedInverse_mul, sub_self]
  · change coords.symm _ = v
    rw [(solves _ _).1 solution, mulVec_zero, sub_zero, coords.symm_apply_apply]

theorem exists_search {test : V → F2} {s d : ℕ} (size : HasCirc test s) (low : HasDegreeLEIn bits test d) :
    ∃ A : (E → F2) → V,
      HasCirc A (2 ^ d * (Fintype.card E + 1) * (2 * eliminationSize (Fintype.card E) (len V) + s + 2 + 3 * len V)) ∧
      ∀ chosen v, Solves form chosen v → test v = 1 → Solves form chosen (A chosen) ∧ test (A chosen) = 1 := by
  classical
  obtain ⟨π, project, onto⟩ := exists_projection form
  let coords := bitsEquiv V
  have often (chosen : E → F2) : 1 / ((2 ^ d : ℕ) : ℝ) ≤ (unif (Idx V → F2)).pr fun u =>
      (∃ v, Solves form chosen v ∧ test v = 1) → test (π chosen (coords.symm u)) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    by_cases solvable : ∃ v, Solves form chosen v ∧ test v = 1
    · have linear (j : Idx V) : HasDegreeLE (fun u => bits (π chosen (coords.symm u)) j) 1 :=
        hasDegreeLEIn_one_iff.2 ⟨_, 0, fun u => (additive_eq_sum (.mk' (fun u => coords (π chosen (coords.symm u)) j)
          fun _ _ => by simp only [map_add, Pi.add_apply]) u).trans (add_zero _).symm⟩
      obtain ⟨v, solution, passes⟩ := solvable
      refine (pr_eq_one_of_degree (low.comp_affine linear) (u := coords v) ?_).trans (Law.pr_mono _ fun _ h _ => h)
      rw [coords.symm_apply_apply, (onto chosen v).2 solution, passes]
    · rw [Law.pr_eq_one _ fun _ h => absurd h solvable]
      exact (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  obtain ⟨list, works⟩ := exists_list_meeting (c := Fintype.card E) (by simp) (Nat.two_pow_pos d) often
  obtain ⟨A, total, finds⟩ := Decides.select (good := fun chosen v => Solves form chosen v ∧ test v = 1)
    (fun l => (Decides.eq (size.comp (project (coords.symm (list l)))) (wires fun _ => 1)).congr fun chosen =>
      and_iff_right (onto chosen _).1) fun l => project (coords.symm (list l))
  exact ⟨A, total.mono (le_of_eq (by rw [Fintype.card_fin, len_F2]; ring)), fun chosen v solution passes =>
    finds chosen ((works chosen).imp fun _ h => ⟨(onto chosen _).1, h ⟨v, solution, passes⟩⟩)⟩

end SecretSBoxes.Cipher
