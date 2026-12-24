import Toolkit.Background.Programs.Calls
import Toolkit.Background.Reductions.Advantage
/-! Building reductions from maps on instances, composing them, and the hybrid argument. -/
namespace Toolkit
noncomputable section
open Classical Law Matrix
open Fintype (card)
variable {B : Operations} {X Y X' Y' X'' Y'' : Type} [Layout X] [Layout Y] [Layout X'] [Layout Y'] [Layout X''] [Layout Y'']
  {N N' k k' c c' : ℕ} {loss loss' : ℝ → ℝ}

/-! ## Weakening and composing -/

section
variable {O : (X'' → Law Y'') → ℝ} {P : (X' → Law Y') → ℝ} {Q : (X → Law Y) → ℝ}

/-- One program. -/
theorem Reduces.one {W : (X → Law Y) → X' → Law Y'} (hW : Calls B W k c)
    (law : ∀ D ε, P (W D) ≤ ε → Q D ≤ loss ε) : Reduces B P Q 1 k c loss :=
  ⟨fun _ => W, fun _ => hW, fun D ε h => law D ε (h 0)⟩

theorem Reduces.le (r : Reduces B P Q N k c loss) (hk : k ≤ k') (hc : c ≤ c') (hl : ∀ ε, loss ε ≤ loss' ε) :
    Reduces B P Q N k' c' loss' :=
  let ⟨W, hW, law⟩ := r; ⟨W, fun i => (hW i).le hk hc, fun D ε h => (law D ε h).trans (hl ε)⟩

/-- Round up the number of steps. -/
theorem Reduces.cost (r : Reduces B P Q N k c loss) (hc : c ≤ c') : Reduces B P Q N k c' loss :=
  r.le le_rfl hc fun _ => le_rfl

/-- Round up the steps and the bound. Since advantages are not negative, the bounds need only be compared at `ε ≥ 0`. -/
theorem Reduces.round (r : Reduces B P Q N k c loss) (N0 : 0 < N) (P0 : ∀ D, 0 ≤ P D) (hc : c ≤ c')
    (h : ∀ ε, 0 ≤ ε → loss ε ≤ loss' ε) : Reduces B P Q N k c' loss' :=
  let ⟨W, hW, law⟩ := r
  ⟨W, fun i => (hW i).le le_rfl hc, fun D ε small => (law D ε small).trans (h ε ((P0 _).trans (small ⟨0, N0⟩)))⟩

theorem Reduces.trans (r' : Reduces B O P N' k' c' loss') (r : Reduces B P Q N k c loss) :
    Reduces B O Q (N' * N) (k' * k) (k' * c + c') fun ε => loss (loss' ε) :=
  let ⟨V, hV, law'⟩ := r'; let ⟨W, hW, law⟩ := r
  ⟨fun i D => V (finProdFinEquiv.symm i).1 (W (finProdFinEquiv.symm i).2 D), fun _ => (hV _).comp (hW _),
    fun D ε h => law D _ fun i => law' _ ε fun j => by
      simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (j, i))⟩

/-- A reduction with one program, then another reduction. -/
theorem Reduces.then (r' : Reduces B O P 1 1 c' loss') (r : Reduces B P Q N 1 c loss) :
    Reduces B O Q N 1 (c' + c) fun ε => loss (loss' ε) := by
  simpa only [one_mul, add_comm] using r'.trans r

end

/-! ## Maps on instances -/

section
variable {P : Decision X'} {Q : Decision X} {f : X' → Law X}

/-- A program that takes real instances to real ones, and random instances to random ones. -/
theorem Reduces.of_maps (hf : Program B f c) (h1 : P.real >>= f = Q.real) (h0 : P.random >>= f = Q.random) :
    Reduces B P.adv Q.adv 1 1 c fun ε => ε :=
  .one (.pre hf) fun D _ h => Decision.adv_of_maps h1 h0 D ▸ h

/-- Hybrid argument: step `j` is the image of `P` under `f j`. -/
theorem Reduces.hybrid {H : ℕ → Law X} {f : Fin N → X' → Law X} (hf : ∀ j, Program B (f j) c)
    (h1 : ∀ j, P.real >>= f j = H (j + 1)) (h0 : ∀ j, P.random >>= f j = H j) :
    Reduces B P.adv (Decision.mk (H N) (H 0)).adv N 1 c fun ε => N * ε :=
  ⟨_, fun j => .pre (hf j), fun D ε h => (Decision.adv_hybrid H N D).trans <|
    (Finset.sum_le_sum (g := fun _ => ε) fun j hj =>
      (Decision.adv_of_maps (Q := ⟨H (j + 1), H j⟩) (h1 ⟨j, Finset.mem_range.1 hj⟩) (h0 ⟨j, _⟩) D).trans_le
        (h _)).trans (by simp)⟩

end

/-- A reduction, then a map on instances. -/
theorem Reduces.thenMap {O : (X'' → Law Y'') → ℝ} {μ ν : Law X} {μ' ν' : Law Y}
    (r : Reduces B O (Decision.mk μ ν).adv N 1 c loss) (f : X → Law Y) (d : ℕ) (hf : Program B f d) (hc : d + c ≤ c')
    (h1 : μ >>= f = μ') (h0 : ν >>= f = ν') : Reduces B O (Decision.mk μ' ν').adv N 1 c' loss := by
  have both := r.trans (Reduces.of_maps (P := ⟨μ, ν⟩) (Q := ⟨μ', ν'⟩) hf h1 h0)
  rw [mul_one] at both
  exact both.cost (by omega)

/-! ## Many draws under one public value -/

/-- If one draw from `κ a` looks like one from `κ' a`, given `a`, then so do many independent draws. -/
theorem many_draws {A : Type} [Layout A] (ι : Type) [Fintype ι] (𝒜 : Law A) {κ κ' : A → Law Y} (p : Program B κ c)
    (p' : Program B κ' c) :
    Reduces B (Decision.mk (joint 𝒜 κ) (joint 𝒜 κ')).adv
      (Decision.mk (joint 𝒜 fun a => (κ a).iid ι) (joint 𝒜 fun a => (κ' a).iid ι)).adv
      (card ι) 1 (card ι * (c + 1)) (card ι * ·) := by
  have e := Fintype.equivFin ι
  obtain ⟨g, hg⟩ : ∃ g : ℕ → A → ι → Law Y, ∀ j a i, g j a i = if (e i).val < j then κ a else κ' a := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin (card ι) → A × Y → Law (A × (ι → Y)), ∀ j, f j = fun x : A × Y =>
    pi (Function.update (g j x.1) (e.symm j) (pure x.2)) >>= fun v => pure (x.1, v) := ⟨_, fun _ => rfl⟩
  have law : ∀ (j : Fin (card ι)) (l : ℕ) (ν : A → Law Y), (∀ a, Function.update (g j a) (e.symm j) (ν a) = g l a) →
      joint 𝒜 ν >>= f j = joint 𝒜 fun a => pi (g l a) := fun j l ν h => by
    simp only [joint, bind_assoc, pure_bind, hf]
    refine congrArg _ (funext fun a => ?_)
    rw [← h, pi_plant _ (e.symm j) (ν a), bind_assoc]
  have r := Reduces.hybrid (B := B) (P := ⟨joint 𝒜 κ, joint 𝒜 κ'⟩) (H := fun j => joint 𝒜 fun a => pi (g j a))
    (f := f) (c := card ι * (c + 1)) (fun j => ?_) (fun j => law j _ κ fun a => funext fun i => ?_)
    (fun j => law j _ κ' fun a => funext fun i => ?_)
  · have h1 : ∀ a, g (card ι) a = fun _ => κ a := fun a => funext fun i => by simp [hg]
    have h0 : ∀ a, g 0 a = fun _ => κ' a := fun a => funext fun i => by simp [hg]
    simpa only [h1, h0] using r
  · rw [hf]
    refine Program.bind (d := 0) (Program.pi fun i => ?_) (Computes.id.fst.fst.pair Computes.id.snd)
    by_cases h : i = e.symm j
    · exact Program.congr (Program.le Computes.id.snd (Nat.zero_le _)) fun x => by simp [h]
    simp only [Function.update_of_ne h, hg]
    exact (Program.iteStatic (Program.call p Computes.id.fst) (Program.call p' Computes.id.fst)).le (by omega)
  · by_cases h : i = e.symm j
    · simp [h, hg]
    have : (e i).val ≠ j := fun h' => h (by rw [← Fin.ext h']; simp)
    rw [Function.update_of_ne h, hg, hg]
    exact if_congr (by omega) rfl rfl
  · by_cases h : i = e.symm j <;> simp [h, hg]

variable {R m n : Type} [Ring R] [Finite R] [Fintype m] [Fintype n]

/-- If one column `κ a` looks uniform beside `a`, so do `n` independent ones; the loss is `n`. -/
theorem many_columns [Arith B R] {A : Type} [Layout A] {𝒜 : Law A} {κ : A → Law (m → R)} {e : ℕ} (c : ℕ)
    (p : Program B κ c)
    (hc : 3 * card m ≤ c) (he : card n * (c + card m + 1) + card m ≤ e) :
    Reduces B (Decision.mk (joint 𝒜 κ) (joint 𝒜 fun _ => unif _)).adv
      (Decision.mk (joint 𝒜 fun a => columns n (κ a)) (joint 𝒜 fun _ => unif _)).adv (card n) 1 e (card n * ·) := by
  have r := many_draws n 𝒜 p (κ' := fun _ => unif _) (Program.uniform.uniformArray.le (by omega))
  rw [← columns_uniform]
  refine Reduces.thenMap r (fun x : A × (n → m → R) => pure (x.1, (Matrix.of x.2)ᵀ)) _
    (Computes.id.fst.pair Computes.id.snd.of.transpose)
    (le_trans (by cost) he) ?_ ?_ <;> exact Law.ext' fun f => by simp only [joint, columns, ex_bind', ex_map, ex_pure']

end
end Toolkit
