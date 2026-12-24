import RunningExamples

/-! Broken variants: with one check of the verifier dropped, a statement with no witness is accepted by a prover that
only repeats each move until its grinding bits are zero, and a pin that reads nothing fails the conclusion of the pin
theorem. -/
open Polynomial Finset
namespace BrokenVariants
open StateRestoration Fold DeepPin DeepPinKnowledge
set_option linter.unusedSectionVars false

/-- a strategy that wins at every challenge, in at most d rounds, each with at most gm bits of grinding and a nonempty
challenge set -/
inductive Sure (gm : ℕ) : ℕ → Tree → Prop
  | done {p d} : p → Sure gm d (.done p)
  | round {g d M C fin k} (hg : g ≤ gm) (hC : Nonempty C) (m) (h : ∀ c, Sure gm d (k m c)) :
      Sure gm (d + 1) (.round g M C fin k)

lemma lift {l t} (A : Adv l t) : ∀ t', t ≤ t' → ∃ A' : Adv l t', win A' = win A := by
  induction A with
  | stop => exact fun _ _ => ⟨.stop, by unfold win; rfl⟩
  | move g M C fin k h m nxt ih =>
    intro t' ht
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    choose B hB using fun cz => ih cz s (by omega)
    exact ⟨.move g M C fin k h m B, by unfold win; simp only [hB]⟩

lemma win_nonneg {l t} (A : Adv l t) : 0 ≤ win A := by
  induction A with
  | stop => unfold win; split_ifs <;> norm_num
  | move g M C fin k h m nxt ih => unfold win; exact div_nonneg (sum_nonneg fun c _ => ih c) (Nat.cast_nonneg _)

/-- N tries at each round: d·N moves, and each round is missed with chance at most (1 - 2^-gm)^N -/
theorem Sure.wins {gm d T} (h : Sure gm d T) (N : ℕ) :
    ∀ l, T ∈ l → ∃ A : Adv l (d * N), 1 - d * (1 - 1 / 2 ^ gm : ℚ) ^ N ≤ win A := by
  have u0 : (0 : ℚ) ≤ 1 - 1 / 2 ^ gm := sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
  induction h with
  | @done p d hp =>
    refine fun l hl => ⟨.stop, ?_⟩
    unfold win
    rw [if_pos ⟨p, hl, hp⟩]
    exact sub_le_self _ (by positivity)
  | @round g d M C fin k hg hC m _ ih =>
    intro l hl
    have key : ∀ n, ∃ A : Adv l (d * N + n),
        1 - d * (1 - 1 / 2 ^ gm : ℚ) ^ N - (1 - 1 / 2 ^ gm) ^ n ≤ win A := by
      intro n
      induction n with
      | zero =>
        refine ⟨.stop, le_trans ?_ (win_nonneg _)⟩
        have : (0 : ℚ) ≤ d * (1 - 1 / 2 ^ gm : ℚ) ^ N := by positivity
        rw [pow_zero]; linarith
      | succ n ihn =>
        have H : ∀ (p : Prop) (i : Decidable p) (c : C), ∃ A : Adv (if p then k m c :: l else l) (d * N + n),
            1 - d * (1 - 1 / 2 ^ gm : ℚ) ^ N - (1 - 1 / 2 ^ gm) ^ n + (if p then (1 - 1 / 2 ^ gm) ^ n else 0) ≤ win A := by
          rintro p (i | i) c
          · exact ihn.imp fun A hA => (add_zero _).trans_le hA
          · obtain ⟨A, hA⟩ := ih c (k m c :: l) List.mem_cons_self
            obtain ⟨A', e⟩ := lift A (d * N + n) (Nat.le_add_right _ _)
            exact ⟨A', (sub_add_cancel _ _).trans_le (e ▸ hA)⟩
        choose B hB using H
        refine ⟨.move g M C fin k hl m fun cz => B (cz.2.val = 0) _ cz.1, ?_⟩
        unfold win
        have cC : (0 : ℚ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
        have z : ∀ x : ℚ, ∑ z : Fin (2 ^ g), (if z.val = 0 then x else 0) = x := fun x => by
          rw [sum_eq_single (⟨0, by positivity⟩ : Fin (2 ^ g)) (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp)]
          exact if_pos rfl
        rw [le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
        refine le_trans ?_ (sum_le_sum fun cz _ => hB _ _ cz.1)
        rw [sum_add_distrib, Fintype.sum_prod_type (f := fun cz : C × Fin (2 ^ g) => if cz.2.val = 0 then _ else 0)]
        simp only [z, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
        push_cast
        have a : (2 : ℚ) ^ g * (1 / 2 ^ gm) ≤ 1 := by
          rw [mul_one_div]; exact div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two hg) (by positivity)
        have b := mul_le_mul_of_nonneg_left a (mul_nonneg cC.le (pow_nonneg u0 n))
        rw [pow_succ]
        nlinarith [b]
    obtain ⟨A, hA⟩ := key N
    rw [Nat.succ_mul]
    exact ⟨A, le_trans (le_of_eq (by push_cast; ring)) hA⟩

/-- up to 32 rounds: 2^(gm+11) moves win with chance at least 1/2 -/
lemma half {gm d : ℕ} {l} (hd : d ≤ 32)
    (h : ∀ N, ∃ A : Adv l (d * N), 1 - d * (1 - 1 / 2 ^ gm : ℚ) ^ N ≤ win A) :
    ∃ A : Adv l (2 ^ (gm + 11)), 1 / 2 ≤ win A := by
  obtain ⟨A, hA⟩ := h (2 ^ (gm + 6))
  obtain ⟨A', e⟩ := lift A (2 ^ (gm + 11)) ((Nat.mul_le_mul_right _ hd).trans_eq (by ring))
  refine ⟨A', e ▸ le_trans ?_ hA⟩
  generalize hN : 2 ^ (gm + 6) = N
  have x0 : (0 : ℚ) < 1 / 2 ^ gm := by positivity
  have x1 : (1 / 2 ^ gm : ℚ) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have xN : (N : ℚ) * (1 / 2 ^ gm) = 64 := by rw [← hN]; push_cast; field_simp; ring
  generalize (1 / 2 ^ gm : ℚ) = x at *
  have b := one_add_mul_le_pow (a := x) (by linarith) N
  have c : (1 - x) ^ N * (1 + x) ^ N ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have p : 0 ≤ (1 - x) ^ N := pow_nonneg (by linarith) N
  have q : (d : ℚ) ≤ 32 := by exact_mod_cast hd
  rw [xN] at b
  nlinarith

lemma scT_sure {K : Type} [Field K] [Fintype K] {gm g3 g4 d : ℕ} (h3 : g3 ≤ gm) (h4 : g4 ≤ gm) :
    ∀ (n : ℕ) (τ : Fin n → K) (v : K) cont,
    (∀ r y β, Sure gm d (cont r y β)) → Sure gm (d + 1 + n) (scT g3 g4 n τ v cont)
  | 0, _, _, _, hc => .round h4 inferInstance (0, 0) fun _ => hc _ _ _
  | n+1, _, _, _, hc => .round h3 inferInstance (0, 0) fun _ => scT_sure h3 h4 n _ _ _ fun _ _ _ => hc _ _ _

section Pass
variable {K M : Type} [Field K] [Fintype K] [AddCommGroup M] [Module K M]

/-- a descent of e rounds in which the prover has, for every claimed value, messages that pass the checks -/
def Pass {F : Type} [Field F] [Algebra F K] [Module F M] (D : Desc K M F) (e : ℕ) : Prop :=
  ∀ gm g d lam y cont, g ≤ gm → (∀ l y', Sure gm d (cont l y')) → Sure gm (d + e) (D.tree g lam y cont)

theorem Pass.top : Pass (Desc.top K M) 0 := fun _ _ _ _ _ _ _ h => h _ _

theorem Pass.step {F F' U : Type} [Field F] [Field F'] [Algebra F F'] [Algebra F K]
    [Algebra F' K] [Module F M] [Module F' M] [IsScalarTower F F' M] [Fintype U]
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (b : Module.Basis U F K)
    {D : Desc K M F'} {e : ℕ} (h : Pass D e) : Pass (Desc.step b D) (e + 1) := by
  intro gm g d lam y cont hg hc
  choose yy hy using fun u => Algebra.trace_surjective F F' (b.repr y u)
  have : ZerocheckDescent.recomb b yy = y := by
    change ∑ u, Algebra.trace F F' (yy u) • b u = y
    simp only [hy, b.sum_repr]
  refine .round hg inferInstance yy fun β => ?_
  rw [if_pos this]
  exact h _ _ _ _ _ _ hg hc

/-- A system over bits with no witness: a·a = a + 1, for any F_2-linear map a to bit vectors. -/
theorem no_witness [Algebra (ZMod 2) K] [Module (ZMod 2) M] {ν : ℕ} (a : M →ₗ[ZMod 2] ((Fin ν → Bool) → ZMod 2)) (w : M) :
    let A := (Algebra.linearMap (ZMod 2) K).compLeft _ ∘ₗ a
    ¬ R1CS A A A (fun _ : Unit => 0) (fun _ => 0) (fun _ => 1) () w := by
  intro A h
  have h := congrFun h fun _ => false
  have s : ∀ z : ZMod 2, z * z = z := by decide
  simp [A, ← map_mul, s] at h
end Pass

section DP
variable {F0 F K K' K0 S G R X ι Ω Qs : Type} [Field F0] [Field F] [Field K] [Fintype K]
  [Field K'] [Finite K'] [Algebra F K'] [Field K0] [Finite K0] [Algebra F K0]
  [CommRing S] [Nontrivial S] [Algebra F S] [Module K S] [Module F0 S] [Algebra F0 K]
  [AddCommGroup G] [Module F G] [Fintype G] [Fintype R] [Fintype ι] [DecidableEq ι]
  [Fintype Ω] [Fintype Qs] {b m : ℕ} (pp : FPar F K K' S R Qs b m)

variable (G ι) in
/-- dp, with the check on Σ h(ζ_j) kept iff c1 and the check top(y') = h(ζ) kept iff c2 -/
noncomputable def dpM (c1 c2 : Prop) (ξ : Ω → K0) (φ : Ω → R → K0) (κ a : ℕ) (P : Mid F0 K (R → Fin b → S) X)
    (D : Desc K (R → Fin b → S) F0) (g1 g4 g5 g6 g7 : ℕ)
    (cl : X → ((PG F R → Prop) → Prop) → Prop) : Tree :=
  .round g1 (X × (ι → F) × (ι → R → F)) Ω inferInstance fun ⟨st, x, v⟩ ω =>
  .round P.g K0 P.C1 P.fin fun y0 τ =>
  P.rest st τ fun lam y => D.tree g4 lam y fun l y1 =>
  .round g5 F[X] pp.Zs inferInstance fun h ζ =>
  .round g6 (Rt pp.T ζ.1) ((K0 × Rt pp.T ζ.1) →ₗ[F] G) inferInstance fun y' γ =>
  .round g7 (Fin κ → G) Qs inferInstance fun z q =>
  let W := Wd x v (ξ ω) (φ ω) y0 (th pp.T ζ.1) (pp.ψ l ζ.1) y'
  .done (cl st (Good x v κ a W (Chk x W γ z)) ∧ h.natDegree ≤ 2 * m ∧ (c1 → pp.tr (aeval pp.t0 h) = y1) ∧
    (c2 → co pp.hT ζ.1 (b - 1) y' = aeval ζ.1 h) ∧ ∀ u ∈ pp.pos q, ∃ s, x s = u ∧ Chk x W γ z s)

theorem dpM_true (ξ : Ω → K0) (φ : Ω → R → K0) (κ a P) (D : Desc K (R → Fin b → S) F0) (g1 g4 g5 g6 g7)
    (cl : X → ((PG F R → Prop) → Prop) → Prop) :
    dpM G ι pp True True ξ φ κ a P D g1 g4 g5 g6 g7 cl = dp G ι pp ξ φ κ a P D g1 g4 g5 g6 g7 cl := by
  simp only [dpM, dp, true_implies]

/-- Without either check, a statement with no witness is accepted: N tries at each of the ν + e + 6 rounds fail with
chance at most (ν + e + 6)(1 - 2^-gm)^N, which is 0 at N = 1 when nothing is ground. -/
theorem dpM_broken (c1 c2 : Prop) (hc : ¬ c1 ∨ ¬ c2) [Nonempty Ω] [Nonempty Qs] (hZ : pp.Zs.Nonempty)
    (hs : ∀ y : K, ∃ h : F[X], h.natDegree ≤ 2 * m ∧ pp.tr (aeval pp.t0 h) = y)
    (ξ : Ω → K0) (φ : Ω → R → K0) (κ a ν : ℕ) (A B C : (R → Fin b → S) →ₗ[F0] ((Fin ν → Bool) → K))
    (a0 b0 c0 : X → (Fin ν → Bool) → K) (st : X) (hst : ∀ w, ¬ R1CS A B C a0 b0 c0 st w)
    (x : ι → F) (hpos : ∀ q, ∀ u ∈ pp.pos q, ∃ s, x s = u)
    (D : Desc K (R → Fin b → S) F0) {e : ℕ} (hD : Pass D e) (gτ gr gβ g1 g4 g5 g6 g7 gm : ℕ)
    (hg : ∀ g ∈ [gτ, gr, gβ, g1, g4, g5, g6, g7], g ≤ gm) (N : ℕ) :
    ∃ Ad : Adv [dpM G ι pp c1 c2 ξ φ κ a (zero A B C a0 b0 c0 gτ gr gβ) D g1 g4 g5 g6 g7
      fun st good => ¬ good fun π => R1CS A B C a0 b0 c0 st (sstar pp.hT pp.t0 π)] ((ν + e + 6) * N),
      1 - (ν + e + 6 : ℕ) * (1 - 1 / 2 ^ gm : ℚ) ^ N ≤ win Ad := by
  refine Sure.wins ?_ N _ (List.mem_singleton.2 rfl)
  simp only [List.forall_mem_cons] at hg
  obtain ⟨gτ', gr', gβ', g1', g4', g5', g6', g7', -⟩ := hg
  rw [show ν + e + 6 = 3 + e + 1 + ν + 1 + 1 by omega]
  refine .round g1' inferInstance (st, x, 0) fun ω => .round gτ' ⟨fun _ => 0⟩ 0 fun τ =>
    scT_sure gr' gβ' _ _ _ _ fun r y β => hD _ _ _ _ _ _ g4' fun l y1 => ?_
  have fin : ∀ (l y1) (h : F[X]), h.natDegree ≤ 2 * m → (c1 → pp.tr (aeval pp.t0 h) = y1) → (c2 → h = 0) →
      Sure gm 3 (.round g5 F[X] pp.Zs inferInstance fun h ζ =>
      .round g6 (Rt pp.T ζ.1) ((K0 × Rt pp.T ζ.1) →ₗ[F] G) inferInstance fun y' γ =>
      .round g7 (Fin κ → G) Qs inferInstance fun z q =>
      let W := Wd x (0 : ι → R → F) (ξ ω) (φ ω) 0 (th pp.T ζ.1) (pp.ψ l ζ.1) y'
      .done ((¬ Good x 0 κ a W (Chk x W γ z) fun π => R1CS A B C a0 b0 c0 st (sstar pp.hT pp.t0 π)) ∧
        h.natDegree ≤ 2 * m ∧ (c1 → pp.tr (aeval pp.t0 h) = y1) ∧
        (c2 → co pp.hT ζ.1 (b - 1) y' = aeval ζ.1 h) ∧ ∀ u ∈ pp.pos q, ∃ s, x s = u ∧ Chk x W γ z s)) :=
    fun l y1 h h1 h2 h3 => .round g5' hZ.to_subtype h fun ζ => .round g6' ⟨0⟩ 0 fun γ => .round g7' inferInstance 0 fun q =>
      .done ⟨fun ⟨⟨E, e1, e2, e3⟩, g⟩ => let ⟨_, _, _, w⟩ := g E e1 e2 e3; hst _ w, h1, h2,
        fun c => by simp [h3 c], fun u hu => let ⟨s, e⟩ := hpos q u hu; ⟨s, e, by simp [Chk, Wd, quo]; exact (map_zero γ).symm⟩⟩
  rcases hc with hc | hc
  · exact fin _ _ 0 (by simp) (fun c => absurd c hc) fun _ => rfl
  · exact (hs _).elim fun h H => fin _ _ h H.1 (fun _ => H.2) fun c => absurd c hc
end DP

section Rot
variable {F0 F K G R J X ι Ω Qs : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F0 K] [Algebra F K] [AddCommGroup G] [Module F G] [Fintype G]
  [Fintype R] [DecidableEq R] [Fintype J] [Fintype ι] [Fintype Ω] [Fintype Qs]
  {κ : ℕ} (pp : Par F K R J Ω Qs κ) (e : ℕ)

/-- rot, with the sum check kept iff c1 and the check of z' on the columns kept iff c2 -/
noncomputable def rotM (c1 c2 : Prop) (P : Mid F0 K (R → J → K) X) (D : Desc K (R → J → K) F0) (g1 g4 g5 : ℕ)
    (φ : X → (ι → F) → (ι → R → F) → (R → Fin e → G) → (Fin (κ + e) → G) → Prop) : Tree :=
  .round g1 (X × (ι → F) × (ι → R → F)) (R → Fin e → G) inferInstance fun ⟨st, x, v⟩ c =>
  .round P.g (Fin (κ + e) → G) P.C1 P.fin fun z1 τ =>
  P.rest st τ fun lam y => D.tree g4 lam y fun l' y' =>
  .round g4 Unit Ω inferInstance fun _ ω =>
  .round g4 K K inferInstance fun y0 γ =>
  .round g5 F[X] Qs inferInstance fun z2 q =>
  .done (φ st x v c z1 ∧ z2.natDegree ≤ 2 * κ ∧ (c1 → ∑ j, aeval (pp.ζ j) z2 = y' + γ * y0) ∧
    ∀ a ∈ pp.pos q, ∃ s, x s = a ∧
      ∑ t : Fin (κ + e), x s ^ (t : ℕ) • z1 t = ∑ i, v s i • ∑ t : Fin e, x s ^ (t : ℕ) • c i t ∧
      (c2 → z2.eval (x s) = ∑ i, (pp.hat (fun i j => (ZerocheckDescent.top_inner l').choose i j + γ * pp.ψ0 ω i j) i).eval
        (x s) * v s i))

theorem rotM_true (P : Mid F0 K (R → J → K) X) (D g1 g4 g5 φ) :
    rotM (G := G) (ι := ι) pp e True True P D g1 g4 g5 φ = rot pp e P D g1 g4 g5 φ := by
  simp only [rotM, rot, true_implies]

/-- Without either check, a statement with no witness is accepted, with the same count of tries. -/
theorem rotM_broken (c1 c2 : Prop) (hc : ¬ c1 ∨ ¬ c2) [Nonempty Ω] [Nonempty Qs] [Nonempty R] [Nonempty J] (ν : ℕ)
    (A B C : (R → J → K) →ₗ[F0] ((Fin ν → Bool) → K))
    (a0 b0 c0 : X → (Fin ν → Bool) → K) (st : X) (hst : ∀ w, ¬ R1CS A B C a0 b0 c0 st w)
    (Ext : (ι → F) → (ι → R → F) → (R → Fin e → G) → (Fin (κ + e) → G) → (R → J → K))
    (x : ι → F) (hpos : ∀ q, ∀ u ∈ pp.pos q, ∃ s, x s = u)
    (D : Desc K (R → J → K) F0) {d : ℕ} (hD : Pass D d) (gτ gr gβ g1 g4 g5 gm : ℕ)
    (hg : ∀ g ∈ [gτ, gr, gβ, g1, g4, g5], g ≤ gm) (N : ℕ) :
    ∃ Ad : Adv [rotM pp e c1 c2 (zero A B C a0 b0 c0 gτ gr gβ) D g1 g4 g5
      fun st x v c z => ¬ R1CS A B C a0 b0 c0 st (Ext x v c z)] ((ν + d + 6) * N),
      1 - (ν + d + 6 : ℕ) * (1 - 1 / 2 ^ gm : ℚ) ^ N ≤ win Ad := by
  classical
  refine Sure.wins ?_ N _ (List.mem_singleton.2 rfl)
  simp only [List.forall_mem_cons] at hg
  obtain ⟨gτ', gr', gβ', g1', g4', g5', -⟩ := hg
  rw [show ν + d + 6 = 3 + d + 1 + ν + 1 + 1 by omega]
  refine .round g1' inferInstance (st, x, 0) fun ω => .round gτ' ⟨fun _ => 0⟩ 0 fun τ =>
    scT_sure gr' gβ' _ _ _ _ fun r y β => hD _ _ _ _ _ _ g4' fun l y1 =>
    .round g4' inferInstance () fun ω => .round g4' inferInstance 0 fun γ => ?_
  rcases hc with hc | hc
  · exact .round g5' inferInstance 0 fun q => .done ⟨hst _, by simp, fun c => absurd c hc,
      fun u hu => let ⟨s, e⟩ := hpos q u hu; ⟨s, e, by simp, fun _ => by simp⟩⟩
  · obtain ⟨i⟩ := ‹Nonempty R›
    obtain ⟨j⟩ := ‹Nonempty J›
    have H : ∀ y : K, ∃ z : F[X], z.natDegree ≤ 2 * κ ∧ ∑ j, aeval (pp.ζ j) z = y := fun y =>
      ⟨pp.hat (fun _ => Pi.single j y) i, (pp.hdeg _ _).trans (by omega), by simp [pp.hval]⟩
    exact (H _).elim fun z hz => .round g5' inferInstance z fun q => .done ⟨hst _, hz.1, fun _ => hz.2,
      fun u hu => let ⟨s, e⟩ := hpos q u hu; ⟨s, e, by simp, fun c => absurd c hc⟩⟩
end Rot

section Running
open RunningExamples

theorem towerDescent_pass : Pass towerDescent 2 := Pass.step _ (Pass.step _ Pass.top)

open Classical in
/-- The tree of dp_running, with the descent along the tower. With both checks, t moves win with chance at most
t·0.7071·2^-128. Without either, 2^40 moves win with chance at least 1/2 on any statement with no witness. -/
theorem dp_running_broken : ∃ pp : FPar (GF 25) (Ex 25 5) (Ex 25 5) (Fin 6 → Ex 25 5) (Fin 200)
      (powersetCard 6 (univ : Finset (GF 25))) 7 29,
    (pp.T = X ^ 7 ∧ (∀ s, pp.tr s = ∑ j, s j) ∧ pp.Zs = Xi (GF 25) (Ex 25 5) 5 ∧ (∀ Q, pp.pos Q = Q.1) ∧
      (∀ j, (minpoly (GF 25) (pp.t0 j)).natDegree = 5) ∧ Function.Injective fun j => minpoly (GF 25) (pp.t0 j)) ∧
    ∀ (St : Type) (A B C : (Fin 200 → Fin 7 → Fin 6 → Ex 25 5) →ₗ[ZMod 2] ((Fin 20 → Bool) → Ex 25 5))
      (a0 b0 c0 : St → (Fin 20 → Bool) → Ex 25 5),
      let T := fun c1 c2 => dpM (GF 25 × GF 25) (GF 25) pp c1 c2
        (fun ω : Xi (GF 25) (Ex 25 302) 302 × (Fin 200 → Ex 25 302) => ω.1.1) (fun ω => ω.2)
        209 336 (zero A B C a0 b0 c0 8 5 4) towerDescent 0 4 10 0 29
        fun st good => ¬ good fun π => R1CS A B C a0 b0 c0 st (sstar pp.hT pp.t0 π)
      (∀ t (Ad : Adv [T True True] t), win Ad ≤ t * (7071 / 10000 / 2 ^ 128)) ∧
      ∀ st, (∀ w, ¬ R1CS A B C a0 b0 c0 st w) → ∀ c1 c2, ¬ c1 ∨ ¬ c2 →
        ∃ Ad : Adv [T c1 c2] (2 ^ 40), 1 / 2 ≤ win Ad := by
  obtain ⟨pp, e1, e2, e3, e4, ⟨hD, hi⟩, H⟩ := dp_running
  have hK := rk 25 5
  have : Module.Finite (GF 25) (Ex 25 5) := Module.Finite.of_finite
  obtain ⟨-, i2, -⟩ := inst_dp (m := 29) pp.t0 (by simpa [hK] using hD) hi (by simp [hK])
  have : Nonempty (Xi (GF 25) (Ex 25 302) 302) := challenges_exist.1.to_subtype
  have : Nonempty (powersetCard 6 (univ : Finset (GF 25))) :=
    (powersetCard_nonempty.2 (by rw [card_univ, cardF 25 (by norm_num)]; norm_num)).to_subtype
  refine ⟨pp, ⟨e1, e2, e3, e4, hD, hi⟩, fun St A B C a0 b0 c0 => ⟨?_, fun st hst c1 c2 hc => ?_⟩⟩
  · beta_reduce
    rw [dpM_true]
    exact (H St towerDescent A B C a0 b0 c0).1
  · refine half (gm := 29) (d := 20 + 2 + 6) (by norm_num) (dpM_broken pp c1 c2 hc (e3 ▸ challenges_exist.2) (fun y => ?_)
      _ _ _ _ _ A B C a0 b0 c0 st hst id (fun _ u _ => ⟨u, rfl⟩) _ towerDescent_pass _ _ _ _ _ _ _ _ _ (by decide))
    obtain ⟨f, h1, h2⟩ := i2 (Pi.single 0 y)
    exact ⟨f, h1.trans (by norm_num), by rw [e2, h2]; simp⟩

/-- The descent along the tower F_2 ≤ F ≤ K for the polynomial test. -/
noncomputable def rotDescent : Desc (Ex 24 5) (Fin 179 → Fin 49 → Ex 24 5) (ZMod 2) :=
  have : Module.Finite (ZMod 2) (Ex 24 5) := Module.Finite.of_finite
  have : Module.Finite (GF 24) (Ex 24 5) := Module.Finite.of_finite
  have : IsScalarTower (ZMod 2) (GF 24) (Fin 179 → Fin 49 → Ex 24 5) := ⟨fun a b c => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_assoc]⟩
  Desc.step (F' := GF 24) (Module.finBasis (ZMod 2) (Ex 24 5))
    (Desc.step (F' := Ex 24 5) (Module.finBasis (GF 24) (Ex 24 5)) (Desc.top _ _))

theorem rotDescent_pass : Pass rotDescent 2 := Pass.step _ (Pass.step _ Pass.top)

open Classical in
/-- The tree of rot_running, with the descent along the tower. With both checks, t moves win with chance at most
t·0.7072·2^-128. Without either, 2^38 moves win with chance at least 1/2 on any statement with no witness. -/
theorem rot_running_broken : ∃ pp : Par (GF 24) (Ex 24 5) (Fin 179) (Fin 49) (Fin 179 → Ex 24 5)
      (powersetCard 7 (univ : Finset (GF 24))) 244,
    ((∀ u i j, pp.ψ0 u i j = u i) ∧ (∀ Q, pp.pos Q = Q.1) ∧
      (∀ j, (minpoly (GF 24) (pp.ζ j)).natDegree = 5) ∧ Function.Injective fun j => minpoly (GF 24) (pp.ζ j)) ∧
    ∀ (St : Type) (A B C : (Fin 179 → Fin 49 → Ex 24 5) →ₗ[ZMod 2] ((Fin 20 → Bool) → Ex 24 5))
      (a0 b0 c0 : St → (Fin 20 → Bool) → Ex 24 5)
      (Ext : (GF 24 → GF 24) → (GF 24 → Fin 179 → GF 24) → (Fin 179 → Fin 93 → GF 24 × GF 24) →
        (Fin (244 + 93) → GF 24 × GF 24) → Fin 179 → Fin 49 → Ex 24 5),
      let T := fun c1 c2 => rotM (G := GF 24 × GF 24) (ι := GF 24) pp 93 c1 c2 (zero A B C a0 b0 c0 13 10 9)
        rotDescent 0 9 27 fun st x v c z => ¬ R1CS A B C a0 b0 c0 st (Ext x v c z)
      ((∀ x v c z, ComposedSoundness.IsExt 244 179 x v pp.ζ (LigeroProximity.agree x v c z) (Ext x v c z)) →
        ∀ t (Ad : Adv [T True True] t), win Ad ≤ t * (7072 / 10000 / 2 ^ 128)) ∧
      ∀ st, (∀ w, ¬ R1CS A B C a0 b0 c0 st w) → ∀ c1 c2, ¬ c1 ∨ ¬ c2 →
        ∃ Ad : Adv [T c1 c2] (2 ^ 38), 1 / 2 ≤ win Ad := by
  obtain ⟨pp, e1, e2, e3, H⟩ := rot_running
  have : Nonempty (powersetCard 7 (univ : Finset (GF 24))) :=
    (powersetCard_nonempty.2 (by rw [card_univ, cardF 24 (by norm_num)]; norm_num)).to_subtype
  refine ⟨pp, ⟨e1, e2, e3⟩, fun St A B C a0 b0 c0 Ext => ⟨fun hE => ?_, fun st hst c1 c2 hc => ?_⟩⟩
  · beta_reduce
    rw [rotM_true]
    exact (H St rotDescent A B C a0 b0 c0).1 Ext hE
  · exact half (gm := 27) (d := 20 + 2 + 6) (by norm_num) (rotM_broken pp 93 c1 c2 hc _ A B C a0 b0 c0 st hst Ext id
      (fun _ u _ => ⟨u, rfl⟩) _ rotDescent_pass _ _ _ _ _ _ _ (by decide))
end Running

section NoPin
open ComposedSoundness (Pr)
lemma Pr_all {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → Prop} (h : ∀ ω, p ω) : Pr p = 1 := by
  simp [Pr, h]

/-- A pin that reads nothing (φ = 0) fails PinOK: a word made of two codewords opens to either. -/
theorem no_pin_fails {F ι G K0 Ω B : Type} [Field F] [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Module F G]
    [Finite G] [Field K0] [Algebra F K0] [Finite K0] [Fintype Ω] [Nonempty Ω] [Field B] [Algebra F B] [Finite B]
    (ξ : Ω → K0) (x : ι → F) (E0 E1 : Finset ι) (h0 : Tr x E0) (h1 : Tr x E1) (hd : Disjoint E0 E1)
    {κ a D' σ0 : ℕ} (c0 : E0.card = a) (c1 : E1.card = a) (θ : B) (hθ : Gen F θ D') (hσ : σ0 < D')
    {εp εg : ℚ} (hp : εp < 1) (hg : εg < 1) :
    ¬ PinOK G ξ (fun _ (_ : Unit) => 0) x (fun s _ => if s ∈ E1 then 1 else 0) κ a D' σ0 εp εg := by
  rintro ⟨bad, hb, H⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ¬ bad ω := by
    by_contra c
    rw [Pr_all fun ω => by_contra fun n => c ⟨ω, n⟩] at hb; linarith
  obtain ⟨π, r, n, H⟩ := H ω hω 0
  have hu := (hθ _ r.1.ne_zero (((le_max_left _ _).trans n).trans_lt hσ)).ne_zero
  have : Nonempty ((K0 × B) →ₗ[F] G) := ⟨0⟩
  by_cases f : Fit θ (fun _ => 1) 0 π
  · have := H B θ (fun _ => 1) 1 hθ
    rw [Pr_all fun γ => ⟨0, E1, h1, c1, fun s hs => by
      simp [Chk, Wd, quo, hs]; exact (map_zero γ).symm, fun k => hu (by
        have a := k.1; simp only [Fit] at a f; rw [f] at a; simpa using a.symm)⟩] at this
    linarith
  · have := H B θ (fun _ => 1) 0 hθ
    rw [Pr_all fun γ => ⟨0, E0, h0, c0, fun s hs => by
      simp [Chk, Wd, quo, disjoint_left.1 hd hs]; exact (map_zero γ).symm, fun k => f k.1⟩] at this
    linarith
end NoPin
end BrokenVariants
#print axioms BrokenVariants.no_pin_fails
#print axioms BrokenVariants.dpM_broken
#print axioms BrokenVariants.rotM_broken
#print axioms BrokenVariants.dp_running_broken
#print axioms BrokenVariants.rot_running_broken
#print axioms BrokenVariants.no_witness
#print axioms BrokenVariants.dpM_true
#print axioms BrokenVariants.rotM_true
