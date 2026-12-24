import Mathlib
/-! From fixed challenges to adaptive ones, for one session and for many; and the interpolation step of correlated agreement. -/
open Finset
namespace SessionHybrids
variable {C M : Type}
/-- messages of strategy s at all prefixes of the challenge list, latest first; the last entry is the message at the empty prefix -/
def tr (s : List C → M) : List C → List M | [] => [s []] | c :: ρ => s (c :: ρ) :: tr s ρ
open Classical in
/-- k moves of an adaptive challenger; one answer per move, invalid challenges ignored -/
noncomputable def run (Val : List C → Prop) (A : ℕ → List C × List M → C) (s : List C → M) : ℕ → List C × List M
  | 0 => ([], [s []])
  | k+1 => let v := run Val A s k; if Val (A k v :: v.1) then (A k v :: v.1, s (A k v :: v.1) :: v.2) else v
variable {Val : List C → Prop} {A : ℕ → List C × List M → C}
lemma inv (h0 : Val []) (s : List C → M) (k : ℕ) : Val (run Val A s k).1 ∧ (run Val A s k).2 = tr s (run Val A s k).1 := by
  induction k with
  | zero => exact ⟨h0, rfl⟩
  | succ k ih => rw [run]; split_ifs with c; exacts [⟨c, by simp [tr, ih.2]⟩, ih]
lemma det (s s' : List C → M) (k : ℕ) (h : tr s' (run Val A s k).1 = (run Val A s k).2) : run Val A s' k = run Val A s k := by
  induction k with
  | zero => simpa [run, tr] using h
  | succ k ih =>
    rw [run] at h; rw [run, run]
    by_cases c : Val (A k (run Val A s k) :: (run Val A s k).1)
    · simp only [c, if_true, tr, List.cons.injEq] at h
      simp only [ih h.2, c, if_true, h.1]
    · simp only [c, if_false] at h
      simp only [ih h, c, if_false]
lemma pre (s : List C → M) (ρ t : List C) : (tr s (t ++ ρ)).drop t.length = tr s ρ := by
  induction t with
  | nil => rfl
  | cons c t ih => simpa [tr] using ih
/-- equal distributions at every full challenge sequence -/
def Same {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (Full : List C → Prop) (s : Bool → Ω → List C → M) : Prop :=
  ∀ ρ, Full ρ → ∀ f : List M → ℝ, ∑ ω, p ω * f (tr (s false ω) ρ) = ∑ ω, p ω * f (tr (s true ω) ρ)
theorem one {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (Full : List C → Prop) (s : Bool → Ω → List C → M) (h0 : Val [])
    (ext : ∀ ρ, Val ρ → ∃ t, Full (t ++ ρ)) (hb : Same p Full s) (k : ℕ) (g : List C × List M → ℝ) :
    ∑ ω, p ω * g (run Val A (s false ω) k) = ∑ ω, p ω * g (run Val A (s true ω) k) := by
  classical
  set T := univ.image fun z : Bool × Ω => run Val A (s z.1 z.2) k
  have e : ∀ b, ∑ ω, p ω * g (run Val A (s b ω) k) = ∑ v ∈ T, ∑ ω, p ω * if tr (s b ω) v.1 = v.2 then g v else 0 := fun b => by
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum, sum_eq_single (run Val A (s b ω) k)]
    · rw [if_pos (inv h0 _ _).2.symm]
    · intro v m ne
      obtain ⟨z, -, rfl⟩ := mem_image.1 m
      exact if_neg fun c => ne (det _ _ _ c).symm
    · exact fun n => absurd (mem_image.2 ⟨(b, ω), mem_univ _, rfl⟩) n
  rw [e, e]
  refine sum_congr rfl fun v m => ?_
  obtain ⟨t, ht⟩ := ext v.1 (by obtain ⟨z, -, rfl⟩ := mem_image.1 m; exact (inv h0 _ _).1)
  simpa only [pre] using hb _ ht fun l => if l.drop t.length = v.2 then g v else 0
section many
variable {I : Type} [Fintype I] [DecidableEq I]
open Classical in
/-- k moves of a challenger that interleaves many sessions: it sees the state of all of them, and names a session and a challenge -/
noncomputable def runs (Val : I → List C → Prop) (A : ℕ → (I → List C × List M) → I × C) (s : I → List C → M) :
    ℕ → I → List C × List M
  | 0 => fun i => ([], [s i []])
  | k+1 => let v := runs Val A s k; let i := (A k v).1; let ρ := (A k v).2 :: (v i).1
    if Val i ρ then Function.update v i (ρ, s i ρ :: (v i).2) else v
variable {Val : I → List C → Prop} {A : ℕ → (I → List C × List M) → I × C}
omit [Fintype I] in
lemma invs (h0 : ∀ i, Val i []) (s : I → List C → M) (k : ℕ) (i : I) :
    Val i (runs Val A s k i).1 ∧ (runs Val A s k i).2 = tr (s i) (runs Val A s k i).1 := by
  induction k with
  | zero => exact ⟨h0 i, rfl⟩
  | succ k ih =>
    rw [runs]; split_ifs with c
    · rcases eq_or_ne i (A k (runs Val A s k)).1 with e | e
      · rw [← e] at c ⊢; rw [Function.update_self]; exact ⟨c, by simp [tr, ih.2]⟩
      · rw [Function.update_of_ne e]; exact ih
    · exact ih
omit [Fintype I] in
lemma dets (s s' : I → List C → M) (k : ℕ) (h : ∀ i, tr (s' i) (runs Val A s k i).1 = (runs Val A s k i).2) :
    runs Val A s' k = runs Val A s k := by
  induction k with
  | zero => funext i; simpa [runs, tr] using h i
  | succ k ih =>
    rw [runs] at h; rw [runs, runs]
    by_cases c : Val (A k (runs Val A s k)).1 ((A k (runs Val A s k)).2 :: (runs Val A s k (A k (runs Val A s k)).1).1)
    · simp only [c, if_true] at h
      have h1 := h (A k (runs Val A s k)).1
      simp only [Function.update_self, tr, List.cons.injEq] at h1
      have := ih fun i => by
        rcases eq_or_ne i (A k (runs Val A s k)).1 with e | e
        · rw [e]; exact h1.2
        · simpa only [Function.update_of_ne e] using h i
      simp only [this, c, if_true, h1.1]
    · simp only [c, if_false] at h
      simp only [ih h, c, if_false]
/-- **Many sessions.** Each session i has its own pair of responders and its own independent randomness. If in every session
the two have equal distributions at every full challenge sequence, a challenger that interleaves the sessions sees equal distributions. -/
theorem many {Ω : I → Type} [∀ i, Fintype (Ω i)] (p : ∀ i, Ω i → ℝ) (Full : I → List C → Prop)
    (s : ∀ i, Bool → Ω i → List C → M) (h0 : ∀ i, Val i []) (ext : ∀ i ρ, Val i ρ → ∃ t, Full i (t ++ ρ))
    (hb : ∀ i, Same (p i) (Full i) (s i)) (k : ℕ) (g : (I → List C × List M) → ℝ) :
    ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * g (runs Val A (fun i => s i false (ω i)) k) =
      ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * g (runs Val A (fun i => s i true (ω i)) k) := by
  classical
  set T := univ.image fun z : Bool × ∀ i, Ω i => runs Val A (fun i => s i z.1 (z.2 i)) k
  have e : ∀ b, ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * g (runs Val A (fun i => s i b (ω i)) k) =
      ∑ v ∈ T, (∏ i, ∑ a, p i a * if tr (s i b a) (v i).1 = (v i).2 then 1 else 0) * g v := fun b => by
    simp only [Fintype.prod_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (runs Val A (fun i => s i b (ω i)) k)]
    · congr 1
      exact prod_congr rfl fun i _ => by
        rw [if_pos (invs h0 (fun i => s i b (ω i)) k i).2.symm, mul_one]
    · intro v m ne
      obtain ⟨z, -, rfl⟩ := mem_image.1 m
      obtain ⟨i, hi⟩ := not_forall.1 fun c => ne (dets _ (fun i => s i b (ω i)) _ c).symm
      rw [prod_eq_zero (mem_univ i) (by rw [if_neg hi, mul_zero]), zero_mul]
    · exact fun n => absurd (mem_image.2 ⟨(b, ω), mem_univ _, rfl⟩) n
  rw [e, e]
  refine sum_congr rfl fun v m => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨t, ht⟩ := ext i (v i).1 (by obtain ⟨z, -, rfl⟩ := mem_image.1 m; exact (invs h0 _ _ i).1)
  simpa only [pre] using hb i _ ht fun l => if l.drop t.length = (v i).2 then 1 else 0
end many
/-- A responder with secret bit b and mask ω answers the challenge c with ω + b c. -/
def masked (b ω : Bool) : List Bool → Bool | [] => false | c :: _ => xor ω (b && c)
/-- One answer hides the secret, so the hypothesis of one holds when a full sequence has one challenge. -/
theorem masked_once : Same (fun _ : Bool => (1 / 2 : ℝ)) (fun ρ => ρ.length = 1) masked := by
  intro ρ h f
  match ρ, h with
  | [c], _ => cases c <;> simp [tr, masked, add_comm]
/-- Two answers with one mask show it. -/
theorem masked_twice : ¬ Same (fun _ : Bool => (1 / 2 : ℝ)) (fun ρ => ρ.length = 2) masked := fun h => by
  have := h [true, false] rfl fun l => if l[0]? = l[1]? then 1 else 0
  simp [tr, masked] at this
/-- The run shows the challenger what it is answered: allowed two moves, it reads the secret. -/
theorem masked_twice_run : ∃ (A : ℕ → List Bool × List Bool → Bool) (g : List Bool × List Bool → ℝ),
    ∑ ω, (1 / 2 : ℝ) * g (run (fun ρ => ρ.length ≤ 2) A (masked false ω) 2) = 1 ∧
    ∑ ω, (1 / 2 : ℝ) * g (run (fun ρ => ρ.length ≤ 2) A (masked true ω) 2) = 0 :=
  ⟨fun k _ => k = 1, fun v => if v.2[0]? = v.2[1]? then 1 else 0, by simp [run, masked], by simp [run, masked]⟩
/-- So does the interleaved run: two sessions under one mask, each answering once, give the secret away. -/
theorem shared_mask : ∃ (A : ℕ → (Bool → List Bool × List Bool) → Bool × Bool) (g : (Bool → List Bool × List Bool) → ℝ),
    ∑ ω, (1 / 2 : ℝ) * g (runs (fun _ ρ => ρ.length ≤ 1) A (fun _ => masked false ω) 2) = 1 ∧
    ∑ ω, (1 / 2 : ℝ) * g (runs (fun _ ρ => ρ.length ≤ 1) A (fun _ => masked true ω) 2) = 0 :=
  ⟨fun k _ => (k = 1, k = 1), fun v => if (v false).2[0]? = (v true).2[0]? then 1 else 0,
    by simp [runs, masked], by simp [runs, masked]⟩
end SessionHybrids

namespace VanishingCurves
open Polynomial
lemma bin {R : Type} [CommRing R] (u v : R) (i m : ℕ) (h : i < m) : (u + v) ^ i = ∑ a ∈ range m, u ^ a * (v ^ (i - a) * i.choose a) := by
  rw [add_pow]; simp only [mul_assoc]
  exact sum_subset (range_mono h) fun a _ n => by rw [Nat.choose_eq_zero_of_lt (by simpa using n)]; simp
abbrev U (μ A D B H el : ℕ) := Σ j : Fin (B+1), Fin (μ * A - D * j) × Fin (H + 1 - el * j)
/-- **Vanishing trivariate polynomial** (subtraction is truncated at zero): a nonzero Q with Q(X, z, P) = 0 for every z and P of degree ≤ D
agreeing with w(z) on at least A points. -/
theorem vanishing_exists {K T : Type} [Field K] [Fintype T] (x : T → K) (hx : Function.Injective x) (μ A D B H el : ℕ) (w : T → K[X])
    (hw : ∀ t, (w t).natDegree ≤ el)
    (h : Fintype.card T * ∑ b ∈ range μ, (μ - b) * (H + 1 - el * b) < ∑ j ∈ range (B+1), (μ * A - D * j) * (H + 1 - el * j)) :
    ∃ q : U μ A D B H el → K, q ≠ 0 ∧ ∀ (z : K) (P : K[X]) (S : Finset T), P.natDegree ≤ D → A ≤ S.card →
      (∀ t ∈ S, P.eval (x t) = (w t).eval z) → ∑ u, C (q u * z ^ u.2.2.val) * (X ^ u.2.1.val * P ^ u.1.val) = 0 := by
  classical
  let F : U μ A D B H el → T → ℕ → ℕ → K[X] := fun u t a b =>
    C (x t ^ (u.2.1.val - a) * u.2.1.val.choose a * u.1.val.choose b) * (w t ^ (u.1.val - b) * X ^ u.2.2.val)
  have : ¬ LinearIndependent K (fun (u : U μ A D B H el) (c : T × Σ b : Fin μ, Fin (μ - b) × Fin (H + 1 - el * b)) =>
      (F u c.1 c.2.2.1 c.2.1).coeff c.2.2.2) := fun l => by
    have := l.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin] at this
    rw [sum_range, sum_range] at h; omega
  obtain ⟨q, h1, i, h2⟩ := Fintype.not_linearIndependent_iff.1 this
  refine ⟨q, fun e => h2 (by simp [e]), fun z P S hP hS ag => ?_⟩
  have z0 : ∀ t a b, a + b < μ → ∑ u, q u • F u t a b = 0 := fun t a b ab => by
    ext k
    rw [finset_sum_coeff, coeff_zero]
    by_cases hk : k < H + 1 - el * b
    · simpa using congrFun h1 ⟨t, ⟨b, by omega⟩, ⟨a, by simp only; omega⟩, ⟨k, hk⟩⟩
    refine sum_eq_zero fun u _ => ?_
    rcases lt_or_ge u.1.val b with l | l
    · simp [F, Nat.choose_eq_zero_of_lt l]
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt, smul_zero]
    refine ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (hw t)) (natDegree_X_pow_le _)))).trans_lt ?_
    have := u.2.2.isLt
    have := Nat.mul_le_mul_left el l
    rw [mul_comm, Nat.mul_sub]; omega
  have dv : ∀ t ∈ S, (X - C (x t)) ^ μ ∣ ∑ u, C (q u * z ^ u.2.2.val) * (X ^ u.2.1.val * P ^ u.1.val) := fun t m => by
    have e : ∀ u : U μ A D B H el, C (q u * z ^ u.2.2.val) * (X ^ u.2.1.val * P ^ u.1.val) =
        ∑ a ∈ range (μ * A), ∑ b ∈ range (B+1), C ((q u • F u t a b).eval z) * ((X - C (x t)) ^ a * (P - C (P.eval (x t))) ^ b) := fun u => by
      have e1 := bin (X - C (x t)) (C (x t)) u.2.1.val (μ * A) (u.2.1.isLt.trans_le (Nat.sub_le _ _))
      have e2 := bin (P - C (P.eval (x t))) (C (P.eval (x t))) u.1.val (B+1) u.1.isLt
      rw [sub_add_cancel] at e1 e2
      rw [e1, e2, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [F, eval_smul, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X, ← ag t m, map_mul, map_pow, map_natCast, eval_natCast]
      ring
    rw [sum_congr rfl fun u _ => e u, sum_comm]
    refine dvd_sum fun a _ => ?_
    rw [sum_comm]
    refine dvd_sum fun b _ => ?_
    rw [← sum_mul, ← map_sum, ← eval_finset_sum]
    rcases lt_or_ge (a + b) μ with l | l
    · simp [z0 t a b l]
    · exact ((pow_dvd_pow _ l).trans (by rw [pow_add]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd X_sub_C_dvd_sub_C_eval _))).mul_left _
  refine eq_zero_of_dvd_of_natDegree_lt (prod_dvd_of_coprime (fun s _ t _ ne => (pairwise_coprime_X_sub_C hx ne).pow) dv) ?_
  rw [natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C _).pow _]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul]
  have := i.2.1.isLt
  have := Nat.mul_le_mul_left μ hS
  refine (natDegree_sum_le_of_forall_le (n := μ * A - 1) _ _ fun u _ => (natDegree_C_mul_le _ _).trans
    (natDegree_mul_le.trans ((add_le_add (natDegree_X_pow_le _) (natDegree_pow_le_of_le _ hP)).trans ?_))).trans_lt (by rw [mul_comm S.card]; omega)
  have := u.2.1.isLt
  rw [mul_comm u.1.val]; omega
/-- The counting condition of `vanishing_exists` for n points, with the two side conditions of a certificate. -/
abbrev Counts (n D A el μ B H : ℕ) : Prop := D * B ≤ μ * A ∧ el * max B μ ≤ H ∧
  n * ∑ b ∈ range μ, (μ - b) * (H + 1 - el * b) < ∑ j ∈ range (B+1), (μ * A - D * j) * (H + 1 - el * j)
/-- The ten certificates of the page's Section H: degree 1 on the four levels, and degree m + 31 on level 0 for m = 32, ..., 1024. -/
theorem certificates :
    Counts 55808 27647 39337 1 153 217 22303 ∧ Counts 56832 27647 39688 1 183 262 31938 ∧
    Counts 11136 1727 4420 1 57 145 5780 ∧ Counts 3072 107 576 1 130 699 62052 ∧
    ∀ p ∈ [(32, 1405144), (64, 2118869), (128, 3546317), (256, 6401215), (512, 12111009), (1024, 23530599)],
      Counts 55808 27647 39337 (p.1 + 31) 153 217 p.2 := by decide +kernel
/-- The interpolation step at level 0, for degree 1. -/
example {K : Type} [Field K] (x : Fin 55808 → K) (hx : Function.Injective x) (w : Fin 55808 → K[X]) (hw : ∀ t, (w t).natDegree ≤ 1) :=
  vanishing_exists x hx 153 39337 27647 217 22303 1 w hw (by rw [Fintype.card_fin]; exact certificates.1.2.2)
/-- The condition is not automatic: it fails with one degree fewer in z. -/
example : ¬ Counts 55808 27647 39337 1 153 217 22302 := by decide +kernel
end VanishingCurves
#print axioms SessionHybrids.one
#print axioms SessionHybrids.many
#print axioms SessionHybrids.masked_twice_run
#print axioms SessionHybrids.shared_mask
#print axioms VanishingCurves.vanishing_exists
#print axioms VanishingCurves.certificates
