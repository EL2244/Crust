import PrivacyLifting.FailingEntryStatements
import PrivacyLifting.ResamplingAskedSet
open Finset Classical
noncomputable section
namespace SearchSampler
variable {X Y V W S E U : Type}

def gate (ok : E → Prop) (g : E → V) (e : E) : Option V := if ok e then some (g e) else none
theorem gate_eq (ok : E → Prop) (g : E → V) (e : E) (v : V) : (gate ok g e = some v) = (ok e ∧ g e = v) := by
  unfold gate; by_cases c : ok e <;> simp [c]
theorem missP_eq {k l : ℕ} (a : Fin k → V) (ok : E → Prop) (g : E → V) (b : Fin l → E) :
    MissP a (fun j => g (b j)) (fun j => ok (b j)) = Miss (fun i => some (a i)) (fun j => gate ok g (b j)) := by
  refine propext (forall₂_congr fun i j => ?_)
  show _ ↔ ¬ (some (a i) = gate ok g (b j))
  rw [eq_comm, gate_eq]
  exact ⟨fun c d => c d.1 d.2.symm, fun c d e => c ⟨d, e.symm⟩⟩
theorem rep_some {n : ℕ} (a : Fin n → V) : (Rep fun i => some (a i)) = Rep a := by simp [Rep]

theorem passAny : PassAny := by
  intro W V E A Ω _ _ _ _ h ν t pass Q μ N N' n ρ w a εR ε' hν hQ hμ hn δ π hR hε
  have hδ : 0 ≤ δ := by positivity
  have hL := law_both (law_iid (law_iid hQ N') ρ) (law_iid hν N)
  set B := Real.exp (-N' / 32) + Real.exp (-δ * N * N' / 4) with hB
  have A0 : 0 ≤ B := by positivity
  have pt : ∀ ω, pr (both (iid (iid Q N') ρ) (iid ν N))
      (fun z => ∃ r, MissP (fun i => h (w ω r, z.1 r i)) (fun j => h (t (z.2 j))) (fun j => pass (a ω r) (z.2 j))) ≤
      ind (∃ r, 1 / 8 < pr Q (fun u => π (a ω r) (h (w ω r, u)) < δ / 2)) +
        ∑ r, (B + 5 * pr (iid Q n) (fun b => Rep fun i => h (w ω r, b i))) := fun ω => by
    by_cases c : ∃ r, 1 / 8 < pr Q (fun u => π (a ω r) (h (w ω r, u)) < δ / 2)
    · rw [ind_pos c]
      exact (pr_le_one hL _).trans (le_add_of_nonneg_right (sum_nonneg fun r _ =>
        add_nonneg A0 (mul_nonneg (by norm_num) (pr_nonneg (law_iid hQ n) _))))
    · rw [ind_neg c, zero_add]
      refine (pr_union hL (fun r z => MissP (fun i => h (w ω r, z.1 r i)) (fun j => h (t (z.2 j))) (fun j => pass (a ω r) (z.2 j)))).trans (sum_le_sum fun r _ => ?_)
      have := spread hν hQ (gate (pass (a ω r)) (fun e => h (t e))) (fun u => some (h (w ω r, u))) N' N n hδ hn
        (by simp only [gate_eq]; exact not_lt.mp fun d => c ⟨r, d⟩)
      simp only [rep_some, ← missP_eq] at this
      refine le_trans (le_of_eq ?_) this
      rw [pr_both, pr_both]
      exact marg1 (law_iid hQ N') r (fun b => pr (iid ν N) (fun y => MissP (fun i => h (w ω r, b i)) (fun j => h (t (y j))) (fun j => pass (a ω r) (y j))))
  rw [pr_both]
  refine (avg_le hμ pt).trans ?_
  rw [pr_eq] at hR
  simp only [mul_add (μ _) (ind _), sum_add_distrib (f := fun ω => μ ω * ind _)]
  refine add_le_add hR ?_
  simp only [mul_sum]
  rw [sum_comm]
  calc _ ≤ ∑ _r : Fin ρ, (B + 5 * ε') := sum_le_sum fun r _ => by
        have := hε r
        rw [pr_both] at this
        have e : ∑ ω, μ ω * (B + 5 * pr (iid Q n) (fun b => Rep fun i => h (w ω r, b i))) =
            (∑ ω, μ ω) * B + 5 * ∑ ω, μ ω * pr (iid Q n) (fun b => Rep fun i => h (w ω r, b i)) := by
          rw [sum_mul, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun ω _ => by ring
        rw [e, hμ.2]; linarith
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hB]; ring

/-- An entry's value is light among passing entries with chance at most p + τ, where p is the chance that an entry fails. -/
theorem lightP [Fintype E] [Fintype V] {ν : E → ℝ} (hν : IsLaw ν) (ok : E → Prop) (g : E → V) {τ : ℝ} (hτ : 0 ≤ τ) :
    pr ν (fun e => pr ν (fun x => ok x ∧ g x = g e) < τ / Fintype.card V) ≤ pr ν (fun e => ¬ ok e) + τ := by
  let Lt : V → Prop := fun v => pr ν (fun x => ok x ∧ g x = v) < τ / Fintype.card V
  have a := light V (fun v => pr ν (fun x => ok x ∧ g x = v)) τ hτ
  have e1 : ∀ F : E → Prop, pr (fun x => ν x * ind (ok x)) F = pr ν (fun x => ok x ∧ F x) := fun F => by
    rw [pr_eq, pr_eq]
    refine sum_congr rfl fun x _ => ?_
    by_cases c : ok x <;> by_cases d : F x <;> simp [ind, c, d]
  have b := pr_push (fun x => ν x * ind (ok x)) g Lt
  simp only [e1] at b
  have c : pr ν (fun e => Lt (g e)) ≤ pr ν (fun e => ¬ ok e) + pr ν (fun x => ok x ∧ Lt (g x)) := by
    rw [pr_eq, pr_eq ν (fun e => ¬ ok e), pr_eq ν (fun x => ok x ∧ Lt (g x)), ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hν.1 x)
    by_cases c : ok x <;> by_cases d : Lt (g x) <;> simp [ind, c, d]
  rw [b] at c
  exact c.trans (add_le_add le_rfl a)

theorem passFixed : PassFixed := by
  intro W V E _ _ _ h T ν t pass N N' n τ hT hν hτ hn U hm ε'
  have hU : IsLaw U := law_both hT hT
  set e := Real.exp (-τ * (1 / Fintype.card V) * N * N' / 2) with he
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have r0 : 0 ≤ ε' := pr_nonneg (law_both hT (law_iid hU n)) _
  have p0 := pr_nonneg hν (fun e => ¬ pass e)
  rcases Nat.eq_zero_or_pos N' with rfl | hk
  · refine (pr_le_one (law_both hT (law_both (law_iid hU 0) (law_iid hν N))) _).trans ?_
    have : e = 1 := by simp [he]
    linarith
  let Lt : V → Prop := fun v => pr ν (fun x => pass x ∧ h (t x) = v) < τ / Fintype.card V
  have per : ∀ w, pr (both (iid U N') (iid ν N)) (fun z => MissP (fun i => h (w, z.1 i)) (fun j => h (t (z.2 j))) (fun j => pass (z.2 j))) ≤
      (2 * pr U (fun u => Lt (h (w, u))) + e) + 5 * pr (iid U n) (fun b => Rep fun i => h (w, b i)) := fun w => by
    have g0 := pr_nonneg (law_both hU hU) (fun z => h (w, z.1) = h (w, z.2))
    have := core hν (law_iid hU N') (gate pass fun e => h (t e)) N (fun b i => some (h (w, b i))) (t := τ / Fintype.card V) (B := e)
      (lam := pr U (fun u => Lt (h (w, u)))) hk (by positivity) g0 e0
      (fun m m0 m1 => (pow_le_exp N m0 m1).trans (le_of_eq (by simp only [he]; congr 1; ring)))
      (fun i => by simp only [gate_eq]; exact (one_iid hU (fun u => Lt (h (w, u))) i).le)
      (fun i j hij => by simp only [Option.some.injEq]; exact (pair_iid hU (fun u => h (w, u)) i j hij).le)
    simp only [← missP_eq] at this
    have l0 := pr_nonneg hU (fun u => Lt (h (w, u)))
    have : 0 ≤ (N' : ℝ) * pr (both U U) (fun z => h (w, z.1) = h (w, z.2)) := by positivity
    exact cap (pr_le_one (law_both (law_iid hU N') (law_iid hν N)) _) (by linarith) (by linarith)
      (rep (W × W) V U (fun u => h (w, u)) N' n hU hn)
  have l1 : ∑ w, T w * pr U (fun u => Lt (h (w, u))) ≤ pr ν (fun e => ¬ pass e) + τ := by
    rw [← pr_both T U (fun x => Lt (h x)), ← funext hm, ← pr_push ν t (fun x => Lt (h x))]
    exact lightP hν pass (fun e => h (t e)) hτ
  simp only [ε']
  rw [pr_both, pr_both]
  refine (avg_le hT per).trans ?_
  have : ∑ w, T w * ((2 * pr U (fun u => Lt (h (w, u))) + e) + 5 * pr (iid U n) (fun b => Rep fun i => h (w, b i))) =
      2 * ∑ w, T w * pr U (fun u => Lt (h (w, u))) + (∑ w, T w) * e +
        5 * ∑ w, T w * pr (iid U n) (fun b => Rep fun i => h (w, b i)) := by
    rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [this, hT.2]
  linarith

theorem keepMet : KeepMet := by
  intro W _ H x y z w u v hw hm
  have e : L H [x, y, z] = L H [w, u, v] := hm.elim (fun c => by unfold L; rw [c]) id
  refine ⟨⟨hw, ⟨0, hch H [w, u, v], by omega, Path.chunk _ (by simp) (by simp), e⟩, rfl⟩, (heads W H (fun _ => True)).1 x y z w u v e⟩

theorem law_coin [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} (hp : IsLaw p) (hq : IsLaw q) : IsLaw (coin p q) :=
  ⟨fun z => by cases z with
    | inl x => exact div_nonneg (hp.1 x) zero_le_two
    | inr y => exact div_nonneg (hq.1 y) zero_le_two,
   by simp only [coin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_div, hp.2, hq.2]; norm_num⟩
theorem avg_coin [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ) (F : X ⊕ Y → ℝ) :
    ∑ z, coin p q z * F z = (∑ x, p x * F (.inl x)) / 2 + (∑ y, q y * F (.inr y)) / 2 := by
  simp only [coin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_div, div_mul_eq_mul_div]
theorem mixed [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} (hp : IsLaw p) (hq : IsLaw q) (F : X ⊕ Y → V) :
    pr (both p q) (fun z => F (.inl z.1) = F (.inr z.2)) ≤ 2 * pr (both (coin p q) (coin p q)) (fun z => F z.1 = F z.2) := by
  have a : ∀ v, pr (coin p q) (fun y => v = F y) = pr p (fun x => v = F (.inl x)) / 2 + pr q (fun y => v = F (.inr y)) / 2 := fun v => by
    simp only [pr_eq]; exact avg_coin p q _
  have s : pr (both p q) (fun z => F (.inl z.1) = F (.inr z.2)) = ∑ y, q y * pr p (fun x => F (.inr y) = F (.inl x)) := by
    simp only [pr_eq, both, Fintype.sum_prod_type, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [eq_comm (a := F (.inr y))]; ring
  have b1 : ∑ x, p x * (pr q (fun y => F (.inl x) = F (.inr y)) / 2) ≤ ∑ x, p x * pr (coin p q) (fun y => F (.inl x) = F y) :=
    avg_le hp fun x => by rw [a]; linarith [pr_nonneg hp (fun x' => F (.inl x) = F (.inl x'))]
  have b2 : ∑ y, q y * (pr p (fun x => F (.inr y) = F (.inl x)) / 2) ≤ ∑ y, q y * pr (coin p q) (fun y' => F (.inr y) = F y') :=
    avg_le hq fun y => by rw [a]; linarith [pr_nonneg hq (fun y' => F (.inr y) = F (.inr y'))]
  simp only [← mul_div_assoc, ← sum_div] at b1 b2
  have s' := pr_both p q (fun z => F (.inl z.1) = F (.inr z.2))
  rw [pr_both (coin p q), avg_coin]
  simp only at s' ⊢
  linarith

theorem markov [Fintype X] [Fintype Y] {p : X → ℝ} (hp : IsLaw p) (M : X → Y → Prop) (J : ℕ) :
    J * pr p (fun x => J ≤ (univ.filter (M x)).card) ≤ ∑ y, pr p (fun x => M x y) := by
  simp only [pr_eq]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp.1 x)
  have e : ∑ y, ind (M x y) = (univ.filter (M x)).card := by simp [ind]
  rw [e]
  by_cases c : J ≤ (univ.filter (M x)).card
  · rw [ind_pos c, mul_one]; exact_mod_cast c
  · rw [ind_neg c, mul_zero]; positivity

theorem stopBound : Stop := by
  intro W V E Ω _ _ _ h ν t Q μ N N' J k n ρ w ε hν hQ hμ hJ hk hn hε
  have hL := law_both (law_iid (law_iid hQ N') ρ) (law_iid hν N)
  have hC := law_coin hQ hν
  have J0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hk' : (N : ℝ) * N' ≤ k * J := by exact_mod_cast hk
  have pt : ∀ ω, pr (both (iid (iid Q N') ρ) (iid ν N))
      (fun z => J ≤ (univ.filter fun x : Fin ρ × Fin N' × Fin N => h (w ω x.1, z.1 x.1 x.2.1) = h (t (z.2 x.2.2))).card) ≤
      ∑ r, 5 * pr (iid (coin Q ν) n) (fun b => Rep fun i => h ((b i).elim (fun u => (w ω r, u)) t)) := fun ω => by
    by_cases c : ∃ r, 1 ≤ 5 * pr (iid (coin Q ν) n) (fun b => Rep fun i => h ((b i).elim (fun u => (w ω r, u)) t))
    · obtain ⟨r, hr⟩ := c
      exact (pr_le_one hL _).trans (hr.trans (single_le_sum (f := fun r => 5 * pr (iid (coin Q ν) n) (fun b => Rep fun i => h ((b i).elim (fun u => (w ω r, u)) t)))
        (fun r _ => mul_nonneg (by norm_num) (pr_nonneg (law_iid hC n) _)) (mem_univ r)))
    refine le_of_mul_le_mul_left ((markov hL (fun z (x : Fin ρ × Fin N' × Fin N) => h (w ω x.1, z.1 x.1 x.2.1) = h (t (z.2 x.2.2))) J).trans ?_) J0
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun r _ => ?_
    have one : ∀ y : Fin N' × Fin N, pr (both (iid (iid Q N') ρ) (iid ν N)) (fun z => h (w ω r, z.1 r y.1) = h (t (z.2 y.2))) =
        pr (both Q ν) (fun z => h (w ω r, z.1) = h (t z.2)) := fun y => by
      rw [pr_both, pr_both]
      simp only [fun v => one_iid hν (fun e => v = h (t e)) y.2]
      exact (marg1 (law_iid hQ N') r (fun b => pr ν (fun e => h (w ω r, b y.1) = h (t e)))).trans
        (marg1 hQ y.1 (fun u => pr ν (fun e => h (w ω r, u) = h (t e))))
    simp only [one, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have a := (min_le_iff.mp (rep _ V (coin Q ν) (fun x => h (x.elim (fun u => (w ω r, u)) t)) k n hC hn)).resolve_left fun d => c ⟨r, d⟩
    have b := mixed hQ hν (fun x => h (x.elim (fun u => (w ω r, u)) t))
    simp only [Sum.elim_inl, Sum.elim_inr] at b
    have g0 := pr_nonneg (law_both hQ hν) (fun z => h (w ω r, z.1) = h (t z.2))
    have d := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ k by positivity)
    have f := mul_le_mul_of_nonneg_right hk' g0
    have g := mul_le_mul_of_nonneg_left (d.trans (le_of_eq_of_le (by ring) a)) J0.le
    push_cast
    linarith
  rw [pr_both]
  refine (avg_le hμ pt).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  calc _ ≤ ∑ _r : Fin ρ, 5 * ε := sum_le_sum fun r _ => by
        have := hε r
        rw [pr_both] at this
        simp only [mul_left_comm (μ _) 5, ← mul_sum]
        exact mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end SearchSampler
