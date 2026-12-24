import BlockCiphers.AnyShallowCipher.FromNaturalProperty.Boosting

/-! A natural property distinguishes the output of a Nisan-Wigderson generator from a uniform table. By a hybrid
argument it then gives a weak learner. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open Filter Pke Pke.Keys Classical
variable {n p r κ : ℕ}

theorem design (h : 2 * p ≤ 2 ^ r) : ∃ M : Fin p → Fin n → V r, ∀ w w' : V n, w ≠ w' →
    (Finset.univ.filter fun j => ∑ q, w q • M j q = ∑ q, w' q • M j q).card ≤ n := by
  obtain ⟨M, hM⟩ := (unif (Fin p → Fin n → V r)).exists_forall_not (ι := V n)
    (E := fun u M => u ≠ 0 ∧ n < (Finset.univ.filter fun j => ∑ q, u q • M j q = 0).card) (by
      have one (u : V n) : (unif (Fin p → Fin n → V r)).pr
          (fun M => u ≠ 0 ∧ n < (Finset.univ.filter fun j => ∑ q, u q • M j q = 0).card) ≤ (1 / 2) ^ (n + 1) := by
        by_cases z : u = 0
        · simp only [z, ne_eq, not_true, false_and]
          exact (rare_of_forall_not (n + 1) fun _ h => h).trans (by rw [one_div_pow])
        refine (Law.pr_mono _ fun M h => h.2).trans ((pr_lt_card_le (M := Fin p) (Ω := fun _ => Fin n → V r)
          (fun _ B => ∑ q, u q • B q = 0) Finset.univ n).trans ?_)
        have e := pr_eq_of_unif (law_sum_smul (W := Fin r) z) 0
        simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_fun, ZMod.card]
        have : ((2 * p : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := Nat.cast_le.2 h
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        push_cast at this ⊢
        linarith
      refine (Finset.sum_le_sum fun u _ => one u).trans_lt ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num)
  refine ⟨M, fun w w' ne => not_lt.1 fun lt => hM (w - w') ⟨sub_ne_zero.2 ne, lt.trans_le (le_of_eq ?_)⟩⟩
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]

abbrev Seed (κ p r : ℕ) : Type := Fin κ → Fin p × V r → F2
variable (H : Fin p → V n → V r)
def pnt (z : Seed κ p r) (w : V n) (l : Fin κ) : V p := fun j => z l (j, H j w)
def gen (T : V p → F2) (z : Seed κ p r) (w : V n) : F2 := ∑ l, T (pnt H z w l)
def put (w : V n) (i : Fin κ) (z : Seed κ p r) (x : V p) : Seed κ p r := Function.update z i (plant x (fun j => H j w) (z i))
def hyb (rk : V n → ℕ) (i : ℕ) (G ρ : V n → F2) : V n → F2 := fun w => if rk w < i then G w else ρ w

theorem pnt_put_self (w : V n) (i : Fin κ) (z : Seed κ p r) (x : V p) : pnt H (put H w i z x) w i = x := by
  funext j; simp [pnt, put, plant]
theorem pnt_put_ne (w w' : V n) {i l : Fin κ} (ne : l ≠ i) (z : Seed κ p r) (x : V p) : pnt H (put H w i z x) w' l = pnt H z w' l := by
  funext j; simp [pnt, put, Function.update_of_ne ne]
theorem part (w : V n) (i : Fin κ) : IsPart (fun z : Seed κ p r => pnt H z w i) (put H w i) := by
  have P := isPart_plant (N := Fin p) (L := V r) (Ky := F2) fun j => H j w
  refine ⟨pnt_put_self H w i, fun z => ?_, fun z a b => ?_⟩
  · exact (congrArg (Function.update z i) (P.set_get (z i))).trans (Function.update_eq_self ..)
  · simp only [put, Function.update_self, Function.update_idem]
    exact congrArg (Function.update z i) (P.set_set (z i) a b)

def hyp (rk : V n → ℕ) (A : (V n → F2) → F2) (c : (V n × Fin κ × F2) × Seed κ p r × (V n → F2)) (a : (V p → F2) × V p) : F2 × F2 :=
  (A (Function.update (hyb rk (rk c.1.1) (gen H a.1 (put H c.1.1 c.1.2.1 c.2.1 a.2)) c.2.2) c.1.1 (c.1.2.2 + 1)),
    A (Function.update (hyb rk (rk c.1.1) (gen H a.1 (put H c.1.1 c.1.2.1 c.2.1 a.2)) c.2.2) c.1.1 c.1.2.2))

theorem circ_hyp (rk : V n → ℕ) {A : (V n → F2) → F2} {S : ℕ} (hA : HasCirc A S)
    (des : ∀ w w' : V n, w ≠ w' → (Finset.univ.filter fun j => H j w = H j w').card ≤ n) (c) :
    HasCirc (hyp (κ := κ) H rk A c) (2 * (S + 2 ^ n * (κ * (2 ^ n * (n + 2) + 1)))) := by
  obtain ⟨⟨w₀, i, σ⟩, z, ρ⟩ := c
  have one (β : F2) : HasCirc (fun a : (V p → F2) × V p => A (Function.update (hyb rk (rk w₀) (gen H a.1 (put H w₀ i z a.2)) ρ) w₀ β))
      (S + 2 ^ n * (κ * (2 ^ n * (n + 2) + 1))) := by
    refine hA.comp ((HasCirc.pi_const (s := κ * (2 ^ n * (n + 2) + 1)) fun w => ?_).mono (by simp))
    by_cases e : w = w₀
    · subst e; simpa using (IsProj.const β).hasCirc
    simp only [Function.update_of_ne e, hyb]
    split
    swap
    · exact (IsProj.const _).hasCirc
    refine (HasCirc.sum (s := 2 ^ n * (n + 2)) Finset.univ fun l _ => ?_).mono (by simp)
    by_cases li : l = i
    swap
    · simp only [pnt_put_ne H _ _ li]
      exact ((IsProj.apply _).comp IsProj.id.fst).hasCirc
    subst li
    let I := {j : Fin p // H j w = H j w₀}
    have cI : Fintype.card I ≤ n := by rw [Fintype.card_subtype]; exact des w w₀ e
    have := HasCirc.cases (ν := I → F2) (α := (V p → F2) × V p) (a := fun a j => a.2 j.1) (s := 0)
      (f := fun y a => a.1 fun j => if h : H j w = H j w₀ then y ⟨j, h⟩ else z l (j, H j w))
      ((IsProj.pi fun j => (IsProj.apply _).comp IsProj.id.snd).hasCirc (s := 0))
      fun y => ((IsProj.apply _).comp IsProj.id.fst).hasCirc
    refine (this.congr fun a => congrArg a.1 (funext fun j => ?_)).mono ?_
    · simp only [pnt, put, Function.update_self, plant]
      split <;> rfl
    · simp only [Fintype.card_fun, ZMod.card, len_fun, len_F2, zero_add, mul_one]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos cI) (by omega)
  exact ((one _).prodMk (one _)).mono (by omega)

theorem telescope {ι : Type} (S : Finset ι) : ∃ U : ι → Finset ι, (∀ i ∈ S, i ∉ U i) ∧
    ∀ μ : ι → ℝ, 1 = ∏ l ∈ S, (1 - μ l) + ∑ i ∈ S, μ i * ∏ l ∈ U i, (1 - μ l) := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact ⟨fun i => {l ∈ S | l < i}, fun i _ m => lt_irrefl i (Finset.mem_filter.1 m).2, fun μ => by rw [Finset.prod_one_sub_ordered, sub_add_cancel]⟩

theorem part_ex {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] {get : Ω → A} {set : Ω → A → Ω} (h : IsPart get set)
    (φ : Ω → ℝ) : (unif Ω).ex φ = (unif Ω).ex fun ω => (unif A).ex fun a => φ (set ω a) :=
  congrArg (fun μ : Law Ω => μ.ex φ) (h.law_eq fun ω => ω)

def ind (b : F2) : ℝ := if b = 1 then 1 else 0
def sR (b : F2) : ℝ := (sg b : ℤ)
theorem hv_ind (a b : F2) : ((hv (a, b) : ℤ) : ℝ) = ind a - ind b := by
  rcases f2 a with rfl | rfl <;> rcases f2 b with rfl | rfl <;> simp [hv, sg, ind]
theorem sR_add (a b : F2) : sR (a + b) = sR a * sR b := by
  rcases f2 a with rfl | rfl <;> rcases f2 b with rfl | rfl <;> simp [sR, sg, show (1 : F2) + 1 = 0 by decide]
theorem sR_sum {ι : Type} (S : Finset ι) (b : ι → F2) : sR (∑ i ∈ S, b i) = ∏ i ∈ S, sR (b i) := by
  induction S using Finset.cons_induction with
  | empty => simp [sR, sg]
  | cons a S ha ih => rw [Finset.sum_cons, Finset.prod_cons, sR_add, ih]
theorem abs_sR (b : F2) : |sR b| = 1 := by rcases sg_cases b with h | h <;> simp [sR, h]
def del (A : (V n → F2) → F2) (rk : V n → ℕ) (w : V n) (G ρ : V n → F2) : ℝ :=
  ind (A (Function.update (hyb rk (rk w) G ρ) w 1)) - ind (A (Function.update (hyb rk (rk w) G ρ) w 0))
theorem abs_del (A : (V n → F2) → F2) (rk : V n → ℕ) (w : V n) (G ρ : V n → F2) : |del A rk w G ρ| ≤ 1 := by
  unfold del ind; split <;> split <;> simp

theorem hybrid {Z : Type} [Finite Z] [Nonempty Z] {A : (V n → F2) → F2} (dense : 1 / 2 ≤ (unif (V n → F2)).pr fun T => A T = 1)
    {G : Z → V n → F2} (rej : ∀ z, A (G z) = 0) {rk : V n → ℕ} (inj : Function.Injective rk) (lt : ∀ w, rk w < 2 ^ n)
    (onto : ∀ i < 2 ^ n, ∃ w, rk w = i) :
    ∃ w, 1 / (2 ^ n : ℝ) ≤ (unif Z).ex fun z => (unif (V n → F2)).ex fun ρ => sR (G z w) * del A rk w (G z) ρ := by
  let D (i : ℕ) : ℝ := (unif Z).ex fun z => (unif (V n → F2)).ex fun ρ => ind (A (hyb rk i (G z) ρ))
  have step (w) : 2 * (D (rk w) - D (rk w + 1)) = (unif Z).ex fun z => (unif (V n → F2)).ex fun ρ => sR (G z w) * del A rk w (G z) ρ := by
    simp only [D]
    rw [← Law.ex_sub, ← Law.ex_const_mul]
    refine congrArg _ (funext fun z => ?_)
    rw [part_ex (isPart_update w) fun ρ => ind (A (hyb rk (rk w) (G z) ρ)), ← Law.ex_sub, ← Law.ex_const_mul]
    refine congrArg _ (funext fun ρ => ?_)
    have a (β) : hyb rk (rk w) (G z) (Function.update ρ w β) = Function.update (hyb rk (rk w) (G z) ρ) w β := by
      funext u
      by_cases e : u = w
      · subst e; simp [hyb]
      · simp [hyb, Function.update_of_ne e]
    have b : hyb rk (rk w + 1) (G z) ρ = Function.update (hyb rk (rk w) (G z) ρ) w (G z w) := by
      funext u
      by_cases e : u = w
      · subst e; simp [hyb]
      · have : rk u ≠ rk w := fun h => e (inj h)
        simp only [hyb, Function.update_of_ne e]
        exact if_congr (by omega) rfl rfl
    rw [ex_unif_F2, a, a, b]
    rcases f2 (G z w) with e | e <;> rw [e] <;> simp [sR, sg, del] <;> ring
  by_contra no
  have small (i) (hi : i ≤ 2 ^ n) (i0 : 0 < i) : 2 * (D 0 - D i) < i * (1 / (2 ^ n : ℝ)) := by
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨w, rfl⟩ := onto i (by omega)
      have := not_le.1 fun h => no ⟨w, h⟩
      rw [← step] at this
      rcases Nat.eq_zero_or_pos (rk w) with e | e
      · rw [e] at this ⊢; simpa using this
      · have := ih (by omega) e
        push_cast; linarith
  have a : 1 / 2 ≤ D 0 := (unif Z).const_le_ex fun z => dense.trans (le_of_eq (by
    rw [Law.pr_eq]; refine congrArg _ (funext fun ρ => ?_)
    rw [show hyb rk 0 (G z) ρ = ρ from funext fun u => ite_eq_right (Nat.not_lt_zero _)]; rfl))
  have b : D (2 ^ n) ≤ 0 := (unif Z).ex_le_const fun z => (unif _).ex_le_const fun ρ => by
    rw [show hyb rk (2 ^ n) (G z) ρ = G z from funext fun u => ite_eq_left (lt u), rej]; simp [ind]
  have := small _ le_rfl (Nat.two_pow_pos n)
  push_cast at this
  rw [mul_one_div_cancel (by positivity)] at this
  linarith

theorem decay {E k : ℕ} (E0 : 0 < E) {α : ℝ} (h : 1 / (E : ℝ) ≤ α) (h1 : α ≤ 1) : (1 - α) ^ (E * k) ≤ 1 / 2 ^ k := by
  have ER : (0 : ℝ) < E := Nat.cast_pos.2 E0
  have a0 : 0 ≤ α := le_trans (by positivity) h
  have b := one_add_mul_le_pow (a := α) (by linarith) E
  have c : (1 : ℝ) ≤ E * α := by rwa [div_le_iff₀ ER, mul_comm] at h
  have d : (1 - α) ^ E * (1 + α) ^ E ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have p : 0 ≤ (1 - α) ^ E := pow_nonneg (by linarith) E
  rw [pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ p (by nlinarith) k

theorem weak {Ky : Type} {T : Ky → V p → F2} {A : (V n → F2) → F2} (dense : 1 / 2 ≤ (unif (V n → F2)).pr fun T => A T = 1)
    {E U : ℕ} (E0 : 0 < E) (rej : ∀ key (z : Seed (E * (n + 1)) p r), A (gen H (T key) z) = 0) {rk : V n → ℕ} (inj : Function.Injective rk)
    (lt : ∀ w, rk w < 2 ^ n) (onto : ∀ i < 2 ^ n, ∃ w, rk w = i) (hU : 4 * 2 ^ n * (E * (n + 1)) ≤ U) :
    WeakLearner T (hyp (κ := E * (n + 1)) H rk A) E U := by
  intro key μ μ0 μ1 dn
  have dec := decay (k := n + 1) E0 dn ((unif _).ex_le_const μ1)
  have κ0 : 0 < E * (n + 1) := by positivity
  generalize E * (n + 1) = κ at *
  have κR : (0 : ℝ) < κ := Nat.cast_pos.2 κ0
  obtain ⟨w, hw⟩ := hybrid dense (rej key) inj lt onto
  obtain ⟨S, hS, tel⟩ := telescope (Finset.univ : Finset (Fin κ))
  let u (z : Seed κ p r) (l : Fin κ) := pnt H z w l
  let Δ (z : Seed κ p r) (ρ : V n → F2) := del A rk w (gen H (T key) z) ρ
  let cor (i : Fin κ) (c : Seed κ p r × (V n → F2)) : ℝ := (unif (V p)).ex fun x => μ x * (sR (T key x) * Δ (put H w i c.1 x) c.2)
  have pabs (s : Finset (Fin κ)) (z) : |∏ l ∈ s, (1 - μ (u z l))| ≤ 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, abs_mul]
      exact mul_le_one₀ (abs_le.2 ⟨by linarith [μ1 (u z a)], by linarith [μ0 (u z a)]⟩) (abs_nonneg _) ih
  have first : (unif (Seed κ p r)).ex (fun z => ∏ l, (1 - μ (u z l))) ≤ 1 / 2 ^ (n + 1) := by
    have := ex_unif_prod (Ω := fun _ : Fin κ => Fin p × V r → F2) fun _ y => 1 - μ fun j => y (j, H j w)
    refine this.trans_le (le_trans (le_of_eq ?_) dec)
    have e : (unif (Fin p × V r → F2)).ex (fun y => 1 - μ fun j => y (j, H j w)) = 1 - (unif (V p)).ex μ := by
      rw [Law.ex_sub, Law.ex_const, ← (isPart_plant (N := Fin p) (L := V r) (Ky := F2) fun j => H j w).law_get]; rfl
    simp [e]
  have each (i : Fin κ) : (unif (Seed κ p r)).ex (fun z => (unif (V n → F2)).ex fun ρ =>
      μ (u z i) * (∏ l ∈ S i, (1 - μ (u z l))) * (sR (gen H (T key) z w) * Δ z ρ)) ≤ (unif _).ex fun c => |cor i c| := by
    rw [part_ex (part H w i), ex_unif_pair]
    refine Law.ex_mono _ fun z => ?_
    rw [Law.ex_comm]
    refine Law.ex_mono _ fun ρ => ?_
    let co : ℝ := (∏ l ∈ S i, (1 - μ (u z l))) * ∏ l ∈ Finset.univ.erase i, sR (T key (u z l))
    have ca : |co| ≤ 1 := by
      rw [abs_mul, Finset.abs_prod (Finset.univ.erase i)]
      simpa [abs_sR] using pabs (S i) z
    have e : ((unif (V p)).ex fun x => μ (u (put H w i z x) i) * (∏ l ∈ S i, (1 - μ (u (put H w i z x) l))) *
        (sR (gen H (T key) (put H w i z x) w) * Δ (put H w i z x) ρ)) = co * cor i (z, ρ) := by
      rw [← Law.ex_const_mul]
      refine congrArg _ (funext fun x => ?_)
      have a : ∏ l ∈ S i, (1 - μ (u (put H w i z x) l)) = ∏ l ∈ S i, (1 - μ (u z l)) :=
        Finset.prod_congr rfl fun l hl => by simp only [u]; rw [pnt_put_ne H _ _ fun h : l = i => hS i (Finset.mem_univ _) (h ▸ hl)]
      have b : sR (gen H (T key) (put H w i z x) w) = sR (T key x) * ∏ l ∈ Finset.univ.erase i, sR (T key (u z l)) := by
        rw [gen, sR_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), pnt_put_self]
        exact congrArg _ (Finset.prod_congr rfl fun l hl => by rw [pnt_put_ne H _ _ (Finset.ne_of_mem_erase hl)])
      rw [a, b]
      simp only [u, co, pnt_put_self]
      ring
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ca
  have tot : 1 / (2 ^ n : ℝ) ≤ 1 / 2 ^ (n + 1) + ∑ i, (unif _).ex fun c => |cor i c| := by
    refine hw.trans (le_trans ?_ (add_le_add first (Finset.sum_le_sum fun i _ => each i)))
    rw [← Law.ex_sum, ← Law.ex_add]
    refine Law.ex_mono _ fun z => ?_
    rw [← Law.ex_sum, ← Law.ex_const (unif (V n → F2)) (∏ l, (1 - μ (u z l))), ← Law.ex_add]
    refine Law.ex_mono _ fun ρ => ?_
    have y : sR (gen H (T key) z w) * Δ z ρ ≤ 1 := (le_abs_self _).trans (by rw [abs_mul, abs_sR, one_mul]; exact abs_del ..)
    have p0 : 0 ≤ ∏ l, (1 - μ (u z l)) := Finset.prod_nonneg fun l _ => by linarith [μ1 (u z l)]
    rw [← Finset.sum_mul]
    have t := tel fun l => μ (u z l)
    have := mul_le_mul_of_nonneg_left y p0
    change sR (gen H (T key) z w) * Δ z ρ ≤ _
    generalize sR (gen H (T key) z w) * Δ z ρ = Y at *
    have : Y = (∏ l, (1 - μ (u z l)) + ∑ i, μ (u z i) * ∏ l ∈ S i, (1 - μ (u z l))) * Y := by rw [← t, one_mul]
    linarith [add_mul (∏ l, (1 - μ (u z l))) (∑ i, μ (u z i) * ∏ l ∈ S i, (1 - μ (u z l))) Y]
  have UR : (4 * 2 ^ n * κ : ℝ) ≤ U := by exact_mod_cast hU
  have U0 : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) UR
  obtain ⟨i, hi⟩ : ∃ i, 2 * (1 / (U : ℝ)) ≤ (unif _).ex fun c => |cor i c| := by
    by_contra no
    have : Nonempty (Fin κ) := ⟨⟨0, κ0⟩⟩
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => not_le.1 fun h => no ⟨i, h⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have a : (κ : ℝ) * (2 * (1 / U)) ≤ 1 / 2 ^ (n + 1) := by
      rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ U0 (by positivity), pow_succ]; linarith
    have b : 1 / (2 ^ n : ℝ) = 1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; ring
    linarith
  have cb (c) : |cor i c| ≤ 1 := by
    have := (unif (V p)).abs_ex_sub_const_le (φ := fun x => μ x * (sR (T key x) * Δ (put H w i c.1 x) c.2)) (b := 0) (c := 1) fun x => by
      rw [sub_zero, abs_mul, abs_mul, abs_sR, one_mul, abs_of_nonneg (μ0 x)]
      exact mul_le_one₀ (μ1 x) (abs_nonneg _) (abs_del ..)
    simpa using this
  have m := (unif _).ex_mono (φ := fun c => |cor i c|) (ψ := fun c => (if 1 / (U : ℝ) ≤ |cor i c| then 1 else 0) + 1 / (U : ℝ)) fun c => by
    have : (0 : ℝ) ≤ 1 / U := by positivity
    split
    · linarith [cb c]
    · linarith
  rw [Law.ex_add, ← Law.pr_eq, Law.ex_const] at m
  refine le_trans (by linarith) (Law.pr_mono _ (E := fun c => 1 / (U : ℝ) ≤ |cor i c|) fun c hc => ?_)
  rcases le_abs.1 hc with h | h
  · refine ⟨(w, i, 0), h.trans (le_of_eq (congrArg _ (funext fun x => ?_)))⟩
    simp only [hyp, Int.cast_mul, hv_ind, Δ, del, sR, zero_add]
  · refine ⟨(w, i, 1), h.trans (le_of_eq ?_)⟩
    rw [← Law.ex_neg]
    refine congrArg _ (funext fun x => ?_)
    simp only [hyp, Int.cast_mul, hv_ind, Δ, del, sR, show (1 : F2) + 1 = 0 by decide]
    ring
end BlockCiphers.AnyShallowCipher
