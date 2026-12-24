import Vrf.Select.Proof.Cut
/-! # The database

Each point is measured: it is absent, with the operator E_x, or holds v, with the operator [g x = v] (1 - E_x). db gives
the mean of a function of the outcomes. -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B N : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x))
set_option linter.unusedSectionVars false

abbrev Db (V : X → Type) := (x : X) → Option (V x)
def mask (x : X) (v : V x) : (Table V → Vec B) →ₗ[ℂ] Table V → Vec B :=
  LinearMap.pi fun g => if g x = v then LinearMap.proj g else 0
theorem mask_apply (x v) (Ψ : Table V → Vec B) (g) : mask x v Ψ g = if g x = v then Ψ g else 0 := by
  simp only [mask, LinearMap.pi_apply]; split_ifs <;> rfl
def kraus (x : X) : Option (V x) → (Table V → Vec B) →ₗ[ℂ] Table V → Vec B
  | none => avg ν x
  | some v => (mask x v).comp (cut ν x)
def cutsL : List X → (Table V → Vec B) →ₗ[ℂ] Table V → Vec B | [] => .id | x :: l => (cut ν x).comp (cutsL l)
theorem cuts_ofFn {t} (z : Fin t → X) : cuts (B := B) ν true z = cutsL ν (List.ofFn z) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [cuts, ih, List.ofFn_succ]; rfl
theorem avg_avg {x y : X} (h : x ≠ y) (Ψ : Table V → Vec B) : avg ν x (avg ν y Ψ) = avg ν y (avg ν x Ψ) := by
  funext g; simp only [avg_apply, Finset.smul_sum, smul_smul, update_comm h]
  rw [Finset.sum_comm]; simp only [mul_comm]
theorem avg_mask {x y : X} (h : x ≠ y) (v) (Ψ : Table V → Vec B) : avg ν x (mask y v Ψ) = mask y v (avg ν x Ψ) := by
  funext g; simp only [avg_apply, mask_apply, update_of_ne h.symm]; split_ifs <;> simp
theorem mask_mask {x y : X} (u v) (Ψ : Table V → Vec B) : mask x u (mask y v Ψ) = mask y v (mask x u Ψ) := by
  funext g; simp only [mask_apply]; split_ifs <;> rfl
theorem kraus_comm {x y : X} (h : x ≠ y) (d e) (Ψ : Table V → Vec B) :
    kraus ν x d (kraus ν y e Ψ) = kraus ν y e (kraus ν x d Ψ) := by
  cases d <;> cases e <;> simp [kraus, cut, avg_avg ν h, avg_mask ν h, avg_mask ν h.symm, mask_mask (x := x)] <;> abel
theorem cutsL_comm {L : (Table V → Vec B) →ₗ[ℂ] Table V → Vec B} {l : List X} (h : ∀ y ∈ l, ∀ Ψ, avg ν y (L Ψ) = L (avg ν y Ψ))
    (Ψ) : cutsL ν l (L Ψ) = L (cutsL ν l Ψ) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [cutsL, LinearMap.comp_apply, ih fun y hy => h y (.tail _ hy), cut, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, h y (.head _)]

variable [Fintype B]
def energy (Ψ : Table V → Vec B) : ℝ≥0∞ := ∑ g, tables ν g * nsq (Ψ g)
theorem variance (x : X) (a : V x → Vec B) : let m := ∑ v, (pr ν x v : ℂ) • a v
    nsq m + ∑ v, ν x v * nsq (a v - m) = ∑ v, ν x v * nsq (a v) := by
  intro m
  simp only [nsq, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_pr, ← ENNReal.ofReal_mul (pr_nonneg ν x _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (pr_nonneg ν x v) (sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (pr_nonneg ν x v) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun v _ => mul_nonneg (pr_nonneg ν x v) (sq_nonneg _))]
  congr 1
  have re : (m b).re = ∑ v, pr ν x v * (a v b).re := by simp [m, Finset.sum_apply]
  have im : (m b).im = ∑ v, pr ν x v * (a v b).im := by simp [m, Finset.sum_apply]
  simp only [Complex.sq_norm, Complex.normSq_apply, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
  have e : ∀ v, pr ν x v * (((a v b).re - (m b).re) * ((a v b).re - (m b).re) + ((a v b).im - (m b).im) * ((a v b).im - (m b).im)) =
      pr ν x v * ((a v b).re * (a v b).re + (a v b).im * (a v b).im) - 2 * (m b).re * (pr ν x v * (a v b).re) -
        2 * (m b).im * (pr ν x v * (a v b).im) + ((m b).re ^ 2 + (m b).im ^ 2) * pr ν x v := fun v => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← re, ← im, sum_pr]
  ring
attribute [local irreducible] nsq
theorem sum_mask (x : X) (Ψ : Table V → Vec B) (g) (F : V x → ℝ≥0∞) : ∑ v, F v * nsq (mask x v Ψ g) = F (g x) * nsq (Ψ g) := by
  rw [Finset.sum_eq_single (g x) (fun v _ hv => by simp [mask_apply, Ne.symm hv]) (by simp)]; simp [mask_apply]
theorem sum_kraus (x : X) (Ψ : Table V → Vec B) : ∑ d, energy ν (kraus ν x d Ψ) = energy ν Ψ := by
  simp only [Fintype.sum_option, energy, kraus, LinearMap.comp_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← mul_add]
  simp only [show ∀ g, ∑ v, nsq (mask x v (cut ν x Ψ) g) = nsq (cut ν x Ψ g) from fun g => by
    simpa using sum_mask x (cut ν x Ψ) g fun _ => 1]
  rw [redraw ν x, redraw ν x fun g => nsq (Ψ g)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← variance ν x]
  simp only [mul_add, Finset.sum_add_distrib, avg_update, cut_apply, ← Finset.sum_mul, sum_pmf, one_mul]
  simp only [avg_apply]

/-- The mean of H over the outcomes at the points of l. -/
def dbOn (H : Db V → ℝ≥0∞) : List X → (Table V → Vec B) → Db V → ℝ≥0∞
  | [], Ψ, D => H D * energy ν Ψ
  | x :: l, Ψ, D => ∑ d, dbOn H l (kraus ν x d Ψ) (update D x d)
theorem dbOn_mono {H H' : Db V → ℝ≥0∞} (l : List X) (Ψ : Table V → Vec B) (D)
    (h : ∀ D', (∀ x, x ∉ l → D' x = D x) → H D' ≤ H' D') : dbOn ν H l Ψ D ≤ dbOn ν H' l Ψ D := by
  induction l generalizing Ψ D with
  | nil => exact mul_le_mul_left (h D fun _ _ => rfl) _
  | cons x l ih =>
    exact Finset.sum_le_sum fun d _ => ih _ _ fun D' e => h D' fun y hy => by
      rw [List.mem_cons, not_or] at hy; rw [e y hy.2, update_of_ne hy.1]
theorem dbOn_sum {ι : Type} (s : Finset ι) (c : ι → ℝ≥0∞) (H : ι → Db V → ℝ≥0∞) (l : List X) (Ψ : Table V → Vec B) (D) :
    dbOn ν (fun D => ∑ i ∈ s, c i * H i D) l Ψ D = ∑ i ∈ s, c i * dbOn ν (H i) l Ψ D := by
  induction l generalizing Ψ D with
  | nil => simp only [dbOn, Finset.sum_mul, mul_assoc]
  | cons x l ih => simp only [dbOn, ih, Finset.mul_sum]; exact Finset.sum_comm
theorem dbOn_const (c : ℝ≥0∞) (l : List X) (Ψ : Table V → Vec B) (D) : dbOn ν (fun _ => c) l Ψ D = c * energy ν Ψ := by
  induction l generalizing Ψ D with
  | nil => rfl
  | cons x l ih => simp only [dbOn, ih, ← Finset.mul_sum, sum_kraus]
theorem dbOn_perm (H : Db V → ℝ≥0∞) {l l' : List X} (p : l.Perm l') (n : l.Nodup) (Ψ : Table V → Vec B) (D) :
    dbOn ν H l Ψ D = dbOn ν H l' Ψ D := by
  induction p generalizing Ψ D with
  | nil => rfl
  | cons x _ ih => exact Finset.sum_congr rfl fun d _ => ih n.of_cons _ _
  | swap x y l =>
    have : y ≠ x := fun e => by simp [e] at n
    simp only [dbOn]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by rw [kraus_comm ν this, update_comm this]
  | trans p _ ih ih' => rw [ih n, ih' (p.nodup_iff.1 n)]
theorem dbOn_comp [Fintype N] (H : Db V → ℝ≥0∞) (l : List X) (Ψ : Table V → Vec (N × B)) (D) :
    dbOn ν H l Ψ D = ∑ n, dbOn ν H l (fun g => comp n (Ψ g)) D := by
  induction l generalizing Ψ D with
  | nil => simp only [dbOn, energy, nsq_comp, Finset.mul_sum]; exact Finset.sum_comm
  | cons x l ih =>
    simp only [dbOn, ih]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ => ?_
    congr 1; funext g
    cases d <;> simp only [kraus, LinearMap.comp_apply, mask_apply, cut_apply, avg_apply] <;> (try split_ifs) <;> simp
/-- A table that agrees with the database where it holds an answer. -/
def fill (D : Db V) : Table V := fun x => (D x).getD (ν x).support_nonempty.some
theorem marginal_on {l r : List X} (n : (l ++ r).Nodup) (F : Table V → ℝ≥0∞) (hF : ∀ g g', (∀ x ∈ l, g x = g' x) → F g = F g')
    (Ψ : Table V → Vec B) (D) : dbOn ν (fun D => ind (∀ x ∈ l, D x ≠ none) * F (fill ν D)) (l ++ r) Ψ D =
      ∑ g, tables ν g * (F g * nsq (cutsL ν l Ψ g)) := by
  induction l generalizing F Ψ D with
  | nil =>
    have : ∀ g, F g = F (fill ν D) := fun g => hF _ _ (by simp)
    simp only [this, ind, List.not_mem_nil, false_imp_iff, imp_true_iff, if_true, dbOn_const, energy, Finset.mul_sum, one_mul]
    exact Finset.sum_congr rfl fun g _ => mul_left_comm _ _ _
  | cons x l ih =>
    rw [List.cons_append, List.nodup_cons] at n
    have hx : x ∉ l := fun h => n.1 (List.mem_append_left _ h)
    rw [List.cons_append, dbOn, Fintype.sum_option, nonpos_iff_eq_zero.1 ((dbOn_mono ν (H' := fun _ => 0) _ _ _ fun D' e => by
      simp [ind, e x n.1]).trans_eq (by simp [dbOn_const])), zero_add]
    have e : ∀ v : V x, dbOn ν (fun D => ind (∀ y ∈ x :: l, D y ≠ none) * F (fill ν D)) (l ++ r) (kraus ν x (some v) Ψ)
        (update D x (some v)) = ∑ g, tables ν g * (F (update g x v) * nsq (cutsL ν l (kraus ν x (some v) Ψ) g)) := fun v => by
      rw [← ih n.2 (fun g => F (update g x v)) (fun g g' h => hF _ _ fun y hy => by
        by_cases c : y = x
        · subst c; simp
        · simp [update_of_ne c, h y ((List.mem_cons.1 hy).resolve_left c)]) _ (update D x (some v))]
      have same : ∀ D' : Db V, (∀ y, y ∉ l ++ r → D' y = update D x (some v) y) → ind (∀ y ∈ x :: l, D' y ≠ none) * F (fill ν D') =
          ind (∀ y ∈ l, D' y ≠ none) * F (update (fill ν D') x v) := fun D' h => by
        have := h x n.1; rw [update_self] at this
        rw [update_eq_self_iff.2 (by simp [fill, this])]; simp [this]
      exact le_antisymm (dbOn_mono ν _ _ _ fun D' h => (same D' h).le) (dbOn_mono ν _ _ _ fun D' h => (same D' h).ge)
    simp only [e]
    simp only [kraus, LinearMap.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have ne : ∀ y ∈ l, y ≠ x := fun y hy c => hx (c ▸ hy)
    simp only [cutsL_comm ν fun y hy => avg_mask ν (ne y hy) _, ← Finset.mul_sum, sum_mask x _ g fun v => F (update g x v),
      update_eq_self, cutsL, LinearMap.comp_apply]
    rw [cutsL_comm ν (L := cut ν x) fun y hy Ψ => by simp [cut, avg_avg ν (ne y hy)]]

/-- The mean of H over the database. -/
def db (H : Db V → ℝ≥0∞) (Ψ : Table V → Vec B) : ℝ≥0∞ := dbOn ν H Finset.univ.toList Ψ fun _ => none
theorem db_mono {H H' : Db V → ℝ≥0∞} (h : ∀ D, H D ≤ H' D) (Ψ : Table V → Vec B) : db ν H Ψ ≤ db ν H' Ψ :=
  dbOn_mono ν _ _ _ fun D _ => h D
theorem marginal {l : List X} (n : l.Nodup) (F : Table V → ℝ≥0∞) (hF : ∀ g g', (∀ x ∈ l, g x = g' x) → F g = F g')
    (Ψ : Table V → Vec B) : db ν (fun D => ind (∀ x ∈ l, D x ≠ none) * F (fill ν D)) Ψ =
      ∑ g, tables ν g * (F g * nsq (cutsL ν l Ψ g)) := by
  have n' : (l ++ (Finset.univ \ l.toFinset).toList).Nodup :=
    List.nodup_append.2 ⟨n, Finset.nodup_toList _, fun a ha b hb e => by simp [← e, ha] at hb⟩
  rw [← marginal_on ν n' F hF Ψ fun _ => none]
  exact dbOn_perm ν _ ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) n').2 fun a => by simp [_root_.em]) (Finset.nodup_toList _) _ _
end Vrf.Select
