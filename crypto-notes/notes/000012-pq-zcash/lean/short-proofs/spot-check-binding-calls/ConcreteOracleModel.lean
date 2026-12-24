import Mathlib
import ViewTiltCounting
import CouplingJensen

open Finset Classical

open Finset Classical Real SpotCheckBinding.KeepingAttackCore

namespace SpotCheckBinding.CausalProverAttack
open SpotCheckBinding.PosteriorCoupling
section View
variable {Tb I W : Type} [Fintype Tb] [Fintype W] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)]
lemma cnt_pos (V : Tb → W × (∀ i, Y i) → I) (t z k) : 0 < cnt V (V t z) z k := by
  unfold cnt; exact_mod_cast card_pos.mpr ⟨(t, z), by simp⟩

lemma defic_nonneg [Nonempty Tb] [Nonempty W] [∀ i, Nonempty (Y i)]
    (V : Tb → W × (∀ i, Y i) → I) (k : Fin N) : 0 ≤ defic V k := by
  have hn : (0:ℝ) < Fintype.card (Tb × (W × (∀ i, Y i))) := by exact_mod_cast Fintype.card_pos
  have hY : (0:ℝ) < Fintype.card (Y k) := by exact_mod_cast Fintype.card_pos
  have r := resample (cls V k) (fun ω => ω.2.2 k)
    (fun a b => log (Fintype.card (Y k) * pst (cls V k) (fun ω => ω.2.2 k) a b))
  have m : 0 ≤ ∑ ω, log (Fintype.card (Y k) *
      pst (cls V k) (fun ω => ω.2.2 k) (cls V k ω) (ω.2.2 k)) := by
    rw [← r]
    exact sum_nonneg fun ω _ => kl_nonneg (pst (cls V k) (fun ω => ω.2.2 k) (cls V k ω))
      (fun b => by unfold pst; positivity) (pst_sum _ _ ω)
  have pe : ∀ ω : Tb × (W × (∀ i, Y i)), pst (cls V k) (fun ω => ω.2.2 k) (cls V k ω) (ω.2.2 k)
      = cnt V (V ω.1 ω.2) ω.2 (k+1) / cnt V (V ω.1 ω.2) ω.2 k := fun ω => pst_eq V _ ω.2 k
  simp only [pe, log_mul hY.ne' (div_pos (cnt_pos V _ _ _) (cnt_pos V _ _ _)).ne', sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul] at m
  unfold defic
  rw [← Fintype.sum_prod_type', ← Nat.cast_mul, ← Fintype.card_prod, sub_nonneg, div_le_iff₀ hn,
    sum_neg_distrib]
  linarith

/-- probability that the resampled (w',y') is consistent with the view, right on J, and not Bad. -/
noncomputable def succ (V : Tb → W × (∀ i, Y i) → I)
    (κ : ∀ k : Fin N, I × (W × (∀ j : {j : Fin N // j.1 < k.1}, Y j)) → Y k → Y k → ℝ)
    (J : Finset (Fin N)) (Bad : I → W → Prop) : ℝ :=
  (∑ ω : Tb × (W × (∀ i, Y i)), ∑ z' : W × (∀ i, Y i), ∑ g : (∀ i, Y i),
    if ((∃ t, V t z' = V ω.1 ω.2) ∧ ∀ k ∈ J, g k = z'.2 k) ∧ ¬ Bad (V ω.1 ω.2) z'.1 then
      cnt V (V ω.1 ω.2) z' 0 / #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} *
        ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (V ω.1 ω.2, past k z') (g k) (z'.2 k))
    else 0) / Fintype.card (Tb × (W × (∀ i, Y i)))

theorem majorizing_kernel [Nonempty Tb] [Nonempty W] [∀ i, Nonempty (Y i)]
    (V : Tb → W × (∀ i, Y i) → I) (ψ : ℝ → ℝ) (hψ : ConcaveOn ℝ (Set.Ici 0) ψ)
    (hM : ∀ k, Maj (Y k) ψ) : ∃ κ, (∀ k a g y, 0 ≤ κ k a g y) ∧ (∀ k a g, ∑ y, κ k a g y = 1) ∧
      ∀ J Bad, ∏ k ∈ J, exp (-ψ (defic V k)) ≤ succ V κ J Bad +
        (∑ ω : Tb × (W × (∀ i, Y i)), if Bad (V ω.1 ω.2) ω.2.1 then (1:ℝ) else 0)
          / Fintype.card (Tb × (W × (∀ i, Y i))) := by
  obtain ⟨κ, k0, k1, k2, k3⟩ := accept_bound V ψ hψ hM
  refine ⟨κ, k0, k1, fun J Bad => (k3 J).trans ?_⟩
  rw [← k2 (fun i z => if Bad i z.1 then (1:ℝ) else 0), succ, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => sum_le_sum fun z' _ => sum_le_sum fun g _ => ?_
  have : 0 ≤ cnt V (V ω.1 ω.2) z' 0 / #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} *
      ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (V ω.1 ω.2, past k z') (g k) (z'.2 k)) :=
    mul_nonneg (by unfold cnt; positivity)
      (prod_nonneg fun k _ => mul_nonneg (by positivity) (k0 _ _ _ _))
  generalize cnt V (V ω.1 ω.2) z' 0 / _ * _ = x at *
  split_ifs <;> first | linarith | tauto
end View

/-! Concrete model. p calls; w = (u,r) and the answers y uniform; x_j = ξ j w y depends on y_{<j}
only; the oracle table at label j is G_j = T_j + (y_j - T_j(x_j)), T uniform: uniform subject to
G_j(x_j) = y_j (lazy sampling of the honest run). -/
variable {W X H A : Type} [Fintype W] [Fintype X] [Fintype H] [Fintype A] [AddCommGroup A]
  [Nonempty W] {p : ℕ}

def Causal (ξ : Fin p → W → (Fin p → A) → X) : Prop :=
  ∀ j w y y', (∀ i : Fin p, i.1 < j.1 → y i = y' i) → ξ j w y = ξ j w y'

def tbl (ξ : Fin p → W → (Fin p → A) → X) (T : Fin p → X → A) (z : W × (Fin p → A)) (j : Fin p)
    (x : X) : A := T j x + (z.2 j - T j (ξ j z.1 z.2))

omit [Nonempty W] in
/-- the model is the honest run: (T,w,y) ↦ (G,w,shift) is a bijection, so (G,w) is uniform, and
y_j = G_j(x_j). -/
theorem lazy (ξ : Fin p → W → (Fin p → A) → X) (hξ : Causal ξ) :
    Function.Bijective (fun ω : (Fin p → X → A) × (W × (Fin p → A)) =>
      (tbl ξ ω.1 ω.2, ω.2.1, fun j => ω.2.2 j - ω.1 j (ξ j ω.2.1 ω.2.2))) ∧
    ∀ T z j, tbl ξ T z j (ξ j z.1 z.2) = z.2 j := by
  have r : ∀ T z j, tbl ξ T z j (ξ j z.1 z.2) = z.2 j := fun T z j => by simp [tbl]
  refine ⟨Finite.injective_iff_bijective.1 ?_, r⟩
  rintro ⟨T, z⟩ ⟨T', z'⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have : ∀ n, ∀ j : Fin p, j.1 < n → z.2 j = z'.2 j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rw [← r T z j, ← r T' z' j, e1, e2, hξ j z'.1 _ _ (fun i hi => ih i (by omega))]
  refine Prod.ext (funext fun j => funext fun x => ?_)
    (Prod.ext e2 (funext fun j => this p j j.2))
  have a := congrFun (congrFun e1 j) x
  simp only [tbl, congrFun e3 j] at a
  exact add_right_cancel a

/-- I_K = (h(x_j), G_j on the fibre of h(x_j))_{j ∈ K}. -/
noncomputable def view (ξ : Fin p → W → (Fin p → A) → X) (h : X → H) (K : Finset (Fin p))
    (T : Fin p → X → A) (z : W × (Fin p → A)) : Fin p → Option (H × (X → Option A)) := fun j =>
  if j ∈ K then some (h (ξ j z.1 z.2),
    fun x => if h x = h (ξ j z.1 z.2) then some (tbl ξ T z j x) else none) else none

omit [Fintype W] [Fintype X] [Fintype H] [Fintype A] [Nonempty W] in
/-- a transcript consistent with the view is right on K: x'_j is in the fibre, y'_j = G_j(x'_j). -/
theorem view_right (ξ : Fin p → W → (Fin p → A) → X) (h : X → H) (K : Finset (Fin p))
    {T T' z z'} (e : view ξ h K T' z' = view ξ h K T z) {j} (hj : j ∈ K) :
    h (ξ j z'.1 z'.2) = h (ξ j z.1 z.2) ∧ z'.2 j = tbl ξ T z j (ξ j z'.1 z'.2) := by
  have := congrFun e j
  simp only [view, hj, ite_true, Option.some.injEq, Prod.mk.injEq] at this
  have h2 := congrFun this.2 (ξ j z'.1 z'.2)
  simp only [this.1, ite_true, Option.some.injEq] at h2
  exact ⟨this.1, by rw [← h2]; simp [tbl]⟩

/-- **Deficiency sum bound** (Lemma 2(a)) in the concrete model. -/
theorem deficiency_sum_concrete (ξ : Fin p → W → (Fin p → A) → X) (hξ : Causal ξ) (h : X → H) [Nonempty H]
    (K : Finset (Fin p)) :
    ∑ k ∈ Kᶜ, defic (Y := fun _ => A) (view ξ h K) k ≤ log (Fintype.card H) * #K := by
  have a := deficiency_sum_bound (Y := fun _ : Fin p => A) (Hh := K → H × A)
    (fun (T : Fin p → X → A) (z : W × (Fin p → A)) (j : K) =>
      (h (ξ j z.1 z.2), z.2 j - T j (ξ j z.1 z.2)))
    (fun T η (j : Fin p) => if hj : j ∈ K then some ((η ⟨j, hj⟩).1,
      fun x => if h x = (η ⟨j, hj⟩).1 then some (T j x + (η ⟨j, hj⟩).2) else none) else none)
  have a' : ∑ k, defic (Y := fun _ => A) (view ξ h K) k ≤ log (Fintype.card (K → H × A)) := a
  have b : ∀ k ∈ K, defic (Y := fun _ => A) (view ξ h K) k = log (Fintype.card A) := by
    intro k hk
    unfold defic
    rw [sum_eq_zero]; · simp
    intro T _
    refine sum_eq_zero fun z _ => ?_
    have : cnt (Y := fun _ => A) (view ξ h K) (view ξ h K T z) z (k+1)
        = cnt (Y := fun _ => A) (view ξ h K) (view ξ h K T z) z k := by
      unfold cnt; congr 2; ext ω
      simp only [mem_filter, mem_univ, true_and]
      refine and_congr_right fun e => and_congr_right fun e1 => ⟨fun h j hj => h j (by omega),
        fun h2 j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
      · exact h2 j h1
      · obtain rfl : j = k := Fin.ext h1
        rw [(view_right ξ h K e hk).2, e1, hξ j z.1 _ _ h2]; simp [tbl]
    rw [this, div_self (cnt_pos _ _ _ _).ne']; simp
  rw [← sum_add_sum_compl K, sum_congr rfl b, Fintype.card_fun, Fintype.card_prod] at a'
  push_cast at a'
  rw [log_pow, log_mul (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)] at a'
  simp only [sum_const, nsmul_eq_mul, Fintype.card_coe] at a'
  linarith

/-- **List term** (Lemma 2(d)) in the concrete model: if Bad(view,·) holds for at most a β fraction
of w, then Pr[Bad] ≤ β |H|^|K|. -/
theorem list_prob (ξ : Fin p → W → (Fin p → A) → X) (hξ : Causal ξ) (h : X → H)
    (K : Finset (Fin p)) (Bad : (Fin p → Option (H × (X → Option A))) → W → Prop) (β : ℝ)
    (hβ : ∀ i, (#{w | Bad i w} : ℝ) ≤ β * Fintype.card W) :
    (∑ ω : (Fin p → X → A) × (W × (Fin p → A)),
        if Bad (view ξ h K ω.1 ω.2) ω.2.1 then (1:ℝ) else 0)
      / Fintype.card ((Fin p → X → A) × (W × (Fin p → A))) ≤ β * (Fintype.card H : ℝ) ^ #K := by
  have a := guess_sum (Hh := K → H × A)
    (fun (T : Fin p → X → A) (z : W × (Fin p → A)) (j : K) =>
      (h (ξ j z.1 z.2), z.2 j - T j (ξ j z.1 z.2)))
    (fun T η (j : Fin p) => if hj : j ∈ K then some ((η ⟨j, hj⟩).1,
      fun x => if h x = (η ⟨j, hj⟩).1 then some (T j x + (η ⟨j, hj⟩).2) else none) else none)
    (fun i z => if Bad i z.1 ∧ ∃ T, view ξ h K T z = i then 1 else 0)
    (β * Fintype.card W * (Fintype.card A : ℝ) ^ #Kᶜ) (fun _ _ => by split_ifs <;> norm_num)
    (fun i => by
      rw [sum_boole]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hβ i) (by positivity))
      rw [← Fintype.card_coe Kᶜ, ← Nat.cast_pow, ← Fintype.card_fun, ← Nat.cast_mul, Nat.cast_le,
        ← card_univ, ← card_product]
      apply card_le_card_of_injOn (fun z => (z.1, fun j => z.2 j))
      · intro z hz
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simpa using hz.1
      · intro z hz z' hz' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hz'
        obtain ⟨-, T, e1⟩ := hz
        obtain ⟨-, T', e2⟩ := hz'
        simp only [Prod.mk.injEq] at e
        have : ∀ n, ∀ j : Fin p, j.1 < n → z.2 j = z'.2 j := by
          intro n
          induction n with
          | zero => intro j hj; omega
          | succ n ih =>
            intro j hj
            by_cases hK : j ∈ K
            · rw [(view_right ξ h K (e1.trans e2.symm) hK).2, e.1,
                hξ j z'.1 _ _ (fun i hi => ih i (by omega))]; simp [tbl]
            · exact congrFun e.2 ⟨j, mem_compl.2 hK⟩
        exact Prod.ext e.1 (funext fun j => this p j j.2))
  have a' : ∑ T, ∑ z, (if Bad (view ξ h K T z) z.1 ∧ ∃ T', view ξ h K T' z = view ξ h K T z
    then (1:ℝ) else 0) ≤ _ := a
  simp only [exists_apply_eq_apply, and_true] at a'
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), Fintype.sum_prod_type]
  refine a'.trans (le_of_eq ?_)
  have : Fintype.card (Fin p → A) = Fintype.card A ^ (#K + #Kᶜ) := by
    rw [card_add_card_compl, Fintype.card_fun]
  rw [Fintype.card_prod, Fintype.card_prod W, this, Fintype.card_fun (α := K), Fintype.card_prod,
    Fintype.card_coe]
  push_cast; ring

omit [Fintype H] [Nonempty W] in
lemma swap_le (ξ : Fin p → W → (Fin p → A) → X) (hξ : Causal ξ) (h : X → H)
    (K K' : Finset (Fin p)) (k : ℕ) (hK : ∀ j : Fin p, k ≤ j.1 → (j ∈ K ↔ j ∈ K'))
    (T z) (n m : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    cnt (Y := fun _ => A) (view ξ h K) (view ξ h K T z) z n
        * cnt (Y := fun _ => A) (view ξ h K') (view ξ h K' T z) z m
      ≤ cnt (Y := fun _ => A) (view ξ h K) (view ξ h K T z) z m
        * cnt (Y := fun _ => A) (view ξ h K') (view ξ h K' T z) z n := by
  have mix : ∀ (K K' : Finset (Fin p)), (∀ j : Fin p, k ≤ j.1 → (j ∈ K ↔ j ∈ K')) →
      ∀ (a b : (Fin p → X → A) × (W × (Fin p → A))),
      view ξ h K a.1 a.2 = view ξ h K T z → view ξ h K' b.1 b.2 = view ξ h K' T z →
      b.2.1 = a.2.1 → (∀ j : Fin p, j.1 < k → b.2.2 j = a.2.2 j) →
      view ξ h K (fun j => if j.1 < k then a.1 j else b.1 j) b.2 = view ξ h K T z := by
    intro K K' hK a b ea eb e1 e2
    funext j
    by_cases hj : j.1 < k
    · rw [← ea]
      have ex : ξ j b.2.1 b.2.2 = ξ j a.2.1 a.2.2 := by
        rw [e1]; exact hξ j _ _ _ fun i hi => e2 i (by omega)
      simp only [view, tbl, hj, ite_true, ex, e2 j hj]
    · have := congrFun eb j
      simp only [view, tbl, hj, ite_false, hK j (by omega)] at this ⊢
      exact this
  unfold cnt
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, ← card_product, ← card_product]
  apply card_le_card_of_injOn (fun ab => ((fun j => if j.1 < k then ab.1.1 j else ab.2.1 j, ab.2.2),
    (fun j => if j.1 < k then ab.2.1 j else ab.1.1 j, ab.1.2)))
  · rintro ⟨a, b⟩ hab
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq] at hab ⊢
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hab
    exact ⟨⟨mix K K' hK a b a1 b1 (b2.trans a2.symm)
        fun j hj => (b3 j (by omega)).trans (a3 j (by omega)).symm, b2, b3⟩,
      mix K' K (fun j hj => (hK j hj).symm) b a b1 a1 (a2.trans b2.symm)
        fun j hj => (a3 j (by omega)).trans (b3 j (by omega)).symm, a2, a3⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
    refine Prod.ext (Prod.ext (funext fun j => ?_) e4) (Prod.ext (funext fun j => ?_) e2) <;>
    · have f1 := congrFun e1 j; have f3 := congrFun e3 j
      by_cases hj : j.1 < k <;> simp only [hj, ite_true, ite_false] at f1 f3 <;> assumption

omit [Fintype H] [Nonempty W] in
/-- **Locality**: d_k(K) depends only on K ∩ [k, p]. -/
theorem deficiency_locality (ξ : Fin p → W → (Fin p → A) → X) (hξ : Causal ξ) (h : X → H)
    (K K' : Finset (Fin p)) (k : Fin p) (hK : ∀ j : Fin p, k.1 ≤ j.1 → (j ∈ K ↔ j ∈ K')) :
    defic (Y := fun _ => A) (view ξ h K) k = defic (Y := fun _ => A) (view ξ h K') k := by
  unfold defic
  congr 2
  refine sum_congr rfl fun T _ => sum_congr rfl fun z _ => ?_
  congr 2
  rw [div_eq_div_iff (cnt_pos _ _ _ _).ne' (cnt_pos _ _ _ _).ne', mul_comm _ (cnt (view ξ h K) _ z k)]
  exact le_antisymm (swap_le ξ hξ h K K' k hK T z _ _ (by omega) le_rfl)
    (swap_le ξ hξ h K K' k hK T z _ _ le_rfl (by omega))

def idx (N n : ℕ) : Fin (N + 1) := ⟨N - 1 - n, by omega⟩
def Kof (N : ℕ) : List Bool → Finset (Fin (N + 1))
  | [] => {Fin.last N}
  | b :: h => if b then insert (idx N h.length) (Kof N h) else Kof N h

lemma Kof_spec (N : ℕ) : ∀ h : List Bool, h.length ≤ N →
    Fin.last N ∈ Kof N h ∧ (∀ j ∈ Kof N h, N - h.length ≤ j.1) ∧ kk h = #(Kof N h)
  | [], _ => by simp [Kof, kk]
  | b :: h, hl => by
    simp only [List.length_cons] at hl
    obtain ⟨a1, a2, a3⟩ := Kof_spec N h (by omega)
    have hni : idx N h.length ∉ Kof N h := fun hh => by
      have := a2 _ hh; simp only [idx] at this; omega
    cases b
    · refine ⟨a1, fun j hj => ?_, by simpa [kk, Kof] using a3⟩
      have := a2 j hj; simp only [List.length_cons]; omega
    · refine ⟨mem_insert_of_mem a1, fun j hj => ?_, ?_⟩
      · simp only [List.length_cons]
        rcases mem_insert.1 hj with rfl | hj
        · simp only [idx]; omega
        · have := a2 j hj; omega
      · simp only [Kof, ite_true, card_insert_of_notMem hni]
        push_cast; rw [← a3]; simp [kk]; ring

lemma hist (N : ℕ) (D : Finset (Fin (N + 1)) → Fin (N + 1) → ℝ)
    (hb : ∀ K K' k, (∀ j : Fin (N + 1), k.1 ≤ j.1 → (j ∈ K ↔ j ∈ K')) → D K k = D K' k)
    (f : ℝ → ℝ) (J : Finset (Fin (N + 1))) (K : Finset (Fin (N + 1))) :
    ∀ h : List Bool, h.length ≤ N → (∀ j : Fin (N + 1), N - h.length ≤ j.1 → (j ∈ K ↔ j ∈ Kof N h)) →
    DD (fun h => D (Kof N h) (idx N h.length)) h
        = ∑ k ∈ Kᶜ.filter (fun k => N - h.length ≤ k.1), D K k ∧
      wt f (fun h => D (Kof N h) (idx N h.length)) ((range N).filter fun n => idx N n ∈ J) h
        = ∏ k ∈ Kᶜ.filter (fun k => N - h.length ≤ k.1), if k ∈ J then f (D K k) else 1
  | [], _, hK => by
    rw [filter_eq_empty_iff.2]; · simp [DD, wt]
    intro k hk h2
    exact mem_compl.1 hk ((hK k h2).2 (by
      simp only [Kof, mem_singleton]; apply Fin.ext; have := k.2; simp at h2 ⊢; omega))
  | b :: h, hl, hK => by
    simp only [List.length_cons] at hl hK ⊢
    have hi : (idx N h.length).1 = N - 1 - h.length := rfl
    have hni : idx N h.length ∉ Kof N h := fun hh => by
      have := (Kof_spec N h (by omega)).2.1 _ hh; omega
    obtain ⟨i1, i2⟩ := hist N D hb f J K h (by omega) (fun j hj => by
      rw [hK j (by omega)]
      have : j ≠ idx N h.length := fun e => by rw [e] at hj; omega
      cases b <;> simp [Kof, this])
    simp only [DD, wt, i1, i2]
    cases b
    · have e : Kᶜ.filter (fun k => N - (h.length + 1) ≤ k.1)
          = insert (idx N h.length) (Kᶜ.filter (fun k => N - h.length ≤ k.1)) := by
        ext k
        simp only [mem_filter, mem_insert, mem_compl]
        by_cases hk : k = idx N h.length
        · subst hk
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨fun hh => hni ((hK _ (by omega)).1 hh), by omega⟩⟩
        · have : k.1 ≠ N - 1 - h.length := fun e => hk (Fin.ext e)
          simp only [hk, false_or]; exact and_congr_right fun _ => by omega
      have hn : idx N h.length ∉ Kᶜ.filter (fun k => N - h.length ≤ k.1) := fun hh => by
        have := (mem_filter.1 hh).2; omega
      rw [e, sum_insert hn, prod_insert hn,
        hb K (Kof N h) (idx N h.length) (fun j hj => hK j (by omega))]
      have : h.length < N := by omega
      simp [add_comm, mul_comm, this]
    · have e : Kᶜ.filter (fun k => N - (h.length + 1) ≤ k.1)
          = Kᶜ.filter (fun k => N - h.length ≤ k.1) := by
        refine filter_congr fun k hk => ?_
        have : k.1 ≠ N - 1 - h.length := fun e => mem_compl.1 hk ((hK k (by omega)).2 (by
          rw [show k = idx N h.length from Fin.ext e]; simp [Kof]))
        omega
      rw [e]; simp

/-- **Resampling bound, with the model facts proved.** Any causal prover with p = N+1 calls, any h : X → H
(B' = ln|H| > 0), oblivious check sets |J(c)| ≤ t = v-1, ψ ≥ 0 concave majorant, f = e^-ψ,
η(d) ≤ (m/B')(1-η(d))d, κ ≥ 2v/(1-m). Then some K ∋ p, |K| ≤ κ, and some resampler output a
transcript consistent with I_K (so right on K, view_right) and right on J(c) minus K and outside
the lists w.p. ≥ w^t/2 - β|H|^|K|, for every list family of density β fixed by the view. -/
theorem resample_bound {N : ℕ} (ξ : Fin (N + 1) → W → (Fin (N + 1) → A) → X) (hξ : Causal ξ)
    (h : X → H) [Nontrivial H] {Cn : Type} [Fintype Cn] (pr : Cn → ℝ) (h0 : ∀ c, 0 ≤ pr c)
    (h1 : ∑ c, pr c = 1) (J : Cn → Finset (Fin (N + 1))) (t : ℕ) (hJ : ∀ c, #(J c) ≤ t)
    (ψ : ℝ → ℝ) (hψ : ConcaveOn ℝ (Set.Ici 0) ψ) (hM : Maj A ψ) (hψ0 : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (w m κ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hm : ∀ x, 0 ≤ x → eta w (exp (-ψ x))
      ≤ m / log (Fintype.card H) * ((1 - eta w (exp (-ψ x))) * x))
    (hκ : 2 * (t + 1) / (1 - m) ≤ κ) :
    ∃ K : Finset (Fin (N + 1)), Fin.last N ∈ K ∧ (#K : ℝ) ≤ κ ∧ ∃ ker,
      (∀ k a g y, 0 ≤ ker k a g y) ∧ (∀ k a g, ∑ y, ker k a g y = 1) ∧
      ∀ Bad (β : ℝ), (∀ i, (#{w | Bad i w} : ℝ) ≤ β * Fintype.card W) →
      w ^ t / 2 ≤ ∑ c, pr c * succ (Y := fun _ => A) (view ξ h K) ker (J c \ K) Bad
        + β * (Fintype.card H : ℝ) ^ #K := by
  set D : Finset (Fin (N + 1)) → Fin (N + 1) → ℝ :=
    fun K k => defic (Y := fun _ => A) (view ξ h K) k with hD
  have hκ1 : 1 ≤ κ := by
    refine le_trans ?_ hκ
    rw [le_div_iff₀ (by linarith)]
    have : (0:ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  obtain ⟨K, hK, hmax⟩ := exists_max_image
    (univ.filter fun K : Finset (Fin (N + 1)) => Fin.last N ∈ K ∧ (#K : ℝ) ≤ κ)
    (fun K => ∑ c, pr c * ∏ k ∈ J c \ K, exp (-ψ (D K k))) ⟨{Fin.last N}, by simpa using hκ1⟩
  obtain ⟨ker, k0, k1, k2⟩ := majorizing_kernel (Y := fun _ => A) (view ξ h K) ψ hψ (fun _ => hM)
  refine ⟨K, (mem_filter.1 hK).2.1, (mem_filter.1 hK).2.2, ker, k0, k1, fun Bad β hβ => ?_⟩
  rw [← one_mul (β * _), ← h1, sum_mul, ← sum_add_distrib]
  simp only [← mul_add]
  refine le_trans ?_ (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ((k2 (J c \ K) Bad).trans
    (add_le_add le_rfl (list_prob ξ hξ h K Bad β hβ))) (h0 c))
  have fe : ∀ x, 0 ≤ x → min 1 (exp (-ψ x)) = exp (-ψ x) := fun x hx =>
    min_eq_right (exp_le_one_iff.2 (by linarith [hψ0 x hx]))
  have hb := deficiency_locality ξ hξ h
  refine tilt_bound pr h0 h1 (fun c => (range N).filter fun n => idx N n ∈ J c) t (fun c => ?_) N
    (fun x => min 1 (exp (-ψ x))) (fun l => D (Kof N l) (idx N l.length)) w m
    (log (Fintype.card H)) κ _ (fun x => by positivity) (fun x => min_le_left _ _) hw0 hw1
    (fun l => defic_nonneg _ _) (log_pos (by exact_mod_cast Fintype.one_lt_card)) hm0 hm1
    (sum_nonneg fun c _ => mul_nonneg (h0 c) (by positivity))
    (fun x hx => by simp only [fe x hx]; exact hm x hx) hκ (fun l hl => ?_) (fun l hl hk => ?_)
  · refine le_trans (card_le_card_of_injOn (idx N) (fun n hn => (mem_filter.1 hn).2) ?_) (hJ c)
    intro a ha b hb e
    have := mem_range.1 (mem_filter.1 ha).1; have := mem_range.1 (mem_filter.1 hb).1
    have := congrArg Fin.val e
    simp only [idx] at this; omega
  · rw [(hist N D hb id ∅ (Kof N l) l hl.le (fun _ _ => Iff.rfl)).1, (Kof_spec N l hl.le).2.2,
      filter_true_of_mem (fun _ _ => by omega)]
    exact deficiency_sum_concrete ξ hξ h _
  · obtain ⟨s1, -, s3⟩ := Kof_spec N l hl.le
    refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_))
      (hmax (Kof N l) (mem_filter.2 ⟨mem_univ _, s1, s3 ▸ hk⟩))
    rw [(hist N D hb _ (J c) (Kof N l) l hl.le (fun _ _ => Iff.rfl)).2,
      filter_true_of_mem (fun _ _ => by omega), prod_ite_mem, inter_comm, ← sdiff_eq_inter_compl]
    exact congrArg _ (prod_congr rfl fun k _ => fe _ (defic_nonneg _ _))

/-- the side condition holds for ψ = d + 1/e, w = 1/B', m = 1/2 whenever B' ≥ 100 nats
(non-vacuity with η ≠ 0: gives (1/B')^t/2 at κ = 4v). -/
theorem hm_ok (B : ℝ) (hB : 100 ≤ B) (x : ℝ) (hx : 0 ≤ x) :
    eta (1 / B) (exp (-(x + exp (-1))))
      ≤ 1 / 2 / B * ((1 - eta (1 / B) (exp (-(x + exp (-1))))) * x) := by
  have hw : 1 / B ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hB
  have hw0 : 0 < 1 / B := by positivity
  have f0 := exp_pos (-(x + exp (-1)))
  have f1 : exp (-(x + exp (-1))) < 1 := exp_lt_one_iff.2 (by linarith [exp_pos (-1)])
  rw [show 1 / 2 / B = 1 / 2 * (1 / B) by ring]
  by_cases h : x ≤ 3
  · have e1 : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    have e2 : exp (-4) ≤ exp (-(x + exp (-1))) := exp_le_exp.2 (by linarith)
    have e3 : exp (-4) = exp (-1) ^ 4 := by rw [← exp_nat_mul]; norm_num
    have e4 : (1/3:ℝ) ^ 4 ≤ exp (-1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [exp_neg_one_gt_d9]) 4
    rw [eta, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    positivity
  · have : eta (1 / B) (exp (-(x + exp (-1)))) ≤ 1 / B :=
      max_le (by rw [div_le_iff₀ (by linarith)]; nlinarith) hw0.le
    generalize eta _ _ = η at *
    have : 2 ≤ (1 - η) * x := by nlinarith
    nlinarith

/-- non-vacuity: all hypotheses of resample_bound are discharged for every causal prover. -/
example {N : ℕ} (ξ : Fin (N + 1) → W → (Fin (N + 1) → A) → X) (hξ : Causal ξ)
    (h : X → H) [Nontrivial H] (hH : 100 ≤ log (Fintype.card H)) :=
  resample_bound ξ hξ h (Cn := Fin (N + 1)) (fun _ => 1 / (N + 1)) (fun _ => by positivity)
    (by simp; field_simp) (fun c => {c}) 1 (by simp) (fun d => d + exp (-1))
    ((concaveOn_id (convex_Ici 0)).add_const _) (maj_add _) (fun x hx => by positivity)
    (1 / log (Fintype.card H)) (1 / 2) 8 (by positivity)
    (by rw [div_le_one (by linarith)]; linarith) (by norm_num) (by norm_num)
    (hm_ok _ hH) (by norm_num)
example : Causal (p := 2) (W := Bool) (A := ZMod 2) (X := Bool × ZMod 2)
    (fun j w y => (w, if j = 1 then y 0 else 0)) := by unfold Causal; decide

#print axioms resample_bound
#print axioms deficiency_sum_concrete
#print axioms deficiency_locality
#print axioms list_prob
#print axioms hm_ok
#print axioms lazy
end SpotCheckBinding.CausalProverAttack
