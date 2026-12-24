import Mathlib
open Finset Classical
namespace UniqueDecodeCount
variable {K : Type} [Field K]
section
open Polynomial
def Deg (d : ℕ) (f : K → K) : Prop := ∃ P : K[X], P.natDegree ≤ d ∧ ∀ x, P.eval x = f x
theorem Deg.const (c : K) {d} : Deg d fun _ => c := ⟨C c, by simp, by simp⟩
theorem Deg.id : Deg 1 fun x : K => x := ⟨X, by simp, by simp⟩
theorem Deg.le {d e} {f : K → K} (h : Deg d f) (l : d ≤ e) : Deg e f := let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem Deg.add {d} {f g : K → K} : Deg d f → Deg d g → Deg d fun x => f x + g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P + Q, (natDegree_add_le _ _).trans (max_le a c), by simp [b, e]⟩
theorem Deg.sub {d} {f g : K → K} : Deg d f → Deg d g → Deg d fun x => f x - g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P - Q, (natDegree_sub_le _ _).trans (max_le a c), by simp [b, e]⟩
theorem Deg.mul {d e} {f g : K → K} : Deg d f → Deg e g → Deg (d + e) fun x => f x * g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P * Q, natDegree_mul_le.trans (add_le_add a c), by simp [b, e]⟩
theorem Deg.cmul {d} (c : K) {f : K → K} (h : Deg d f) : Deg d fun x => c * f x := by simpa using (Deg.const c (d := 0)).mul h
theorem Deg.mulc {d} (c : K) {f : K → K} (h : Deg d f) : Deg d fun x => f x * c := h.mul (Deg.const c (d := 0))
theorem Deg.pow (n : ℕ) : Deg n fun x : K => x ^ n := ⟨X ^ n, by simp, by simp⟩
theorem Deg.sum {ι : Type} {d} (s : Finset ι) {f : ι → K → K} (h : ∀ i ∈ s, Deg d (f i)) : Deg d fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const 0
  | insert a s n ih => simpa [sum_insert n] using (h a (by simp)).add (ih fun i m => h i (by simp [m]))
theorem Deg.lin (a b : K) : Deg 1 fun x => a + x * b := (Deg.const a).add (Deg.id.mulc b)
end
variable [Fintype K]
theorem Deg.zero {ι : Type} {d} {f : K → K} (h : Deg d f) {x : ι → K} {s : Finset ι} (inj : Function.Injective x) (c : d < #s) (z : ∀ i ∈ s, f (x i) = 0) (y) : f y = 0 := by
  obtain ⟨P, a, b⟩ := h
  rw [← b, Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (s.image x) (by simpa [b] using z) (by rw [card_image_of_injective _ inj]; omega), Polynomial.eval_zero]
theorem coef_zero {N} (h : N ≤ Fintype.card K) {c : Fin N → K} (z : ∀ x : K, ∑ i, c i * x ^ (i : ℕ) = 0) (i) : c i = 0 := by
  have := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (∑ i : Fin N, Polynomial.monomial i (c i)) univ (by simpa [Polynomial.eval_finsetSum] using z)
    (lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := N - 1) _ _ fun j _ => (Polynomial.natDegree_monomial_le _).trans (by omega)) (by have := i.2; rw [card_univ]; omega))
  simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · i) this
def bi {a b : ℕ} (c : Fin a × Fin b → K) (x z : K) : K := ∑ p, c p * (x ^ (p.1 : ℕ) * z ^ (p.2 : ℕ))
theorem bi_x {a b} (c : Fin a × Fin b → K) (z) : Deg (a - 1) fun x => bi c x z := Deg.sum _ fun p _ => Deg.cmul _ (((Deg.pow _).le (by omega)).mulc _)
theorem bi_z {a b} (c : Fin a × Fin b → K) (x) : Deg (b - 1) fun z => bi c x z := Deg.sum _ fun p _ => Deg.cmul _ (Deg.cmul _ ((Deg.pow _).le (by omega)))
theorem bi_zero {a b} (ha : a ≤ Fintype.card K) (hb : b ≤ Fintype.card K) {c : Fin a × Fin b → K} (h : ∀ x z, bi c x z = 0) (p) : c p = 0 :=
  coef_zero hb (c := fun j => c (p.1, j)) (fun z => coef_zero ha (c := fun i => ∑ j, c (i, j) * z ^ (j : ℕ)) (fun x => by
    rw [← h x z, bi, Fintype.sum_prod_type]; simp only [sum_mul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) p.1) p.2
theorem dbl {α β : Type} (A : Finset α) (B : Finset β) (r : α → β → Prop) [∀ a b, Decidable (r a b)] : ∑ a ∈ A, #{b ∈ B | r a b} = ∑ b ∈ B, #{a ∈ A | r a b} := by
  simp only [card_filter]; exact sum_comm
/-- numbers: locator degrees (e, t), light threshold θ, s light points, G close points -/
def udOK (n k a G e t θ s : ℕ) : Prop := 0 < k ∧ n * (t + 2) < (e + 1) * (t + 1) + (k + e) * (t + 2) ∧ k + e ≤ a ∧ a ≤ n ∧ e + 3 * θ + k ≤ n ∧ t + 2 ≤ n ∧
  (∀ H, H * (θ + 1) ≤ (n - e) * t → H + s ≤ G + 1) ∧ 2 ≤ s ∧ (n - a) * s < (a - k + 1) * (s - 1)
theorem ud_row {n k a G e t θ s : ℕ} (o : udOK n k a G e t θ s) {x u v : Fin n → K} (inj : Function.Injective x) (S : Finset K) (hS : G < #S) (P : K → K → K)
    (hP : ∀ z ∈ S, Deg (k - 1) (P z) ∧ a ≤ #{i | P z (x i) = u i + z * v i}) :
    ∃ Q R : K → K, ∀ z p, Deg (k - 1) p → a ≤ #{i | p (x i) = u i + z * v i} → ∀ y, p y = Q y + z * R y := by
  obtain ⟨k0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := o
  have q : n ≤ Fintype.card K := by simpa using Fintype.card_le_of_injective x inj
  obtain ⟨c, hc, j0, n0⟩ := Fintype.not_linearIndependent_iff.mp fun h : LinearIndependent K fun (p : Fin (e + 1) × Fin (t + 1) ⊕ Fin (k + e) × Fin (t + 2))
      (y : Fin n × Fin (t + 2)) => p.elim (fun p => x y.1 ^ (p.1 : ℕ) * x (y.2.castLE o5) ^ (p.2 : ℕ) * (u y.1 + x (y.2.castLE o5) * v y.1))
        fun p => x y.1 ^ (p.1 : ℕ) * x (y.2.castLE o5) ^ (p.2 : ℕ) => by
    have := h.fintype_card_le_finrank; simp at this; omega
  let A := bi fun p => c (.inl p)
  let B := bi fun p => c (.inr p)
  have AB : ∀ i z, A (x i) z * (u i + z * v i) + B (x i) z = 0 := fun i => (((bi_z _ _).mul (Deg.lin _ _)).add (bi_z (fun p => c (.inr p)) (x i))).zero (s := univ)
    (inj.comp (Fin.castLE_injective o5)) (by simp) fun j _ => by simpa [A, B, bi, sum_mul, mul_assoc] using congrFun hc (i, j)
  let X1 : Finset (Fin n) := {i | ∀ z, A (x i) z = 0}
  have x1 : #X1 ≤ e := by
    by_contra h
    have a0 : ∀ y z, A y z = 0 := fun y z => (bi_x _ z).zero inj (s := X1) (not_le.mp h) (fun i m => (mem_filter.mp m).2 z) y
    have b0 : ∀ y z, B y z = 0 := fun y z => (bi_x _ z).zero (s := univ) inj (by simp; omega) (fun i _ => by simpa [a0] using AB i z) y
    exact n0 (by cases j0; exacts [bi_zero (by omega) (by omega) a0 _, bi_zero (by omega) (by omega) b0 _])
  obtain ⟨X0, sX, -, cX⟩ := exists_subsuperset_card_eq (subset_univ X1) x1 (by rw [card_fin]; omega)
  have x0 := cX.le
  have loc : ∀ z ∈ S, ∀ i, A (x i) z ≠ 0 → P z (x i) = u i + z * v i := fun z m i h => mul_left_cancel₀ h (by
    have := ((((bi_x (fun p => c (.inl p)) z).mul (hP z m).1).le (e := k + e - 1) (by omega)).add (bi_x (fun p => c (.inr p)) z)).zero inj
      (lt_of_lt_of_le (by omega) (hP z m).2) (fun j l => by rw [(mem_filter.mp l).2]; exact AB j z) (x i)
    linear_combination this - AB i z)
  obtain ⟨L, sL, cL⟩ : ∃ L ⊆ {z ∈ S | #{i ∈ X0ᶜ | A (x i) z = 0} ≤ θ}, #L = s := exists_subset_card_eq (by
    have h1 := card_filter_add_card_filter_not (s := S) fun z => #{i ∈ X0ᶜ | A (x i) z = 0} ≤ θ
    have h2 : #{z ∈ S | ¬ #{i ∈ X0ᶜ | A (x i) z = 0} ≤ θ} * (θ + 1) ≤ (n - e) * t := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun z m => not_le.mp (mem_filter.mp m).2).trans ((dbl _ _ _).le.trans ((sum_le_card_nsmul _ _ t fun i m => ?_).trans ?_))
      · by_contra h
        exact mem_compl.mp m (sX <| mem_filter.mpr ⟨mem_univ _, (bi_z _ _).zero Function.injective_id (not_le.mp h) fun z l => (mem_filter.mp l).2⟩)
      · rw [smul_eq_mul, card_compl, Fintype.card_fin, cX]
    have := o6 _ h2; omega)
  obtain ⟨z1, m1, z2, m2, ne⟩ := one_lt_card.mp (cL ▸ o7)
  have s1 := mem_filter.mp (sL m1); have s2 := mem_filter.mp (sL m2)
  have d := sub_ne_zero.mpr ne
  let R := fun y => (P z1 y - P z2 y) * (z1 - z2)⁻¹
  have dR : Deg (k - 1) R := ((hP _ s1.1).1.sub (hP _ s2.1).1).mulc _
  have dl : ∀ z p, Deg (k - 1) p → Deg (k - 1) fun y => p y - (P z1 y - z1 * R y + z * R y) := fun z p h => h.sub (((hP _ s1.1).1.sub (dR.cmul _)).add (dR.cmul _))
  have on : ∀ z ∈ L, ∀ y, P z y - (P z1 y - z1 * R y + z * R y) = 0 := fun z m => by
    have s3 := mem_filter.mp (sL m)
    refine (dl z _ (hP _ s3.1).1).zero inj (s := (X0 ∪ ({i ∈ X0ᶜ | A (x i) z1 = 0} ∪ ({i ∈ X0ᶜ | A (x i) z2 = 0} ∪ {i ∈ X0ᶜ | A (x i) z = 0})))ᶜ) ?_ fun i h => ?_
    · have := (card_union_le X0 _).trans (add_le_add x0 ((card_union_le _ _).trans (add_le_add s1.2 ((card_union_le _ _).trans (add_le_add s2.2 s3.2)))))
      rw [card_compl, Fintype.card_fin]; omega
    · simp only [mem_compl, mem_union, mem_filter, not_or, not_and] at h
      simp only [R, loc _ s1.1 i (h.2.1 h.1), loc _ s2.1 i (h.2.2.1 h.1), loc _ s3.1 i (h.2.2.2 h.1)]; field_simp; ring
  let N : Finset (Fin n) := {i | ¬ (P z1 (x i) - z1 * R (x i) = u i ∧ R (x i) = v i)}
  have hN : #N * (s - 1) ≤ (n - a) * s := by
    rw [← smul_eq_mul, mul_comm, ← cL, ← smul_eq_mul]
    refine (card_nsmul_le_sum _ (fun i => #{z ∈ L | ¬ P z (x i) = u i + z * v i}) _ fun i m => ?_).trans ((dbl N L fun i z => ¬ P z (x i) = u i + z * v i).le.trans (sum_le_card_nsmul _ _ _ fun z m => ?_))
    · have := card_filter_add_card_filter_not (s := L) fun z => P z (x i) = u i + z * v i
      have : #{z ∈ L | P z (x i) = u i + z * v i} ≤ 1 := card_le_one.mpr fun a ha b hb => by
        by_contra w
        have ea := on a (mem_filter.mp ha).1 (x i); have eb := on b (mem_filter.mp hb).1 (x i)
        rw [(mem_filter.mp ha).2] at ea; rw [(mem_filter.mp hb).2] at eb
        have : R (x i) = v i := mul_left_cancel₀ (sub_ne_zero.mpr w) (by linear_combination eb - ea)
        exact (mem_filter.mp m).2 ⟨by linear_combination -ea - a * this, this⟩
      omega
    · have := card_filter_add_card_filter_not (s := univ) fun i => P z (x i) = u i + z * v i
      have h2 := (hP z (mem_filter.mp (sL m)).1).2
      rw [card_fin] at this
      exact (card_le_card (t := {i | ¬ P z (x i) = u i + z * v i}) fun i h => by simpa using (mem_filter.mp h).2).trans (by omega)
  have := lt_of_mul_lt_mul_right (hN.trans_lt o8) (Nat.zero_le _)
  refine ⟨fun y => P z1 y - z1 * R y, R, fun z p hp ag y => sub_eq_zero.mp ((dl z p hp).zero inj (s := ({i | p (x i) = u i + z * v i} : Finset _) \ N) ?_ (fun i h => ?_) y)⟩
  · have := le_card_sdiff N {i | p (x i) = u i + z * v i}; omega
  · simp only [N, mem_sdiff, mem_filter, mem_univ, true_and, not_not] at h
    rw [h.1, h.2.1, h.2.2, sub_self]

theorem udOK_closed {n k a : ℕ} (k2 : 2 ≤ k) (kn : k < n) (h2 : n + k ≤ 2 * a) (ha : a ≤ n) :
    ∃ e t θ s, udOK n k a (3 * n / (2 * a - n - k + 1)) e t θ s := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d, rfl⟩ : ∃ d, a = b + k + d := ⟨a - b - k, by omega⟩
  rw [show 2 * (b + k + d) - (b + k + d + b) - k + 1 = d + 1 by omega]
  have u1 := Nat.div_mul_le_self b (d + 1)
  have u2 := Nat.lt_div_mul_add (a := b) (show 0 < d + 1 by omega)
  have u3 := Nat.div_le_self b (d + 1)
  generalize b / (d + 1) = u at *
  refine ⟨b + d, u, b / 3, u + 2, by omega, by nlinarith, by omega, by omega, by omega, by omega, fun H hH => ?_,
    by omega, ?_⟩
  · have t : b ≤ 3 * (b / 3 + 1) := by omega
    rw [show b + k + d + b - (b + d) = b + k by omega] at hH
    have : H * (d + 1) ≤ 3 * (b + k) := by
      rcases Nat.eq_zero_or_pos u with rfl | u0
      · simp at hH; simp [hH]
      · refine Nat.le_of_mul_le_mul_right ?_ u0
        have := Nat.mul_le_mul_left H (u1.trans t)
        nlinarith
    have : H + u + 1 ≤ 3 * (b + k + d + b) / (d + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), add_mul, add_mul]; omega
    omega
  · rw [show b + k + d + b - (b + k + d) = b by omega, show b + k + d - k + 1 = b + d + 1 by omega,
      show u + 2 - 1 = u + 1 by omega]
    nlinarith
end UniqueDecodeCount
