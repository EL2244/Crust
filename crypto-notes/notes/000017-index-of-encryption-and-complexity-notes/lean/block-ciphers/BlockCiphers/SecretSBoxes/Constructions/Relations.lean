import BlockCiphers.SecretSBoxes.Notions

/-! A relation between the inputs and the value of a sum of permutations holds always or fails noticeably often. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (SBox)

theorem rl_sum {I M : Type} [Fintype I] [AddCommGroup M] {u : ℕ} (φ : I → V u → M) {i j : I} (ne : j ≠ i) (y : I → V u) :
    ∃ c, ∀ e : E2 u, ∑ k, φ k ((y + pt (i, j) e 0) k) = φ i (y i + e.1) + φ j (y j + e.2) + c := by
  refine ⟨∑ k, if k = i then 0 else if k = j then 0 else φ k (y k), fun e => ?_⟩
  have h (k : I) : φ k ((y + pt (i, j) e 0) k) = (if k = i then φ i (y i + e.1) else 0) + (if k = j then φ j (y j + e.2) else 0) +
      if k = i then 0 else if k = j then 0 else φ k (y k) := by
    show φ k (y k + if k = i then e.1 else if k = j then e.2 else 0) = _
    by_cases a : k = i
    · subst a
      simp only [ite_eq_left, ite_eq_right ne.symm, add_zero]
    · by_cases b : k = j
      · subst b
        simp only [ite_eq_left, ite_eq_right ne, add_zero, zero_add]
      · simp only [ite_eq_right a, ite_eq_right b, add_zero, zero_add]
  have o (i : I) (m : M) : (∑ k, if k = i then m else 0) = m :=
    (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun x _ n => ite_eq_right n).trans (ite_eq_left rfl)
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_add_distrib, o, o]

theorem rl_aff {I : Type} {u : ℕ} {t : V u → F2} (h : ∀ a b, t (a + b) = t a + t b + t 0) (v : I → V u) (T : Finset I) :
    t (∑ i ∈ T, v i) = t 0 + ∑ i ∈ T, (t (v i) + t 0) := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, add_zero]
  | cons a s n ih =>
    rw [Finset.sum_cons, Finset.sum_cons, h, ih]
    exact (show ∀ a b c : F2, a + (b + c) + b = b + (a + b + c) by decide) _ _ _

theorem rl_x {u : ℕ} (a b : V u) : a + (a + b) = b := funext fun _ => (show ∀ a b : F2, a + (a + b) = b by decide) _ _
theorem rl_y {u : ℕ} (a b c : V u) : a + c + b + c = a + b := funext fun _ => (show ∀ a b c : F2, a + c + b + c = a + b by decide) _ _ _

theorem relationStep : RelationStep := fun n u W t s hW ⟨x, hx⟩ => by
  by_cases pl : ∃ j : Fin (n + 2), j ≠ 0 ∧ ∀ y : Rw (n + 2) u, ∃ e : E2 u,
      t (∑ k, W k ((y + pt (0, j) e 0 : Rw (n + 2) u) k)) ≠ ∑ k, s k ((y + pt (0, j) e 0 : Rw (n + 2) u) k)
  · obtain ⟨j, -, h⟩ := pl
    have un := Law.pr_exists_le_card_mul_const (unif (Rw (n + 2) u)) (p := (unif (Rw (n + 2) u)).pr fun x => t (∑ j, W j (x j)) ≠ ∑ j, s j (x j))
      (E := fun (e : E2 u) y => t (∑ k, W k ((y + pt (0, j) e 0 : Rw (n + 2) u) k)) ≠ ∑ k, s k ((y + pt (0, j) e 0 : Rw (n + 2) u) k)) fun e =>
      le_of_eq (congrArg (·.pr fun x => t (∑ j, W j (x j)) ≠ ∑ j, s j (x j)) (law_add_right (pt (0, j) e 0 : Rw (n + 2) u)))
    have lo := le_trans (Law.pr_mono (unif (Rw (n + 2) u)) (E := fun _ => True) fun y _ => h y) un
    have c : Fintype.card (E2 u) = 2 ^ (2 * u) := by rw [two_mul, pow_add]; simp
    have one : ((unif (Rw (n + 2) u)).pr fun _ => True) = 1 := by simp [Law.pr_eq]
    rw [one, c] at lo
    rw [div_le_iff₀ (by exact_mod_cast Nat.two_pow_pos _), mul_comm]
    exact lo
  · have p1 (j : Fin (n + 2)) (hj : j ≠ 0) : ∃ y : Rw (n + 2) u, ∀ e : E2 u,
        t (∑ k, W k ((y + pt (0, j) e 0 : Rw (n + 2) u) k)) = ∑ k, s k ((y + pt (0, j) e 0 : Rw (n + 2) u) k) := by
      by_contra c
      refine pl ⟨j, hj, fun y => ?_⟩
      by_contra d
      refine c ⟨y, fun e => ?_⟩
      by_contra f
      exact d ⟨e, f⟩
    have p2 (j : Fin (n + 2)) (hj : j ≠ 0) : ∃ c d, ∀ a b, t (W 0 a + W j b + c) = s 0 a + s j b + d := by
      obtain ⟨y, h⟩ := p1 j hj
      obtain ⟨c, hc⟩ := rl_sum W hj y
      obtain ⟨d, hd⟩ := rl_sum s hj y
      refine ⟨c, d, fun a b => ?_⟩
      have q := h (y 0 + a, y j + b)
      rw [hc, hd] at q
      simpa only [rl_x] using q
    have n1 : (Fin.last (n + 1)) ≠ 0 := fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero n)
    have af (a b : V u) : t (a + b) = t a + t b + t 0 := by
      obtain ⟨c, d, h⟩ := p2 _ n1
      choose f hf using Finite.injective_iff_surjective.1 (hW 0)
      choose g hg using Finite.injective_iff_surjective.1 (hW (Fin.last (n + 1)))
      have q (a b : V u) : t (a + b) = s 0 (f (a + c)) + s (Fin.last (n + 1)) (g b) + d := by rw [← h, hf, hg, rl_y]
      have q1 := q a 0
      have q2 := q 0 b
      have q3 := q 0 0
      rw [add_zero] at q1 q3
      rw [zero_add b] at q2
      rw [q, q1, q2, q3]
      exact (show ∀ a b c d e : F2, a + b + e = a + d + e + (c + b + e) + (c + d + e) by decide) _ _ _ _ _
    have cs (j : Fin (n + 2)) (a b : V u) : t (W j a) + t 0 + s j a = t (W j b) + t 0 + s j b := by
      by_cases hj : j = 0
      · subst hj
        obtain ⟨c, d, h⟩ := p2 _ n1
        have q1 := h a 0
        have q2 := h b 0
        rw [af, af] at q1 q2
        exact (show ∀ a b c d e f g h i : F2, a + b + c + d + c = e + f + g → h + b + c + d + c = i + f + g → a + c + e = h + c + i by decide) _ _ _ _ _ _ _ _ _ q1 q2
      · obtain ⟨c, d, h⟩ := p2 _ hj
        have q1 := h 0 a
        have q2 := h 0 b
        rw [af, af] at q1 q2
        exact (show ∀ a b c d e f g h i : F2, b + a + c + d + c = f + e + g → b + h + c + d + c = f + i + g → a + c + e = h + c + i by decide) _ _ _ _ _ _ _ _ _ q1 q2
    obtain ⟨y, h⟩ := p1 _ n1
    have h0 := h 0
    generalize (y + pt (0, Fin.last (n + 1)) (0 : E2 u) 0 : Rw (n + 2) u) = z at h0
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => cs j (x j) (z j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib (g := fun j => s j (z j))] at e
    rw [rl_aff af] at hx h0
    exact absurd ((show ∀ a b c d k : F2, a + b = c + d → k + c = d → k + a = b by decide) _ _ _ _ _ e h0) hx

end BlockCiphers.SecretSBoxes
