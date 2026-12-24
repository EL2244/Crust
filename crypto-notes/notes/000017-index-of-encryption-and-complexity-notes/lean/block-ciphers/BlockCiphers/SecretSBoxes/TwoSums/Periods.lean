import BlockCiphers.SecretSBoxes.Notions

/-! For a function of two sums, the hidden bits describe the periods of the outer function. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)

variable {u : ℕ}
theorem pe_one {I : Type} [Fintype I] (W : I → V u → V u) (i₀ : I) (h : Function.Injective (W i₀)) :
    (law fun q : I → V u => ∑ i, W i (q i)) = unif (V u) := by
  have b : Function.Bijective fun q : I → V u => Function.update q i₀ (∑ i, W i (q i)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun q q' e => ?_, rfl⟩
    have o (i : I) (ne : i ≠ i₀) : q i = q' i := by
      have x : Function.update q i₀ (∑ i, W i (q i)) i = Function.update q' i₀ (∑ i, W i (q' i)) i := congrFun e i
      rwa [Function.update_of_ne ne, Function.update_of_ne ne] at x
    have x : Function.update q i₀ (∑ i, W i (q i)) i₀ = Function.update q' i₀ (∑ i, W i (q' i)) i₀ := congrFun e i₀
    rw [Function.update_self, Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ (fun i => W i (q' i)) (Finset.mem_univ i₀),
      Finset.sum_congr rfl fun i hi => congrArg (W i) (o i (Finset.mem_erase.1 hi).1)] at x
    funext i
    by_cases ne : i = i₀
    · rw [ne]; exact h (add_right_cancel x)
    · exact o i ne
  refine Eq.trans (law_congr fun q => ?_) ((law_comp (law_bijective b) fun q => q i₀).trans (law_apply (K := fun _ : I => V u) i₀))
  exact (Function.update_self (β := fun _ : I => V u) _ _ _).symm
theorem pe_two {I I' : Type} [Fintype I] [Fintype I'] (W : I ⊕ I' → V u → V u) (i₀ : I) (i₁ : I') (h : Function.Injective (W (.inl i₀))) (h' : Function.Injective (W (.inr i₁))) :
    (law fun p : I ⊕ I' → V u => ((∑ i, W (.inl i) (p (.inl i)), ∑ i, W (.inr i) (p (.inr i))) : E2 u)) = unif (E2 u) :=
  (law_equiv (Equiv.sumArrowEquivProdArrow I I' (V u)) fun q => ((∑ i, W (.inl i) (q.1 i), ∑ i, W (.inr i) (q.2 i)) : E2 u)).trans
    (law_pair_unif (pe_one (fun i => W (.inl i)) i₀ h) fun _ => pe_one (fun i => W (.inr i)) i₁ h')
theorem pe_sum {m : ℕ} (f g : Fin (m + 1) → V u) (j : Fin m) (h : ∀ i : Fin m, i ≠ j → f i.succ = g i.succ) :
    ∑ i, g i = ∑ i, f i + (f 0 + f j.succ + (g 0 + g j.succ)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ (fun i : Fin m => f i.succ) (Finset.mem_univ j),
    Finset.sum_congr rfl fun i hi => (h i (Finset.mem_erase.1 hi).1).symm]
  exact funext fun t => (show ∀ a b c d s : F2, c + (d + s) = a + (b + s) + (a + b + (c + d)) by decide) _ _ _ _ _
theorem pe_abs {A Y : Type} [Finite A] [Nonempty A] {φ : A → E2 u} (h : law φ = unif _) {f f' : A → Y} (G G' : V u → V u → Y)
    (e : ∀ p, f p = G (φ p).1 (φ p).2) (e' : ∀ p, f' p = G' (φ p).1 (φ p).2) :
    ((if ∀ p, f p = f' p then (0 : F2) else 1) = 0 ↔ ∀ a a', G' a a' = G a a') ∧
    ((if ∀ p, f p = f' p then (0 : F2) else 1) = 1 → 1 / ((2 ^ (2 * u) : ℕ) : ℝ) ≤ (unif A).pr fun p => f p ≠ f' p) := by
  have cv : Fintype.card (V u) = 2 ^ u := by simp
  have c2u : Fintype.card (E2 u) = 2 ^ (2 * u) := by rw [Fintype.card_prod, cv, two_mul, pow_add]
  have gp (a a' : V u) (ne : G' a a' ≠ G a a') : 1 / ((2 ^ (2 * u) : ℕ) : ℝ) ≤ (unif A).pr fun p => f p ≠ f' p := by
    rw [← c2u, ← pr_eq_of_unif h (a, a')]
    refine Law.pr_mono _ fun p hp x => ne ?_
    rw [e, e', hp] at x
    exact x.symm
  by_cases c : ∀ p, f p = f' p
  · rw [ite_eq_left c]
    refine ⟨⟨fun _ a a' => ?_, fun _ => rfl⟩, fun x => absurd x (by decide)⟩
    by_contra ne
    have z := (gp a a' ne).trans (Law.pr_mono (unif A) (E' := fun _ => False) fun p hp => hp (c p))
    have o : (unif A).pr (fun _ => False) = 0 := by simp [Law.pr_eq]
    have q : (0 : ℝ) < 1 / ((2 ^ (2 * u) : ℕ) : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.two_pow_pos _))
    linarith
  · rw [ite_eq_right c]
    refine ⟨⟨fun x => absurd x (by decide), fun x => absurd (fun p => by rw [e, e', x]) c⟩, fun _ => ?_⟩
    by_contra no
    refine c fun p => ?_
    rw [e, e']
    by_contra ne
    exact no (gp _ _ fun x => ne x.symm)
theorem pe_c (a b : ℕ) : ∃ c, c < 3 ∧ c ≠ a ∧ c ≠ b := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ b
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ a ∧ 1 ≠ b
  · exact ⟨1, by omega, h1⟩
  exact ⟨2, by omega, by omega⟩
theorem pe_off {I : Type} {π : I × I} (e : E2 u) (p : I → V u) {i : I} (h : i ≠ π.1) (h' : i ≠ π.2) : pt π e p i = p i := by
  unfold pt; rw [ite_eq_right h, ite_eq_right h']
theorem pe_p1 {I : Type} (a b : I) (e : E2 u) (p : I → V u) : pt (a, b) e p a = e.1 := ite_eq_left rfl
theorem pe_p2 {I : Type} {a b : I} (h : b ≠ a) (e : E2 u) (p : I → V u) : pt (a, b) e p b = e.2 := (ite_eq_right h).trans (ite_eq_left rfl)

section
variable {Ky X T Λ : Type} {n n' w : ℕ} {D : TwoSums Ky X T Λ n n' u w} (inj : D.Inj)
include inj
theorem pe_uni (k : Ky) (l : Λ) (π : I2 n n' × I2 n n') (e : E2 u) : (law fun p => ((D.a k l (pt π e p), D.a' k l (pt π e p)) : E2 u)) = unif (E2 u) := by
  obtain ⟨c, h, h1, h2⟩ := pe_c (π.1.elim Fin.val Fin.val) (π.2.elim Fin.val Fin.val)
  have o (i : I2 n n') (x : i.elim Fin.val Fin.val = c) : Function.Injective fun v => D.W k l i (pt π e (fun _ => v) i) := fun v v' y => by
    have n1 : i ≠ π.1 := fun z => h1 (by rw [← z, x])
    have n2 : i ≠ π.2 := fun z => h2 (by rw [← z, x])
    have y' := inj k l i (by omega) y
    rwa [pe_off _ _ n1 n2, pe_off _ _ n1 n2] at y'
  exact pe_two (fun i v => D.W k l i (pt π e (fun _ => v) i)) ⟨c, by omega⟩ ⟨c, by omega⟩ (o _ rfl) (o _ rfl)
theorem pe_left (k : Ky) (l : Λ) (i : Fin (n + 2)) (e e' : E2 u) :
    (D.fam.c k ((l, .inl i), e, e') = 0 ↔ ∀ a a', D.g k l (a + D.δ k l (.inl 0) (.inl i.succ) e e') a' = D.g k l a a') ∧
    (D.fam.c k ((l, .inl i), e, e') = 1 → 1 / ((2 ^ (2 * u) : ℕ) : ℝ) ≤ (unif (I2 n n' → V u)).pr fun p => D.fam.at k (l, .inl i) e p ≠ D.fam.at k (l, .inl i) e' p) := by
  refine pe_abs (pe_uni inj k l (.inl 0, .inl i.succ) e) (D.g k l) (fun a a' => D.g k l (a + D.δ k l (.inl 0) (.inl i.succ) e e') a') (fun p => rfl) fun p => ?_
  have ne : (Sum.inl i.succ : I2 n n') ≠ .inl 0 := fun x => Fin.succ_ne_zero _ (Sum.inl.inj x)
  have s := pe_sum (fun j => D.W k l (.inl j) (pt (.inl 0, .inl i.succ) e p (.inl j))) (fun j => D.W k l (.inl j) (pt (.inl 0, .inl i.succ) e' p (.inl j))) i fun j hj => by
    have n1 : (Sum.inl j.succ : I2 n n') ≠ .inl 0 := fun x => Fin.succ_ne_zero _ (Sum.inl.inj x)
    have n2 : (Sum.inl j.succ : I2 n n') ≠ .inl i.succ := fun x => hj (Fin.succ_inj.1 (Sum.inl.inj x))
    exact congrArg _ ((pe_off (π := (.inl 0, .inl i.succ)) e p n1 n2).trans (pe_off (π := (.inl 0, .inl i.succ)) e' p n1 n2).symm)
  simp only [pe_p1, pe_p2 ne] at s
  have t : D.a' k l (pt (.inl 0, .inl i.succ) e' p) = D.a' k l (pt (.inl 0, .inl i.succ) e p) := Finset.sum_congr rfl fun j _ =>
    congrArg _ ((pe_off (π := (.inl 0, .inl i.succ)) e' p Sum.inr_ne_inl Sum.inr_ne_inl).trans (pe_off (π := (.inl 0, .inl i.succ)) e p Sum.inr_ne_inl Sum.inr_ne_inl).symm)
  exact congr (congrArg (D.g k l) s) t
theorem pe_right (k : Ky) (l : Λ) (i : Fin (n' + 2)) (e e' : E2 u) :
    (D.fam.c k ((l, .inr i), e, e') = 0 ↔ ∀ a a', D.g k l a (a' + D.δ k l (.inr 0) (.inr i.succ) e e') = D.g k l a a') ∧
    (D.fam.c k ((l, .inr i), e, e') = 1 → 1 / ((2 ^ (2 * u) : ℕ) : ℝ) ≤ (unif (I2 n n' → V u)).pr fun p => D.fam.at k (l, .inr i) e p ≠ D.fam.at k (l, .inr i) e' p) := by
  refine pe_abs (pe_uni inj k l (.inr 0, .inr i.succ) e) (D.g k l) (fun a a' => D.g k l a (a' + D.δ k l (.inr 0) (.inr i.succ) e e')) (fun p => rfl) fun p => ?_
  have ne : (Sum.inr i.succ : I2 n n') ≠ .inr 0 := fun x => Fin.succ_ne_zero _ (Sum.inr.inj x)
  have s := pe_sum (fun j => D.W k l (.inr j) (pt (.inr 0, .inr i.succ) e p (.inr j))) (fun j => D.W k l (.inr j) (pt (.inr 0, .inr i.succ) e' p (.inr j))) i fun j hj => by
    have n1 : (Sum.inr j.succ : I2 n n') ≠ .inr 0 := fun x => Fin.succ_ne_zero _ (Sum.inr.inj x)
    have n2 : (Sum.inr j.succ : I2 n n') ≠ .inr i.succ := fun x => hj (Fin.succ_inj.1 (Sum.inr.inj x))
    exact congrArg _ ((pe_off (π := (.inr 0, .inr i.succ)) e p n1 n2).trans (pe_off (π := (.inr 0, .inr i.succ)) e' p n1 n2).symm)
  simp only [pe_p1, pe_p2 ne] at s
  have t : D.a k l (pt (.inr 0, .inr i.succ) e' p) = D.a k l (pt (.inr 0, .inr i.succ) e p) := Finset.sum_congr rfl fun j _ =>
    congrArg _ ((pe_off (π := (.inr 0, .inr i.succ)) e' p Sum.inl_ne_inr Sum.inl_ne_inr).trans (pe_off (π := (.inr 0, .inr i.succ)) e p Sum.inl_ne_inr Sum.inl_ne_inr).symm)
  exact congr (congrArg (D.g k l) t) s
end

theorem periodsStep : PeriodsStep := fun Ky X T Λ n n' u w D inj =>
  ⟨fun k l => pe_two (D.W k l) 0 0 (inj k l _ (show (0 : ℕ) < 3 by omega)) (inj k l _ (show (0 : ℕ) < 3 by omega)),
   fun k l i e e' => (pe_left inj k l i e e').1, fun k l i e e' => (pe_right inj k l i e e').1, fun k ι => by
    obtain ⟨⟨l, i | i⟩, e, e'⟩ := ι
    · exact (pe_left inj k l i e e').2
    · exact (pe_right inj k l i e e').2⟩

end BlockCiphers.SecretSBoxes
