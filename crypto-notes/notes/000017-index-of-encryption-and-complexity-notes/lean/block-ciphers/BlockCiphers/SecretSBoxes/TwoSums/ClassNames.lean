import BlockCiphers.SecretSBoxes.Notions

/-! Canonical names for classes of words. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)

section
variable {u : ℕ} (pk : (V u → F2) × (V u → V u) → V u)
def rc_st (r : V u → F2) : V u := pk (fun v => r v + 1, fun v => v)
def rc_nm : (n : ℕ) → (Fin n → E2 u → V u → F2) × V u × (Fin n → V u) → V u
  | 0, x => x.2.1
  | n + 1, x => rc_st pk (x.1 (Fin.last n) (rc_nm n (fun i => x.1 i.castSucc, x.2.1, fun i => x.2.2 i.castSucc), x.2.2 (Fin.last n)))

theorem rc_circ {g : ℕ} (h : HasCirc pk g) : ∀ n, HasCirc (rc_nm pk n) (n * (g + 2 ^ u + 2 ^ u * 2 ^ u * (2 * u + 2 * 2 ^ u)))
  | 0 => (IsProj.hasCirc (f := fun x : (Fin 0 → E2 u → V u → F2) × V u × (Fin 0 → V u) => x.2.1) (by fun_prop)).congr fun _ => rfl
  | n + 1 => by
    have c : Fintype.card (V u) = 2 ^ u := by simp
    have a := HasCirc.pi_const (δ := fun _ : V u => F2) (f := fun (r : V u → F2) v => r v + 1) fun v =>
      IsProj.op (· + ·) (IsProj.apply (δ := fun _ : V u => F2) v) (IsProj.const 1)
    have st : HasCirc (rc_st pk) (g + 2 ^ u) :=
      (h.comp (a.prodMk ((IsProj.const (fun v : V u => v)).hasCirc (s := 0)))).mono (by rw [c]; omega)
    have pj : IsProj fun x : (Fin (n + 1) → E2 u → V u → F2) × V u × (Fin (n + 1) → V u) =>
      ((fun i => x.1 i.castSucc, x.2.1, fun i => x.2.2 i.castSucc) : (Fin n → E2 u → V u → F2) × V u × (Fin n → V u)) := by fun_prop
    have b := ((rc_circ h n).comp_proj pj).prodMk (IsProj.hasCirc (s := 0)
      (f := fun x : (Fin (n + 1) → E2 u → V u → F2) × V u × (Fin (n + 1) → V u) => x.2.2 (Fin.last n)) (by fun_prop))
    have d := HasCirc.lookup (IsProj.hasCirc (s := 0)
      (f := fun x : (Fin (n + 1) → E2 u → V u → F2) × V u × (Fin (n + 1) → V u) => x.1 (Fin.last n)) (by fun_prop)) b
    have l1 : len (E2 u) = 2 * u := by simp; omega
    have l2 : len (V u → F2) = 2 ^ u := by simp
    rw [l1, l2, Fintype.card_prod, c] at d
    refine ((st.comp d).congr fun _ => rfl).mono ?_
    rw [Nat.add_mul n 1]; omega

variable {pk} (hp : ∀ t o, (∃ i, t i = 1) → ∃ i, t i = 1 ∧ pk (t, o) = o i) {P : V u → Prop} (P0 : P 0) (Pa : ∀ a b, P a → P b → P (a + b))
  {W₀ : V u → V u} (hW : Function.Injective W₀)
theorem rc_f (a : F2) : a + 1 = 1 ↔ a = 0 := by decide +revert
theorem rc_g (a b : F2) : (a = 0 ↔ b = 0) → a = b := by decide +revert
include hp P0 Pa hW
theorem rc_inv : ∀ (n : ℕ) (W : Fin n → V u → V u) (c : Fin n → E2 u → V u → F2),
    (∀ i e v, c i e v = 0 ↔ P (W₀ e.1 + W i e.2 + (W₀ v + W i 0))) → ∀ p₀ p, P (W₀ (rc_nm pk n (c, p₀, p)) + ∑ i, W i 0 + (W₀ p₀ + ∑ i, W i (p i)))
  | 0, W, c, _, p₀, p => by
    have e : W₀ (rc_nm pk 0 (c, p₀, p)) + ∑ i, W i 0 + (W₀ p₀ + ∑ i, W i (p i)) = 0 := by
      rw [Fin.sum_univ_zero, Fin.sum_univ_zero]
      exact funext fun t => (show ∀ a : F2, a + 0 + (a + 0) = 0 by decide) _
    rw [e]; exact P0
  | n + 1, W, c, h, p₀, p => by
    have ih := rc_inv n (fun i => W i.castSucc) (fun i => c i.castSucc) (fun i => h _) p₀ fun i => p i.castSucc
    have sj : Function.Surjective W₀ := ((Fintype.bijective_iff_injective_and_card W₀).2 ⟨hW, rfl⟩).2
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    show P (W₀ (pk (fun v => c (Fin.last n) (rc_nm pk n (fun i => c i.castSucc, p₀, fun i => p i.castSucc), p (Fin.last n)) v + 1, fun v => v)) + _ + _)
    generalize rc_nm pk n (fun i => c i.castSucc, p₀, fun i => p i.castSucc) = x at ih ⊢
    obtain ⟨v, hv⟩ := sj (W₀ x + W (Fin.last n) (p (Fin.last n)) + W (Fin.last n) 0)
    obtain ⟨y, h1, h2⟩ := hp (fun v => c (Fin.last n) (x, p (Fin.last n)) v + 1) (fun v => v) ⟨v, (rc_f _).2 ((h _ _ _).2 (by
      have e : W₀ x + W (Fin.last n) (p (Fin.last n)) + (W₀ v + W (Fin.last n) 0) = 0 := by
        rw [hv]; exact funext fun t => (show ∀ a b : F2, a + (a + b + b) = 0 by decide) _ _
      show P (W₀ x + W (Fin.last n) (p (Fin.last n)) + (W₀ v + W (Fin.last n) 0))
      rw [e]; exact P0))⟩
    rw [h2]
    refine (congrArg P (funext fun t => ?_)).mp (Pa _ _ ih ((h _ _ _).1 ((rc_f _).1 h1)))
    exact (show ∀ x s p q l y z : F2, x + s + (p + q) + (x + l + (y + z)) = y + (s + z) + (p + (q + l)) by decide) _ _ _ _ _ _ _

theorem rc_iff {n : ℕ} {W : Fin (n + 1) → V u → V u} {c : Fin (n + 1) → E2 u → V u → F2}
    (h : ∀ i e v, c i e v = 0 ↔ P (W₀ e.1 + W i e.2 + (W₀ v + W i 0))) (p₀ q₀ : V u) (p q : Fin (n + 1) → V u) :
    rc_nm pk (n + 1) (c, p₀, p) = rc_nm pk (n + 1) (c, q₀, q) ↔ P (W₀ p₀ + ∑ i, W i (p i) + (W₀ q₀ + ∑ i, W i (q i))) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have a := rc_inv hp P0 Pa hW _ W c h p₀ p
    rw [e] at a
    refine (congrArg P (funext fun t => ?_)).mp (Pa _ _ a (rc_inv hp P0 Pa hW _ W c h q₀ q))
    exact (show ∀ x a b : F2, x + a + (x + b) = a + b by decide) _ _ _
  · have ih := rc_inv hp P0 Pa hW n (fun i => W i.castSucc) (fun i => c i.castSucc) (fun i => h _)
    have a := Pa _ _ e (Pa _ _ (ih p₀ fun i => p i.castSucc) (ih q₀ fun i => q i.castSucc))
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at a
    refine congrArg (rc_st pk) (funext fun v => rc_g _ _ ?_)
    rw [h, h]
    refine ⟨fun b => ?_, fun b => ?_⟩
    · refine (congrArg P (funext fun t => ?_)).mp (Pa _ _ a b)
      exact (show ∀ p s l q r k x z y w : F2, p + (s + l) + (q + (r + k)) + (x + z + (p + s) + (y + z + (q + r))) + (x + l + w) = y + k + w by
        intro p s l q r k x z y w; have e : ∀ a : F2, a + a = 0 := by decide
        linear_combination e p + e s + e l + e q + e r + e x + e z) _ _ _ _ _ _ _ _ _ _
    · refine (congrArg P (funext fun t => ?_)).mp (Pa _ _ a b)
      exact (show ∀ p s l q r k x z y w : F2, p + (s + l) + (q + (r + k)) + (x + z + (p + s) + (y + z + (q + r))) + (y + k + w) = x + l + w by
        intro p s l q r k x z y w; have e : ∀ a : F2, a + a = 0 := by decide
        linear_combination e p + e s + e k + e q + e r + e y + e z) _ _ _ _ _ _ _ _ _ _
end

section
variable {Ky X T Λ : Type} {n n' u w : ℕ}
abbrev rc_J (Λ : Type) (n n' : ℕ) : Type := Λ × (Fin (n + 2) ⊕ Fin (n' + 2))
def rc_N (pk : (V u → F2) × (V u → V u) → V u) (l : Λ) (x : (Sw (rc_J Λ n n') u → F2) × (I2 n n' → V u)) : E2 u :=
  (rc_nm pk (n + 2) (fun i e v => x.1 ((l, .inl i), e, (v, 0)), x.2 (.inl 0), fun i => x.2 (.inl i.succ)),
   rc_nm pk (n' + 2) (fun i e v => x.1 ((l, .inr i), e, (v, 0)), x.2 (.inr 0), fun i => x.2 (.inr i.succ)))
theorem rc_cN [Finite Λ] (pk : (V u → F2) × (V u → V u) → V u) {g : ℕ} (h : ∀ n, HasCirc (rc_nm pk n) (n * g)) (l : Λ) :
    HasCirc (rc_N (n := n) (n' := n') pk l) ((n + 2 + (n' + 2)) * g) := by
  have a : IsProj fun x : (Sw (rc_J Λ n n') u → F2) × (I2 n n' → V u) =>
    ((fun i e v => x.1 ((l, .inl i), e, (v, 0)), x.2 (.inl 0), fun i => x.2 (.inl i.succ)) : (Fin (n + 2) → E2 u → V u → F2) × V u × (Fin (n + 2) → V u)) := by fun_prop
  have b : IsProj fun x : (Sw (rc_J Λ n n') u → F2) × (I2 n n' → V u) =>
    ((fun i e v => x.1 ((l, .inr i), e, (v, 0)), x.2 (.inr 0), fun i => x.2 (.inr i.succ)) : (Fin (n' + 2) → E2 u → V u → F2) × V u × (Fin (n' + 2) → V u)) := by fun_prop
  have c := ((h (n + 2)).comp_proj a).prodMk ((h (n' + 2)).comp_proj b)
  rw [← Nat.add_mul] at c
  exact c.congr fun _ => rfl
theorem rc_names {pk : (V u → F2) × (V u → V u) → V u} (hp : ∀ t o, (∃ i, t i = 1) → ∃ i, t i = 1 ∧ pk (t, o) = o i)
    (D : TwoSums Ky X T Λ n n' u w) (inj : D.Inj) (pe : D.Per) (k : Ky) (l : Λ) (p q : I2 n n' → V u) :
    ((D.a k l p, D.a' k l p) = (D.a k l q, D.a' k l q) → rc_N pk l (D.fam.c k, p) = rc_N pk l (D.fam.c k, q)) ∧
    (rc_N pk l (D.fam.c k, p) = rc_N pk l (D.fam.c k, q) → D.ψ k p l = D.ψ k q l) := by
  have L := rc_iff hp (P := fun d => ∀ a a', D.g k l (a + d) a' = D.g k l a a') (fun a a' => by rw [add_zero])
    (fun d d' h h' a a' => by rw [← add_assoc, h', h]) (inj k l (.inl 0) (show (0 : ℕ) < 3 by omega)) (W := fun i => D.W k l (.inl i.succ))
    (c := fun i e v => D.fam.c k ((l, .inl i), e, (v, 0))) (fun i e v => pe.left k l i e (v, 0)) (p (.inl 0)) (q (.inl 0))
    (fun i => p (.inl i.succ)) fun i => q (.inl i.succ)
  have R := rc_iff hp (P := fun d => ∀ a a', D.g k l a (a' + d) = D.g k l a a') (fun a a' => by rw [add_zero])
    (fun d d' h h' a a' => by rw [← add_assoc, h', h]) (inj k l (.inr 0) (show (0 : ℕ) < 3 by omega)) (W := fun i => D.W k l (.inr i.succ))
    (c := fun i e v => D.fam.c k ((l, .inr i), e, (v, 0))) (fun i e v => pe.right k l i e (v, 0)) (p (.inr 0)) (q (.inr 0))
    (fun i => p (.inr i.succ)) fun i => q (.inr i.succ)
  have ea (p : I2 n n' → V u) : D.W k l (.inl 0) (p (.inl 0)) + ∑ i : Fin (n + 1 + 1), D.W k l (.inl i.succ) (p (.inl i.succ)) = D.a k l p :=
    (Fin.sum_univ_succ fun i : Fin (n + 3) => D.W k l (.inl i) (p (.inl i))).symm
  have eb (p : I2 n n' → V u) : D.W k l (.inr 0) (p (.inr 0)) + ∑ i : Fin (n' + 1 + 1), D.W k l (.inr i.succ) (p (.inr i.succ)) = D.a' k l p :=
    (Fin.sum_univ_succ fun i : Fin (n' + 3) => D.W k l (.inr i) (p (.inr i))).symm
  rw [ea, ea] at L
  rw [eb, eb] at R
  have z (a b : V u) : a + (b + b) = a := funext fun t => (show ∀ a b : F2, a + (b + b) = a by decide) _ _
  have z' (a b : V u) : b + (a + b) = a := funext fun t => (show ∀ a b : F2, b + (a + b) = a by decide) _ _
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have e1 : D.a k l p = D.a k l q := congrArg Prod.fst e
    have e2 : D.a' k l p = D.a' k l q := congrArg Prod.snd e
    exact Prod.ext (L.2 fun a a' => by rw [e1, z]) (R.2 fun a a' => by rw [e2, z])
  · have e1 := L.1 (congrArg Prod.fst e) (D.a k l q) (D.a' k l p)
    have e2 := R.1 (congrArg Prod.snd e) (D.a k l q) (D.a' k l q)
    rw [z'] at e1 e2
    exact e1.trans e2
end

end BlockCiphers.SecretSBoxes
