import BlockCiphers.SecretSBoxes.Notions

/-! Bounds on sizes, and learning a sum of lookups from samples. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)

def gr_B (t k x : ℕ) : Prop := x ≤ 2 ^ (k * (t + 1))
section
variable {t a b x y : ℕ}
theorem gr_B.up (h : gr_B t a x) (e : a ≤ b) : gr_B t b x := le_trans h (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ e))
theorem gr_B.le (h : gr_B t a x) (e : y ≤ x) : gr_B t a y := le_trans e h
theorem gr_B.mul (h : gr_B t a x) (h' : gr_B t b y) : gr_B t (a + b) (x * y) := by
  unfold gr_B
  rw [Nat.add_mul, Nat.pow_add]
  exact Nat.mul_le_mul h h'
theorem gr_B.rf : gr_B t a (2 ^ (a * (t + 1))) := le_rfl
theorem gr_B.pw (h : x ≤ 2 ^ t) : gr_B t 1 x := le_trans h (Nat.pow_le_pow_right two_pos (by omega))
theorem gr_B.two : gr_B t 1 2 := by
  unfold gr_B
  rw [Nat.one_mul, Nat.pow_succ]
  have := Nat.two_pow_pos t
  omega
theorem gr_B.add (h : gr_B t a x) (h' : gr_B t b y) : gr_B t (a + b + 1) (x + y) := by
  have h1 : x ≤ _ := h.up (b := a + b) (by omega)
  have h2 : y ≤ _ := h'.up (b := a + b) (by omega)
  exact ((gr_B.rf (a := a + b)).mul gr_B.two).le (by omega)
theorem gr_B.ex (h : x ≤ t) : gr_B t 1 (2 ^ x) := gr_B.pw (Nat.pow_le_pow_right two_pos h)
theorem gr_B.lo (h : x ≤ t) : gr_B t 1 x := (gr_B.ex h).le Nat.lt_two_pow_self.le
variable {α β γ : Type} [Bits α] [Bits β] [Bits γ]
def gr_C (t k : ℕ) (f : α → β) : Prop := HasCirc f (2 ^ (k * (t + 1)))
theorem gr_C.of {f : α → β} (h : HasCirc f x) (e : gr_B t a x) : gr_C t a f := h.mono e
theorem gr_C.up {f : α → β} (h : gr_C t a f) (e : a ≤ b) : gr_C t b f := .of h (gr_B.rf.up e)
theorem gr_C.pj {f : α → β} (h : IsProj f) : gr_C t 0 f := h.hasCirc
theorem gr_C.comp {g : β → γ} {f : α → β} (hg : gr_C t a g) (hf : gr_C t b f) : gr_C t (a + b + 1) fun x => g (f x) :=
  .of (HasCirc.comp hg hf) (gr_B.rf.add .rf)
theorem gr_C.cp {g : β → γ} {f : α → β} (hg : gr_C t a g) (hf : IsProj f) : gr_C t a fun x => g (f x) := HasCirc.comp_proj hg hf
theorem gr_C.pc {g : β → γ} {f : α → β} (hg : IsProj g) (hf : gr_C t a f) : gr_C t a fun x => g (f x) := hg.comp_circ hf
theorem gr_C.pair {f : α → β} {g : α → γ} (hf : gr_C t a f) (hg : gr_C t b g) : gr_C t (a + b + 1) fun x => (f x, g x) :=
  .of (HasCirc.prodMk hf hg) (gr_B.rf.add .rf)
theorem gr_C.pi {ι : Type} [Fintype ι] {f : α → ι → β} (hι : gr_B t a (Fintype.card ι)) (h : ∀ i, gr_C t b fun x => f x i) : gr_C t (a + b) f :=
  .of (HasCirc.pi_const (δ := fun _ => β) h) (hι.mul .rf)
theorem gr_C.add [AddCommGroup β] [LinearBits β] {f g : α → β} {l : ℕ} (hl : gr_B t l (len β)) (hf : gr_C t a f) (hg : gr_C t b g) :
    gr_C t (a + b + 1 + l + 1) fun x => f x + g x := .of (HasCirc.add hf hg) ((gr_B.rf.add .rf).add hl)
end

section
variable {I J : Type} {u t : ℕ}
def gr_ap (T : I → SBox u) (q : I → V u) : I → V u := fun i => T i (q i)
def gr_Sep (Λ : (I → V u) → J → V u) : Prop := ∀ y y' j, (∀ i, i ≠ j → y i = y' i) → Λ y = Λ y' → y j = y' j
theorem gr_vv (a : V u) : a + a = 0 := funext fun t => (show ∀ b : F2, b + b = 0 by decide) _
theorem gr_qq (a : I → V u) : a + a = 0 := funext fun i => gr_vv _
theorem gr_vv' (a b : V u) : a + (a + b) = b := by rw [← add_assoc, gr_vv, zero_add]
theorem gr_qq' (a b : I → V u) : a + (a + b) = b := by rw [← add_assoc, gr_qq, zero_add]
theorem gr_eq {a b : I → V u} (h : a + b = 0) : a = b := by rw [← gr_qq' a b, h, add_zero]
theorem gr_cV : Fintype.card (V u) = 2 ^ u := by simp
theorem gr_ap_circ [Fintype I] {a : ℕ} (hI : gr_B t a (Fintype.card I)) (hu : u ≤ t) :
    gr_C t (a + 5) fun p : (I → SBox u) × (I → V u) => gr_ap p.1 p.2 := by
  refine gr_C.pi hI fun i => .of (HasCirc.lookup (s := 0) (t := 0) (T := fun p : (I → SBox u) × (I → V u) => p.1 i) (a := fun p => p.2 i)
    (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))) ?_
  have l : len (V u) = u := by simp
  rw [gr_cV, l]
  exact ((gr_B.ex hu).mul ((gr_B.lo hu).add (gr_B.two.mul (.lo hu)))).le (by omega)
theorem gr_sep {Λ : (I → V u) → J → V u} (h : gr_Sep Λ) (w : I → SBox u) (q : I → V u) (j : I) (a b : V u)
    (e : Λ (gr_ap w (q + fun i => if i = j then q j + a else 0)) = Λ (gr_ap w (q + fun i => if i = j then q j + b else 0))) : w j a = w j b := by
  have := h _ _ j (fun i ne => by simp only [gr_ap, Pi.add_apply, ite_eq_right ne]) e
  simpa only [gr_ap, Pi.add_apply, ite_true, gr_vv'] using this
theorem gr_share [Fintype I] {Λ : (I → V u) → J → V u} (h : gr_Sep Λ) (w : I → SBox u) (ex : ∃ x, Λ (gr_ap w x) ≠ 0) :
    1 / ((2 ^ u : ℕ) : ℝ) ≤ (unif (I → V u)).pr fun x => Λ (gr_ap w x) ≠ 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : V u → I → V u, ∀ q, ∃ e, Λ (gr_ap w (q + δ e)) ≠ 0 := by
    by_cases c : ∃ j a b, w j a ≠ w j b
    · obtain ⟨j, a, b, ne⟩ := c
      refine ⟨fun e i => if i = j then e else 0, fun q => ?_⟩
      by_contra no
      have z (e : V u) : Λ (gr_ap w (q + fun i => if i = j then e else 0)) = 0 := by
        by_contra n
        exact no ⟨e, n⟩
      exact ne (gr_sep h w q j a b ((z _).trans (z _).symm))
    · obtain ⟨x, hx⟩ := ex
      refine ⟨fun _ => 0, fun q => ⟨0, ?_⟩⟩
      have : gr_ap w (q + 0) = gr_ap w x := funext fun j => by
        by_contra n
        exact c ⟨j, _, _, n⟩
      rwa [this]
  have un := Law.pr_exists_le_card_mul_const (unif (I → V u)) (E := fun (e : V u) q => Λ (gr_ap w (q + δ e)) ≠ 0)
    (p := (unif (I → V u)).pr fun x => Λ (gr_ap w x) ≠ 0) fun e => by
    have bj : Function.Bijective fun q : I → V u => q + δ e :=
      ⟨fun a b h => add_right_cancel h, fun a => ⟨a + δ e, by show a + δ e + δ e = a; rw [add_assoc, gr_qq, add_zero]⟩⟩
    exact (congrArg (·.pr fun x => Λ (gr_ap w x) ≠ 0) (law_bijective bj)).le
  have one : ((unif (I → V u)).pr fun q => ∃ e, Λ (gr_ap w (q + δ e)) ≠ 0) = 1 := by
    rw [Law.pr_eq]
    simp only [ite_eq_left (hδ _)]
    exact Law.ex_const ..
  rw [one, gr_cV] at un
  rw [div_le_iff₀ (by exact_mod_cast Nat.two_pow_pos u), mul_comm]
  exact un

def gr_Good {m : ℕ} (Λ : (I → V u) → J → V u) (Sol : (Fin m → (I → V u) × (J → V u)) → I → SBox u) (xs : Fin m → I → V u) : Prop :=
  ∀ S k d, (∀ i, d i = (xs i + k, Λ (gr_ap S (xs i)))) →
    (∀ q, Λ (gr_ap (Sol d) (q + k)) = Λ (gr_ap S q)) ∧ ∃ e : I → V u, ∀ j a, Sol d j (a + k j) = S j a + e j
end

section
variable {I J : Type} {u t m : ℕ} {Λ : (I → V u) → J → V u}
theorem gr_good {Sol : (Fin m → (I → V u) × (J → V u)) → I → SBox u} (ad : ∀ x y, Λ (x + y) = Λ x + Λ y) (sep : gr_Sep Λ)
    (ok : ∀ d T, (∀ i, Λ (gr_ap T (d i).1) = (d i).2) → ∀ i, Λ (gr_ap (Sol d) (d i).1) = (d i).2) (xs : Fin m → I → V u)
    (no : ¬∃ w : I → SBox u, (∃ x, Λ (gr_ap w x) ≠ 0) ∧ ∀ i, ¬Λ (gr_ap w (xs i)) ≠ 0) : gr_Good Λ Sol xs := fun S₀ k d hd => by
  have sol := ok d (fun j a => S₀ j (a + k j)) fun i => by
    have : gr_ap (fun j a => S₀ j (a + k j)) (xs i + k) = gr_ap S₀ (xs i) := funext fun j => by
      show S₀ j (xs i j + k j + k j) = S₀ j (xs i j)
      rw [add_assoc, gr_vv, add_zero]
    rw [hd]
    exact congrArg Λ this
  generalize Sol d = T at sol ⊢
  have sol' (i : Fin m) : Λ (gr_ap T (xs i + k)) = Λ (gr_ap S₀ (xs i)) := by
    have := sol i
    rwa [hd] at this
  have hw (q : I → V u) : Λ (gr_ap (fun j a => T j (a + k j) + S₀ j a) q) = Λ (gr_ap T (q + k)) + Λ (gr_ap S₀ q) := ad (gr_ap T (q + k)) (gr_ap S₀ q)
  have z (q : I → V u) : Λ (gr_ap (fun j a => T j (a + k j) + S₀ j a) q) = 0 :=
    Classical.byContradiction fun n => no ⟨_, ⟨q, n⟩, fun i f => f (by rw [hw, sol', gr_qq])⟩
  refine ⟨fun q => gr_eq ((hw q).symm.trans (z q)), fun j => T j (0 + k j) + S₀ j 0, fun j a => ?_⟩
  have e : T j (a + k j) + S₀ j a = T j (0 + k j) + S₀ j 0 := gr_sep sep (fun j a => T j (a + k j) + S₀ j a) 0 j a 0 ((z _).trans (z _).symm)
  show T j (a + k j) = S₀ j a + (T j (0 + k j) + S₀ j 0)
  rw [← e, add_comm (T j (a + k j)), gr_vv']
theorem gr_bD [Fintype I] (hI : gr_B t 5 (Fintype.card I)) (hu : u ≤ t) : gr_B t 7 (Fintype.card (I × V u × Fin u)) := by
  rw [Fintype.card_prod, Fintype.card_prod, gr_cV, Fintype.card_fin]
  exact (hI.mul ((gr_B.ex hu).mul (.lo hu))).up (by omega)
theorem gr_hit (hi : HittingStep) [Fintype I] (hI : gr_B t 5 (Fintype.card I)) (hu : u ≤ t) (hm : ∀ x, gr_B t 12 x → x ≤ m) (sep : gr_Sep Λ) :
    ((unif (Fin m → I → V u)).pr fun xs => ∃ w : I → SBox u, (∃ x, Λ (gr_ap w x) ≠ 0) ∧ ∀ i, ¬Λ (gr_ap w (xs i)) ≠ 0) ≤ 1 / 32 := by
  have lW : len (I → SBox u) = Fintype.card (I × V u × Fin u) := by simp
  have b5 : gr_B t 3 5 := (((gr_B.two.mul gr_B.two).mul gr_B.two).le (by omega)).up (by omega)
  have b : 2 ^ u * (len (I → SBox u) + 5) ≤ Fintype.card (Fin m) := by
    rw [lW, Fintype.card_fin]
    exact hm _ (((gr_B.ex hu).mul ((gr_bD hI hu).add b5)).up (by omega))
  exact (hi (I → SBox u) (I → V u) (Fin m) (fun w x => Λ (gr_ap w x) ≠ 0) (2 ^ u) (len (I → SBox u)) 5 (Nat.two_pow_pos u) card_le_two_pow_len b (gr_share sep)).trans
    (by norm_num)
def gr_sys (Λ : (I → V u) → J → V u) (p : (Fin m → (I → V u) × (J → V u)) × (I × V u × Fin u → F2)) (r : Fin m × J × Fin u) : F2 :=
  Λ (gr_ap (fun j a b => p.2 (j, a, b)) (p.1 r.1).1) r.2.1 r.2.2
theorem gr_sys_circ [Fintype I] [Fintype J] (hI : gr_B t 5 (Fintype.card I)) (hu : u ≤ t) (hm : gr_B t 12 m) (hΛ : gr_C t 30 Λ) : gr_C t 53 (gr_sys (m := m) Λ) := by
  have bm : gr_B t 12 (Fintype.card (Fin m)) := by rwa [Fintype.card_fin]
  have c0 := hΛ.comp (gr_ap_circ hI hu)
  have c1 := gr_C.pi (f := fun (p : (Fin m → (I → V u) × (J → V u)) × (I × V u × Fin u → F2)) (i : Fin m) => Λ (gr_ap (fun j a b => p.2 (j, a, b)) (p.1 i).1))
    bm fun i => c0.cp
      (f := fun p : (Fin m → (I → V u) × (J → V u)) × (I × V u × Fin u → F2) => ((fun j a b => p.2 (j, a, b), (p.1 i).1) : (I → SBox u) × (I → V u))) (by fun_prop)
  exact (gr_C.pc (g := fun (y : Fin m → J → V u) (r : Fin m × J × Fin u) => y r.1 r.2.1 r.2.2) (by fun_prop) c1).up (by omega)
end

theorem gr_learn (hi : HittingStep) (so : LinearSystemStep) : ∃ c, ∀ (I J : Type) [Fintype I] [Fintype J] (u t m : ℕ) (Λ : (I → V u) → J → V u),
    gr_B t 5 (Fintype.card I) → gr_B t 5 (Fintype.card J) → u ≤ t → gr_B t 12 m → (∀ x, gr_B t 12 x → x ≤ m) → gr_C t 30 Λ → (∀ x y, Λ (x + y) = Λ x + Λ y) → gr_Sep Λ →
    ∃ Sol : (Fin m → (I → V u) × (J → V u)) → I → SBox u, gr_C t c Sol ∧ ((unif (Fin m → I → V u)).pr fun xs => ¬gr_Good Λ Sol xs) ≤ 1 / 32 := by
  obtain ⟨c, so⟩ := so
  refine ⟨60 + 21 * c, fun I J _ _ u t m Λ hI hJ hu hm hm' hΛ ad sep => ?_⟩
  have bD : gr_B t 20 (Fintype.card (I × V u × Fin u)) := (gr_bD hI hu).up (by omega)
  have bR : gr_B t 20 (Fintype.card (Fin m × J × Fin u)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (hm.mul (hJ.mul (.lo hu))).up (by omega)
  have pj : IsProj fun (d : Fin m → (I → V u) × (J → V u)) (r : Fin m × J × Fin u) => (d r.1).2 r.2.1 r.2.2 := by fun_prop
  have ad' (a : Fin m → (I → V u) × (J → V u)) (w w' : I × V u × Fin u → F2) : gr_sys Λ (a, w + w') = gr_sys Λ (a, w) + gr_sys Λ (a, w') :=
    funext fun r => congrFun (congrFun (ad (gr_ap (fun j a b => w (j, a, b)) (a r.1).1) (gr_ap (fun j a b => w' (j, a, b)) (a r.1).1)) r.2.1) r.2.2
  obtain ⟨S, hS, ok⟩ := so _ _ _ (gr_sys Λ) _ (2 ^ (53 * (t + 1))) (20 * (t + 1)) bD bR ad' (gr_sys_circ hI hu hm hΛ) pj.hasCirc
  have b1 : gr_B t (21 * c) (2 ^ (c * (20 * (t + 1)) + c)) := Nat.pow_le_pow_right two_pos (by
    have : 21 * c * (t + 1) = c * (20 * (t + 1)) + c + c * t := by ring
    rw [this]
    exact Nat.le_add_right _ _)
  have b2 : gr_B t 1 1 := gr_B.two.le (by omega)
  have c3 := gr_C.of hS (((gr_B.rf (a := 53)).add b2).mul b1)
  have p2 : IsProj fun (w : I × V u × Fin u → F2) (j : I) (a : V u) (b : Fin u) => w (j, a, b) := by fun_prop
  refine ⟨_, (gr_C.pc p2 c3).up (by omega), le_trans (Law.pr_mono _ fun xs bad => Classical.byContradiction fun no => bad ?_) (gr_hit hi hI hu hm' sep)⟩
  refine gr_good ad sep (fun d T h i => ?_) xs no
  have sol := ok d (fun r => T r.1 r.2.1 r.2.2) (funext fun r => congrFun (congrFun (h r.1) r.2.1) r.2.2)
  exact funext fun j => funext fun b => congrFun sol (i, j, b)

end BlockCiphers.SecretSBoxes
