import BlockCiphers.SecretSBoxes.KeyFromCodebook.Notions

/-! Boolean functions of bounded degree on an abelian group. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
section
variable {W : Type} [AddCommGroup W]

theorem dg_congr {k : ℕ} {f g : W → F2} (h : Deg k f) (e : ∀ w, g w = f w) : Deg k g := (funext e : g = f) ▸ h
theorem dg_const (k : ℕ) : ∀ c : F2, Deg k fun _ : W => c := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih => exact fun c _ => ih (c + c)
theorem dg_add (k : ℕ) : ∀ {f g : W → F2}, Deg k f → Deg k g → Deg k fun w => f w + g w := by
  induction k with
  | zero => exact fun hf hg a b => by show _ + _ = _ + _; rw [hf a b, hg a b]
  | succ k ih => exact fun hf hg a => dg_congr (ih (hf a) (hg a)) fun w =>
      (show ∀ a b c d : F2, a + b + (c + d) = a + c + (b + d) by decide) _ _ _ _
theorem dg_shift (k : ℕ) (c : W) : ∀ {f : W → F2}, Deg k f → Deg k fun w => f (w + c) := by
  induction k with
  | zero => exact fun hf a b => hf _ _
  | succ k ih =>
    exact fun {f} hf a => dg_congr (ih (hf a)) fun w => by
      show f (w + a + c) + _ = f (w + c + a) + _
      rw [add_right_comm]
theorem dg_smul {k : ℕ} {f : W → F2} (hf : Deg k f) (c : F2) : Deg k fun w => f w * c := by
  rcases (show ∀ c : F2, c = 0 ∨ c = 1 by decide) c with h | h
  · exact dg_congr (dg_const k 0) fun w => by rw [h, mul_zero]
  · exact dg_congr hf fun w => by rw [h, mul_one]
theorem dg_mul {l : W → F2} (hl : ∀ a b, l (a + b) = l a + l b) (k : ℕ) : ∀ {f : W → F2}, Deg k f → Deg (k + 1) fun w => f w * (1 + l w) := by
  induction k with
  | zero =>
    exact fun {f} hf a => dg_congr (dg_const 0 (f 0 * l a)) fun w => by
      show f (w + a) * (1 + l (w + a)) + f w * (1 + l w) = f 0 * l a
      rw [hl, hf (w + a) 0, hf w 0]
      exact (show ∀ a b c : F2, a * (1 + (b + c)) + a * (1 + b) = a * c by decide) _ _ _
  | succ k ih =>
    exact fun {f} hf a => dg_congr (dg_add (k + 1) (ih (hf a)) (dg_smul (dg_shift (k + 1) a hf) (l a))) fun w => by
      show f (w + a) * (1 + l (w + a)) + f w * (1 + l w) = (f (w + a) + f w) * (1 + l w) + f (w + a) * l a
      rw [hl]
      exact (show ∀ a b c d : F2, a * (1 + (b + c)) + d * (1 + b) = (a + d) * (1 + b) + a * c by decide) _ _ _ _
theorem dg_ind (u : ℕ) : ∀ ℓ : W → V u, (∀ a b, ℓ (a + b) = ℓ a + ℓ b) → Deg u fun w => if ℓ w = 0 then (1 : F2) else 0 := by
  induction u with
  | zero => exact fun ℓ _ => dg_congr (dg_const 0 1) fun w => ite_eq_left (funext fun t => t.elim0)
  | succ u ih =>
    intro ℓ h
    refine dg_congr (dg_mul (l := fun w => ℓ w 0) (fun a b => congrFun (h a b) 0) u
      (ih (fun w t => ℓ w t.succ) fun a b => funext fun t => congrFun (h a b) t.succ)) fun w => ?_
    by_cases z : ℓ w = 0
    · have z1 : (fun t : Fin u => ℓ w t.succ) = 0 := funext fun t => congrFun z t.succ
      have z0 : ℓ w 0 = 0 := congrFun z 0
      rw [ite_eq_left z, ite_eq_left z1, z0, add_zero, mul_one]
    · rw [ite_eq_right z]
      by_cases z1 : (fun t : Fin u => ℓ w t.succ) = 0
      · rcases (show ∀ c : F2, c = 0 ∨ c = 1 by decide) (ℓ w 0) with z0 | z0
        · exact absurd (funext fun t => Fin.cases z0 (fun t => congrFun z1 t) t) z
        · rw [ite_eq_left z1, z0]; decide
      · rw [ite_eq_right z1, zero_mul]
theorem dg_sum {I : Type} {k : ℕ} {f : I → W → F2} (h : ∀ i, Deg k (f i)) (T : Finset I) : Deg k fun w => ∑ i ∈ T, f i w := by
  induction T using Finset.cons_induction with
  | empty => exact dg_congr (dg_const k 0) fun w => Finset.sum_empty
  | cons a s n ih => exact dg_congr (dg_add k (h a) ih) fun w => by rw [Finset.sum_cons]
theorem dg_comp {W' : Type} [AddCommGroup W'] {φ : W' → W} (h : ∀ a b, φ (a + b) = φ a + φ b) (k : ℕ) :
    ∀ {f : W → F2}, Deg k f → Deg k fun w => f (φ w) := by
  induction k with
  | zero => exact fun hf a b => hf _ _
  | succ k ih =>
    exact fun {f} hf a => dg_congr (ih (hf (φ a))) fun w => by
      show f (φ (w + a)) + _ = f (φ w + φ a) + _
      rw [h]
theorem dg_all [Finite W] {f : W → F2} (h : ∀ w, f w = 1) : 1 ≤ (unif W).pr fun w => f w = 1 := by
  have one : ((unif W).pr fun _ => True) = 1 := by simp [Law.pr_eq]
  exact one ▸ Law.pr_mono (unif W) (E := fun _ => True) fun y _ => h y
theorem dg_share [Finite W] (k : ℕ) : ∀ {f : W → F2}, Deg k f → (∃ w, f w = 1) → 1 / ((2 ^ k : ℕ) : ℝ) ≤ (unif W).pr fun w => f w = 1 := by
  induction k with
  | zero =>
    intro f hf ⟨w, hw⟩
    refine le_trans (le_of_eq ?_) (dg_all fun a => (hf a w).trans hw)
    norm_num
  | succ k ih =>
    intro f hf ⟨w, hw⟩
    have pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos _
    have pos' : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos _
    by_cases c : ∀ a, f a = 1
    · refine le_trans ?_ (dg_all c)
      rw [div_le_iff₀ pos', one_mul]
      exact_mod_cast Nat.two_pow_pos _
    · obtain ⟨b, hb⟩ := not_forall.1 c
      have lo := ih (hf (b - w)) ⟨w, by
        show f (w + (b - w)) + f w = 1
        rw [show w + (b - w) = b by abel, hw]
        exact (show ∀ c : F2, ¬c = 1 → c + 1 = 1 by decide) _ hb⟩
      have un := Law.pr_exists_le_card_mul_const (unif W) (p := (unif W).pr fun x => f x = 1)
        (E := fun (e : Fin 2) y => f (y + if e = 0 then b - w else 0) = 1) fun e =>
        le_of_eq (congrArg (·.pr fun x => f x = 1) (law_add_right (if e = 0 then b - w else 0)))
      have l2 := le_trans lo (le_trans (Law.pr_mono (unif W) fun y hy => by
        rcases (show ∀ a b : F2, a + b = 1 → a = 1 ∨ b = 1 by decide) _ _ hy with q | q
        · exact ⟨0, by rw [ite_eq_left rfl]; exact q⟩
        · exact ⟨1, by rw [ite_eq_right (by decide), add_zero]; exact q⟩) un)
      rw [Fintype.card_fin, div_le_iff₀ pos] at l2
      rw [div_le_iff₀ pos', pow_succ, Nat.cast_mul]
      exact le_trans l2 (le_of_eq (by ring))
end

theorem lowDegreeStep : LowDegreeStep :=
  ⟨fun _ _ _ k _ => dg_share k, fun _ _ _ _ k _ _ h => dg_comp h k, fun _ _ _ _ u ℓ h => dg_sum (fun i => dg_ind u (ℓ i) (h i)) _⟩

end BlockCiphers.SecretSBoxes
