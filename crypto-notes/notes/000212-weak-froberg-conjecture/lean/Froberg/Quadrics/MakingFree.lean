import Froberg.Quadrics.Derivative
/-!
# Giving the derivative its variable back (Lemma 6.6)

The derivative is not free, because each of its summands has lost one variable. A single new variable η of square
zero can replace all the lost ones. As xⱼ + η does not have square zero, we attach anticommuting Pauli matrices to
its two terms, and let xⱼ act as xⱼ Zⱼ + η Xⱼ on B ⊗ F[η]/(η²) ⊗ (F²)^⊗n.
-/
noncomputable section
namespace Froberg
open Module Submodule
open PowerSeries (coeff)

variable {F M α : Type*} [Field F] [AddCommGroup M] [Module F M] {n : ℕ}

/-- The space M ⊗ F[η]/(η²) ⊗ (F²)^⊗n. An element assigns to each string of n bits a pair (v, w), which stands for
v + η w. -/
abbrev Hat (M : Type*) (n : ℕ) := (Fin n → Bool) → M × M

namespace Hat

/-- Flip the bit `j` of a string. -/
def flip (j : Fin n) (s : Fin n → Bool) : Fin n → Bool := Function.update s j (!s j)

@[simp] theorem flip_flip (j : Fin n) (s : Fin n → Bool) : flip j (flip j s) = s := by simp [flip]

variable (F) in
/-- The eigenvalue of the Pauli matrix Z on a bit. -/
def sign (b : Bool) : F := if b then -1 else 1

theorem sign_ne_zero (b : Bool) : sign F b ≠ 0 := by cases b <;> simp [sign]

/-- The Pauli matrix X on the factor `j`. -/
def pauliX (j : Fin n) : End F (Hat M n) := .funLeft F _ (flip j)

/-- The Pauli matrix Z on the factor `j`. -/
def pauliZ (j : Fin n) : End F (Hat M n) := .pi fun s => sign F (s j) • .proj s

/-- Multiplication by η. -/
def eta : End F (Hat M n) := .compLeft (.inr F M M ∘ₗ .fst F M M) _

/-- A map on M acts on the first tensor factor. -/
def lift (A : End F M) : End F (Hat M n) := (A.prodMap A).compLeft _

/-- The new action xⱼ Zⱼ + η Xⱼ of a variable. -/
def var (x : Fin n → End F M) (j : Fin n) : End F (Hat M n) := lift (x j) * pauliZ j + eta * pauliX j

theorem lift_apply (A : End F M) (φ : Hat M n) (s) : lift A φ s = (A (φ s).1, A (φ s).2) := rfl

theorem var_apply (x : Fin n → End F M) (j : Fin n) (φ : Hat M n) (s) :
    var x j φ s = (sign F (s j) • x j (φ s).1, sign F (s j) • x j (φ s).2 + (φ (flip j s)).1) := by
  simp [var, lift_apply, pauliZ, pauliX, eta]

theorem lift_single (A : End F M) (s : Fin n → Bool) (v w : M) :
    lift A (Pi.single s (v, w)) = Pi.single s (A v, A w) := by
  ext1 t
  by_cases h : t = s <;> simp [lift_apply, h]

theorem var_single (x : Fin n → End F M) (j : Fin n) (s : Fin n → Bool) (b : M) :
    var x j (Pi.single s (b, 0)) =
      sign F (s j) • (Pi.single s (x j b, 0) : Hat M n) + (Pi.single (flip j s) (0, b) : Hat M n) := by
  ext1 t
  have : flip j t = s ↔ t = flip j s := ⟨fun h => by simp [← h], fun h => by simp [h]⟩
  simp only [var_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, this]
  by_cases h : t = s
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    split_ifs <;> simp
  · rw [ite_eq_right h, ite_eq_right h]
    split_ifs <;> simp

theorem commute_lift {A B : End F M} (h : Commute A B) : Commute (lift A : End F (Hat M n)) (lift B) :=
  LinearMap.ext fun φ => funext fun s => by simp [lift_apply, h.apply_comm]

theorem commute_lift_var {A : End F M} {x : Fin n → End F M} {j : Fin n} (h : Commute A (x j)) :
    Commute (lift A) (var x j) :=
  LinearMap.ext fun φ => funext fun s => by simp [lift_apply, var_apply, h.apply_comm]

end Hat

/-- The component in the degree below `e`. -/
def below (G : ℕ → Submodule F M) : ℕ → Submodule F M
  | 0 => ⊥
  | e + 1 => G e

/-- The grading in which η has degree one. -/
abbrev hat (G : ℕ → Submodule F M) (n e : ℕ) : Submodule F (Hat M n) := vectors _ ((G e).prod (below G e))

variable {G : ℕ → Submodule F M}

theorem single_mem_hat (s : Fin n → Bool) {e : ℕ} {v w : M} (hv : v ∈ G e) (hw : w ∈ below G e) :
    (Pi.single s (v, w) : Hat M n) ∈ hat G n e := single_mem_vectors s (mem_prod.2 ⟨hv, hw⟩)

theorem Raises.below {A : End F M} {d : ℕ} (h : Raises G A d) : Raises (below G) A d
  | 0, b, hb => by rw [(mem_bot F).1 hb, map_zero]; exact zero_mem _
  | e + 1, b, hb => by rw [add_right_comm]; exact h e b hb

theorem Raises.hat {A : End F M} {d : ℕ} (h : Raises G A d) : Raises (hat G n) (Hat.lift A) d := fun e _ hφ =>
  mem_vectors.2 fun s => ⟨h e _ (mem_vectors.1 hφ s).1, h.below e _ (mem_vectors.1 hφ s).2⟩

/-- **Lemma 6.6.** The new variables commute and have square zero. They generate the module: on an element that
xⱼ annihilates, the new xⱼ acts as η, and modulo η the new variables are the old ones. -/
theorem IsModuleModSquares.hat {x : Fin n → End F M} (hx : IsModuleModSquares G x) (split : IsSplit G x) :
    IsModuleModSquares (hat G n) (Hat.var x) where
  raises j e φ hφ := mem_vectors.2 fun s => by
    rw [mem_vectors] at hφ
    rw [Hat.var_apply]
    exact ⟨smul_mem _ _ (hx.raises j e _ (hφ s).1),
      (below G (e + 1)).add_mem (smul_mem _ _ ((hx.raises j).below e _ (hφ s).2)) (hφ _).1⟩
  commute j l := by
    obtain rfl | ne := eq_or_ne j l
    · rfl
    refine LinearMap.ext fun φ => funext fun s => Prod.ext ?_ ?_ <;>
      simp only [End.mul_apply, Hat.var_apply, Hat.flip, Function.update_of_ne ne, Function.update_of_ne ne.symm,
        map_add, map_smul, (hx.commute j l).apply_comm] <;> module
  mul_self j := LinearMap.ext fun φ => funext fun s => by
    have (b : M) : x j (x j b) = 0 := LinearMap.congr_fun (hx.mul_self j) b
    cases h : s j <;> simp [Hat.var_apply, Hat.flip, Hat.sign, this, h]
  spans e E h := by
    have reached (j : Fin n) (s : Fin n → Bool) {b : M} (hb : b ∈ G e) :
        Hat.sign F (s j) • (Pi.single s (x j b, 0) : Hat M n) + (Pi.single (Hat.flip j s) (0, b) : Hat M n) ∈ E := by
      rw [← Hat.var_single]
      exact h j _ (single_mem_hat s hb (zero_mem _))
    have second (s) : G e ≤ E.comap (.single F (fun _ => M × M) s ∘ₗ .inr F M M) :=
      split e _ fun j b hb killed => by simpa [killed, Prod.mk_zero_zero] using reached j (Hat.flip j s) hb
    have first (s) : G (e + 1) ≤ E.comap (.single F (fun _ => M × M) s ∘ₗ .inl F M M) :=
      hx.spans e _ fun j b hb => (E.smul_mem_iff (Hat.sign_ne_zero (F := F) (s j))).1
        ((E.add_mem_iff_left (second _ hb)).1 (reached j s hb))
    refine vectors_le fun s v hv => ?_
    simpa [← Pi.single_add] using E.add_mem (first s hv.1) (second s hv.2)

variable [∀ e, FiniteDimensional F (G e)]

instance (e : ℕ) : FiniteDimensional F (below G e) := by cases e <;> rw [below] <;> infer_instance

theorem finrank_hat (e : ℕ) : finrank F (hat G n e) = 2 ^ n * (finrank F (G e) + finrank F (below G e)) := by
  simp [finrank_vectors, finrank_submodule_prod]

/-- The construction multiplies the series of a cokernel by at most 2ⁿ (1 + z). -/
theorem cokerSeries_hat_le (A : α → End F M) (d : α → ℕ) :
    cokerSeries (hat G n) (fun i => Hat.lift (A i)) d ≼ (2 ^ n : ℝ) • ((1 + z) * cokerSeries G A d) := fun e => by
  let I := images G A d
  have (c : (Fin n → Bool) × Bool) : FiniteDimensional F (cond c.2 (G e) (below G e) : Submodule F M) := by
    cases c.2
    exacts [inferInstanceAs (FiniteDimensional F (below G e)), inferInstanceAs (FiniteDimensional F (G e))]
  have reached (i : α) (s : Fin n → Bool) {c : ℕ} {v w : M} (hv : v ∈ G c) (hw : w ∈ below G c) (he : c + d i = e) :
      (Pi.single s (A i v, A i w) : Hat M n) ∈ images (hat G n) (fun i => Hat.lift (A i)) d e := by
    rw [← Hat.lift_single]
    exact mem_images (G := hat G n) (A := fun i => Hat.lift (A i)) i (single_mem_hat s hv hw) he
  have count := dimModulo_le_sum (Finset.univ : Finset ((Fin n → Bool) × Bool))
    (fun c => .single F (fun _ => M × M) c.1 ∘ₗ cond c.2 (.inl F M M) (.inr F M M))
    (fun c => cond c.2 (G e) (below G e)) (fun c => cond c.2 (I e) (below I e))
    (V' := hat G n e) (N' := images (hat G n) (fun i => Hat.lift (A i)) d e) (by
      rintro ⟨s, _ | _⟩ - v - hv
      · cases e with
        | zero => rw [(mem_bot F).1 hv, map_zero]; exact zero_mem _
        | succ e =>
          refine map_mem_of_mem_images (G := G) (A := A) (d := d) (e := e) _ hv fun i c he b hb => ?_
          simpa using reached i s (zero_mem (G (c + 1))) hb (by omega)
      · refine map_mem_of_mem_images (G := G) (A := A) (d := d) (e := e) _ hv fun i c he b hb => ?_
        simpa using reached i s hb (zero_mem _) he)
    fun E _ h => vectors_le fun s v hv => by
      simpa [← Pi.single_add] using
        E.add_mem (h (s, true) (Finset.mem_univ _) _ hv.1) (h (s, false) (Finset.mem_univ _) _ hv.2)
  have shifted : coeff e (z * cokerSeries G A d) = dimModulo (below G e) (below I e) := by
    cases e with
    | zero => rw [PowerSeries.coeff_zero_X_mul, below, dimModulo_eq_zero_iff.2 bot_le, Nat.cast_zero]
    | succ e => rw [PowerSeries.coeff_succ_X_mul, coeff_cokerSeries]; rfl
  rw [PowerSeries.coeff_smul, add_mul, one_mul, map_add, shifted]
  simpa [Fintype.sum_prod_type, cokerDim, I] using (Nat.cast_le (α := ℝ)).2 count

end Froberg
