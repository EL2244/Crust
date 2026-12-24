import Mathlib
open Finset
namespace GateProgram
variable {F : Type*} [Field F]
/-- A cell is an input, y := p(cells), or y := inv0(p(cells)). -/
inductive Gate (F : Type*) [Field F] where
  | inp : Gate F
  | pol : MvPolynomial ℕ F → Gate F
  | inv : MvPolynomial ℕ F → Gate F

/-- The emitted constraints of cell c. -/
def Gate.Holds (w : ℕ → F) (c : ℕ) : Gate F → Prop
  | .inp => True
  | .pol p => w c - MvPolynomial.eval w p = 0
  | .inv p => MvPolynomial.eval w p ^ 2 * w c = MvPolynomial.eval w p ∧ MvPolynomial.eval w p * w c ^ 2 = w c

noncomputable def Gate.reads : Gate F → Finset ℕ
  | .inp => ∅
  | .pol p => p.vars
  | .inv p => p.vars

/-- The syntax check for one cone S: every gate of S reads earlier cells of S only. -/
def Cone (Pi : ℕ → Gate F) (S : Set ℕ) : Prop := ∀ c ∈ S, ∀ v ∈ (Pi c).reads, v < c ∧ v ∈ S
def Sat (Pi : ℕ → Gate F) (S : Set ℕ) (w : ℕ → F) : Prop := ∀ c ∈ S, (Pi c).Holds w c

theorem inv_gate (x y : F) : (x ^ 2 * y = x ∧ x * y ^ 2 = y) ↔ y = x⁻¹ := by
  by_cases h : x = 0
  · subst h; simp [eq_comm]
  · constructor
    · rintro ⟨a, -⟩
      exact eq_inv_of_mul_eq_one_right (mul_left_cancel₀ h (by rw [mul_one]; linear_combination a))
    · rintro rfl; constructor <;> field_simp

theorem det (Pi : ℕ → Gate F) (S : Set ℕ) (hS : Cone Pi S) (w w' : ℕ → F) (h : Sat Pi S w) (h' : Sat Pi S w')
    (hi : ∀ c ∈ S, Pi c = .inp → w c = w' c) : ∀ c ∈ S, w c = w' c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc
    have a := h c hc; have b := h' c hc; have r := hS c hc
    have ev : ∀ p : MvPolynomial ℕ F, (∀ v ∈ p.vars, v < c ∧ v ∈ S) →
        MvPolynomial.eval w p = MvPolynomial.eval w' p := fun p hp =>
      MvPolynomial.hom_congr_vars (by ext; simp) (fun i hi _ => by simpa using ih i (hp i hi).1 (hp i hi).2) rfl
    cases e : Pi c with
    | inp => exact hi c hc e
    | pol p => rw [e] at a b r; have := ev p r; simp only [Gate.Holds] at a b; linear_combination a - b + this
    | inv p =>
      rw [e] at a b r
      rw [(inv_gate _ _).mp a, (inv_gate _ _).mp b, ev p r]

/-- The function of the program: evaluate the gates in order, on the inputs u. -/
noncomputable def run (Pi : ℕ → Gate F) (u : ℕ → F) (c : ℕ) : F :=
  match Pi c with
  | .inp => u c
  | .pol p => MvPolynomial.eval (fun v => if v < c then run Pi u v else 0) p
  | .inv p => (MvPolynomial.eval (fun v => if v < c then run Pi u v else 0) p)⁻¹

theorem run_inp {Pi : ℕ → Gate F} (u : ℕ → F) {c : ℕ} (h : Pi c = .inp) : run Pi u c = u c := by
  rw [run, h]

/-- Evaluating the gates satisfies the emitted constraints, for every input. -/
theorem run_sat (Pi : ℕ → Gate F) (S : Set ℕ) (hS : Cone Pi S) (u : ℕ → F) : Sat Pi S (run Pi u) := by
  intro c hc
  have r := hS c hc
  have ev : ∀ p : MvPolynomial ℕ F, (∀ v ∈ p.vars, v < c ∧ v ∈ S) →
      MvPolynomial.eval (fun v => if v < c then run Pi u v else 0) p = MvPolynomial.eval (run Pi u) p := fun p hp =>
    MvPolynomial.hom_congr_vars (by ext; simp) (fun i hi _ => by simp [(hp i hi).1]) rfl
  cases e : Pi c with
  | inp => trivial
  | pol p => rw [e] at r; simp only [Gate.Holds]; rw [run, e]; simp only [ev p r, sub_self]
  | inv p => rw [e] at r; exact (inv_gate _ _).mpr (by rw [run, e]; simp only [ev p r])

/-- **Lemma 2.** In every assignment that satisfies the emitted constraints, each cell has the value
that the program computes from the declared inputs. -/
theorem determinism (Pi : ℕ → Gate F) (S : Set ℕ) (hS : Cone Pi S) (w u : ℕ → F) (h : Sat Pi S w)
    (hi : ∀ c ∈ S, Pi c = .inp → w c = u c) : ∀ c ∈ S, w c = run Pi u c :=
  det Pi S hS w _ h (run_sat Pi S hS u) fun c hc e => by rw [run_inp u e, hi c hc e]

/-- The two cells of an S-box, y = x⁻¹ and y^16, pass the syntax check and have these values. -/
theorem sbox_cells (u : ℕ → F) :
    let Pi : ℕ → Gate F := fun c => match c with
      | 1 => .inv (MvPolynomial.X 0) | 2 => .pol (MvPolynomial.X 1 ^ 16) | _ => .inp
    Cone Pi {0, 1, 2} ∧ run Pi u 1 = (u 0)⁻¹ ∧ run Pi u 2 = (u 0)⁻¹ ^ 16 := by
  intro Pi
  have r0 : run Pi u 0 = u 0 := run_inp u rfl
  have r1 : run Pi u 1 = (u 0)⁻¹ := by rw [run]; simp [Pi, r0]
  refine ⟨?_, r1, by rw [run]; simp [Pi, r1]⟩
  rintro c (rfl | rfl | rfl) v hv
  · simp [Pi, Gate.reads] at hv
  · simp [Pi, Gate.reads, MvPolynomial.vars_X] at hv; simp [hv]
  · have := MvPolynomial.vars_pow _ _ hv
    simp [MvPolynomial.vars_X] at this; simp [this]

/-- Dropping either inversion equation loses determinism. -/
theorem inv_needs_both : (∃ x y y' : F, y ≠ y' ∧ x ^ 2 * y = x ∧ x ^ 2 * y' = x) ∧
    ∃ x y y' : F, y ≠ y' ∧ x * y ^ 2 = y ∧ x * y' ^ 2 = y' := ⟨⟨0, 0, 1, by simp⟩, 1, 0, 1, by simp⟩

open Polynomial in
/-- The byte check x16 = x^16, x16^16 = x leaves at most 256 values. -/
theorem byte_dom (T : Finset F) (h : ∀ x ∈ T, ∃ x16, x16 = x ^ 16 ∧ x16 ^ 16 = x) : T.card ≤ 256 := by
  have d : (X ^ 256 - X : F[X]).natDegree = 256 := FiniteField.X_pow_card_sub_X_natDegree_eq F (by norm_num)
  rw [← d]
  refine card_le_degree_of_subset_roots fun x hx => ?_
  obtain ⟨_, rfl, e⟩ := h x hx
  rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F (by norm_num))]
  simp only [IsRoot, eval_sub, eval_pow, eval_X]
  rw [← pow_mul] at e; exact sub_eq_zero.mpr e

/-- **Lemma 2, the byte check.** It holds exactly on the subfield with 256 elements. -/
theorem byte_check {B : Type*} [Field B] [Fintype B] (hB : Fintype.card B = 256) (φ : B →+* F) (x : F) :
    (∃ x16, x16 = x ^ 16 ∧ x16 ^ 16 = x) ↔ x ∈ φ.range := by
  classical
  have back : ∀ y ∈ φ.range, ∃ x16, x16 = y ^ 16 ∧ x16 ^ 16 = y := by
    rintro _ ⟨b, rfl⟩
    refine ⟨_, rfl, ?_⟩
    rw [← pow_mul, ← map_pow, show 16 * 16 = Fintype.card B from hB.symm, FiniteField.pow_card]
  refine ⟨fun h => by_contra fun n => ?_, back x⟩
  have m : x ∉ univ.image φ := fun m => n (by obtain ⟨b, -, e⟩ := mem_image.mp m; exact ⟨b, e⟩)
  have := byte_dom (insert x (univ.image φ)) fun y hy => by
    rcases mem_insert.mp hy with rfl | hy
    · exact h
    · obtain ⟨b, -, e⟩ := mem_image.mp hy; exact back y ⟨b, e⟩
  rw [card_insert_of_notMem m, card_image_of_injective _ φ.injective, card_univ, hB] at this
  omega

/-- The range check on an amount v, which a binary field holds as V = g^v: bit cells force v < 2^n. -/
theorem range_gadget [CharP F 2] (g : F) (n : ℕ) (b : ℕ → F) (hb : ∀ j < n, b j * b j = b j) :
    ∃ v < 2 ^ n, ∏ j ∈ range n, (1 + b j * (g ^ 2 ^ j + 1)) = g ^ v := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, e⟩ := ih fun j hj => hb j (by omega)
    rw [prod_range_succ, e]
    have two : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
    by_cases z : b n = 0
    · exact ⟨v, by omega, by simp [z]⟩
    · have : b n = 1 := mul_left_cancel₀ z (by rw [mul_one]; exact hb n (by omega))
      exact ⟨v + 2 ^ n, by omega, by rw [this, pow_add]; linear_combination g ^ v * two⟩

/-- The balance of one slot, in the exponent: amounts below 2^52 and |net| < 2^53 cannot wrap around. -/
theorem exp_balance (g : F) (hg : 2 ^ 55 ≤ orderOf g) (i₁ i₂ o₁ o₂ : ℕ) (net : ℤ) (h₁ : i₁ < 2 ^ 52) (h₂ : i₂ < 2 ^ 52)
    (h₃ : o₁ < 2 ^ 52) (h₄ : o₂ < 2 ^ 52) (hn : |net| < 2 ^ 53)
    (bal : g ^ i₁ * g ^ i₂ = g ^ o₁ * g ^ o₂ * g ^ net) : (i₁ : ℤ) + i₂ = o₁ + o₂ + net := by
  have g0 : g ≠ 0 := fun e => by simp [e] at hg
  have u : (Units.mk0 g g0) ^ ((i₁ : ℤ) + i₂ - (o₁ + o₂ + net)) = 1 := by
    ext
    have := zpow_ne_zero net g0
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one, zpow_sub₀ g0, zpow_add₀ g0, zpow_natCast]
    rw [bal]; field_simp
  rw [← orderOf_dvd_iff_zpow_eq_one, ← orderOf_units, Units.val_mk0] at u
  have big : (2 : ℤ) ^ 55 ≤ orderOf g := by exact_mod_cast hg
  have := Int.eq_zero_of_abs_lt_dvd u (by rw [abs_lt] at hn ⊢; constructor <;> omega)
  omega

/-- Without the range check the balance does wrap around: an output worth the order of g balances against nothing. -/
theorem balance_needs_range (g : F) : g ^ 0 * g ^ 0 = g ^ orderOf g * g ^ 0 * g ^ (0 : ℤ) := by
  simp [pow_orderOf_eq_one]
end GateProgram
#print axioms GateProgram.determinism
#print axioms GateProgram.run_sat
#print axioms GateProgram.sbox_cells
#print axioms GateProgram.byte_check
#print axioms GateProgram.range_gadget
#print axioms GateProgram.exp_balance
