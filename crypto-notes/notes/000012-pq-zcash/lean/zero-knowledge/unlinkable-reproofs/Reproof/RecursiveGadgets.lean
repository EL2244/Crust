import Reproof.RecursiveProgram
/-! Product counts for powers, Lagrange values, multilinear extensions and the sumcheck chain. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Comp
variable {F : Type} [Field F] {U Y : Type} [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y]
  {s s' : ℕ}

theorem congr {f g : U → Y} (h : Comp F s f) (e : ∀ u, f u = g u) : Comp F s g := funext e ▸ h

theorem powers : ∀ m : ℕ, Comp F m fun (v : F × F) (i : Fin m) => v.1 * v.2 ^ (i : ℕ)
  | 0 => (aff (f := fun _ => 0) (by fun_prop)).congr fun _ => Subsingleton.elim _ _
  | m + 1 => by
    have := (((powers m).comp ((mul₀ (f := fun v : F × F => v.1) (g := fun v => v.2) (by fun_prop)
      (by fun_prop)).post (g := fun v => (v.2, v.1.2)) (by fun_prop))).post
      (g := fun v => (Fin.cons v.1.1 v.2 : Fin (m + 1) → F)) (by fun_prop)).mono (add_comm 1 m).le
    refine this.congr fun v => funext fun i => Fin.cases (by simp) (fun i => ?_) i
    simp [pow_succ]; ring

theorem squares : ∀ m : ℕ, Comp F m fun (z : F) (i : Fin m) => z ^ 2 ^ (i : ℕ)
  | 0 => (aff (f := fun _ => 0) (by fun_prop)).congr fun _ => Subsingleton.elim _ _
  | m + 1 => by
    have := (((squares m).comp (mul₀ (f := fun v : F => v) (g := fun v => v) (by fun_prop)
      (by fun_prop))).post
      (g := fun v => (Fin.cons v.1 v.2 : Fin (m + 1) → F)) (by fun_prop)).mono (add_comm 1 m).le
    refine this.congr fun v => funext fun i => Fin.cases (by simp) (fun i => ?_) i
    simp [pow_succ, pow_mul, mul_pow]

theorem prodFin : ∀ m : ℕ, Comp F m fun v : Fin m → F => ∏ i, v i
  | 0 => (aff (f := fun _ => 1) (by fun_prop)).congr fun _ => by simp
  | m + 1 => by
    have := (aff (f := fun v : Fin (m + 1) → F => v 0) (by fun_prop)).mul
      ((prodFin m).on (f := fun v : Fin (m + 1) → F => Fin.tail v) (by fun_prop))
    exact (this.mono (by simp)).congr fun v => by simp [Fin.prod_univ_succ, Fin.tail]

/-- all products that omit one factor, and the full product -/
theorem allBut : ∀ m : ℕ, Comp F (3 * m) fun v : F × (Fin m → F) =>
    (fun i => v.1 * ∏ j ∈ univ.erase i, v.2 j, ∏ j, v.2 j)
  | 0 => (aff (f := fun _ => (0, 1)) (by fun_prop)).congr fun _ =>
      Prod.ext (Subsingleton.elim _ _) (by simp)
  | m + 1 => by
    have a := (allBut m).comp ((mul₀ (f := fun v : F × (Fin (m + 1) → F) => v.1) (g := fun v => v.2 0)
      (by fun_prop) (by fun_prop)).post (g := fun v => (v.2, Fin.tail v.1.2)) (by fun_prop))
    have b := a.bind (((mul₀ (f := fun v : (F × (Fin (m + 1) → F)) × (Fin m → F) × F => v.1.1)
      (g := fun v => v.2.2) (by fun_prop) (by fun_prop)).pair (mul₀ (f := fun v => v.1.2 0)
      (g := fun v => v.2.2) (by fun_prop) (by fun_prop))).post
      (g := fun v => ((Fin.cons v.2.1 v.1.2.1 : Fin (m + 1) → F), v.2.2)) (by fun_prop))
    refine (b.mono (by omega)).congr fun v => Prod.ext (funext fun i => ?_) ?_
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [Fin.tail, Fin.univ_succ, prod_map]
      · simp only [Fin.cons_succ, Fin.tail, Fin.univ_succ, cons_eq_insert]
        rw [erase_insert_of_ne (Fin.succ_ne_zero i).symm, prod_insert (by simp), mul_assoc]
        congr 2
        rw [show i.succ = (⟨Fin.succ, Fin.succ_injective _⟩ : _ ↪ _) i from rfl, ← map_erase, prod_map]
        rfl
    · simp [Fin.tail, Fin.prod_univ_succ]

theorem dot {ι : Type} [Fintype ι] {f g : U → ι → F} (hf : Aff F f) (hg : Aff F g) :
    Comp F (Fintype.card ι) fun u => ∑ i, f u i * g u i := by
  simpa using sum (s := 1) (f := fun u i => f u i * g u i) fun i =>
    mul₀ (by fun_prop) (by fun_prop)

/-- scalar times vector, in a space of dimension d -/
theorem smul [FiniteDimensional F Y] {f : U → F} {g : U → Y} (hf : Aff F f) (hg : Aff F g) :
    Comp F (Module.finrank F Y) fun u => f u • g u := by
  let e := (Module.finBasis F Y).equivFun
  have := (pi (s := 1) (f := fun u i => f u * e (g u) i) fun i =>
    mul₀ hf (by fun_prop)).post (g := fun v => e.symm v.2) (by fun_prop)
  refine (this.mono (by simp)).congr fun u => ?_
  rw [e.symm_apply_eq, map_smul]; rfl

theorem comb [FiniteDimensional F Y] {ι : Type} [Fintype ι] {f : U → ι → F} {g : U → ι → Y}
    (hf : Aff F f) (hg : Aff F g) :
    Comp F (Fintype.card ι * Module.finrank F Y) fun u => ∑ i, f u i • g u i :=
  sum fun i => smul (by fun_prop) (by fun_prop)

theorem mle : ∀ n : ℕ, Comp F (2 ^ n - 1) fun v : ((Fin n → Bool) → F) × (Fin n → F) => mle v.1 v.2
  | 0 => (aff (f := fun v => v.1 default) (by fun_prop)).congr fun v => by
      simp [Reproofs.mle]; exact congrArg _ (Subsingleton.elim _ _)
  | n + 1 => by
    let h := fun b : Bool => (mle n).on
      (f := fun v : ((Fin (n + 1) → Bool) → F) × (Fin (n + 1) → F) =>
        (fun z => v.1 (Fin.cons b z), Fin.tail v.2)) (by fun_prop)
    have a := ((h false).pair (h true)).bind ((mul₀ (f := fun v => v.1.2 0)
      (g := fun v => v.2.2 - v.2.1) (by fun_prop) (by fun_prop)).post
      (g := fun v => v.1.2.1 + v.2) (by fun_prop))
    refine (a.mono (by have := Nat.one_le_two_pow (n := n); omega)).congr fun v => ?_
    simp only [Reproofs.mle]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail, ite_true, Bool.false_eq_true, ite_false, mul_sub, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring

theorem gamEnd : ∀ n : ℕ, Comp F (2 * n) fun v : (Fin n → F) × (Fin n → F × F) × F =>
    gamEnd v.1 v.2.1 v.2.2
  | 0 => (aff (f := fun v => v.2.2) (by fun_prop)).congr fun v => by simp [Reproofs.gamEnd]
  | n + 1 => by
    have a := (mul₀ (f := fun v : (Fin (n + 1) → F) × (Fin (n + 1) → F × F) × F => v.1 0)
      (g := fun v => (v.2.1 0).2) (by fun_prop) (by fun_prop)).bind
      ((mul₀ (f := fun v => v.1.1 0)
        (g := fun v => v.1.2.2 - 2 * (v.1.2.1 0).1 - (v.1.2.1 0).2 + v.2)
        (by fun_prop) (by fun_prop)).post
      (g := fun v => (Fin.tail v.1.1.1, Fin.tail v.1.1.2.1, (v.1.1.2.1 0).1 + v.2)) (by fun_prop))
    refine (((gamEnd n).comp a).mono (by omega)).congr fun v => ?_
    simp only [Reproofs.gamEnd, List.ofFn_succ, List.foldl_cons, Fin.tail, gpoly]
    congr 1; ring

/-- the values at ζ of the Lagrange basis of I, without division -/
theorem lagrange (I : Finset F) :
    Comp F (3 * I.card) fun (ζ : F) (a : I) => (Lagrange.basis I id a).eval ζ := by
  let e := I.equivFin
  have := ((allBut I.card).on (f := fun ζ : F => (1, fun j => ζ - e.symm j)) (by fun_prop)).post
    (g := fun v (a : I) => (∏ b ∈ I.erase a, ((a : F) - b)⁻¹) * v.2.1 (e a)) (by fun_prop)
  refine this.congr fun ζ => funext fun a => ?_
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
    prod_mul_distrib, id, one_mul]
  congr 1
  refine prod_bij (fun j _ => (e.symm j : F)) (fun j hj => ?_) (fun _ _ _ _ h => ?_)
    (fun b hb => ⟨e ⟨b, mem_of_mem_erase hb⟩, ?_, by simp⟩) fun _ _ => rfl
  · refine mem_erase.mpr ⟨fun h => ne_of_mem_erase hj ?_, (e.symm j).2⟩
    rw [← Subtype.ext h, e.apply_symm_apply]
  · exact e.symm.injective (Subtype.ext h)
  · refine mem_erase.mpr ⟨fun h => ne_of_mem_erase hb ?_, mem_univ _⟩
    exact congrArg Subtype.val (e.injective h)

/-- any power by repeated squaring -/
theorem pow : ∀ b m : ℕ, m < 2 ^ b → Comp F (2 * b) fun z : F => z ^ m
  | 0, m, h => by
    obtain rfl : m = 0 := by simpa using h
    exact (aff (f := fun _ => 1) (by fun_prop)).congr fun _ => by simp
  | b + 1, m, h => by
    have a := (pow b (m / 2) (by omega)).bind ((mul₀ (f := fun v => v.2) (g := fun v => v.2)
      (by fun_prop) (by fun_prop)).mul (aff (f := fun v => if m % 2 = 1 then v.1 else 1) (by fun_prop)))
    refine (a.mono (by omega)).congr fun z => ?_
    conv_rhs => rw [← Nat.div_add_mod m 2]
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e] <;> ring
end Reproofs.Comp
