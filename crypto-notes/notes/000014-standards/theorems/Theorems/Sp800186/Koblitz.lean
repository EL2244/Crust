import Theorems.Sp800186.BinaryCurves

/-! G.2: scalar multiplication on Koblitz curves. -/
namespace Standards.Sp800186.Koblitz
open BinaryWeierstrass

theorem s_spec (a i : Fin 2) : s a i 0 = 0 ∧ s a i 1 = 1 - i.val ∧
    ∀ m, s a i (m + 2) = μ a * s a i (m + 1) - 2 * s a i m + (-1) ^ i.val := ⟨rfl, rfl, fun _ => rfl⟩

theorem V_spec (a : Fin 2) : V a 0 = 2 ∧ V a 1 = μ a ∧ ∀ m, V a (m + 2) = μ a * V a (m + 1) - 2 * V a m :=
  ⟨rfl, rfl, fun _ => add_zero _⟩

theorem values : [(1, 163), (0, 233), (0, 283), (0, 409), (0, 571)].map (fun (a, m) => [s a 0 m, s a 1 m, V a m]) =
    [[2579386439110731650419537,
      -755360064476226375461594,
      -4845466632539410776804317],
     [-27859711741434429761757834964435883,
      -44192136247082304936052160908934886,
      -137381546011108235394987299651366779],
     [-665981532109049041108795536001591469280025,
      1155860054909136775192281072591609913945968,
      7777244870872830999287791970962823977569917],
     [-18307510456002382137810317198756461378590542487556869338419259,
      -8893048526138304097196653241844212679626566100996606444816790,
      10457288737315625927447685387048320737638796957687575791173829],
     [-3737319446876463692429385892476115567147293964596131024123406420235241916729983261305,
      -31918577064464160995381459594895967413196891214856465861056511758982848515832612248752,
      -148380926981691413899619140297051490364542574180493936232912339534208516828973111459843]] := by
  decide +kernel

/-- `V(m)` is the trace of the curve. -/
theorem V_eq_tr : V 1 163 = tr F163.q K163.h K163.n ∧ V 0 233 = tr F233.q K233.h K233.n ∧ V 0 283 = tr F283.q K283.h K283.n ∧
    V 0 409 = tr F409.q K409.h K409.n ∧ V 0 571 = tr F571.q K571.h K571.n := by
  decide +kernel

theorem curve_eq : K163.binaryWeierstrass = curve 1 ∧ K233.binaryWeierstrass = curve 0 ∧ K283.binaryWeierstrass = curve 0 ∧
    K409.binaryWeierstrass = curve 0 ∧ K571.binaryWeierstrass = curve 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {m : ℕ} {r : BitVec m} [Fact (Irreducible (modulus r))] {a : Fin 2}

instance : (curve (r := r) a).Smooth := ⟨one_ne_zero⟩

/-- `τ` as an endomorphism of the group of points. -/
noncomputable def frobenius (a : Fin 2) : (curve (r := r) a).Point →+ (curve (r := r) a).Point :=
  have ha : (curve (r := r) a).a ^ 2 = (curve a).a := by simp [curve]
  .mk' (fun P => ⟨τ P.1, by
      obtain ⟨_ | ⟨x, y⟩, h⟩ := P
      exacts [trivial, by simp only [τ, OnCurve, show (curve (r := r) a).b = 1 from rfl] at h ⊢; grind]⟩)
    fun P Q => Subtype.ext (by
      obtain ⟨_ | ⟨x₁, y₁⟩, _⟩ := P <;> obtain ⟨_ | ⟨x₂, y₂⟩, _⟩ := Q <;> try rfl
      have inj (x y : GF2 m r) : x ^ 2 = y ^ 2 ↔ x = y := (frobenius_inj (GF2 m r) 2).eq_iff
      simp only [Point.val_add, add, τ, ← CharTwo.add_sq, inj, ← div_pow, ← apply_ite (· ^ 2)]
      by_cases e : x₁ = x₂ ∧ y₂ = x₁ + y₁ <;> simp only [e, and_self, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq]
      generalize (if x₁ = x₂ then _ else _ : GF2 m r) = l
      grind)

private theorem μ_eq (a : Fin 2) : a = 0 ∧ μ a = -1 ∨ a = 1 ∧ μ a = 1 := by revert a; decide

private theorem slope (x l A : GF2 m r) (hA : A = 0 ∨ A = 1) (h : (l * x) ^ 2 + x * (l * x) = x ^ 3 + A * x ^ 2 + 1) :
    let x₃ := (x + l) ^ 2 + (x + l) + A
    ∃ L, ((l * x) ^ 2) ^ 2 + ((l * x) ^ 2 + A * x ^ 2) = L * ((x ^ 2) ^ 2 + x ^ 2) ∧
      L ^ 2 + L + (x ^ 2) ^ 2 + x ^ 2 + A = x₃ ∧
      L * ((x ^ 2) ^ 2 + x₃) + x₃ + ((l * x) ^ 2) ^ 2 = x₃ + (x ^ 2 + (x + l + 1) * x₃) := by
  refine ⟨x ^ 2 * ((l * x) ^ 2 + A * x ^ 2 + x ^ 2 + (x + l + 1) * ((x + l) ^ 2 + (x + l) + A)), ?_, ?_, ?_⟩ <;>
    rcases hA with rfl | rfl <;> grind

/-- The points `τ² P`, `-μ τ P` and `2 P` are on a line. -/
private theorem collinear (B : BinaryWeierstrass (GF2 m r)) (hA : B.a = 0 ∨ B.a = 1) {x y : GF2 m r}
    (h : y ^ 2 + x * y = x ^ 3 + B.a * x ^ 2 + 1) :
    B.add (some ((x ^ 2) ^ 2, (y ^ 2) ^ 2)) (some (x ^ 2, y ^ 2 + B.a * x ^ 2)) = neg (B.add (some (x, y)) (some (x, y))) := by
  by_cases h₀ : x = 0
  · have : (y + 1) ^ 2 = 0 := by grind
    have : y = 1 := by grind
    simp [add, neg, *]
  rw [add_self h₀]
  by_cases h₁ : x = 1
  · subst h₁
    rw [show (y ^ 2) ^ 2 = y by grind, show y ^ 2 + B.a * 1 ^ 2 = y by grind, one_pow, one_pow, add_self h₀]
    simp only [neg, Option.some.injEq, Prod.mk.injEq]; grind
  have n : (x ^ 2) ^ 2 + x ^ 2 ≠ 0 := by
    rw [show (x ^ 2) ^ 2 + x ^ 2 = (x * (x + 1)) ^ 2 by grind]; grind
  obtain ⟨l, rfl⟩ : ∃ l, l * x = y := ⟨_, div_mul_cancel₀ y h₀⟩
  obtain ⟨L, h₂, h₃, h₄⟩ := slope x l B.a hA h
  rw [add_of_ne (by grind)]
  simp only [neg, mul_div_cancel_right₀ _ h₀, (div_eq_iff n).2 h₂, h₃, h₄]

/-- `τ² - μ τ + 2 = 0`. -/
theorem frobenius_frobenius (P : (curve (r := r) a).Point) :
    frobenius a (frobenius a P) = μ a • frobenius a P - 2 • P := by
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm, add_eq_zero_iff_eq_neg, sub_eq_add_neg, ← neg_smul, two_nsmul]
  obtain ⟨_ | ⟨x, y⟩, h⟩ := P
  · change frobenius a (frobenius a 0) + _ • frobenius a 0 = -(0 + 0); simp
  have : (-μ a • frobenius a ⟨_, h⟩).1 = some (x ^ 2, y ^ 2 + (curve (r := r) a).a * x ^ 2) := by
    rcases μ_eq a with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> simp only [e, neg_neg, curve]
    exacts [by simp; rfl, by simp [add_comm]; rfl]
  refine Subtype.ext ?_
  rw [Point.val_add, this]
  exact collinear _ (by simp [curve, em']) h

theorem frobenius_iterate (P : (curve (r := r) a).Point) : (frobenius a)^[m] P = P := by
  have (k : ℕ) : ((frobenius a)^[k] P).1 = P.1.map fun (x, y) => (x ^ 2 ^ k, y ^ 2 ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']; change τ _ = _
      rw [ih]; rcases P.1 with _ | _ <;> simp [τ, pow_succ, pow_mul]
  exact Subtype.ext (by simp [this, GF2.pow_card])

/-- The loop adds `(r₀ + r₁ τ) P₀` to `Q`. -/
theorem while_eq (r₀ r₁ : ℤ) (Q P₀ : (curve (r := r) a).Point) :
    mul.while a r₀ r₁ Q.1 P₀.1 = (Q + r₀ • P₀ + r₁ • frobenius a P₀).1 := by
  generalize hQ : Q.1 = Q', hP : P₀.1 = P'
  fun_induction mul.while a r₀ r₁ Q' P' generalizing Q P₀ with
  | case2 r₀ r₁ _ _ h => simp_all
  | case1 r₀ r₁ _ _ h u r Q₁ Q₂ ih =>
    subst hQ hP
    have hu : u = 0 ∨ u = 1 ∨ u = -1 := by simp only [u]; split <;> omega
    obtain ⟨t, ht⟩ : ∃ t, r = 2 * t := ⟨r / 2, by simp only [r, u]; split <;> omega⟩
    rw [ih (Q + u • P₀) (frobenius a P₀) _ rfl, frobenius_frobenius, show r₀ = 2 * t + u by omega, ht,
      show μ a * (2 * t) / 2 = μ a * t by rw [mul_left_comm, Int.mul_ediv_cancel_left _ two_ne_zero],
      show -(2 * t) / 2 = -t by omega]
    · congr 1; module
    · rcases hu with e | e | e <;> simp [Q₂, Q₁, e] <;> rfl

/-- `(s₀ + μ s₁) - s₁ τ = (τ^k - 1) / (τ - 1)`. -/
private theorem delta (P : (curve (r := r) a).Point) (k : ℕ) :
    let D := (s a 0 k + μ a * s a 1 k) • P - s a 1 k • frobenius a P
    frobenius a D - D = (frobenius a)^[k] P - P := by
  have step (k) : s a 1 (k + 1) = -s a 0 k ∧ s a 0 (k + 1) = 1 + 2 * s a 1 k + μ a * s a 0 k := by
    induction k with
    | zero => simp [(s_spec a _).1, (s_spec a _).2.1]
    | succ k ih => simp only [(s_spec a _).2.2, ih.1, ih.2]; simp; constructor <;> ring
  induction k with
  | zero => simp [(s_spec a _).1]
  | succ k ih =>
    have := congrArg (frobenius a) ih
    simp only [Function.iterate_succ_apply', step, map_sub, map_zsmul, map_nsmul, frobenius_frobenius] at this ⊢
    linear_combination (norm := module) this

/-- The algorithm gives `k P` for every point of odd order. -/
theorem mul_eq {n : ℕ} (odd : n % 2 = 1) (C k : ℕ) (hC) {P} (h : (curve (r := r) a).OnCurve P)
    (hn : (curve a).mul n P = none) : mul a C k P hC = (curve a).mul k P := by
  lift P to (curve (r := r) a).Point using h
  have hn : n • P = 0 := Subtype.ext ((Point.val_nsmul ..).trans hn)
  have d := delta P m
  simp only [frobenius_iterate, sub_self, sub_eq_zero] at d
  set D := (s a 0 m + μ a * s a 1 m) • P - s a 1 m • frobenius a P with hD
  have four : 4 • D = 0 := by
    have := frobenius_frobenius D
    rw [d, d] at this
    rcases μ_eq a with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at this
    exacts [by linear_combination (norm := module) this, by linear_combination (norm := module) 2 • this]
  have zero : D = 0 := by
    have : n • D = 0 := by
      rw [hD, nsmul_sub, smul_comm, smul_comm n, ← map_nsmul, hn]; simp
    have : (n * n) • D = 0 := by rw [mul_nsmul, this, nsmul_zero]
    rwa [← Nat.div_add_mod (n * n) 4, add_nsmul, mul_nsmul, four, nsmul_zero, zero_add,
      show n * n % 4 = 1 by rw [Nat.mul_mod]; rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with e | e <;> rw [e],
      one_nsmul] at this
  obtain ⟨q₀, q₁, e⟩ : ∃ q₀ q₁, reduce a m C k =
      (k - (s a 0 m + μ a * s a 1 m) * q₀ - 2 * s a 1 m * q₁, s a 1 m * q₀ - s a 0 m * q₁) := by
    simp only [reduce]; split_ifs <;> exact ⟨_, _, rfl⟩
  rw [mul, e, ← Point.val_nsmul]
  refine (while_eq _ _ 0 P).trans (congrArg _ ?_)
  rw [hD] at zero
  have := congrArg (frobenius a) zero
  simp only [map_sub, map_zsmul, map_zero, frobenius_frobenius] at this
  linear_combination (norm := module) -q₀ • zero - q₁ • this

theorem mul_eq_of_valid {odd} (D : Domain (.binary m r odd)) [h : D.Valid] (e : D.binaryWeierstrass = curve a) (C k : ℕ) (hC)
    {P} (hP : D.OnCurve P) (hn : D.mul D.n P = none) : mul a C k P hC = D.mul k P :=
  (mul_eq (h.prime.eq_two_or_odd.resolve_left h.two_lt.ne') C k hC (e ▸ hP) (e ▸ hn)).trans (e ▸ rfl)

/-- The point of order two shows that the condition on the order is needed. -/
theorem mul_ne : mul 1 6 (2 ^ 81) (some (0, 1)) ≠ K163.mul (2 ^ 81) (some (0, 1)) := by decide +kernel

end Standards.Sp800186.Koblitz
