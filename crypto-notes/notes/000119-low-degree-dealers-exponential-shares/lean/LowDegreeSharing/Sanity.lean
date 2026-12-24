import LowDegreeSharing.LowerBound
import LowDegreeSharing.Tightness

/-!
# Checks on the definitions

* Can a property and its negation both hold for almost all access structures? No: `AlmostAll.not_compl`.
* Can a scheme that leaks or fails pass? A scheme realizes at most one access structure, and a protocol at most one
  function: `Scheme.Realizes.unique`, `Disclosure.Realizes.unique`. Splitting a bit into two summands realizes "both
  parties" and not "either party": `additive_realizes_both`.
* Are the textbook schemes covered? Shamir's scheme is linear and perfect, with one field element for each party:
  `shamir_realizes`. Every function has a perfect protocol of degree 1, for any number of servers:
  `Disclosure.exists_linear`. A recovery that tosses coins counts, at twice its error: `Reveals.of_randomized`.
* Does functional degree tell degrees apart? The product of two bits has degree 2 and not 1: `product_has_degree_two`.
  For almost every access structure, a dealer of degree 2 beats every dealer of degree 1: `quadratic_beats_linear`.
* Do polynomial servers, and dealers whose parts use different fields, have low degree?
  `Disclosure.serversHaveDegree_of_polynomial`, `Scheme.hasDegree_of_parts`.
* The groups may be chosen freely. Does every dealer have a degree for some choice? No, and Theorem 6.1 covers a dealer
  that has none: `signs_need_coins`.
* A perfect scheme has `κ = 6`: `extraBits_perfect`.
-/

namespace LowDegreeSharing

variable {n : ℕ} {δ ε : ℝ}

theorem extraBits_perfect : extraBits 0 0 = 6 := by simp [extraBits, gap]

theorem AlmostAll.not_compl {p : ∀ n, AccessStructure n → Prop} (hp : AlmostAll p) : ¬AlmostAll fun n Γ => ¬p n Γ := by
  intro hq
  have never (n : ℕ) : (fraction n fun _ => False) = 0 := Law.pr_eq_zero _ fun _ => id
  simpa [AlmostAll, never] using hp.and hq

/-! ## Correctness and privacy exclude each other -/

theorem Reveals.not_hides {S G V : Type} [Nontrivial S] [Finite G] [Nonempty G] {view : S → G → V}
    (errors : SmallErrors δ ε) (reveals : Reveals view δ) : ¬Hides view ε := fun hides => by
  obtain ⟨s₀, s₁, distinct⟩ := exists_pair_ne S
  linarith [reveals.le_statDist distinct, hides s₀ s₁, errors.2.2]

theorem Scheme.Realizes.unique {P : Scheme n} {Γ Γ' : AccessStructure n} (errors : SmallErrors δ ε)
    (h : P.Realizes Γ δ ε) (h' : P.Realizes Γ' δ ε) : Γ = Γ' := by
  ext A
  exact ⟨fun hA => by_contra fun hA' => (h.reveals A hA).not_hides errors (h'.hides A hA'),
    fun hA => by_contra fun hA' => (h'.reveals A hA).not_hides errors (h.hides A hA')⟩

theorem Disclosure.Realizes.unique {k : ℕ} {X : Fin k → Type} {P : Disclosure X} {f f' : (∀ i, X i) → Bool}
    (errors : SmallErrors δ ε) (h : P.Realizes f δ ε) (h' : P.Realizes f' δ ε) : f = f' := by
  ext x
  cases hx : f x <;> cases hx' : f' x
  exacts [rfl, absurd (h.hides x hx) ((h'.reveals x hx').not_hides errors),
    absurd (h'.hides x hx') ((h.reveals x hx).not_hides errors), rfl]

/-- Any party suffices. -/
def anyParty (n : ℕ) : AccessStructure n := ⟨Finset.Nonempty, Finset.not_nonempty_empty, fun _ _ sub h => h.mono sub⟩

/-- Both parties are needed. -/
def bothParties : AccessStructure 2 :=
  ⟨fun A => 0 ∈ A ∧ 1 ∈ A, fun h => Finset.notMem_empty _ h.1, fun _ _ sub h => ⟨sub h.1, sub h.2⟩⟩

/-- One party gets `r` and the other `r + s`. -/
abbrev additive : Scheme 2 where
  Secret := ZMod 2
  Randomness := ZMod 2
  Share _ := ZMod 2
  deal s r i := if i = 0 then r else r + s

theorem additive_realizes_both : additive.HasDegree 1 ∧ additive.size = 2 ∧ additive.Realizes bothParties 0 0 ∧
    ¬additive.Realizes (anyParty 2) (1 / 4) (1 / 4) := by
  have realizes (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : additive.Realizes bothParties δ ε := by
    refine ⟨fun A hA => (Reveals.of_determined (S := ZMod 2) fun s r s' r' same => ?_).imp fun _ right s =>
      (sub_le_sub_left hδ 1).trans (right s), fun A hA s s' =>
        (Hides.of_permutation (S := ZMod 2) (G := ZMod 2) (fun s s' => ?_) s s').trans hε⟩
    · have first : r = r' := congrFun same ⟨0, hA.1⟩
      have second : r + s = r' + s' := congrFun same ⟨1, hA.2⟩
      exact add_left_cancel (first ▸ second)
    · by_cases h : 0 ∈ A
      · refine ⟨id, Function.injective_id, fun r => funext fun ⟨i, hi⟩ => ?_⟩
        obtain rfl : i = 0 := by_contra fun ne => hA ⟨h, (by omega : i = 1) ▸ hi⟩
        rfl
      · refine ⟨(· + (s - s')), add_left_injective _, fun r => funext fun ⟨i, hi⟩ => ?_⟩
        obtain rfl : i = 1 := by_contra fun ne => h ((by omega : i = 0) ▸ hi)
        show r + (s - s') + s' = r + s
        ring
  refine ⟨⟨inferInstance, inferInstance, fun s => ?_⟩, ?_, realizes 0 0 le_rfl le_rfl, fun h => ?_⟩
  · simp only [degreeLE_succ_iff, degreeLE_zero_iff]
    revert s
    decide
  · simp [Scheme.size, additive]
  · have same := h.unique (by norm_num [SmallErrors]) (realizes _ _ (by norm_num) (by norm_num))
    have : bothParties.Authorizes {0} := same ▸ Finset.singleton_nonempty 0
    exact absurd this.2 (by decide)

/-! ## Textbook schemes -/

/-- More than `k` parties are needed. -/
def moreThan (n k : ℕ) : AccessStructure n :=
  ⟨fun A => k < A.card, by simp, fun _ _ sub h => h.trans_le (Finset.card_le_card sub)⟩

/-- Shamir's scheme: party `i` gets the value at `point i` of a random polynomial of degree at most `k` whose constant
term is the secret. -/
abbrev shamir {F : Type} [Field F] [Finite F] (k : ℕ) (point : Fin n → F) : Scheme n where
  Secret := F
  Randomness := Fin k → F
  Share _ := F
  deal s r i := s + ∑ j, r j * point i ^ (j.1 + 1)

open Polynomial in
theorem shamir_realizes {F : Type} [Field F] [Finite F] (k : ℕ) {point : Fin n → F} (distinct : point.Injective)
    (nonzero : ∀ i, point i ≠ 0) :
    (shamir k point).IsJointlyPolynomial F 1 ∧ (shamir k point).Realizes (moreThan n k) 0 0 ∧
      (shamir k point).size = n * Real.logb 2 (Nat.card F) := by
  classical
  refine ⟨⟨.refl F, ⟨k, fun _ => 1, .refl _, fun _ => (Equiv.funUnique (Fin 1) F).symm⟩, fun i _ => ?_⟩,
    ⟨fun A hA => .of_determined (S := F) fun s r s' r' same => ?_,
      fun A hA => .of_permutation (S := F) (G := Fin k → F) fun s s' => ?_⟩, by simp [Scheme.size]⟩
  · exact (hasDegreeLE_apply none).add (.sum fun j _ => (hasDegreeLE_apply (some j)).mul_const _)
  · let p : F[X] := C (s - s') + ∑ j : Fin k, Polynomial.monomial (j.1 + 1) (r j - r' j)
    have degree : p.natDegree ≤ k := natDegree_add_le_of_degree_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans j.2)
    have zero : p = 0 := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (A.image point) (by
      simp only [Finset.forall_mem_image]
      intro i hi
      have : s + ∑ j, r j * point i ^ (j.1 + 1) = s' + ∑ j, r' j * point i ^ (j.1 + 1) := congrFun same ⟨i, hi⟩
      simp only [p, eval_add, eval_C, eval_finsetSum, eval_monomial, sub_mul, Finset.sum_sub_distrib]
      linear_combination this) (by rw [Finset.card_image_of_injective _ distinct]; exact degree.trans_lt hA)
    simpa [p, eval_finsetSum, sub_eq_zero] using congrArg (eval 0) zero
  · -- Add a multiple of `q - 1`, where `q` vanishes at the points of `A` and is 1 at 0.
    let q : F[X] := ∏ i ∈ A, (1 - C (point i)⁻¹ * X)
    have degree : q.natDegree < k + 1 := by
      refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_))
      · compute_degree
      · simpa using not_lt.1 hA
    refine ⟨fun r j => r j + (s' - s) * q.coeff (j.1 + 1), fun r r' h => funext fun j => add_right_cancel (congrFun h j),
      fun r => funext fun ⟨i, hi⟩ => ?_⟩
    have root : q.eval (point i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero hi (by simp [nonzero i])
    have one : q.coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero, q, eval_prod]
    rw [eval_eq_sum_range' degree, Finset.sum_range_succ', one, Finset.sum_range] at root
    show s' + ∑ j : Fin k, (r j + (s' - s) * q.coeff (j.1 + 1)) * point i ^ (j.1 + 1) =
      s + ∑ j : Fin k, r j * point i ^ (j.1 + 1)
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination (s' - s) * root

/-- For each input `y` with `f y`, split the secret into one summand for each server. A server sends the summands for
the inputs that agree with its own. -/
theorem Disclosure.exists_linear {k : ℕ} (X : Fin (k + 1) → Type) [∀ i, Finite (X i)] (f : (∀ i, X i) → Bool) :
    ∃ P : Disclosure X, P.Realizes f 0 0 ∧ P.ServersHaveDegree Set.univ 1 := by
  classical
  let send (i) (x : X i) (s : ZMod 2) (r : (∀ i, X i) × Fin (k + 1) → ZMod 2) (y : ∀ i, X i) : ZMod 2 :=
    if f y = true ∧ y i = x then (if i = 0 then s - ∑ j ∈ {0}ᶜ, r (y, j) else r (y, i)) else 0
  refine ⟨⟨ZMod 2, _, fun _ => (∀ i, X i) → ZMod 2, send⟩,
    ⟨fun x yes => .of_determined (S := ZMod 2) fun s r s' r' same => ?_,
      fun x no => .of_permutation (S := ZMod 2) fun s s' => ?_⟩,
    ⟨Pi.addCommGroup, fun i _ => ⟨Pi.addCommGroup, fun x s => .pi fun y => .of_polynomial (F := ZMod 2) ?_⟩⟩⟩
  · have same (i) : send i (x i) s r x = send i (x i) s' r' x := congrFun (congrFun same i) x
    have first := same 0
    simp only [send, yes, true_and, ite_true] at same first
    rw [Finset.sum_congr rfl fun j hj => by simpa [show j ≠ 0 by simpa using hj] using same j] at first
    exact sub_left_injective first
  · have missing (y) : ∃ j, f y = true → y j ≠ x j := by
      by_cases same : y = x
      · exact ⟨0, by simp [same, no]⟩
      · exact (Function.ne_iff.1 same).imp fun _ h _ => h
    choose absent missing using missing
    refine ⟨fun r => r + fun p => if p.2 = absent p.1 then s' - s else 0, add_left_injective _,
      fun r => funext fun i => funext fun y => ite_congr rfl (fun h => ?_) fun _ => rfl⟩
    have other : i ≠ absent y := fun same => missing y h.1 (same ▸ h.2)
    split_ifs with first
    · simp [Finset.sum_add_distrib, (first ▸ other).symm]
      ring
    · simp [other]
  · simp only [send]
    split_ifs
    exacts [(HasDegreeLEIn.const _).sub (.sum fun j _ => hasDegreeLE_apply _), hasDegreeLE_apply _, .const 0]

/-- A recovery that tosses coins can be replaced by a function, at twice the error: take the answer that it gives more
than half the time. -/
theorem Reveals.of_randomized {S G V : Type} [Nonempty S] [Finite G] [Nonempty G] {view : S → G → V}
    (recover : V → Law S) (right : ∀ s, 1 - δ ≤ ((law (view s)).bind recover).mass s) : Reveals view (2 * δ) := by
  classical
  refine ⟨fun v => if h : ∃ s, 1 / 2 < (recover v).mass s then h.choose else Classical.arbitrary S, fun s => ?_⟩
  have markov := (unif G).pr_ge_le (φ := fun r => 1 - (recover (view s r)).mass s)
    (fun r => sub_nonneg.2 (Law.mass_le_one _ _)) one_half_pos
  have mean : ((unif G).ex fun r => (recover (view s r)).mass s) = ((law (view s)).bind recover).mass s := rfl
  rw [Law.ex_sub, Law.ex_const, mean] at markov
  refine le_trans ?_ (Law.pr_mono (E := fun r => ¬1 / 2 ≤ 1 - (recover (view s r)).mass s) _ fun r likely => ?_)
  · rw [Law.pr_not]
    linarith [right s]
  · have some : ∃ t, 1 / 2 < (recover (view s r)).mass t := ⟨s, by linarith [not_le.1 likely]⟩
    beta_reduce
    rw [dite_eq_left some]
    by_contra differ
    have both := (recover (view s r)).pr_or_of_disjoint (E := (· = some.choose)) (F := (· = s))
      fun _ h h' => differ (h ▸ h')
    linarith [some.choose_spec, not_le.1 likely, (recover (view s r)).pr_le_one fun t => t = some.choose ∨ t = s,
      Law.mass_def (recover (view s r)) s, Law.mass_def (recover (view s r)) some.choose]

/-! ## Degree -/

theorem product_has_degree_two :
    DegreeLE (fun r : ZMod 2 × ZMod 2 => r.1 * r.2) 2 ∧ ¬DegreeLE (fun r : ZMod 2 × ZMod 2 => r.1 * r.2) 1 := by
  simp only [degreeLE_succ_iff, degreeLE_zero_iff]
  decide

open Filter Real in
/-- The lower bound for degree 1 fails without the limit on the degree. -/
theorem quadratic_beats_linear : AlmostAll fun n Γ => ∃ P : Scheme n, P.HasDegree 2 ∧ P.Realizes Γ 0 0 ∧
    ∀ Q : Scheme n, Q.HasDegree 1 → Q.Realizes Γ 0 0 → P.size < Q.size := by
  refine ((exponent_is_tight 2 (.inr rfl) (1 / 12) (by norm_num)).and
    (almostAll_exponent_le (δ := 0) (ε := 0) (by norm_num [SmallErrors]))).mono ?_
  filter_upwards [show ∀ᶠ n : ℕ in atTop, logb 2 n < n / 12 by growth] with n large Γ ⟨⟨P, poly, realizes, short⟩, bound⟩
  refine ⟨P, poly.isPolynomial.hasDegree, realizes, fun Q linear realizes => not_le.1 fun le => ?_⟩
  have := bound 1 _ Q le_rfl (by positivity) linear realizes (le.trans short)
  push_cast at this
  linarith

/-- A server whose message is a list of polynomials of degree `d` over a ring has degree `d`. -/
theorem Disclosure.serversHaveDegree_of_polynomial {k d m ℓ : ℕ} {X : Fin k → Type} {P : Disclosure X} {i : Fin k}
    {F : Type} [CommRing F] (randomness : (Fin m → F) ≃ P.Randomness) (message : P.Message i ≃ (Fin ℓ → F))
    (h : ∀ x s j, HasDegreeLE (fun r => message (P.send i x s (randomness r)) j) d) : P.ServersHaveDegree {i} d := by
  let G := randomness.symm.addCommGroup
  let H := message.addCommGroup
  refine ⟨G, ?_⟩
  rintro _ rfl
  refine ⟨H, fun x s => ?_⟩
  convert (DegreeLE.pi fun j => .of_polynomial (h x s j)).comp randomness.symm.addEquiv.toAddMonoidHom
    message.addEquiv.symm.toAddMonoidHom using 2 with r
  show _ = message.symm (message (P.send _ x s (randomness (randomness.symm r))))
  simp

/-- A dealer has degree `d` if each share has a part over each of several rings, made of polynomials of degree `d` in
random elements of that ring. -/
theorem Scheme.hasDegree_of_parts {ι : Type} {R : ι → Type} [∀ t, CommRing (R t)] {d : ℕ} {m : ι → ℕ}
    {length : Fin n → ι → ℕ} {P : Scheme n} (randomness : (∀ t, Fin (m t) → R t) ≃ P.Randomness)
    (share : ∀ i, P.Share i ≃ ∀ t, Fin (length i t) → R t)
    (h : ∀ s i t j, ∃ g, HasDegreeLE g d ∧ ∀ r, share i (P.deal s (randomness r) i) t j = g (r t)) : P.HasDegree d := by
  choose g degree value using h
  let G := randomness.symm.addCommGroup
  let H (i : Fin n) := (share i).addCommGroup
  refine ⟨G, H, fun s => .pi fun i => ?_⟩
  have parts : DegreeLE (fun (r : ∀ t, Fin (m t) → R t) t j => g s i t j (r t)) d := .pi fun t => .pi fun j =>
    (DegreeLE.of_polynomial (degree s i t j)).comp (Pi.evalAddMonoidHom (fun t => Fin (m t) → R t) t) (.id _)
  convert parts.comp randomness.symm.addEquiv.toAddMonoidHom (share i).addEquiv.symm.toAddMonoidHom using 2 with r
  refine (share i).eq_symm_apply.2 (funext fun t => funext fun j => ?_)
  simpa using value s i t j (randomness.symm r)

/-- Between groups of coprime orders, only the constant maps have a degree. -/
theorem DegreeLE.zero_of_coprime {G H : Type} [AddCommGroup G] [AddCommGroup H] {g : G → H} {d : ℕ}
    (coprime : (Nat.card G).Coprime (Nat.card H)) (h : DegreeLE g d) : DegreeLE g 0 := by
  induction d generalizing g with
  | zero => exact h
  | succ d ih =>
    refine degreeLE_zero_iff.2 fun a => ?_
    have constant := degreeLE_zero_iff.1 (ih (degreeLE_succ_iff.1 h a))
    -- Going once around the cycle of `a` adds the derivative `|G|` times.
    have walk (k : ℕ) : g (k • a) = g 0 + k • fwdDiff a g 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ← add_assoc, ← ih, ← constant (k • a), fwdDiff, add_sub_cancel]
    have around := walk (Nat.card G)
    rw [card_nsmul_eq_zero', left_eq_add] at around
    have order := Nat.eq_one_of_dvd_coprimes coprime (addOrderOf_dvd_of_nsmul_eq_zero around) (addOrderOf_dvd_natCard _)
    simpa [fwdDiff, sub_eq_zero] using order

/-- The share is 0 for one secret and a random sign, modulo 3, for the other. -/
abbrev signs : Scheme 1 where
  Secret := Bool
  Randomness := Unit × (Fin 1 → Bool)
  Share _ := ZMod 3
  deal s x _ := if s then 1 - 2 * (x.2 0).toNat else 0

theorem signs_need_coins :
    signs.Realizes (anyParty 1) 0 0 ∧ signs.HasDegreeWithCoins 1 ∧ ∀ d, ¬signs.HasDegree d := by
  refine ⟨⟨fun A ⟨i, hi⟩ => .of_determined fun s r s' r' same => ?_, fun A hA => ?_⟩,
    ⟨Unit, inferInstance, 1, .refl _, inferInstance, fun s =>
      ⟨fun _ _ _ => if s then 1 else 0, fun _ _ => .const _, ?_⟩⟩, fun d ⟨_, _, degree⟩ => ?_⟩
  · have : signs.deal s r i = signs.deal s' r' i := congrFun same ⟨i, hi⟩
    clear same hi
    revert s r s' r' i
    decide
  · exact .of_permutation fun _ _ => ⟨id, Function.injective_id, fun _ => funext fun i => absurd ⟨i, i.2⟩ hA⟩
  · revert s
    decide
  · have constant := degreeLE_zero_iff.1 ((degree true).zero_of_coprime (by simp [signs]; decide))
    have : (1 - 2 * 1 : ZMod 3) = 1 - 2 * 0 :=
      congrFun ((constant ((), fun _ => true)).trans (constant ((), fun _ => false)).symm) 0
    exact absurd this (by decide)

end LowDegreeSharing
