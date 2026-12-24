import Shared.Algebra.MvPolynomial.Basic

/-!
Rules for the degree of a function. They are stated for `HasDegreeLEIn`, and so apply to `HasDegreeLE` and to
`HasCubeDegreeLE`.
-/

noncomputable section

open Finset MvPolynomial

variable {σ τ ι Ω Ω' R S : Type*} {d e : ℕ}

variable [CommRing R] [CommRing S] {v : Ω → σ → R} {f g : Ω → R}

@[simp] theorem mem_lowDegreeIn : f ∈ lowDegreeIn v d ↔ HasDegreeLEIn v f d := Iff.rfl
theorem mem_lowDegree {f : (σ → R) → R} : f ∈ lowDegree σ R d ↔ HasDegreeLE f d := Iff.rfl

namespace HasDegreeLEIn

theorem mono (hf : HasDegreeLEIn v f d) (h : d ≤ e) : HasDegreeLEIn v f e :=
  Exists.imp (fun _ hp => ⟨hp.1.trans h, hp.2⟩) hf

theorem congr (hf : HasDegreeLEIn v f d) (h : ∀ x, f x = g x) : HasDegreeLEIn v g d := funext h ▸ hf

theorem of_eval {p : MvPolynomial σ R} (h : p.totalDegree ≤ d) : HasDegreeLEIn v (fun x => eval (v x) p) d :=
  ⟨p, h, fun _ => rfl⟩

theorem const (a : R) : HasDegreeLEIn v (fun _ => a) d := ⟨C a, by simp⟩
theorem coord (i : σ) : HasDegreeLEIn v (fun x => v x i) 1 := ⟨X i, totalDegree_X_le i, by simp⟩

theorem add (hf : HasDegreeLEIn v f d) (hg : HasDegreeLEIn v g d) : HasDegreeLEIn v (fun x => f x + g x) d :=
  (lowDegreeIn v d).add_mem hf hg

theorem const_mul (a : R) (hf : HasDegreeLEIn v f d) : HasDegreeLEIn v (fun x => a * f x) d :=
  (lowDegreeIn v d).smul_mem a hf

theorem mul : HasDegreeLEIn v f d → HasDegreeLEIn v g e → HasDegreeLEIn v (fun x => f x * g x) (d + e)
  | ⟨p, hp, ep⟩, ⟨q, hq, eq⟩ => ⟨p * q, totalDegree_mul_le hp hq, by simp [ep, eq]⟩

theorem mul_const (hf : HasDegreeLEIn v f d) (a : R) : HasDegreeLEIn v (fun x => f x * a) d :=
  hf.mul (const (d := 0) a)

theorem sum {I : Finset ι} {f : ι → Ω → R} (h : ∀ j ∈ I, HasDegreeLEIn v (f j) d) :
    HasDegreeLEIn v (fun x => ∑ j ∈ I, f j x) d :=
  congr ((lowDegreeIn v d).sum_mem h) fun x => Finset.sum_apply x I f

theorem prod {I : Finset ι} {f : ι → Ω → R} {d : ι → ℕ} (h : ∀ j ∈ I, HasDegreeLEIn v (f j) (d j)) :
    HasDegreeLEIn v (fun x => ∏ j ∈ I, f j x) (∑ j ∈ I, d j) := by
  induction I using Finset.cons_induction with
  | empty => exact const 1
  | cons j I hj ih => simpa using (h j (mem_cons_self ..)).mul (ih fun k hk => h k (mem_cons.2 (.inr hk)))

theorem pow (hf : HasDegreeLEIn v f d) (n : ℕ) : HasDegreeLEIn v (fun x => f x ^ n) (n * d) := by
  simpa using prod (I := range n) fun _ _ => hf

theorem prod_coord (I : Finset σ) : HasDegreeLEIn v (fun x => ∏ i ∈ I, v x i) #I := by
  simpa using prod (I := I) fun i _ => coord (v := v) i

theorem affine (I : Finset σ) (a : σ → R) (b : R) : HasDegreeLEIn v (fun x => ∑ i ∈ I, a i * v x i + b) 1 :=
  (sum fun i _ => (coord i).const_mul (a i)).add (const b)

/-- Degrees multiply under composition. -/
theorem comp {w : Ω' → τ → R} {g : Ω' → Ω} (hf : HasDegreeLEIn v f d)
    (hg : ∀ i, HasDegreeLEIn w (fun y => v (g y) i) e) : HasDegreeLEIn w (fun y => f (g y)) (d * e) := by
  obtain ⟨p, hp, ep⟩ := hf
  choose q hq eq using hg
  refine ⟨bind₁ q p, (totalDegree_bind₁_le hq p).trans (Nat.mul_le_mul_right e hp), fun y => ?_⟩
  simp only [eval_bind₁, ← eq, ep]

/-- Restrictions, projections and affine changes of variables do not raise the degree. -/
theorem comp_affine {w : Ω' → τ → R} {g : Ω' → Ω} (hf : HasDegreeLEIn v f d)
    (hg : ∀ i, HasDegreeLEIn w (fun y => v (g y) i) 1) : HasDegreeLEIn w (fun y => f (g y)) d :=
  (hf.comp hg).mono (mul_one d).le

theorem map (φ : R →+* S) : HasDegreeLEIn v f d → HasDegreeLEIn (fun x i => φ (v x i)) (fun x => φ (f x)) d
  | ⟨p, hp, ep⟩ => ⟨MvPolynomial.map φ p, (totalDegree_map_le φ p).trans hp, fun x =>
      (congrArg φ (ep x)).trans (map_eval φ _ p)⟩

/-- The functions of low degree are built from constants by adding and by multiplying with a coordinate. -/
@[elab_as_elim]
theorem induction {motive : (f : Ω → R) → (d : ℕ) → HasDegreeLEIn v f d → Prop}
    (const : ∀ a d, motive (fun _ => a) d (const a))
    (add : ∀ f g d hf hg, motive f d hf → motive g d hg → motive (fun x => f x + g x) d (hf.add hg))
    (mul_coord : ∀ f d i hf, motive f d hf → motive (fun x => f x * v x i) (d + 1) (hf.mul (coord i)))
    {f : Ω → R} {d : ℕ} (hf : HasDegreeLEIn v f d) : motive f d hf := by
  have term (a : R) (m : Multiset σ) (k : ℕ) : ∃ h, motive (fun x => a * (m.map (v x)).prod) (k + m.card) h := by
    induction m using Multiset.induction_on with
    | empty => exact ⟨_, const (a * 1) _⟩
    | cons i m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (v _ i), ← mul_assoc]
      exact ⟨ih.1.mul (coord i), mul_coord _ _ i _ ih.2⟩
  have ⟨p, hp, ep⟩ := hf
  obtain rfl := funext ep
  suffices ∃ h, motive (fun x => eval (v x) p) d h from this.2
  rw [as_sum p]
  refine sum_induction _ (fun q => ∃ h, motive (fun x => eval (v x) q) d h) (fun q r hq hr => ?_) ?_ fun s hs => ?_
  · simp only [map_add]; exact ⟨hq.1.add hr.1, add _ _ _ _ _ hq.2 hr.2⟩
  · simp only [map_zero]; exact ⟨.const 0, const 0 d⟩
  · classical
    have h := term (p.coeff s) s.toMultiset (d - s.toMultiset.card)
    rw [Nat.sub_add_cancel ((Finsupp.card_toMultiset s).trans_le ((le_totalDegree hs).trans hp))] at h
    simpa [eval_monomial, Finset.prod_multiset_map_count, Finsupp.prod] using h

end HasDegreeLEIn

theorem lowDegreeIn_mono (h : d ≤ e) : lowDegreeIn v d ≤ lowDegreeIn v e := fun _ hf => HasDegreeLEIn.mono hf h

theorem hasDegreeLEIn_zero_iff : HasDegreeLEIn v f 0 ↔ ∃ a, ∀ x, f x = a :=
  ⟨fun ⟨p, hp, ep⟩ => ⟨p.coeff 0, fun x =>
    (ep x).trans ((congrArg _ (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp))).trans (eval_C _))⟩,
   fun ⟨a, h⟩ => (HasDegreeLEIn.const a).congr fun x => (h x).symm⟩

theorem hasDegreeLEIn_one_iff [Fintype σ] :
    HasDegreeLEIn v f 1 ↔ ∃ (a : σ → R) (b : R), ∀ x, f x = ∑ i, a i * v x i + b := by
  classical
  refine ⟨fun h => ?_, fun ⟨a, b, h⟩ => (HasDegreeLEIn.affine univ a b).congr fun x => (h x).symm⟩
  generalize hd : 1 = d at h
  induction h using HasDegreeLEIn.induction with
  | const a d => exact ⟨0, a, by simp⟩
  | add f g d _ _ hf hg =>
    obtain ⟨⟨a, b, hf⟩, a', b', hg⟩ := And.intro (hf hd) (hg hd)
    exact ⟨a + a', b + b', fun x => by simp [hf, hg, add_mul, sum_add_distrib, add_add_add_comm]⟩
  | mul_coord f d i hf _ =>
    obtain ⟨a, h⟩ := hasDegreeLEIn_zero_iff.1 (hf.mono (by omega))
    exact ⟨fun j => if j = i then a else 0, 0, by simp [h]⟩

theorem hasDegreeLE_apply (i : σ) : HasDegreeLE (fun x : σ → R => x i) 1 := HasDegreeLEIn.coord i

theorem hasCubeDegreeLE_bit (i : σ) : HasCubeDegreeLE (fun x : σ → Bool => if x i then (1 : R) else 0) 1 :=
  HasDegreeLEIn.coord i

theorem LinearMap.hasDegreeLE [Fintype σ] (l : (σ → R) →ₗ[R] R) : HasDegreeLE l 1 := by
  classical
  refine hasDegreeLEIn_one_iff.2 ⟨fun i => l fun j => if i = j then 1 else 0, 0, fun x => ?_⟩
  simp [LinearMap.pi_apply_eq_sum_univ l x, mul_comm]

/-- The degree does not rise under an affine map. -/
theorem HasDegreeLE.comp_linear_add [Fintype τ] {f : (σ → R) → R} (hf : HasDegreeLE f d)
    (l : (τ → R) →ₗ[R] σ → R) (b : σ → R) : HasDegreeLE (fun y => f (l y + b)) d :=
  hf.comp_affine fun i => (LinearMap.proj i ∘ₗ l).hasDegreeLE.add (.const (b i))

theorem HasDegreeLE.comp_add_right {f : (σ → R) → R} (hf : HasDegreeLE f d) (b : σ → R) :
    HasDegreeLE (fun x => f (x + b)) d :=
  hf.comp_affine fun i => (hasDegreeLE_apply i).add (.const (b i))

theorem HasCubeDegreeLE.map {f : (σ → Bool) → R} (φ : R →+* S) (hf : HasCubeDegreeLE f d) :
    HasCubeDegreeLE (fun x => φ (f x)) d :=
  (HasDegreeLEIn.map φ hf).comp_affine (g := id) fun i => by simpa [cubePoint, apply_ite φ] using hasCubeDegreeLE_bit i

theorem HasDegreeLEIn.neg (hf : HasDegreeLEIn v f d) : HasDegreeLEIn v (fun x => -f x) d :=
  (lowDegreeIn v d).neg_mem hf

theorem HasDegreeLEIn.sub (hf : HasDegreeLEIn v f d) (hg : HasDegreeLEIn v g d) :
    HasDegreeLEIn v (fun x => f x - g x) d := (lowDegreeIn v d).sub_mem hf hg

/-- Any function of one bit has degree at most one. -/
theorem hasCubeDegreeLE_comp_apply (g : Bool → R) (i : σ) : HasCubeDegreeLE (fun x : σ → Bool => g (x i)) 1 :=
  (((hasCubeDegreeLE_bit i).const_mul (g true - g false)).add (.const (g false))).congr fun x => by
    cases h : x i <;> simp

/-- A finite difference lowers the degree. -/
theorem HasDegreeLE.difference {f : (σ → R) → R} (hf : HasDegreeLE f d) (h : σ → R) :
    HasDegreeLE (fun x => f (x + h) - f x) (d - 1) := by
  induction hf using HasDegreeLEIn.induction with
  | const a d => exact .const _
  | add f g d _ _ hf hg => exact (hf.add hg).congr fun x => by ring
  | mul_coord f d i hf ih =>
    have : HasDegreeLE (fun x => (f (x + h) - f x) * x i) d := by
      cases d with
      | zero => obtain ⟨a, e⟩ := hasDegreeLEIn_zero_iff.1 hf; simpa [e] using HasDegreeLEIn.const 0
      | succ d => exact ih.mul (.coord i)
    exact (this.add ((HasDegreeLE.comp_add_right hf h).mul_const (h i))).congr fun x => by
      simp only [Pi.add_apply]; ring
