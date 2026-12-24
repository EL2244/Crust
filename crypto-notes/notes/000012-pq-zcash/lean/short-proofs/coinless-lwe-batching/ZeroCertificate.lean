import Mathlib
/-! Dictator bounds for LSB and MSB labels, up to efficiency of the test; the second-difference bound, excluding the case nu_j = 0 for all j != i. -/
open Finset Matrix
namespace ZeroCertificate
variable {S : Type*} {M : ℕ}

/-- g lies in Ls = (Zs ∩ Z^S) mod p, Zs = Q-span of the coordinate functions z_1..z_M on S -/
def InL (p : ℕ) (z : Fin M → S → ℤ) (g : S → ZMod p) : Prop :=
  ∃ f : S → ℤ, (fun s => (f s : ℚ)) ∈ Submodule.span ℚ (Set.range fun m s => (z m s : ℚ)) ∧
    ∀ s, (f s : ZMod p) = g s

/-- independence mod p (any p >= 2) gives independence over Z (descent) -/
theorem indep_lift {I : Type*} [Fintype I] (p : ℕ) (hp : 2 ≤ p) (f : I → S → ℤ)
    (h : LinearIndependent (ZMod p) fun i s => (f i s : ZMod p)) : LinearIndependent ℤ f := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  have step : ∀ k : ℕ, ∀ c : I → ℤ, ∑ i, c i • f i = 0 → ∀ i, (p : ℤ) ^ k ∣ c i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro c hc
      have h1 : ∀ i, (p : ℤ) ∣ c i := fun i => by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine h (fun i => (c i : ZMod p)) ?_ i
        funext s
        have := congrArg (fun x : ℤ => (x : ZMod p)) (congrFun hc s)
        simpa using this
      choose d hd using h1
      have h2 : ∑ i, d i • f i = 0 := by
        funext s
        have := congrFun hc s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hd, mul_assoc,
          ← mul_sum] at this ⊢
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      intro i
      rw [hd, pow_succ']
      exact mul_dvd_mul_left _ (ih d h2 i)
  intro c hc i
  refine Int.eq_zero_of_abs_lt_dvd (step (c i).natAbs c hc i) ?_
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.lt_pow_self (by omega)

/-- **rank step**: a mod-p independent family inside Ls has at most M members -/
theorem rank_step {I : Type*} [Fintype I] (p : ℕ) (hp : 2 ≤ p) (z : Fin M → S → ℤ)
    (g : I → S → ZMod p) (hg : LinearIndependent (ZMod p) g) (hL : ∀ i, InL p z (g i)) :
    Fintype.card I ≤ M := by
  choose f hf hfg using hL
  have h1 : LinearIndependent ℤ f :=
    indep_lift p hp f (by rwa [show (fun i s => (f i s : ZMod p)) = g from by funext i s; exact hfg i s])
  have h2 : LinearIndependent ℤ fun i s => (f i s : ℚ) := by
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc
    refine h1 c ?_
    funext s
    have := congrFun hc s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this ⊢
    simp only [zsmul_eq_mul] at this ⊢
    exact_mod_cast this
  have h3 : LinearIndependent ℚ fun i s => (f i s : ℚ) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h2
  set W := Submodule.span ℚ (Set.range fun m s => (z m s : ℚ))
  have : Module.Finite ℚ W := Module.Finite.span_of_finite _ (Set.finite_range _)
  have h4 : LinearIndependent ℚ fun i => (⟨fun s => (f i s : ℚ), hf i⟩ : W) :=
    LinearIndependent.of_comp W.subtype h3
  exact h4.fintype_card_le_finrank.trans ((finrank_range_le_card (R := ℚ) fun m s => (z m s : ℚ)).trans (by simp))

/-- dim Ls <= M over F_p -/
theorem dim_L [Fintype S] (p : ℕ) [hp : Fact p.Prime] (z : Fin M → S → ℤ) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) {g | InL p z g}) ≤ M := by
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent (ZMod p) {g | InL p z g}
  have : Fintype b := (hi.setFinite).fintype
  rw [← hs]
  refine (finrank_span_le_card b).trans ?_
  rw [Set.toFinset_card]
  exact rank_step p hp.out.two_le z _ hi fun i => hb i.2

/-- at most M dictators lie in Ls once S contains the unit vectors -/
theorem dictators {n : ℕ} (p : ℕ) (hp : 2 ≤ p) (w : S → Fin n → ℤ)
    (hw : ∀ i, ∃ s, w s = Pi.single i 1) (z : Fin M → S → ℤ) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, InL p z fun s => (w s i : ZMod p)) : I.card ≤ M := by
  rw [← Fintype.card_coe]
  refine rank_step p hp z (fun i : I => fun s => (w s i : ZMod p)) ?_ fun i => hI i i.2
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨s, hs⟩ := hw i
  have := congrFun hc s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hs] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    have : (j : Fin n) ≠ i := fun e => hj (Subtype.ext e)
    simp [Pi.single_eq_of_ne this]
  · simp

/-- projection soundness, nothing wraps: s^T A = e, A z = T mod q, |<e,z>| < q/2 give
centred(s^T T) = <e,z> over Z -/
theorem nowrap {q k : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin M) (ZMod q)) (s T : Fin k → ZMod q)
    (e z : Fin M → ℤ) (he : s ᵥ* A = fun m => (e m : ZMod q)) (hz : A *ᵥ (fun m => (z m : ZMod q)) = T)
    (hw : 2 * |∑ m, e m * z m| < q) : (s ⬝ᵥ T).valMinAbs = ∑ m, e m * z m := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hz, dotProduct_mulVec, he]; simp [dotProduct]
  · have := neg_abs_le (∑ m, e m * z m); linarith
  · have := le_abs_self (∑ m, e m * z m); linarith

theorem comb_mem (z : Fin M → S → ℤ) (e : Fin M → ℤ) (c : ℚ) (f : S → ℤ)
    (h : ∀ x, (f x : ℚ) = c * ((∑ m, e m * z m x : ℤ) : ℚ)) :
    (fun s => (f s : ℚ)) ∈ Submodule.span ℚ (Set.range fun m s => (z m s : ℚ)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun m => c * e m, ?_⟩
  funext x
  simp [h, mul_sum, mul_assoc]

/-- probability of an event under a law on a finite space -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  by classical exact ∑ ω, if E ω then μ ω else 0

/-- averaging over modes -/
theorem avg {Ω : Type*} [Fintype Ω] {n : ℕ} (μ : Fin n → Ω → ℝ) (h0 : ∀ i ω, 0 ≤ μ i ω)
    (h1 : ∀ i, ∑ ω, μ i ω = 1) (Good Test : Fin n → Ω → Prop) (dl adv : ℝ) (c : ℕ)
    (hGT : ∀ i ω, Good i ω → Test i ω)
    (hc : ∀ ω (I : Finset (Fin n)), (∀ i ∈ I, Test i ω) → I.card ≤ c)
    (hcor : ∀ i, 1 - dl ≤ Pr (μ i) (Good i))
    (hadv : ∀ i j, |Pr (μ i) (Test j) - Pr (μ j) (Test j)| ≤ adv) : (1 - dl - adv) * n ≤ c := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let i0 : Fin n := ⟨0, hn⟩
  have a : ∀ j, 1 - dl - adv ≤ Pr (μ i0) (Test j) := fun j => by
    have b : Pr (μ j) (Good j) ≤ Pr (μ j) (Test j) := by
      unfold Pr
      refine sum_le_sum fun ω _ => ?_
      by_cases hg : Good j ω
      · simp [hg, hGT j ω hg]
      · simp only [hg, ite_false]; split_ifs; exacts [h0 j ω, le_rfl]
    have := (abs_le.1 (hadv i0 j)).1
    have := hcor j
    linarith
  calc (1 - dl - adv) * n = ∑ _j : Fin n, (1 - dl - adv) := by simp; ring
    _ ≤ ∑ j, Pr (μ i0) (Test j) := sum_le_sum fun j _ => a j
    _ ≤ ∑ ω, (c : ℝ) * μ i0 ω := by
      unfold Pr
      rw [sum_comm]
      refine sum_le_sum fun ω _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (h0 _ _)
      exact_mod_cast hc ω _ fun i hi => (mem_filter.1 hi).2
    _ = c := by rw [← mul_sum, h1, mul_one]

/-- **Dictator bound, LSB labels.** ω = (crs, prover coins); mode i = law μ i. A(ω) fixed by ω, independent of the point
x in S; LSB encoding mod a public t0 >= 2. 'hadv' is indistinguishability for the one
test 'dictator j in Ls'. -/
theorem dictator_bound_lsb {Ω : Type*} [Fintype Ω] {n q k : ℕ} [NeZero q] (t0 : ℕ) (ht : 2 ≤ t0)
    (w : S → Fin n → ℤ) (hw : ∀ i, ∃ s, w s = Pi.single i 1)
    (μ : Fin n → Ω → ℝ) (h0 : ∀ i ω, 0 ≤ μ i ω) (h1 : ∀ i, ∑ ω, μ i ω = 1)
    (A : Ω → Matrix (Fin k) (Fin M) (ZMod q)) (U : Ω → S → Fin k → ZMod q)
    (z : Ω → Fin M → S → ℤ) (dl adv : ℝ)
    (hcor : ∀ i, 1 - dl ≤ Pr (μ i) fun ω => ∃ (s : Fin k → ZMod q) (e : Fin M → ℤ),
      s ᵥ* A ω = (fun m => (e m : ZMod q)) ∧ ∀ x,
        A ω *ᵥ (fun m => (z ω m x : ZMod q)) = U ω x ∧ 2 * |∑ m, e m * z ω m x| < q ∧
        ((s ⬝ᵥ U ω x).valMinAbs : ZMod t0) = w x i)
    (hadv : ∀ i j, |Pr (μ i) (fun ω => InL t0 (z ω) fun x => (w x j : ZMod t0)) -
      Pr (μ j) (fun ω => InL t0 (z ω) fun x => (w x j : ZMod t0))| ≤ adv) :
    (1 - dl - adv) * n ≤ M := by
  refine avg μ h0 h1 _ (fun j ω => InL t0 (z ω) fun x => (w x j : ZMod t0)) dl adv M ?_
    (fun ω I hI => dictators t0 ht w hw (z ω) I hI) hcor hadv
  rintro i ω ⟨s, e, he, hx⟩
  refine ⟨fun x => ∑ m, e m * z ω m x, comb_mem _ e 1 _ (by simp), fun x => ?_⟩
  obtain ⟨a, b, c⟩ := hx x
  rw [nowrap (A ω) s _ e _ he a b] at c
  exact c

/-- **Dictator bound, MSB labels**: q = pΔ, s^T U = Δ w_i + a mod q, <e,z> = p a over Z give (1 - dl - adv) n ≤ M + D.
U is given by integer representatives; the test is 'dictator in Ls' for the M+D functions (z, U) mod p
(any p >= 2). -/
theorem dictator_bound_msb {Ω : Type*} [Fintype Ω] {n D : ℕ} (p : ℕ) (hp : 2 ≤ p) (Δ : ℤ) (hΔ : Δ ≠ 0)
    (w : S → Fin n → ℤ) (hw : ∀ i, ∃ s, w s = Pi.single i 1)
    (μ : Fin n → Ω → ℝ) (h0 : ∀ i ω, 0 ≤ μ i ω) (h1 : ∀ i, ∑ ω, μ i ω = 1)
    (U : Ω → Fin D → S → ℤ) (z : Ω → Fin M → S → ℤ) (dl adv : ℝ)
    (hcor : ∀ i, 1 - dl ≤ Pr (μ i) fun ω => ∃ (s : Fin D → ℤ) (e : Fin M → ℤ) (a : S → ℤ), ∀ x,
      ∑ d, s d * U ω d x ≡ Δ * w x i + a x [ZMOD p * Δ] ∧ ∑ m, e m * z ω m x = p * a x)
    (hadv : ∀ i j, |Pr (μ i) (fun ω => InL p (Fin.append (z ω) (U ω)) fun x => (w x j : ZMod p)) -
      Pr (μ j) (fun ω => InL p (Fin.append (z ω) (U ω)) fun x => (w x j : ZMod p))| ≤ adv) :
    (1 - dl - adv) * n ≤ M + D := by
  have := avg μ h0 h1 _ (fun j ω => InL p (Fin.append (z ω) (U ω)) fun x => (w x j : ZMod p)) dl adv
    (M + D) ?_ (fun ω I hI => dictators p hp w hw _ I hI) hcor hadv
  · exact_mod_cast this
  rintro i ω ⟨s, e, a, hx⟩
  choose c hc using fun x => (hx x).1.symm.dvd
  refine ⟨fun x => w x i + p * c x,
    comb_mem _ (Fin.append (-e) fun d => p * s d) (1 / (p * Δ)) _ fun x => ?_, fun x => by simp⟩
  have e1 : ∑ m, Fin.append (-e) (fun d => p * s d) m * Fin.append (z ω) (U ω) m x =
      p * Δ * (w x i + p * c x) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_mul, sum_neg_distrib, mul_assoc,
      ← mul_sum, (hx x).2]
    linear_combination (p : ℤ) * hc x
  rw [e1]
  have : (p : ℚ) ≠ 0 := by positivity
  have : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ
  push_cast; field_simp

/-- pivot coordinates -/
theorem pivots {F X : Type*} [Field F] [Fintype X] (d : ℕ) : ∀ W : Submodule F (X → F),
    Module.finrank F W ≤ d → ∃ P : Finset X, P.card ≤ d ∧ ∀ v ∈ W, (∀ x ∈ P, v x = 0) → v = 0 := by
  classical
  induction d with
  | zero =>
    intro W hW
    have : W = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact ⟨∅, by simp, fun v hv _ => by simpa [this] using hv⟩
  | succ d ih =>
    intro W hW
    by_cases h : ∀ v ∈ W, v = 0
    · exact ⟨∅, by simp, fun v hv _ => h v hv⟩
    push Not at h
    obtain ⟨v, hv, hv0⟩ := h
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
    have hlt : W ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : X => F) x) < W := by
      refine lt_of_le_of_ne inf_le_left fun e => hx ?_
      rw [← e] at hv
      simpa using hv.2
    obtain ⟨P, hP, hP'⟩ := ih _ (Nat.lt_succ_iff.1 ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hW))
    refine ⟨insert x P, (card_insert_le _ _).trans (by omega), fun u hu h0 => ?_⟩
    exact hP' u ⟨hu, by simpa using h0 x (mem_insert_self _ _)⟩ fun y hy => h0 y (mem_insert_of_mem hy)

/-- star count: coordinates are k-sets; nonzero stars at i in I inside Ls give |I| <= kM -/
theorem stars {X N : Type*} [Fintype X] [DecidableEq N] (p : ℕ) [Fact p.Prime] (k : ℕ)
    (mem : X → Finset N) (hk : ∀ x, (mem x).card ≤ k) (z : Fin M → X → ℤ) (I : Finset N)
    (hI : ∀ i ∈ I, ∃ g, InL p z g ∧ g ≠ 0 ∧ ∀ x, g x ≠ 0 → i ∈ mem x) : I.card ≤ k * M := by
  obtain ⟨P, hP, hP'⟩ := pivots M _ (dim_L p z)
  have : I ⊆ P.biUnion mem := fun i hi => by
    obtain ⟨g, hg, g0, hs⟩ := hI i hi
    by_contra hc
    refine g0 (hP' g (Submodule.subset_span hg) fun x hx => ?_)
    by_contra hx0
    exact hc (mem_biUnion.2 ⟨x, hx, hs x hx0⟩)
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ k fun x _ => hk x).trans ?_)
  rw [mul_comm]; gcongr

/-- ordered pairs j != k -/
abbrev Pair (n : ℕ) := {x : Fin n × Fin n // x.1 ≠ x.2}
/-- second difference of a function on Z^n, read at 0, e_j, e_k, e_j+e_k (weight <= 2) -/
def secondDiff {n : ℕ} (f : (Fin n → ℤ) → ℤ) (x : Pair n) : ℤ :=
  f (Pi.single x.1.1 1 + Pi.single x.1.2 1) - f (Pi.single x.1.1 1) - f (Pi.single x.1.2 1) + f 0
/-- 0/1 vectors of weight <= 2 -/
def Wt2 {n : ℕ} (w : Fin n → ℤ) : Prop :=
  w = 0 ∨ (∃ j, w = Pi.single j 1) ∨ ∃ x : Pair n, w = Pi.single x.1.1 1 + Pi.single x.1.2 1
/-- the test at i: the saturated space of second differences holds a nonzero star at i -/
def Star {n : ℕ} (p : ℕ) (z : Fin M → (Fin n → ℤ) → ℤ) (i : Fin n) : Prop :=
  ∃ g, InL p (fun m => secondDiff (z m)) g ∧ g ≠ 0 ∧ ∀ x : Pair n, g x ≠ 0 → i ∈ ({x.1.1, x.1.2} : Finset _)

/-- Second-difference form, one mode: <e,z(w)> = U(1-U), U = sum nu_j w_j over Z on weight <= 2, nu = [j=i] mod p,
not all nu_j (j != i) zero, gives the star -/
theorem star_of_good {n : ℕ} (p : ℕ) [hp : Fact p.Prime] (z : Fin M → (Fin n → ℤ) → ℤ) (i : Fin n)
    (e : Fin M → ℤ) (ν : Fin n → ℤ) (hi : (ν i : ZMod p) = 1) (hj : ∀ j, j ≠ i → (ν j : ZMod p) = 0)
    (hne : ∃ j, j ≠ i ∧ ν j ≠ 0)
    (hT : ∀ w, Wt2 w → ∑ m, e m * z m w = (ν ⬝ᵥ w) * (1 - ν ⬝ᵥ w)) : Star p z i := by
  obtain ⟨j0, hj0, hν0⟩ := hne
  obtain ⟨μ, hμ, hg⟩ := Finset.extract_gcd ν (s := univ.erase i) ⟨j0, by simp [hj0]⟩
  set d := (univ.erase i).gcd ν with hd
  have hμ' : ∀ j, j ≠ i → ν j = d * μ j := fun j h => hμ j (by simp [h])
  have d0 : d ≠ 0 := fun h => hν0 (by rw [hμ' j0 hj0, h, zero_mul])
  have hex : ∃ j, j ≠ i ∧ (μ j : ZMod p) ≠ 0 := by
    by_contra hc
    push Not at hc
    have : (p : ℤ) ∣ (univ.erase i).gcd μ := Finset.dvd_gcd fun j h =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hc j (by simpa using h))
    rw [hg] at this
    have := Int.le_of_dvd one_pos this
    have := hp.out.two_le
    omega
  let f : Pair n → ℤ := fun x => if x.1.1 = i then ν i * μ x.1.2 else μ x.1.1 * ν x.1.2
  have hf : ∀ x, d * f x = ν x.1.1 * ν x.1.2 := fun x => by
    by_cases h : x.1.1 = i
    · have : x.1.2 ≠ i := fun e => x.2 (h.trans e.symm)
      simp only [f, ite_eq_left h, hμ' _ this, h]; ring
    · simp only [f, ite_eq_right h, hμ' _ h]; ring
  have hD : ∀ x : Pair n, ∑ m, e m * secondDiff (z m) x = -2 * (ν x.1.1 * ν x.1.2) := fun x => by
    simp only [secondDiff, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [hT _ (Or.inr (Or.inr ⟨x, rfl⟩)), hT _ (Or.inr (Or.inl ⟨_, rfl⟩)),
      hT _ (Or.inr (Or.inl ⟨_, rfl⟩)), hT _ (Or.inl rfl)]
    simp only [dotProduct_add, dotProduct_single, dotProduct_zero]; ring
  refine ⟨fun x => (f x : ZMod p), ⟨f, comb_mem _ e (-1 / (2 * d)) _ fun x => ?_, fun _ => rfl⟩, ?_, ?_⟩
  · rw [hD, ← hf]
    have : (d : ℚ) ≠ 0 := by exact_mod_cast d0
    push_cast; field_simp
  · obtain ⟨j, h1, h2⟩ := hex
    intro h
    have := congrFun h ⟨(i, j), h1.symm⟩
    simp [f, hi, h2] at this
  · intro x hx
    by_contra hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    apply hx
    simp [f, Ne.symm hc.1, hj _ (Ne.symm hc.2)]

/-- **Second-difference bound**, exception charged to dl, from the integer identity onwards -/
theorem second_diff_bound {Ω : Type*} [Fintype Ω] {n : ℕ} (t0 : ℕ) [Fact t0.Prime]
    (μ : Fin n → Ω → ℝ) (h0 : ∀ i ω, 0 ≤ μ i ω) (h1 : ∀ i, ∑ ω, μ i ω = 1)
    (z : Ω → Fin M → (Fin n → ℤ) → ℤ) (dl adv : ℝ)
    (hcor : ∀ i, 1 - dl ≤ Pr (μ i) fun ω => ∃ (e : Fin M → ℤ) (ν : Fin n → ℤ),
      (ν i : ZMod t0) = 1 ∧ (∀ j, j ≠ i → (ν j : ZMod t0) = 0) ∧ (∃ j, j ≠ i ∧ ν j ≠ 0) ∧
      ∀ w, Wt2 w → ∑ m, e m * z ω m w = (ν ⬝ᵥ w) * (1 - ν ⬝ᵥ w))
    (hadv : ∀ i j, |Pr (μ i) (fun ω => Star t0 (z ω) j) - Pr (μ j) (fun ω => Star t0 (z ω) j)| ≤ adv) :
    (1 - dl - adv) * n / 2 ≤ M := by
  have := avg μ h0 h1 _ (fun j ω => Star t0 (z ω) j) dl adv (2 * M) ?_
    (fun ω I hI => stars t0 2 (fun x : Pair n => {x.1.1, x.1.2}) (fun _ => card_le_two) _ I hI) hcor hadv
  · push_cast at this; linarith
  rintro i ω ⟨e, ν, a, b, c, d⟩
  exact star_of_good t0 _ i e ν a b c d

/-- An event that always holds has probability 1, so the witnesses below meet hcor with dl = 0. -/
theorem Pr_sure {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (h1 : ∑ ω, μ ω = 1) (E : Ω → Prop) (h : ∀ ω, E ω) : Pr μ E = 1 := by
  simp [Pr, h, h1]

/-- The event of projection in dictator_bound_lsb, on the unit vectors, holds in every mode for the scheme that sends
w itself: M = n with dl = 0, and adv = 0 since the string is constant. So the bound is attained. -/
theorem lsb_attained {n q : ℕ} [NeZero q] (hq : 2 < q) (t0 : ℕ) (i : Fin n) :
    ∃ (s : Fin n → ZMod q) (e : Fin n → ℤ), s ᵥ* (1 : Matrix (Fin n) (Fin n) (ZMod q)) = (fun m => (e m : ZMod q)) ∧
      ∀ x : Fin n, let w : Fin n → ℤ := Pi.single x 1
        2 * |∑ m, e m * w m| < q ∧ ((s ⬝ᵥ (1 : Matrix (Fin n) (Fin n) (ZMod q)) *ᵥ fun m => (w m : ZMod q)).valMinAbs : ZMod t0) = w i := by
  refine ⟨fun m => ((Pi.single i 1 : Fin n → ℤ) m : ZMod q), Pi.single i 1, by simp, fun x => ?_⟩
  have e : ∑ m, (Pi.single i 1 : Fin n → ℤ) m * (Pi.single x 1 : Fin n → ℤ) m = (Pi.single x 1 : Fin n → ℤ) i := by
    simp [Pi.single_apply, eq_comm]
  have b : 2 * |∑ m, (Pi.single i 1 : Fin n → ℤ) m * (Pi.single x 1 : Fin n → ℤ) m| < q := by
    rw [e, Pi.single_apply]; split_ifs <;> simp <;> omega
  exact ⟨b, by rw [nowrap 1 _ _ _ _ (by simp) rfl b, e]⟩

/-- Hiding is needed: a string that names the mode i has certificates of one entry, z = w_i, and its test for i passes. -/
theorem lsb_needs_hiding {n : ℕ} (t0 : ℕ) (i : Fin n) :
    InL t0 (M := 1) (fun _ (x : Fin n) => (Pi.single x 1 : Fin n → ℤ) i) fun x => (((Pi.single x 1 : Fin n → ℤ) i : ℤ) : ZMod t0) :=
  ⟨_, Submodule.subset_span ⟨0, rfl⟩, fun _ => rfl⟩

/-- The event of projection in second_diff_bound holds in every mode for the certificate that lists all products w_j w_k. -/
theorem second_diff_witness {n : ℕ} (hn : 2 ≤ n) (t0 : ℕ) [ht : Fact t0.Prime] (i : Fin n) :
    ∃ (e : Fin (n * n) → ℤ) (ν : Fin n → ℤ), (ν i : ZMod t0) = 1 ∧ (∀ j, j ≠ i → (ν j : ZMod t0) = 0) ∧ (∃ j, j ≠ i ∧ ν j ≠ 0) ∧
      ∀ w, Wt2 w → ∑ m, e m * (w (finProdFinEquiv.symm m).1 * w (finProdFinEquiv.symm m).2) = (ν ⬝ᵥ w) * (1 - ν ⬝ᵥ w) := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  set ν : Fin n → ℤ := fun j => if j = i then 1 else t0 with hν
  refine ⟨fun m => (if (finProdFinEquiv.symm m).1 = (finProdFinEquiv.symm m).2 then ν (finProdFinEquiv.symm m).1 else 0)
    - ν (finProdFinEquiv.symm m).1 * ν (finProdFinEquiv.symm m).2, ν, by simp [hν], fun j hj => by simp [hν, hj],
    ⟨j, hj, by simpa [hν, hj] using ht.out.ne_zero⟩, fun w hw => ?_⟩
  have hb : ∀ j, w j * w j = w j := by
    intro j
    rcases hw with rfl | ⟨k, rfl⟩ | ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
    · simp
    · rw [Pi.single_apply]; split_ifs <;> simp
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hab
      all_goals simp
  rw [finProdFinEquiv.symm.sum_comp (fun x : Fin n × Fin n => ((if x.1 = x.2 then ν x.1 else 0) - ν x.1 * ν x.2) * (w x.1 * w x.2)),
    Fintype.sum_prod_type]
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, hb, mul_sub, mul_one, dotProduct, sum_mul_sum]
  congr 1
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
end ZeroCertificate
#print axioms ZeroCertificate.rank_step
#print axioms ZeroCertificate.dim_L
#print axioms ZeroCertificate.dictator_bound_lsb
#print axioms ZeroCertificate.dictator_bound_msb
#print axioms ZeroCertificate.stars
#print axioms ZeroCertificate.second_diff_bound
#print axioms ZeroCertificate.lsb_attained
#print axioms ZeroCertificate.lsb_needs_hiding
#print axioms ZeroCertificate.second_diff_witness
