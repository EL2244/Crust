import HonestProverSimulation

/-! Pr[not Good], and layouts exist. -/
open Finset Polynomial
namespace SampledLists.FlatSoundness.HonestLayersModel
open Pt Module MaskedFront BuiltInstances FlatHiding PinProtocolCounts Fold
open UniformProbability (Pr Pr_mono)
variable {F K J A : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] [Fintype J] [DecidableEq J]
  [Fintype A]

/-- psi_R is a unit but for (4J) mu values of ζ -/
theorem unit_bad [Algebra Z2 F] {m n : ℕ} (h : 4 ≤ 2 ^ m) (hn : 2 ≤ n) : Pr (fun ζ : K => ¬ IsUnit
    (aeval ζ (XX F (4 * n - 1)) • aeval (th (sb F m) ζ) (Xd F m 1) + aeval (th (sb F m) ζ) (Xd F m 2) +
      aeval ζ (XX F 4) • aeval (th (sb F m) ζ) (Xd F m 3))) ≤ (4 * n * 2 ^ m : ℕ) / (Fintype.card K : ℚ) := by
  have := ch2 F
  have e : ∀ ζ : K, aeval ζ (XX F (4 * n - 1)) • aeval (th (sb F m) ζ) (Xd F m 1) + aeval (th (sb F m) ζ) (Xd F m 2) +
      aeval ζ (XX F 4) • aeval (th (sb F m) ζ) (Xd F m 3) = aeval (th (sb F m) ζ) ((XX F (4 * n - 1)).comp (sb F m) *
      Xd F m 1 + Xd F m 2 + (XX F 4).comp (sb F m) * Xd F m 3) := fun ζ => by
    simp only [map_add, map_mul, aeval_cmp, Algebra.smul_def]
  have d : ∀ j c, j < 4 * n → ((XX F j).comp (sb F m) * Xd F m c).natDegree ≤ 4 * n * 2 ^ m := fun j c k =>
    natDegree_mul_le.trans (by
      have := Xd_deg (F := F) m c
      have := Nat.mul_le_mul_right (2 ^ m) k
      rw [natDegree_comp, (XX_deg _).2, (sb_blk m).deg]; rw [Nat.succ_mul] at this; omega)
  have d' := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (d (4 * n - 1) 1 (by omega))
    ((Xd_deg m 2).le.trans (Nat.le_mul_of_pos_left _ (by omega))))) (d 4 3 (by omega)))
  generalize _ * Xd F m 1 + _ + _ = f at e d'
  have f0 : f ≠ 0 := fun z => by
    have := congrArg (fun t => Fold.co (sb_blk m) (0 : K) (2 ^ m - 1) (t * aeval (th (sb F m) (0 : K)) (Xn F m 2))) (e 0)
    have s := fun c => (spec_dual (F := F) m).2 K 0 c ⟨2, by omega⟩
    simp [z, add_mul, s ⟨1, by omega⟩, s ⟨2, by omega⟩, s ⟨3, by omega⟩] at this
  obtain ⟨a, b, r, c⟩ := nu_spec (sb F m) f0
  refine le_trans (Pr_mono fun ζ k => by_contra fun z => k ?_) (Pr_poly (g := (nu (sb F m) f).map (algebraMap F K))
    (by simpa) (natDegree_map_le.trans (b.trans d')))
  rw [eval_map_algebraMap] at z
  have := (Ne.isUnit z).map (algebraMap K (Rt (sb F m) ζ))
  rw [← aeval_cmp, c, map_mul] at this
  exact e ζ ▸ isUnit_of_mul_isUnit_left this

theorem distinct_bad : Pr (fun ξ : J → K => ¬ Function.Injective ξ) ≤
    (Fintype.card J : ℚ) ^ 2 / Fintype.card K := by
  refine (union (univ : Finset J).offDiag (fun j (ξ : J → K) => ξ j.1 = ξ j.2) (fun _ => 1 / Fintype.card K)
    (fun j e => ?_) _ fun ξ e => ?_).trans ?_
  · rw [← Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.funSplitAt j.1 K).symm)]
    refine (Pr_step (fun _ => False) _ (by positivity) fun a _ => Pr_one fun x y p q => ?_).trans
      (by rw [UniformProbability.Pr_false (by simp), zero_add])
    have n := (mem_offDiag.1 e).2.2.symm
    simp [n] at p q
    rw [p, q]
  · obtain ⟨a, b, p, q⟩ := Function.not_injective_iff.1 e
    exact ⟨(a, b), by simpa, p⟩
  · rw [sum_const, offDiag_card, nsmul_eq_mul, mul_one_div, sq]
    gcongr; exact_mod_cast Nat.sub_le _ _

/-- the gcd test: fails with ≤ Q^-D + Σ_{e≥1} Q^(-(D-1)e) (D = 4, Q = 2^32: below 2^-95) -/
theorem gcd_bad (ka : Basis A F K) {pr : K →ₗ[F] F} (hpr : pr ≠ 0) {ξ : J → K} (hξ : Function.Injective ξ)
    (hp : 0 < Fintype.card J) :
    Pr (fun γ : J → K => ¬ ((∃ a, (cmp (pr ∘ₗ LinearMap.mulLeft F (ka a)) (P ξ univ γ)).degree + 1 = Fintype.card J) ∧
      ∃ u : A → F[X], ∑ a, cmp (pr ∘ₗ LinearMap.mulLeft F (ka a)) (P ξ univ γ) * u a = 1)) ≤
    1 / Fintype.card F ^ Fintype.card A +
      ∑ e ∈ Ico 1 (Fintype.card J), (Fintype.card F ^ e / Fintype.card F ^ (Fintype.card A * e) : ℚ) := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  let Φ := fun (γ : J → K) a => cmp (pr ∘ₗ LinearMap.mulLeft F (ka a)) (P ξ univ γ)
  have dg : ∀ γ a, Φ γ a ∈ degreeLT F (Fintype.card J) := fun γ a => cmp_lt _ (lt_iff.2 fun i e =>
    P_coeff (κ := 0) ⟨by simp, by simp⟩ (by simpa using e))
  have inj : Function.Injective Φ := fun γ γ' e => funext fun j => by
    have z : P ξ univ (γ - γ') = 0 := Polynomial.ext fun i => by_contra fun n => hpr (LinearMap.ext fun t => by
      have : pr ∘ₗ LinearMap.mulRight F ((P ξ univ (γ - γ')).coeff i) = 0 := ka.ext fun a => by
        have := congrArg (coeff · i) (congrFun e a)
        simp only [Φ, cmp_coeff] at this
        simpa [mul_sub, sub_eq_zero] using this
      simpa [-map_sub, show (P ξ univ (γ - γ')).coeff i ≠ 0 from n] using
        LinearMap.congr_fun this (t / (P ξ univ (γ - γ')).coeff i))
    have := P_eval (x := ξ) (mem_univ j) (γ - γ')
    rw [z, eval_zero, Z, eval_prod] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right (prod_ne_zero_iff.2 fun b h =>
      by simpa using sub_ne_zero.2 fun k => ne_of_mem_erase h (hξ k).symm))
  have q0 : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have k : ∀ (f : F[X]) e, e ≤ Fintype.card J → Pr (fun γ => ∀ a, ∃ g ∈ degreeLT F (Fintype.card J - e), Φ γ a = f * g) ≤
      1 / Fintype.card F ^ (Fintype.card A * e) := fun f e he => by
    unfold Pr
    rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity), one_mul, Fintype.card_fun,
      Module.card_eq_pow_finrank (K := F) (V := K), finrank_eq_card_basis ka, ← pow_mul, ← card_image_of_injective _ inj]
    norm_cast
    refine (Nat.mul_le_mul_right _ ((card_le_card (t := univ.image fun (g : A → Fin (Fintype.card J - e) → F) a =>
      f * ((degreeLTEquiv F _).symm (g a)).1) fun w hw => ?_).trans card_image_le)).trans (le_of_eq ?_)
    · obtain ⟨γ, h, rfl⟩ := mem_image.1 hw
      choose g g1 g2 using UniformProbability.mf h
      exact mem_image.2 ⟨fun a => degreeLTEquiv F _ ⟨g a, g1 a⟩, mem_univ _, funext fun a => by simp [g2]⟩
    · simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
      rw [mul_comm, ← mul_add, Nat.sub_add_cancel he]
  have := Pr_or (k 1 1 hp) (union ((Ico 1 (Fintype.card J)).sigma fun e => (univ : Finset (Fin e → F))) _ _
    (fun j h => k (X ^ j.1 + ((degreeLTEquiv F _).symm j.2).1) j.1 (mem_Ico.1 (mem_sigma.1 h).1).2.le) _ fun _ h => h)
  refine le_trans (Pr_mono fun γ h => ?_) (this.trans (le_of_eq (by rw [sum_sigma]; simp [div_eq_mul_inv])))
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨a, ha⟩ := not_forall.1 n
  have a1 : Φ γ a ∉ degreeLT F (Fintype.card J - 1) := fun z => ha ⟨_, z, (one_mul _).symm⟩
  have a0 : Φ γ a ≠ 0 := fun z => a1 (z ▸ zero_mem _)
  have a2 : (Φ γ a).natDegree + 1 = Fintype.card J := by
    have := nat_le (dg γ a); have := mt lt_nat a1; omega
  obtain ⟨u, hu⟩ := Finset.gcd_eq_sum_mul univ (Φ γ)
  have dv : ∀ a, univ.gcd (Φ γ) ∣ Φ γ a := fun a => gcd_dvd (mem_univ a)
  have mo : (univ.gcd (Φ γ)).Monic := normalize_gcd (s := univ) (f := Φ γ) ▸ monic_normalize (ne_zero_of_dvd_ne_zero a0 (dv a))
  generalize univ.gcd (Φ γ) = f at hu dv mo
  have f1 : f.natDegree ≠ 0 := fun z => h ⟨⟨a, by
    show (Φ γ a).degree + 1 = _
    rw [degree_eq_natDegree a0]; exact_mod_cast a2⟩, u, hu.symm.trans (mo.natDegree_eq_zero.1 z)⟩
  have := natDegree_le_of_dvd (dv a) a0
  refine ⟨⟨f.natDegree, degreeLTEquiv F _ ⟨f - X ^ f.natDegree, mem_degreeLT.2 (by
    rw [← degree_eq_natDegree mo.ne_zero]
    exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree mo.ne_zero]) mo.ne_zero (by simp [mo]))⟩⟩,
    by simp; omega, fun b => ?_⟩
  obtain ⟨g, hg⟩ := dv b
  exact ⟨g, lt_div mo.ne_zero (hg ▸ dg γ b) (by dsimp only; omega), by simpa using hg⟩
theorem gcd_95 (p : ℕ) : 1 / (2 ^ 32) ^ 4 + ∑ e ∈ Ico 1 p, ((2 ^ 32) ^ e / (2 ^ 32) ^ (4 * e) : ℚ) ≤ 1 / 2 ^ 95 := by
  rw [sum_congr rfl (g := fun e => (1 / 2 ^ 96) ^ e) fun e _ => by rw [pow_mul, ← div_pow]; norm_num]
  exact (add_le_add le_rfl (geom_sum_Ico_le_of_lt_one (by positivity) (by norm_num))).trans (by norm_num)

lemma gl0 {G Row Z Pp I : Type} [Algebra Z2 K] [Fintype G] [Fintype Row] [Fintype Z] {l hc : ℕ}
    (τ : Tab K G Row Z Pp I l hc) (h : ∀ i, (τ.T i).ow = 0 ∧ (τ.T i).gr = 0 ∧ (τ.T i).gc = 0) (b pad c j) :
    ∀ i, τ.Gl b pad i c j = 0
  | 0 => rfl
  | i + 1 => by simp [Tab.Gl, gl0 τ h b pad c j i, TL.gl, h i, pv]
/-- Layouts exist: all gates zero, so that every array is a witness, and 21 + 4(2N + 23) + 2 hc pads. The other symbols of
the data rows hold the array. -/
theorem lo_ex {G Row Z X Ω Qs Dt : Type} [Algebra Z2 F] [Algebra Z2 K] [IsScalarTower Z2 F K] [Fintype G]
    [DecidableEq G] [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype Dt] [DecidableEq Dt]
    {l hc m n q lh : ℕ} (hF : finrank Z2 F = 32) (hK : finrank F K = 4) (hn : 2 ≤ n) (ξ : Ω → J → K)
    (pt : Qs → Fin q → F) (h1 : 21 + 4 * (2 * l + 23) + 2 * hc ≤ Fintype.card Dt * (2 ^ m * n))
    (h2 : Fintype.card Dt + 5 ≤ 4 ^ lh) (m4 : 4 ≤ 2 ^ m) (q1 : 1 ≤ q) (qm : q + 1 ≤ 2 ^ m) (qn : q + 4 ≤ 4 * n)
    (hp : 2 * Fintype.card J ≤ 4 * 2 ^ m * n + 2) :
    ∃ (S : Shape F K G Row Z (Fin (finrank Z2 K)) (Dt ⊕ Unit ⊕ Fin 4) X (Fin (finrank Z2 K)) l hc m n)
      (L : Lo S J Ω Qs F Dt q lh), L.ξ = ξ ∧ L.pt = pt ∧ L.ρ = .refl _ ∧
      L.Pd.card = 21 + 4 * (2 * l + 23) + 2 * hc ∧ ∀ st om, (S.τ st).Rel (S.bits om) om := by
  have : Module.Finite Z2 K := Module.Finite.of_finite
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨et, het⟩ := et_ex hF hK
  obtain ⟨x, hx⟩ := powers_ex (K := K)
  obtain ⟨nm⟩ : Nonempty (Nm l 6 ↪ Fin (l + 1) × Fin 8) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r4⟩ : Nonempty (Dt ⊕ Unit ⊕ Fin 4 ↪ (Fin lh → Fin 4)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨e0⟩ : Nonempty ((Empty ⊕ Fin 2 ⊕ L4 (fun _ => LI l 10 3) Empty ⊕ (Fin 6 ⊕ Fin 6) ⊕ Fin hc ⊕ Fin hc) ⊕ Fin 7 ↪
    Dt × Fin (2 ^ m) × Fin n) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let e := e0.trans ((Function.Embedding.inl (β := Unit ⊕ Fin 4)).prodMap (.refl _))
  let pl : ℕ → LI l 10 3 → _ := fun i a => e (.inl (.inr (.inr (.inl (match i with
    | 0 => .inr (.inr (.inr (.inl a))) | 1 => .inr (.inr (.inl a)) | 2 => .inr (.inl a) | _ => .inl a)))))
  let S : Shape F K G Row Z (Fin (finrank Z2 K)) (Dt ⊕ Unit ⊕ Fin 4) X (Fin (finrank Z2 K)) l hc m n :=
    ⟨hF, hK, finBasis _ _, et, het, hn, .inr (.inl ()), fun b => e (.inr b), ⟨6, l + 1, 6, nm, fun i =>
    ⟨10, 3, fun _ _ => false, 0, 0, 0, 0, 0, by simp, fun _ a t s => if a = (fun _ => true) ∧ s = 0 then
      padF (pl i (.inr (.inr t))) else 0, 0, 0, 0, fun b j => padF (pl i (.inl (b, j))),
      fun b => (padF (pl i (.inr (.inl (.inl b)))), padF (pl i (.inr (.inl (.inr b))))), 0, 0, 0⟩, _, hx, 0,
    fun j => e (.inl (.inr (.inl j))), fun _ => none, fun _ => true, 0, 0, 0, fun _ => rfl, fun _ => rfl,
    fun b => (e (.inl (.inr (.inr (.inr (.inl (.inl b)))))), e (.inl (.inr (.inr (.inr (.inl (.inr b))))))),
    fun b => (e (.inl (.inr (.inr (.inr (.inr (.inl b)))))), e (.inl (.inr (.inr (.inr (.inr (.inr b)))))))⟩,
    0, fun _ _ => none⟩
  have E : Sum.elim (frPl S.τ0 pl) S.yi = e := funext (by
    rintro ((⟨⟨⟩⟩ | _ | (_ | _ | _ | _ | ⟨⟨⟩⟩) | (_ | _) | _ | _) | _) <;> rfl)
  refine ⟨S, ⟨ξ, fun _ _ => Sum.elim 0 (Sum.elim 0 (finBasisOfFinrankEq F K hK)), fun _ => ∅, pt,
    finBasisOfFinrankEq F K hK, r4, id, id, fun _ _ => rfl, .refl _, rfl, fun _ _ _ => rfl,
    univ.map e, fun p h => let ⟨i, _, z⟩ := mem_map.1 h; ⟨(e0 i).1, z ▸ rfl⟩, fun _ _ _ h => (by cases h), pl,
    fun i _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun t => ⟨fun _ => true, rfl, fun _ => rfl,
      fun c a s pd => apply_ite (fun f : Dual K _ => f (0, pd, 0)) _ _ _⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ => rfl⟩, fun i => E ▸ mem_map_of_mem e (mem_univ i), E ▸ e.injective, m4, q1, qm, qn, hp⟩, rfl, rfl, rfl,
    (card_map e).trans (by simp; omega),
    fun st om => ⟨⟨fun _ _ _ => rfl, fun c j => ?_⟩, fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩⟩
  rw [gl0 (S.τ st) (fun _ => ⟨rfl, rfl, rfl⟩)]; exact dvd_zero _

lemma ex_of_lt {C : Type} [Fintype C] {p : C → Prop} (T : Finset C) (h : Pr p < T.card / Fintype.card C) :
    ∃ c ∈ T, ¬ p c := by
  classical
  by_contra! k
  refine absurd h (not_lt.2 ?_)
  unfold Pr
  gcongr
  exact fun c hc => by simpa using k c hc
/-- Good coins exist at the sizes of the running example: N = 11, 169 data and pad rows, 32 components, J = 9,
12 columns, 201 samples. All but 221 of the 48,672 symbols of those rows hold the witness. -/
theorem good_exists [Algebra Z2 F] [Algebra Z2 K] [IsScalarTower Z2 F K] (hF : finrank Z2 F = 32)
    (hK : finrank F K = 4) :
    ∃ (S : Shape F K Unit Unit Unit (Fin (finrank Z2 K)) (Fin 169 ⊕ Unit ⊕ Fin 4) Unit (Fin (finrank Z2 K)) 11 10 5 9)
      (L : Lo S (Fin 201) Unit Unit F (Fin 169) 12 4) (c : L.Cn), L.Good c ∧ L.Pd.card = 221 ∧
      ∀ st om, (S.τ st).Rel (S.bits om) om := by
  classical
  have cK := cardK hF hK
  have cA := A_card hF hK
  obtain ⟨ξ⟩ : Nonempty (Fin 201 ↪ Aset K) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_coe]; omega)
  have im : 12 ≤ (univ.image fun u : F => (sb F 5).eval u).card := by
    have := card_le_mul_card_image (f := fun u : F => (sb F 5).eval u) univ 32 fun a _ => by
      have d : (sb F 5 - C a).natDegree = 2 ^ 5 := by rw [natDegree_sub_C, (sb_blk 5).deg]
      refine (card_le_degree_of_subset_roots (p := sb F 5 - C a) fun u hu => (mem_roots fun z => by
        simp [z] at d).2 ?_).trans d.le
      simpa [sub_eq_zero] using hu
    rw [card_univ, cardF hF] at this
    omega
  obtain ⟨y⟩ : Nonempty (Fin 12 ↪ (univ.image fun u : F => (sb F 5).eval u)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, Fintype.card_coe])
  choose pt _ hpt using fun t => mem_image.1 (y t).2
  obtain ⟨S, L, e1, e2, -, e3, e4⟩ := lo_ex (G := Unit) (Row := Unit) (Z := Unit) (X := Unit) (Dt := Fin 169) (l := 11)
    (hc := 10) (m := 5) (n := 9) (lh := 4) hF hK (by norm_num) (fun (_ : Unit) j => (ξ j).1) (fun (_ : Unit) => pt)
    (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
  have inj : Function.Injective (L.ξ ()) := e1 ▸ Subtype.val_injective.comp ξ.injective
  have mem : ∀ j, L.ξ () j ∈ Aset K := fun j => by rw [e1]; exact (ξ j).2
  have xi : Function.Injective fun t => (sb F 5).eval (L.pt () t) := by
    rw [e2]; exact fun a b e => y.injective (Subtype.ext ((hpt a).symm.trans (e.trans (hpt b))))
  obtain ⟨ζ, z1, z2⟩ := ex_of_lt (Aset K) ((unit_bad (F := F) (K := K) (m := 5) (n := 9) (by norm_num) (by norm_num)).trans_lt
    (div_lt_div_of_pos_right (by exact_mod_cast by omega) (by rw [cK]; positivity)))
  obtain ⟨γ, -, g⟩ := ex_of_lt univ ((gcd_bad L.ka (pr := L.ka.coord 0)
    (fun e => by simpa using LinearMap.congr_fun e (L.ka 0)) inj (by simp)).trans_lt (by
      rw [card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero), cardF hF, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      exact (gcd_95 _).trans_lt (by norm_num)))
  have o : ∀ {k}, ∀ b : Fin k, (1 : Fin k → K) b ≠ 0 := fun _ => one_ne_zero
  exact ⟨S, L, ⟨(), 1, ζ, (γ, 0), (), 0, 1⟩, ⟨⟨trivial, trivial, fun _ => ⟨⟨o, o, o, o, trivial⟩, o, o⟩⟩, o, z1, inj,
    fun j f f0 d => A_gen hF hK (mem j) f f0 (d.trans (by norm_num)),
    xi, not_not.1 z2,
    by convert (not_not.1 g).1, by convert (not_not.1 g).2⟩, e3, e4⟩
end SampledLists.FlatSoundness.HonestLayersModel
#print axioms SampledLists.FlatSoundness.HonestLayersModel.good_exists
#print axioms SampledLists.FlatSoundness.HonestLayersModel.unit_bad
#print axioms SampledLists.FlatSoundness.HonestLayersModel.distinct_bad
#print axioms SampledLists.FlatSoundness.HonestLayersModel.gcd_bad
#print axioms SampledLists.FlatSoundness.HonestLayersModel.gcd_95
#print axioms SampledLists.FlatSoundness.HonestLayersModel.lo_ex
