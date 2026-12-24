import ByteFormatInstance
import AcceptanceBounds
import Aes256Permutation
/-! Soundness, its tightness, completeness and simulation for one verifier and one prover at the two parameter sets,
and two ways to lose hiding. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL fcl xin linInv pack16 wL frob unpack wd evF tblS pack om

lemma low_zero {R : Type} [Field R] (f : R[X] →ₗ[R] R) (N : ℕ → R[X]) (hN : ∀ i, (N i).degree = i) :
    ∀ n : ℕ, (∀ i < n, f (N i) = 0) → ∀ p : R[X], p.degree < n → f p = 0
  | 0, _, p, h => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 h), map_zero]
  | n + 1, h0, p, h => by
    have := low_zero f N hN n (fun i hi => h0 i (by omega)) (p - (p.coeff n / (N n).coeff n) • N n) (by
      rw [degree_lt_iff_coeff_zero] at h ⊢
      intro m hm
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      rcases hm.eq_or_lt with rfl | lt
      · rw [div_mul_cancel₀ _ (coeff_ne_zero_of_eq_degree (hN _)), sub_self]
      · rw [h m lt, coeff_eq_zero_of_degree_lt (p := N n) (n := m) (by rw [hN]; exact_mod_cast lt), mul_zero, sub_self])
    rwa [map_sub, map_smul, h0 n (by omega), smul_zero, sub_zero] at this
lemma nx_onto {l : ℕ} (i) (hi : i < 8 + l - 1) : ∃ x : Fin l ⊕ Cube 3, x ≠ .inr (fun _ => true) ∧ nx x = i := by
  by_cases c : i < l
  · exact ⟨.inl ⟨i, c⟩, by simp, rfl⟩
  have : ∀ n < 7, bits n ≠ (fun _ => true) ∧ (bits n 0).toNat + 2 * (bits n 1).toNat + 4 * (bits n 2).toNat = n := by decide +kernel
  obtain ⟨a, b⟩ := this (i - l) (by omega)
  exact ⟨.inr (bits (i - l)), by simpa using a, by simp only [nx, Sum.elim_inr]; omega⟩

section
variable {l : ℕ} {Nb : ℕ → K[X]} {cf : Cube 3 → ℕ → K}
  (hcf : ∀ (x : Fin l ⊕ Cube 3) j, (Nb (nx x)).natDegree ≤ 8 + l - 1 ∧
    ∑ i ∈ range (8 + l - 1 + 1), cf j i * (Nb (nx x)).coeff i = if x = .inr j then 1 else 0)
include hcf
lemma read_poly (w : Fin l ⊕ Cube 3 → K) (j) :
    ∑ i ∈ range (8 + l - 1 + 1), cf j i * (Lay.poly (fun x => Nb (nx x)) w).coeff i = w (.inr j) := by
  simp only [Lay.poly, finsetSum_coeff, coeff_smul, smul_eq_mul, mul_sum, mul_left_comm (cf j _)]
  rw [sum_comm]
  simp only [← mul_sum, (hcf _ j).2]; simp
lemma poly_deg (w : Fin l ⊕ Cube 3 → K) : (Lay.poly (fun x => Nb (nx x)) w).natDegree ≤ 8 + l - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (hcf i default).1
lemma read_monic (hb : ∀ i, (Nb i).degree = i) (Z : LL[X]) (hZ : Z.Monic) (hd : Z.natDegree = 8 + l - 1) :
    ∑ i ∈ range (8 + l - 1 + 1), algebraMap K LL (cf (fun _ => true) i) * Z.coeff i ≠ 0 := fun z => by
  let f : LL[X] →ₗ[LL] LL := ∑ i ∈ range (8 + l - 1 + 1), algebraMap K LL (cf (fun _ => true) i) • lcoeff LL i
  have hf : ∀ p, f p = ∑ i ∈ range (8 + l - 1 + 1), algebraMap K LL (cf (fun _ => true) i) * p.coeff i := fun p => by
    simp [f, LinearMap.sum_apply]
  have hx : ∀ x : Fin l ⊕ Cube 3, f ((Nb (nx x)).map (algebraMap K LL)) = if x = .inr (fun _ => true) then 1 else 0 := fun x => by
    have := congrArg (algebraMap K LL) (hcf x fun _ => true).2
    simp only [map_sum, map_mul, apply_ite (algebraMap K LL), map_one, map_zero, ← coeff_map] at this
    rw [hf, this]
  have := low_zero f (fun i => if i = 8 + l - 1 then Z else (Nb i).map (algebraMap K LL)) (fun i => by
      split_ifs with c
      · rw [degree_eq_natDegree hZ.ne_zero, hd, c]
      · rw [degree_map, hb]) (8 + l - 1 + 1) (fun i hi => by
      split_ifs with c
      · rw [hf, z]
      · obtain ⟨x, a, rfl⟩ := nx_onto i (show i < 8 + l - 1 by omega)
        rw [hx, if_neg a]) ((Nb (nx (.inr (fun _ => true) : Fin l ⊕ Cube 3))).map (algebraMap K LL)) (by
      rw [degree_map, hb]; exact_mod_cast (by simp only [nx, Sum.elim_inr, Bool.toNat_true]; omega))
  rw [hx, if_pos rfl] at this
  exact one_ne_zero this
end

/-- The extracted key is not a preimage of q. -/
def Coefs.Fails (c : Coefs) (N l : ℕ) (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) (q : ℕ → AesBytes.B) (D : Finset (Fin N))
    (col : Fin N → Fin 18 → K) (mask : Fin N → Fin 5 → K) (G : Fin (5 + 18 - 1) → K) (R : Fin 5 → K[X]) : Prop :=
  ¬ ∀ i < 32, pk (key q ((c.ly e).wire (8 + l - 1) (extr (c.pub N l e q).x D col mask G R))) i = q i

/-- For either set, and any basis with deg N_i = i, there are constants, fixed before the statement, with the following properties.
(a) For every statement and commitment, the game is doomed with error 2^-128 in each round.
(b) For every statement with no preimage (0 is one, by no_pre), on the zero commitment the last error cannot be lowered to 2^-129.
(c) For every key and tape, some prover that redraws nothing has the honest table accepted with at least 2^-35.
(d) For every key and all causal coins with nonzero rho, the honest run exists and what it sends is uniform; jointly with
it, rows 0..3 at an unopened position take each value with at most 2^-256. -/
theorem aes_proof (N l hb g1 g : ℕ) (hN : N ≤ 2 ^ hb)
    (set : (N, l, hb, g1, g) = (3328, 15, 12, 10, 6) ∨ (N, l, hb, g1, g) = (1024, 20, 10, 0, 9))
    (Nb : ℕ → K[X]) (hb' : ∀ i, (Nb i).degree = i) (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) : ∃ c : Coefs,
    (∀ q extra D col mask, Doomed (lsGame l g1 g (Fin.castLEEmb hN) (c.pub N l e q) extra D col mask (c.Fails N l e q D col mask))
      (List.replicate 20 (1 / 2 ^ 128))) ∧
    (∀ q, (∀ z, ¬ ∀ i < 32, pk z i = q i) →
      ¬ Doomed (lsGame l g1 g (Fin.castLEEmb hN) (c.pub N l e q) (fun _ => True) univ 0 0 (c.Fails N l e q univ 0 0))
        (List.replicate 19 (1 / 2 ^ 128) ++ [1 / 2 ^ 129])) ∧
    ∀ key, let z := c.lay (pk key) (packed key)
      let x := fun p : Fin N => om be 12 p
      (∀ T : Lay.Tape K LL (Fin 14) (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 5 l,
        Wins (1 / 2 ^ 35) (lsGame l g1 g (Fin.castLEEmb hN) (c.pub N l e (pk key)) (fun _ => True) univ
          (fun p w => (Lay.poly (fun x => Nb (nx x)) (Sum.elim (z.low T.1.1.2 T.1.2 (e w)) (z.top T.1.1.1 (e w)))).eval (x p))
          (fun p i => (Lay.poly (fun x => Nb (nx x)) (T.2 i)).eval (x p)) fun _ _ => True)) ∧
      ∀ coins : Sent K LL (Fin 14) (Fin 2) 3 2 5 3 3 3 5 l (fun _ => true) → Coins K LL (Fin N) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 l,
        (∀ t v v', Ag t v v' → Cg t (coins v) (coins v')) → (∀ v i, (coins v).ρ i ≠ 0) →
        ∃ run, (∀ T, z.sent (coins (run T)) x (fun i => Nb i) (fun j => Nb (nx (l := l) (.inr j))) (fun _ => true) T = run T) ∧
          Unif run ∧ ∀ v p, (∀ i, (coins v).J i ≠ p) → ∀ y : Fin 4 → K,
            pr (fun T => run T = v ∧ (fun r => (z.row (fun i => Nb i) (fun j => Nb (nx (l := l) (.inr j))) T
              (r.castLE (by omega))).eval (x p)) = y) ≤
            1 / Fintype.card (Sent K LL (Fin 14) (Fin 2) 3 2 5 3 3 3 5 l fun _ => true) / 2 ^ 256 := by
  obtain ⟨c, hcf, hc, hr⟩ := one_instance l Nb hb'
  have h4 : N ≤ 4096 ∧ 8 + l - 1 ≤ N := by
    rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> omega
  have hh : ∀ q, Function.Injective (c.pub N l e q).hp := fun _ => (algebraMap K LL).injective.comp (points_inj 4 (by norm_num))
  have cnt : ∀ A : Finset (Fin N), (A.card.descFactorial l : ℚ) / (2 ^ hb : ℚ) ^ l ≤ pr fun t : Fin l → Fin (2 ^ hb) =>
      (Function.Injective t ∧ (∀ i, ∃ p, Fin.castLEEmb hN p = t i) ∧ True) ∧
        (univ.filter fun p => ∃ i, Fin.castLEEmb hN p = t i) ⊆ A := fun A => by
    have := le_pr_tuple l (A.map (Fin.castLEEmb hN))
    rw [card_map, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this
    refine this.trans (pr_mono fun t h => ⟨⟨h.1, fun i => let ⟨p, _, a⟩ := mem_map.1 (h.2 i); ⟨p, a⟩, trivial⟩, fun p hp => ?_⟩)
    obtain ⟨i, a⟩ := (mem_filter.1 hp).2
    exact (mem_map' _).1 (a ▸ h.2 i)
  refine ⟨c, fun q extra D col mask => ls_aes N l hb g1 g _ set _ _ q (hc N e q) rfl rfl rfl (points_inj N h4.1) (hh q) extra
    D col mask, fun q np d => ?_, fun key => ?_⟩
  · obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := 8 + l - 1) (by simpa using h4.2)
    refine (c.pub N l e q).last_tight (η := 5) _ _ (by rw [card_L]; norm_num) A hA.le (fun z => read_monic hcf hb' _
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) (by
        rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simpa using hA) (congrFun z fun _ => true))
      _ (fun _ => np _) (1 / 2 ^ 129 * 2 ^ g) (lt_of_lt_of_le ?_ (cnt A))
      (Doomed.mono _ _ _ ?_ (Doomed.ungr _ _ _ (by simp) d))
    · rw [hA]
      rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := s <;> decide +kernel
    · rw [show (c.pub N l e q).n1 = 2 from rfl, show (c.pub N l e q).n2 = 3 from rfl]
      rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := s <;> decide +kernel
  intro z x
  refine ⟨fun T => ?_, fun coins ca h0 => ?_⟩
  · obtain ⟨s, hs⟩ := (c.pub N l e (pk key)).complete_good
      (fun t : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, Fin.castLEEmb hN p = t i)
      (fun t => Function.Injective t ∧ (∀ i, ∃ p, Fin.castLEEmb hN p = t i) ∧ True) (hh _) (by simp)
      (fun w => Lay.poly (fun x => Nb (nx x)) (Sum.elim (z.low T.1.1.2 T.1.2 (e w)) (z.top T.1.1.1 (e w)))) (fun i => Lay.poly (fun x => Nb (nx x)) (T.2 i))
      (fun _ => poly_deg hcf _) (fun _ => poly_deg hcf _) ((rel_iff (hc N e _) _).2 (by
        convert sat_S key T.1.1.1.1 using 2 with u
        refine congrArg (unpack · _) ((read_poly hcf _ _).trans ?_)
        simp only [Coefs.ly, Equiv.apply_symm_apply]; rfl))
    refine (Wins.gr _ _ s).mono (le_trans ?_ (div_le_div_of_nonneg_right (((cnt univ).trans (pr_mono fun _ h => h.1)).trans hs)
      (by positivity)))
    rw [card_univ, Fintype.card_fin]
    rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := s <;> decide +kernel
  · choose run fix _ using z.run_unique x (fun i => Nb i) (fun j => Nb (nx (l := l) (.inr j))) _ coins ca
    exact ⟨run, fix, sim_S N l h4.1 _ _ _ _ _ _ _ _ _ _ Nb hb' coins h0 run fix⟩

/-- join applies to the constants of one_instance, with the positions read as in lsGame. -/
example (N l hb : ℕ) (em : Fin N ↪ Fin (2 ^ hb)) (Nb : ℕ → K[X]) (hb' : ∀ i, (Nb i).degree = i)
    (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) (key : ℕ → B) (k : Coins K LL (Fin N) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 l)
    (G : Fin (5 + 18 - 1) → K) (hG : ∀ i w, k.Γ i (e w) = G ⟨i + w, by omega⟩) (h0 : ∀ i, k.ρ i ≠ 0) (T) :=
  let c := (one_instance l Nb hb').choose
  let h := (one_instance l Nb hb').choose_spec
  (c.lay (pk key) (packed key)).join (n1 := 2) e (fun p : Fin N => om be 12 p) (8 + l - 1) (fun j i => algebraMap K LL (c.cf j i))
    (fun x => Nb (nx x)) (fun x => (h.1 x default).1) (fun x j => by
      have := congrArg (algebraMap K LL) (h.1 x j).2
      simp only [map_sum, map_mul, apply_ite (algebraMap K LL), map_one, map_zero, ← coeff_map] at this
      exact this)
    ((algebraMap K LL).injective.comp (points_inj 4 (by norm_num))) (by simp) k G hG _ (eqv_top _ h0)
    (fun t : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, em p = t i)
    (fun t => Function.Injective t ∧ (∀ i, ∃ p, em p = t i) ∧ True) (fun i => em (k.J i))
    ⟨em.injective.comp k.J.injective, fun i => ⟨_, rfl⟩, trivial⟩ (by ext p; simp [eq_comm]) T (h.2.2 key _).1 (h.2.2 key _).2

/-- Any 8 + l columns of an honest table fix the key, so the bound l on the opened columns matters. -/
theorem columns_fix_key (N l : ℕ) (hN : N ≤ 4096) (Nb : ℕ → K[X]) (hb' : ∀ i, (Nb i).degree = i) (c : Coefs)
    (key key' : ℕ → B) (T T' : Lay.Tape K LL (Fin 14) (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 5 l)
    (A : Finset (Fin N)) (hA : A.card = 8 + l) (h : ∀ p ∈ A, ∀ r,
      ((c.lay (pk key) (packed key)).row (fun i => Nb i) (fun j => Nb (nx (l := l) (.inr j))) T r).eval (om be 12 p) =
      ((c.lay (pk key') (packed key')).row (fun i => Nb i) (fun j => Nb (nx (l := l) (.inr j))) T' r).eval (om be 12 p)) :
    ∀ i < 32, key i = key' i := by
  obtain ⟨cf, hcf⟩ := cf_ex l Nb hb'
  have row : ∀ key (T : Lay.Tape K LL (Fin 14) (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 5 l) r,
      (c.lay (pk key) (packed key)).row (fun i => Nb i) (fun j => Nb (nx (l := l) (.inr j))) T r =
      Lay.poly (fun x => Nb (nx x)) (Sum.elim (T.1.1.2 (.inl r)) (tblS (packed key) T.1.1.1.1 r)) := fun key T r => by
    rw [Lay.row, Lay.poly, Fintype.sum_sum_type, add_comm]; rfl
  have t : ∀ r j, tblS (packed key) T.1.1.1.1 r j = tblS (packed key') T'.1.1.1.1 r j := fun r j => by
    have : Lay.poly (fun x => Nb (nx x)) (Sum.elim (T.1.1.2 (.inl r)) (tblS (packed key) T.1.1.1.1 r)) =
        Lay.poly (fun x => Nb (nx x)) (Sum.elim (T'.1.1.2 (.inl r)) (tblS (packed key') T'.1.1.1.1 r)) := by
      by_contra ne
      have := few_roots _ (sub_ne_zero.2 ne) (8 + l - 1) ((natDegree_sub_le _ _).trans (max_le (poly_deg hcf _) (poly_deg hcf _)))
        (A.image fun p : Fin N => om be 12 p) fun y hy => by
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
          rw [eval_sub, ← row, ← row, h p hp r, sub_self]
      rw [card_image_of_injective _ (points_inj N hN)] at this
      omega
    exact (read_poly hcf _ j).symm.trans ((congrArg (fun f : K[X] => ∑ i ∈ range (8 + l - 1 + 1), cf j i * f.coeff i) this).trans
      (read_poly hcf _ j))
  have w : ∀ u < 496, wires key u = wires key' u := fun u hu => by
    rw [← wire_S key T.1.1.1.1 u hu, ← wire_S key' T'.1.1.1.1 u hu]; exact congrArg (unpack · _) (t _ _)
  intro i hi
  by_cases lo : i < 16
  · have := w i (by omega)
    simp only [wires, if_pos (show i < 480 by omega), if_pos (show i < 224 by omega), Nat.div_eq_of_lt lo, Nat.mod_eq_of_lt lo,
      sin, ks] at this
    exact add_left_cancel (sb_inj (add_right_cancel this))
  · have := w (464 + i) (by omega)
    simpa only [wires, if_neg (show ¬ 464 + i < 480 by omega), Nat.add_sub_cancel_left] using this

/-- If all entries of the pad row have the same weight, the messages of shown_unif are not uniform. -/
theorem equal_weights_fail {L W : Type} [Field L] [Fintype L] [Fintype W] {κ : ℕ} (hκ : 0 < κ) (c : L) (ρ : Fin κ → L) (j0)
    (a t : W → Cube κ → L) :
    ¬ Unif fun p => shown ρ j0 (Sum.elim a fun b : Bool => if b then c • 1 else 1) (tab t p) := fun h => by
  classical
  have e : ∀ p, shown ρ j0 (Sum.elim a fun b : Bool => if b then c • 1 else 1) (tab t p) =
      shown ρ j0 a t + shown ρ j0 (fun _ : Unit => 1) fun _ => c • p.1 + p.2 := fun p => by
    rw [shown_sum, shown_sum ρ j0 a, Fintype.sum_sum_type, Fintype.sum_bool]
    refine congrArg₂ _ rfl (Eq.trans ?_ (map_add _ (c • fun _ => p.1) fun _ => p.2).symm)
    exact congrArg₂ _ (shown_smul ρ j0 c (fun _ => 1) fun _ => p.1) rfl
  have s : Function.Surjective fun m : Cube κ → L => shown ρ j0 a t + shown ρ j0 (fun _ : Unit => 1) fun _ => m := fun y => by
    by_contra n
    have := h y
    rw [pr_false fun p z => n ⟨_, (e p).symm.trans z⟩] at this
    exact absurd this.symm (one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
  have := Fintype.card_le_of_surjective _ s
  simp only [Fintype.card_prod, Fintype.card_fun (β := L), Fintype.card_fun (β := L × L), Fintype.card_fin, ← pow_two, ← pow_mul,
    ← pow_add, ← pow_succ'] at this
  have k := (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := L))).1 this
  have : Fintype.card {j // j ≠ j0} = Fintype.card (Cube κ) - 1 := by simp [Fintype.card_subtype_compl]
  have : 0 < Fintype.card (Cube κ) := Fintype.card_pos
  omega
end AesProofSig
#print axioms AesProofSig.aes_proof
#print axioms AesProofSig.columns_fix_key
#print axioms AesProofSig.equal_weights_fail
