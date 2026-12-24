import Vrf.Symmetric.Keys.Proof.PlantBase
/-! # Ambiguous commitments, rows (a) and (b), and the key of the AES-sum VRF -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Finset Function Equiv
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {Ω U C : Type}

theorem ofReal_count {ω : ℝ} (h : 0 ≤ ω) {n : ℕ} {b : ℝ} (l : ω * n ≤ b) : ENNReal.ofReal ω * n ≤ .ofReal b := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h]; exact ENNReal.ofReal_le_ofReal l
/-- An ambiguous commitment has two ordered pairs of keys. `f k k' b` are the draws that the planting at `(k, k')` takes to `u`. -/
theorem Simple.reach_two {P K : Type} {S : Simple U Ω C} (e : P × K × K → S.ι) (he : e.Injective) {u w c} {p : P} {Q : K → Prop}
    (two : Twice Q) (D : ℕ) (big : 1 ≤ 2 * D * S.ω)
    (h : ∀ k k', k ≠ k' → Q k → Q k' → ∃ (B : Type) (_ : Fintype B) (f : B → U), f.Injective ∧ D ≤ Fintype.card B ∧
      ∀ b, S.ok w (e (p, k, k')) ∧ S.alt (f b) w (e (p, k, k')) = u ∧ S.out (f b) w (e (p, k, k')) c) : S.Reach u w c := by
  obtain ⟨k, k', ne, a, a'⟩ := two
  obtain ⟨B, _, f, inj, card, ok⟩ := h k k' ne a a'
  obtain ⟨B', _, f', inj', card', ok'⟩ := h k' k ne.symm a' a
  refine ⟨B ⊕ B', inferInstance, Sum.elim (fun b => (f b, e (p, k, k'))) fun b => (f' b, e (p, k', k)), ?_, big.trans ?_, ?_⟩
  · rintro (b | b) (b' | b') h <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    · rw [inj h₁]
    · exact (ne (congrArg (·.2.1) (he h₂))).elim
    · exact (ne (congrArg (·.2.2) (he h₂))).elim
    · rw [inj' h₁]
  · refine mul_le_mul_of_nonneg_right ?_ S.pos
    rw [Fintype.card_sum]; norm_cast; omega
  · rintro (b | b); exacts [ok b, ok' b]
theorem ncard_cover {ι κ : Type} [Finite ι] {T : Set ι} (s : Finset κ) (A : κ → Set ι) (n : ℕ) (h : ∀ i ∈ T, ∃ k ∈ s, i ∈ A k)
    (few : ∀ k ∈ s, (A k).ncard ≤ n) : T.ncard ≤ s.card * n := by
  refine (Set.ncard_le_ncard (t := ⋃ k ∈ s, A k) (fun i hi => by simpa using h i hi) (Set.toFinite _)).trans ?_
  refine (Finset.set_ncard_biUnion_le s A).trans ?_
  simpa using sum_le_card_nsmul s _ n few
/-- Pairs `(k, k')` of different keys, where `k'` lies in `Q`. -/
theorem ncard_pairs {P K : Type} [Finite P] [Fintype K] (p : P) (Q : Set K) {T : Set (P × K × K)}
    (h : ∀ i ∈ T, i.1 = p ∧ i.2.1 ≠ i.2.2 ∧ i.2.2 ∈ Q) : T.ncard ≤ Q.ncard * (Fintype.card K - 1) := by
  rw [Set.ncard_eq_toFinset_card' Q]
  refine ncard_cover _ (fun k' => (fun k => (p, k, k')) '' (univ.erase k')) _ (fun i hi => ⟨i.2.2, by simpa using (h i hi).2.2,
    i.2.1, by simpa using (h i hi).2.1, by rw [← (h i hi).1]⟩) fun k _ => (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset, card_erase_of_mem (mem_univ _), card_univ]

theorem rowB : RowB := fun Ω K Y Pos _ _ _ _ τ => by
  intro amb
  have Y0 : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have main : Even (V := fun _ => Y) (unif _) id τ amb 2 (Fintype.card K / (2 * Fintype.card Y)) := by
    let S : Simple (Pos × K → Y) Ω (Pos × K) := ⟨Pos × K × K, 1 / (2 * Fintype.card Y), by positivity, fun _ i => i.2.1 ≠ i.2.2,
      fun H _ i => update H (i.1, i.2.1) (H (i.1, i.2.2)), fun _ _ i c => c = (i.1, i.2.1) ∨ c = (i.1, i.2.2)⟩
    refine S.hard id τ (by positivity) (fun H w c ⟨k, ne, e⟩ => ?_) (fun H w z => ofReal_count S.pos ?_) (mean_const _ _).le
      (mean_le _ fun u _ => iSup_le fun c => ofReal_count S.pos ?_)
    · refine Simple.reach_two (S := S) id injective_id (p := c.1) (Q := fun x => x = k ∨ x = c.2) ⟨k, c.2, ne, .inl rfl, .inr rfl⟩
        (Fintype.card Y) (by simp only [S]; field_simp; rfl) fun x x' xx a a' => ⟨Y, inferInstance, update H (c.1, x),
          update_injective _ _, le_rfl, fun y => ⟨xx, ?_, ?_⟩⟩
      · have : H (c.1, x') = H (c.1, x) := by rcases a with rfl | rfl <;> rcases a' with rfl | rfl <;> simp_all
        simp only [S, id, update_idem]
        rw [update_of_ne (by simpa using xx.symm), this, update_eq_self]
      · rcases a with rfl | rfl <;> rcases a' with rfl | rfl <;> simp_all [S]
    · have : {i : Pos × K × K | S.ok w i ∧ id (S.alt H w i) z ≠ id H z}.ncard ≤ Fintype.card K := by
        refine (Set.ncard_le_ncard_of_injOn (t := Set.univ) (·.2.2) (fun _ _ => trivial) fun i hi i' hi' e => ?_).trans (by simp)
        have at' (i : Pos × K × K) (h : id (S.alt H w i) z ≠ id H z) : z = (i.1, i.2.1) := by_contra fun c => h (update_of_ne c ..)
        have := (at' i hi.2).symm.trans (at' i' hi'.2)
        exact Prod.ext (Prod.mk.inj this).1 (Prod.ext (Prod.mk.inj this).2 e)
      rw [mul_comm, mul_one_div]; gcongr
    · have : {i : Pos × K × K | S.ok u.2 i ∧ S.out u.1 u.2 i c}.ncard ≤ 2 * Fintype.card K := by
        refine ncard_cover (univ : Finset Bool) (fun b => Set.range fun k => if b then (c.1, c.2, k) else (c.1, k, c.2)) _
          (fun i hi => ?_) fun b _ => ?_
        · rcases hi.2 with rfl | rfl; exacts [⟨true, mem_univ _, i.2.2, rfl⟩, ⟨false, mem_univ _, i.2.1, rfl⟩]
        · rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)
      have : (_ : ℝ) ≤ _ := Nat.cast_le.2 this
      push_cast at this ⊢
      rw [mul_comm, mul_one_div, ← mul_div_assoc]; gcongr
  refine ⟨main, fun hK hY => ?_⟩
  rw [hK, hY] at main; convert main using 1; norm_num

/-- Five of `N`, against the weight of five pairs of blocks. -/
theorem choose_five {K N : ℕ} (h : K ≤ N) (h2 : 2 ≤ N) : K.choose 5 ≤ (N - 1) ^ 5 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have a := Nat.descFactorial_eq_factorial_mul_choose (M + 1) 5
  rw [Nat.succ_descFactorial_succ] at a
  have b := Nat.descFactorial_le_pow M 4
  have c := Nat.choose_le_choose 5 h
  have d : (M + 1) * M.descFactorial 4 ≤ 120 * M * M ^ 4 := Nat.mul_le_mul (by omega) b
  rw [a, show Nat.factorial 5 = 120 from rfl, mul_assoc, ← pow_succ'] at d
  exact c.trans (Nat.le_of_mul_le_mul_left d (by norm_num))
/-- The mean of the largest number of keys for one commitment is at most five. -/
theorem mean_keys {K ι : Type} [Fintype K] (p : PMF Ω) (Q : Ω → ι → Set K) {x : ℝ}
    (h : mass p {w | ∃ i, 4 < (Q w i).ncard} ≤ x) (hx : Fintype.card K * x ≤ 1) :
    mean p (fun w => ⨆ i, ((Q w i).ncard : ℝ≥0∞)) ≤ .ofReal 5 :=
  (mean_top p (fun w i => (Q w i).ncard) 4 0 0 (Fintype.card K) (fun _ _ => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le)
    h h h).trans (ENNReal.ofReal_le_ofReal (by push_cast; linarith))
theorem five_of {K : Type} [Fintype K] {Q : Set K} (h : 4 < Q.ncard) : ∃ T ∈ (univ : Finset K).powersetCard 5, ∀ k ∈ T, k ∈ Q := by
  rw [Set.ncard_eq_toFinset_card'] at h
  obtain ⟨T, sub, e⟩ := exists_subset_card_eq (n := 5) h
  exact ⟨T, mem_powersetCard.2 ⟨subset_univ _, e⟩, fun k hk => by simpa using sub hk⟩
/-- The heap of a planting on pairs of keys. -/
theorem heap_le {ι : Type} (p : PMF Ω) (n Q : Ω → ι → ℕ) {ω ε : ℝ} (k : ℕ) (h0 : 0 ≤ ω) (h : ∀ w i, n w i ≤ Q w i * k)
    (avg : mean p (fun w => ⨆ i, (Q w i : ℝ≥0∞)) ≤ .ofReal 5) (l : ω * k * 5 ≤ ε) :
    mean p (fun w => ⨆ i, ENNReal.ofReal ω * n w i) ≤ .ofReal ε := by
  refine le_trans (mean_mono _ (g' := fun w => .ofReal (ω * k) * ⨆ i, (Q w i : ℝ≥0∞)) fun w _ => iSup_le fun i => ?_) ?_
  · rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_natCast, mul_assoc]
    refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right (le_iSup (fun i => (Q w i : ℝ≥0∞)) i) _)) _
    rw [mul_comm]; exact_mod_cast h w i
  · rw [mean_mul]
    refine (mul_le_mul_right avg _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal l

theorem rowA : RowA := fun Ω K T κ X Pos _ _ _ _ τ key t z z' r hK hP zz r1 uses => by
  set N := Fintype.card X with hN
  have two (p : Pos) : 2 ≤ N := Fintype.one_lt_card_iff.2 ⟨_, _, zz p⟩
  have kne {a : T} {k k' : K} (h : k ≠ k') : key (a, k') ≠ key (a, k) := fun e => h (congrArg Prod.snd (key.injective e)).symm
  let S : Simple (κ → Perm X) Ω (Pos × X × X) := ⟨Pos × K × K, 1 / (2 * (N * (N - 1) : ℕ)), by positivity, fun _ i => i.2.1 ≠ i.2.2,
    fun E _ i => update E (key (t i.1, i.2.1)) (plantAt (plantAt (E (key (t i.1, i.2.1))) (z i.1) (E (key (t i.1, i.2.2)) (z i.1)))
      (z' i.1) (E (key (t i.1, i.2.2)) (z' i.1))),
    fun E _ i c => c = (i.1, E (key (t i.1, i.2.2)) (z i.1), E (key (t i.1, i.2.2)) (z' i.1))⟩
  have per (n : ℕ) : S.ω * (Fintype.card K - 1 : ℕ) * n ≤ n / 2 / N := by
    rcases N.eq_zero_or_pos with e | N0
    · simp [S, e]
    rcases (N - 1).eq_zero_or_pos with e | N1
    · simp only [S, e]; simp; positivity
    have : ((Fintype.card K - 1 : ℕ) : ℝ) ≤ (N - 1 : ℕ) := Nat.cast_le.2 (by omega)
    calc _ ≤ S.ω * (N - 1 : ℕ) * n := by have := S.pos; gcongr
      _ = _ := by simp only [S, Nat.cast_mul]; field_simp
  refine S.hard cipher τ (by positivity) (fun E w c two' => ?_) (fun E w x => ofReal_count S.pos ?_) (mean_const _ _).le ?_
  · refine Simple.reach_two (S := S) id injective_id (p := c.1) two' (N * (N - 1)) ?_ fun k k' ne a a' => ?_
    · have : 0 < N * (N - 1) := Nat.mul_pos (by have := two c.1; omega) (by have := two c.1; omega)
      simp only [S]; field_simp; rfl
    set π := E (key (t c.1, k))
    have keep (b : {b // b ≠ c.2.1}) : plantAt π (z' c.1) b (z c.1) = c.2.1 := 
      (plantAt_other (zz _) (by rw [a.1]; exact b.2.symm)).trans a.1
    refine ⟨X × {b // b ≠ c.2.1}, inferInstance, fun b => update E (key (t c.1, k)) (plantAt (plantAt π (z' c.1) b.2) (z c.1) b.1),
      fun b b' e => ?_, by simp [N], fun b => ⟨ne, ?_, ?_⟩⟩
    · have e := update_injective _ _ e
      have e₁ : b.1 = b'.1 := by simpa using DFunLike.congr_fun e (z c.1)
      have e₂ := congrArg (plantAt · (z c.1) c.2.1) e
      simp only [plantAt_back' (keep _)] at e₂
      exact Prod.ext e₁ (Subtype.ext (by simpa using DFunLike.congr_fun e₂ (z' c.1)))
    · simp only [S, id, update_self, update_of_ne (kne ne), update_idem, a'.1, a'.2]
      rw [plantAt_back' (keep _), plantAt_back' a.2, update_eq_self]
    · simp only [S, id, update_of_ne (kne ne), a'.1, a'.2]
  · have : {i : Pos × K × K | S.ok w i ∧ cipher (S.alt E w i) x ≠ cipher E x}.ncard ≤ (Fintype.card K - 1) * (2 * r) := by
      by_cases some : ∃ a k, key (a, k) = x.1
      swap
      · rw [Set.eq_empty_of_forall_notMem (s := {i | _}) fun i hi => hi.2 (by
          simp only [cipher, S]; rw [update_of_ne fun e => some ⟨_, _, e.symm⟩])]; simp
      obtain ⟨a, k, ak⟩ := some
      set x₀ := src (E x.1) x.2
      refine (ncard_cover (univ.erase k) (fun k' => (fun p => (p, k, k')) '' ({p | t p = a ∧ (z p = x₀ ∨ z' p = x₀)} ∪
        {p | t p = a ∧ (z p = (E (key (a, k'))).symm (E x.1 x₀) ∨ z' p = (E (key (a, k'))).symm (E x.1 x₀))})) (2 * r)
        (fun i hi => ?_) fun k' _ => ?_).trans_eq (by rw [card_erase_of_mem (mem_univ _), card_univ])
      · have ch := both_ne hi.2
        have at' : x.1 = key (t i.1, i.2.1) := by_contra fun c => ch (by simp only [S]; rw [update_of_ne c])
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (key.injective (ak.trans at'))
        refine ⟨i.2.2, by simpa using Ne.symm hi.1, i.1, ?_, rfl⟩
        simp only [S] at ch
        rw [← at', update_self] at ch
        simp only [Set.mem_union, Set.mem_ofPred_eq, true_and, eq_symm_apply]
        by_cases f : plantAt (E x.1) (z i.1) (E (key (t i.1, i.2.2)) (z i.1)) x₀ = E x.1 x₀
        · rcases plantAt_ne (f ▸ ch) with e | e
          · exact .inl (.inr e.symm)
          · exact .inr (.inr (f.symm.trans e).symm)
        · rcases plantAt_ne f with e | e
          · exact .inl (.inl e.symm)
          · exact .inr (.inl e.symm)
      · refine (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
        rw [two_mul]; exact add_le_add (uses _ _) (uses _ _)
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 this) S.pos).trans ?_
    rw [Nat.cast_mul, ← mul_assoc]; refine (per _).trans_eq ?_; push_cast; ring
  · let Q (u : (κ → Perm X) × Ω) (c : Pos × X × X) := {k | u.1 (key (t c.1, k)) (z c.1) = c.2.1 ∧ u.1 (key (t c.1, k)) (z' c.1) = c.2.2}
    refine heap_le _ _ (fun u c => (Q u c).ncard) (Fintype.card K - 1) S.pos (fun u c => ncard_pairs c.1 _ fun i hi => ?_)
      (mean_keys _ Q (x := Fintype.card (Pos × X × X) * ((Fintype.card K).choose 5 * (1 / N.descFactorial 2) ^ 5)) ?_ ?_) ?_
    · have e : c = _ := hi.2
      subst e; exact ⟨rfl, hi.1, rfl, rfl⟩
    · rw [mass_eq, mean_pair]; simp only [Q, mean_const]; rw [← mass_eq]
      refine le_trans (mass_mono _ fun E ⟨c, hc⟩ => ⟨c, mem_univ c, five_of hc⟩)
        (mass_union _ _ _ fun c _ => (mass_union _ _ _ fun A hA => ?_).trans_eq (by rw [card_powersetCard, card_univ]))
      have := entries_le (a := fun k : A => key (t c.1, k)) (fun _ _ e => Subtype.ext (congrArg Prod.snd (key.injective e)))
        (x := fun _ => ![z c.1, z' c.1]) (fun _ => by simpa [injective_pair_iff_ne] using zz c.1) fun _ => ![c.2.1, c.2.2]
      rw [Fintype.card_coe, (mem_powersetCard.1 hA).2, Fintype.card_fin] at this
      refine le_trans ?_ this
      exact mass_mono _ fun E h k => Fin.forall_fin_two.2 (h k k.2)
    · rcases isEmpty_or_nonempty Pos with e | ⟨⟨p⟩⟩
      · simp
      have n2 := two p
      have c5 : ((Fintype.card K).choose 5 : ℝ) ≤ (N - 1 : ℕ) ^ 5 := by exact_mod_cast choose_five hK n2
      have N1 : (0 : ℝ) < (N - 1 : ℕ) := Nat.cast_pos.2 (by omega)
      have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      have hK' : (Fintype.card K : ℝ) ≤ N := Nat.cast_le.2 hK
      have hP' : (Fintype.card Pos : ℝ) ≤ N ^ 2 := by exact_mod_cast hP
      simp only [Fintype.card_prod, ← hN, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_mul]
      calc _ ≤ N * (N ^ 2 * (N * N) * (((N - 1 : ℕ) : ℝ) ^ 5 * (1 / ((N - 1 : ℕ) * N)) ^ 5)) := by gcongr
        _ = 1 := by field_simp
    · refine (per 5).trans ?_
      have : (1 : ℝ) ≤ r := Nat.one_le_cast.2 r1
      rw [← mul_div_assoc]; gcongr; push_cast; linarith

/-- Of the blocks `c` and `c + 1`, the one whose first bit is zero names the position. -/
theorem sum_even {S : Type} {n : ℕ} (τ : PMF Ω) (c : Ω → S → Bits (n + 1)) : Even (ciphers (Bits (n + 1)) (Bits (n + 1))) cipher τ
    (fun E w (pk : S × _ × _) => Twice fun k => E k (c w pk.1) = pk.2.1 ∧ E k (c w pk.1 + Pi.single 0 1) = pk.2.2) 3 (1 / 2 ^ (n + 1)) := by
  have one : (Pi.single 0 1 : Bits (n + 1)) + Pi.single 0 1 = 0 := Math.bits_add_self _
  have h := rowA Ω (Bits (n + 1)) Unit (Bits (n + 1)) (Bits (n + 1)) {x : Bits (n + 1) // x 0 = 0} τ ⟨Prod.snd, fun _ _ e => Prod.ext rfl e⟩
    (fun _ => ()) (·.1) (·.1 + Pi.single 0 1) 1 le_rfl ((Fintype.card_subtype_le _).trans (Nat.le_self_pow two_ne_zero _))
    (fun p e => by simpa using congrFun e 0) le_rfl fun _ x => (Set.ncard_le_one (Set.toFinite _)).2 fun p h p' h' => by
      have a := p.2; have a' := p'.2
      rcases h.2 with e | e <;> rcases h'.2 with e' | e'
      · exact Subtype.ext (e.trans e'.symm)
      · simpa [a, a'] using congrFun (e.trans e'.symm) 0
      · simpa [a, a'] using congrFun (e.trans e'.symm) 0
      · exact Subtype.ext (add_right_cancel (e.trans e'.symm))
  rw [card_bits, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
  have bit : ∀ a : F2, a ≠ 0 → a + 1 = 0 := by decide
  refine h.comap (fun w pk => if e : c w pk.1 0 = 0 then (⟨_, e⟩, pk.2) else
    (⟨c w pk.1 + Pi.single 0 1, by simpa using bit _ e⟩, pk.2.swap)) fun E w pk => ?_
  split_ifs
  · rfl
  · simp only [add_assoc, one, add_zero, and_comm]; rfl
theorem sumKey_even (Ω S : Type) (τ : PMF Ω) (c : Ω → S → Bits 128) : Even (ciphers _ _) cipher τ (sumKey c) 3 (1 / 2 ^ 128) :=
  sum_even τ c
end Vrf.Symmetric.Keys
