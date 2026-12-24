import Join.ApprovalIopDefs
import LayoutProtocol.UniformProbability
import LayoutProtocol.StrataCoverage
/-! The decoder, the coins Γ and δ, and cov. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger.ApprovalProof
open ClaimLayer ClaimLayer.LayerProofs

section code
variable {B H W G : Type} [Field B] [Fintype B] [Fintype H] [Fintype W] [Fintype G]
/-- The tuple through the columns on S. -/
noncomputable def thru (U : B → W → B) (S : Finset B) (i : W) : B[X] := Lagrange.interpolate S id fun a => U a i
theorem thru_on (U : B → W → B) {S : Finset B} {a} (ha : a ∈ S) : On (thru U S) a (U a) := fun i =>
  Lagrange.eval_interpolate_at_node (v := id) (fun a => U a i) (Set.injOn_id _) ha
theorem thru_low (U : B → W → B) {S : Finset B} {d} (h : #S = d + 1) : Low d (thru U S) := fun i => by
  have := Lagrange.degree_interpolate_le (s := S) (v := id) (fun a => U a i) (Set.injOn_id _)
  rw [h] at this
  exact natDegree_le_iff_degree_le.2 this
theorem low_eq {d} {φ ψ : W → B[X]} (h : Low d φ) (h' : Low d ψ) (U : B → W → B) (T : Finset B) (hT : d < #T)
    (o : ∀ a ∈ T, On φ a (U a)) (o' : ∀ a ∈ T, On ψ a (U a)) : φ = ψ := funext fun i =>
  eq_of_natDegree_lt_card_of_eval_eq' _ _ T (fun a ha => (o a ha i).trans (o' a ha i).symm)
    (lt_of_le_of_lt (max_le (h i) (h' i)) hT)
/-- The syndrome of the columns on T. -/
noncomputable def syn (d : ℕ) (U : B → W → B) (T : Finset B) : W → B :=
  ∑ a ∈ T, (Lagrange.basis T id a).coeff (d + 1) • U a
theorem syn_eq (d) (U : B → W → B) (T i) : syn d U T i = (thru U T i).coeff (d + 1) := by
  simp [syn, thru, mul_comm]
theorem syn_iff {d} (U : B → W → B) {T : Finset B} (h : #T = d + 2) :
    syn d U T = 0 ↔ ∃ φ, Low d φ ∧ ∀ a ∈ T, On φ a (U a) := by
  have lo := thru_low U (d := d + 1) h
  refine ⟨fun e => ⟨_, fun i => natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_, fun a => thru_on U⟩,
    fun ⟨φ, l, o⟩ => funext fun i => ?_⟩
  · rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn
    · exact (syn_eq d U T i).symm.trans (congrFun e i)
    · exact coeff_eq_zero_of_natDegree_lt ((lo i).trans_lt hn)
  · rw [syn_eq, low_eq lo (fun i => (l i).trans d.le_succ) U T (by omega) (fun a => thru_on U) o]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (l i))

theorem bad_hash_rare (Γ : G → (W → B) →ₗ[B] (H → B)) (hΓ : Univ Γ) (Xs : Finset B) (d A : ℕ) (hA : d < A)
    (U : B → (H → B) × (W → B)) :
    ClaimLayer.Pr (fun g => ¬ GoodΓ Xs d A U (Γ g)) ≤ epsA #Xs d A (Fintype.card B) (Fintype.card H) := by
  let V : B → W → B := fun a => (U a).2
  let Ev : Finset B → G → Prop := fun T g => syn d V T ≠ 0 ∧ Γ g (syn d V T) = - syn d (fun a => (U a).1) T
  have c0 : 0 < A.choose (d + 1) := Nat.choose_pos hA
  set c := (A.choose (d + 1) + d + 1) / (d + 2) with hc
  have c1 : A.choose (d + 1) ≤ (d + 2) * c := by
    have := Nat.div_add_mod (A.choose (d + 1) + d + 1) (d + 2)
    have := Nat.mod_lt (A.choose (d + 1) + d + 1) (show 0 < d + 2 by omega)
    rw [hc]; omega
  have cp : 0 < c := Nat.pos_of_ne_zero fun e => by rw [e] at c1; omega
  refine (Pr_count (powersetCard (d + 2) Xs) Ev cp fun g bad => ?_).trans ?_
  · simp only [GoodΓ, not_forall] at bad
    obtain ⟨R, lo, T, hT, big, fit, no⟩ := bad
    have ex : ∀ S ∈ powersetCard (d + 1) T, ∃ T' ∈ {t ∈ powersetCard (d + 2) Xs | Ev t g}, S ⊆ T' := fun S hS => by
      obtain ⟨s1, s2⟩ := mem_powersetCard.1 hS
      obtain ⟨a, ha, na⟩ : ∃ a ∈ T, ¬ On (thru V S) a (V a) := by
        by_contra h
        exact no ⟨_, thru_low V s2, fun a ha => by_contra fun n => h ⟨a, ha, n⟩⟩
      have aS : a ∉ S := fun h => na (thru_on V h)
      have cd : #(insert a S) = d + 2 := by rw [card_insert_of_notMem aS, s2]
      have sb : insert a S ⊆ T := insert_subset ha s1
      refine ⟨insert a S, mem_filter.2 ⟨mem_powersetCard.2 ⟨sb.trans hT, cd⟩, fun e => ?_, ?_⟩, subset_insert _ _⟩
      · obtain ⟨φ, l, o⟩ := (syn_iff V cd).1 e
        exact na (low_eq l (thru_low V s2) V S (by omega) (fun b hb => o b (mem_insert_of_mem hb)) (fun b => thru_on V) ▸
          o a (mem_insert_self _ _))
      · have := (syn_iff (fun a => (U a).1 + Γ g (U a).2) cd).2 ⟨R, lo, fun b hb => fit b (sb hb)⟩
        simp only [syn, smul_add, sum_add_distrib] at this
        simp only [syn, map_sum, map_smul]
        exact eq_neg_of_add_eq_zero_right this
    choose! f f1 f2 using ex
    have k := card_le_mul_card_image_of_maps_to f1 (d + 2) fun T' hT' => by
      have e : #(powersetCard (d + 1) T') = d + 2 := by
        rw [card_powersetCard, (mem_powersetCard.1 (mem_filter.1 hT').1).2, Nat.choose_succ_self_right]
      refine le_trans (card_le_card fun S hS => ?_) e.le
      obtain ⟨h1, h2⟩ := mem_filter.1 hS
      exact mem_powersetCard.2 ⟨h2 ▸ f2 S h1, (mem_powersetCard.1 h1).2⟩
    rw [card_powersetCard] at k
    have k2 := (Nat.choose_le_choose (d + 1) big).trans k
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    rw [Nat.succ_mul, mul_comm]
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (by convert k2) _) _) (Nat.lt_succ_self _)
  · have s : ∑ T ∈ powersetCard (d + 2) Xs, Pr (Ev T) ≤ (#Xs).choose (d + 2) / (Fintype.card B : ℝ) ^ Fintype.card H := by
      refine (sum_le_card_nsmul _ _ (1 / (Fintype.card B : ℝ) ^ Fintype.card H) fun T _ => ?_).trans_eq (by
        rw [card_powersetCard, nsmul_eq_mul, mul_one_div])
      by_cases e : syn d V T = 0
      · exact (Pr_false fun g h => h.1 e).trans_le (by positivity)
      · exact (Pr_mono fun g h => h.2).trans (hΓ _ e _)
    have cp' : (1 : ℝ) ≤ c := by exact_mod_cast cp
    rw [div_eq_mul_one_div, epsA]
    refine mul_le_mul s (le_min ((div_le_one (by linarith)).2 cp') ?_) (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast c0), one_mul]
    exact_mod_cast c1

theorem short_list (Xs : Finset B) (d A : ℕ) (hA : d < A) (U : B → W → B) : ∃ Lst : Finset (W → B[X]),
    (#Lst : ℝ) ≤ Lam #Xs d A ∧ ∀ φ, Low d φ → ∀ T ⊆ Xs, A ≤ #T → (∀ a ∈ T, On φ a (U a)) → φ ∈ Lst := by
  set Lst := {φ ∈ (powersetCard (d + 1) Xs).image (thru U) | Low d φ ∧ A ≤ #{a ∈ Xs | On φ a (U a)}} with hL
  have th : ∀ φ, Low d φ → ∀ S : Finset B, #S = d + 1 → (∀ a ∈ S, On φ a (U a)) → thru U S = φ := fun φ l S c o =>
    low_eq (thru_low U c) l U S (by omega) (fun a => thru_on U) o
  refine ⟨Lst, ?_, fun φ l T hT big o => ?_⟩
  · have k := mul_card_image_le_card_of_maps_to (s := {S ∈ powersetCard (d + 1) Xs | thru U S ∈ Lst}) (t := Lst)
      (f := thru U) (fun S hS => (mem_filter.1 hS).2) (A.choose (d + 1)) fun φ hφ => by
        obtain ⟨-, l, big⟩ := mem_filter.1 hφ
        refine ((Nat.choose_le_choose _ big).trans_eq (card_powersetCard _ _).symm).trans (card_le_card fun S hS => ?_)
        obtain ⟨s1, s2⟩ := mem_powersetCard.1 hS
        have e := th φ l S s2 fun a ha => (mem_filter.1 (s1 ha)).2
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨s1.trans (filter_subset _ _), s2⟩, e ▸ hφ⟩, e⟩
    have k2 := k.trans ((card_filter_le _ _).trans_eq (card_powersetCard _ _))
    rw [Lam, le_div_iff₀ (by exact_mod_cast Nat.choose_pos hA), mul_comm]
    exact_mod_cast k2
  · obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (show d + 1 ≤ #T by omega)
    exact mem_filter.2 ⟨mem_image.2 ⟨S, mem_powersetCard.2 ⟨s1.trans hT, s2⟩, th φ l S s2 fun a ha => o a (s1 ha)⟩, l,
      big.trans (card_le_card fun a ha => mem_filter.2 ⟨hT ha, o a ha⟩)⟩

theorem dec_eq (d : ℕ) (𝒜 : Finset B) (u : B → W → B) (φ : W → B[X]) (h : Low d φ)
    (c : #𝒜 + (d + 1) ≤ 2 * #{a ∈ 𝒜 | On φ a (u a)}) : Dec d 𝒜 u = φ := by
  obtain ⟨l, c'⟩ : Low d (Dec d 𝒜 u) ∧ #𝒜 + (d + 1) ≤ 2 * #{a ∈ 𝒜 | On (Dec d 𝒜 u) a (u a)} :=
    epsilon_spec (p := fun φ => Low d φ ∧ #𝒜 + (d + 1) ≤ 2 * #{a ∈ 𝒜 | On φ a (u a)}) ⟨φ, h, c⟩
  have i := card_union_add_card_inter {a ∈ 𝒜 | On (Dec d 𝒜 u) a (u a)} {a ∈ 𝒜 | On φ a (u a)}
  have j := card_le_card (union_subset (filter_subset (fun a => On (Dec d 𝒜 u) a (u a)) 𝒜)
    (filter_subset (fun a => On φ a (u a)) 𝒜))
  exact low_eq l h u ({a ∈ 𝒜 | On (Dec d 𝒜 u) a (u a)} ∩ {a ∈ 𝒜 | On φ a (u a)}) (by omega)
    (fun a ha => (mem_filter.1 (mem_inter.1 ha).1).2) fun a ha => (mem_filter.1 (mem_inter.1 ha).2).2
end code

section coins
theorem Pr_onto {X Y : Type} [AddGroup X] [AddGroup Y] [Fintype X] [Fintype Y] (f : X →+ Y) (hf : Function.Surjective f)
    (c : Y) : Pr (fun x => f x = c) = 1 / Fintype.card Y := by
  have k : Fintype.card X = Fintype.card Y * #{x | f x = c} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _,
      sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf c), sum_const, card_univ, smul_eq_mul]
  rw [Pr, div_eq_div_iff (by exact_mod_cast Fintype.card_pos.ne') (by exact_mod_cast Fintype.card_pos.ne'), one_mul, k,
    mul_comm]
  norm_cast
variable {B H W G : Type} [Field B] [Fintype B] [Fintype H] [Fintype W]
theorem univ_of_onto [AddGroup G] [Fintype G] (Γ : G → (W → B) →ₗ[B] (H → B)) (add : ∀ g g' v, Γ (g + g') v = Γ g v + Γ g' v)
    (h : ∀ v ≠ 0, Function.Surjective fun g => Γ g v) : Univ Γ := fun v hv c => by
  have := Pr_onto (AddMonoidHom.mk' (fun g => Γ g v) fun g g' => add g g' v) (h v hv) c
  rw [Fintype.card_fun, Nat.cast_pow] at this
  exact this.le
/-- A full matrix of coins. -/
def full (g : H → W → B) : (W → B) →ₗ[B] (H → B) := (Matrix.of g).mulVecLin
theorem full_apply (g : H → W → B) (v h) : full g v h = ∑ i, g h i * v i := rfl
/-- The Hankel matrix of η + w - 1 coins. -/
def hankel {η w : ℕ} (eh : H ≃ Fin η) (ew : W ≃ Fin w) (g : Fin (η + w - 1) → B) : (W → B) →ₗ[B] (H → B) :=
  full fun h i => g ⟨eh h + ew i, by have := (eh h).2; have := (ew i).2; omega⟩
theorem hankel_univ {η w : ℕ} (eh : H ≃ Fin η) (ew : W ≃ Fin w) : Univ (hankel (B := B) eh ew) := by
  have add : ∀ g g' v, hankel (B := B) eh ew (g + g') v = hankel eh ew g v + hankel eh ew g' v := fun g g' v =>
    funext fun h => by simp [hankel, full_apply, add_mul, sum_add_distrib]
  refine univ_of_onto _ add fun v hv => ?_
  obtain ⟨j, hj, top⟩ := exists_max_image {i | v i ≠ 0} (fun i => (ew i : ℕ))
    ((Function.ne_iff.1 hv).imp fun i hi => mem_filter.2 ⟨mem_univ _, hi⟩)
  let ι : (H → B) →+ (Fin (η + w - 1) → B) := AddMonoidHom.mk'
    (fun y m => ∑ h, if (m : ℕ) = eh h + ew j then y h else 0) fun y y' => funext fun m => by
      simp only [Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun h _ => by split_ifs <;> simp
  let Φ := (AddMonoidHom.mk' (fun g => hankel (B := B) eh ew g v) fun g g' => add g g' v).comp ι
  refine Function.Surjective.of_comp (g := ι) (Finite.injective_iff_surjective.1
    ((injective_iff_map_eq_zero Φ).2 fun y hy => by_contra fun y0 => ?_))
  obtain ⟨h0, hh, bot⟩ := exists_min_image {h | y h ≠ 0} (fun h => (eh h : ℕ))
    ((Function.ne_iff.1 y0).imp fun i hi => mem_filter.2 ⟨mem_univ _, hi⟩)
  have e : ∑ i, (∑ h, if (eh h0 : ℕ) + ew i = eh h + ew j then y h else 0) * v i = 0 := congrFun hy h0
  rw [sum_eq_single j (fun i _ ne => ?_) (by simp), sum_eq_single h0 (fun h _ ne => ?_) (by simp), if_pos rfl] at e
  · exact mul_ne_zero (mem_filter.1 hh).2 (mem_filter.1 hj).2 e
  · exact if_neg fun q => ne (eh.injective (Fin.ext (by omega)))
  · by_cases z : v i = 0
    · rw [z, mul_zero]
    have := top i (mem_filter.2 ⟨mem_univ _, z⟩)
    have : (ew i : ℕ) ≠ ew j := fun q => ne (ew.injective (Fin.ext q))
    refine mul_eq_zero_of_left (sum_eq_zero fun h _ => ite_eq_right_iff.2 fun q => by_contra fun n => ?_) _
    have := bot h (mem_filter.2 ⟨mem_univ _, n⟩)
    omega

variable {L P Cl S : Type} [Field L] [Fintype L] [Fintype P] [Fintype Cl] [Fintype S]
/-- One free coin a part. -/
theorem evades_free : Evades (fun δ : P → L => δ) (1 / Fintype.card L) := fun err he c => by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 he
  exact (Pr_onto (AddMonoidHom.mk' (fun δ : P → L => ∑ p, δ p * err p) fun δ δ' => by simp [add_mul, sum_add_distrib])
    (fun c => ⟨fun p => if p = j then c / err j else 0, by simp [div_mul_cancel₀ _ hj]⟩) c).le
/-- δ_(c,σ) = ε_c ψ_c(θ_σ) from the coins (θ, ε). -/
def dstruct (e : P ≃ Cl × S) (ψ : Cl → L ≃+* L) (o : (S → L) × (Cl → L)) (p : P) : L :=
  o.2 (e p).1 * ψ (e p).1 (o.1 (e p).2)
theorem evades_struct (e : P ≃ Cl × S) (ψ : Cl → L ≃+* L) : Evades (dstruct e ψ) (2 / Fintype.card L) := fun err he c => by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 he
  let er : S → L := fun σ => (ψ (e j).1).symm (err (e.symm ((e j).1, σ)))
  have e0 : er ≠ 0 := fun q => hj (by simpa [er] using congrFun q (e j).2)
  refine (Pr_prod_le (Bad := fun θ : S → L => ∑ σ, θ σ * er σ = 0) (q := 1 / Fintype.card L) zero_le_one (by positivity)
    (fun _ _ => Pr_le_one _) fun θ nb => ?_).trans ?_
  · refine le_trans (Pr_congr fun ε => ?_).le
      (evades_free (fun k => ∑ σ, ψ k (θ σ) * err (e.symm (k, σ))) (fun q => nb ((ψ (e j).1).injective ?_)) c)
    · rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp [dstruct, mul_sum, mul_assoc]
    · simpa [er] using congrFun q (e j).1
  · have := evades_free er e0 0
    rw [mul_one, show (2 : ℝ) / Fintype.card L = 1 / Fintype.card L + 1 / Fintype.card L by ring]
    linarith
end coins

section cov
variable {B St Pt Ω : Type} [Fintype St] [Fintype Pt] [Fintype Ω] {l : ℕ} (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt l)
  {fac : ℝ}
theorem es_coeff {ι : Type} (a : ι → ℝ) (S : Finset ι) : ∀ t, es a S t = (∏ i ∈ S, (1 + C (a i) * X)).coeff t := by
  induction S using Finset.induction_on with
  | empty =>
    rintro (_ | t)
    · simp [es]
    · rw [es, powersetCard_eq_empty.2 (by simp)]; simp [coeff_one]
  | insert i S hi ih =>
    rintro (_ | t)
    · simp [es, coeff_zero_prod, prod_insert hi]
    · rw [es_succ a (mem_insert_self i S), erase_insert hi, prod_insert hi, ih, ih, add_mul, one_mul, coeff_add, mul_assoc,
        coeff_C_mul, coeff_X_mul]
theorem es_const {ι : Type} {a : ι → ℝ} {S : Finset ι} {α : ℝ} (h : ∀ i ∈ S, a i = α) (t) :
    es a S t = (#S).choose t * α ^ t := by
  rw [es, sum_congr rfl fun T hT => (prod_congr rfl fun i hi => h i ((mem_powersetCard.1 hT).1 hi)).trans
    (by rw [prod_const, (mem_powersetCard.1 hT).2]), sum_const, card_powersetCard, nsmul_eq_mul]
/-- e_t of r counts q + 1 and s counts q. -/
def bal (q r s t : ℕ) : ℕ := ∑ j ∈ range (t + 1), r.choose j * (q + 1) ^ j * (s.choose (t - j) * q ^ (t - j))
/-- Among integer counts of bounded sum, the balanced ones have the largest e_t. -/
theorem es_int (q r s t : ℕ) (hS : Fintype.card St = r + s) (n : ℕ) : ∀ c : St → ℕ, ∑ i, c i ^ 2 = n →
    ∑ i, c i ≤ q * (r + s) + r → es (fun i => (c i : ℝ)) univ t ≤ bal q r s t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hn hc
  by_cases ex : ∃ i j, c j + 2 ≤ c i
  · obtain ⟨i, j, hij⟩ := ex
    have ne : j ≠ i := fun e => by rw [e] at hij; omega
    have mj : j ∈ univ.erase i := mem_erase.2 ⟨ne, mem_univ _⟩
    obtain ⟨u, hu⟩ : ∃ u, c i = u + 1 := ⟨c i - 1, by omega⟩
    let c' : St → ℕ := fun k => if k = i then u else if k = j then c j + 1 else c k
    have ci : c' i = u := if_pos rfl
    have cj : c' j = c j + 1 := (if_neg ne).trans (if_pos rfl)
    have ck : ∀ k ∈ (univ.erase i).erase j, c' k = c k := fun k hk =>
      (if_neg (mem_erase.1 (mem_erase.1 hk).2).1).trans (if_neg (mem_erase.1 hk).1)
    have sp : ∀ f : St → ℕ, ∑ k, f k = f i + (f j + ∑ k ∈ (univ.erase i).erase j, f k) := fun f => by
      rw [add_sum_erase _ _ mj, add_sum_erase _ _ (mem_univ i)]
    refine le_trans ?_ (ih _ ?_ c' rfl ?_)
    · have e : ∀ t, es (fun k => (c' k : ℝ)) ((univ.erase i).erase j) t = es (fun k => (c k : ℝ)) ((univ.erase i).erase j) t :=
        fun t => sum_congr rfl fun T hT => prod_congr rfl fun k hk => congrArg Nat.cast (ck k ((mem_powersetCard.1 hT).1 hk))
      have z : ∀ (a : St → ℝ) S, es a S 0 = 1 := fun a S => by simp [es]
      rcases t with _ | _ | t
      · rw [z, z]
      · simp only [es_succ _ (mem_univ i), es_succ _ mj, e, z, ci, cj, hu]
        push_cast; linarith
      · simp only [es_succ _ (mem_univ i), es_succ _ mj, e, ci, cj, hu]
        have := es_nn (fun k => (c k : ℝ)) (fun _ => Nat.cast_nonneg _) ((univ.erase i).erase j) t
        have : (c j : ℝ) ≤ u := by exact_mod_cast (by omega : c j ≤ u)
        push_cast; nlinarith
    · rw [← hn, sp, sp fun k => c k ^ 2, sum_congr rfl fun k hk => congrArg (· ^ 2) (ck k hk), ci, cj, hu]
      nlinarith
    · have s3 : ∑ k ∈ (univ.erase i).erase j, c' k = ∑ k ∈ (univ.erase i).erase j, c k := sum_congr rfl ck
      rw [sp c', s3, ci, cj]
      rw [sp c] at hc; omega
  have near : ∀ i j, c i ≤ c j + 1 := fun i j => by_contra fun h => ex ⟨i, j, by omega⟩
  have low : ∀ m, (∀ k, m ≤ c k) → m * (r + s) + #{k | m < c k} ≤ ∑ k, c k := fun m hm => by
    rw [← hS, card_filter, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by have := hm k; split_ifs <;> omega
  have up : ∀ i, c i ≤ q + 1 := fun i => by_contra fun h => by
    have a := low (q + 1) fun k => by have := near i k; omega
    have : 0 < #{k | q + 1 < c k} := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
    rw [add_mul] at a; omega
  have hi : #{k | q < c k} ≤ r := by
    rcases eq_empty_or_nonempty {k | q < c k} with e | ⟨i, hi⟩
    · rw [e]; exact Nat.zero_le _
    have := (mem_filter.1 hi).2
    have := low q fun k => by have := near i k; omega
    omega
  obtain ⟨T, t1, t2⟩ := exists_superset_card_eq hi (by omega)
  let b : St → ℝ := fun k => if k ∈ T then q + 1 else q
  refine le_trans (b := es b univ t) (sum_le_sum fun T' _ => prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => ?_) ?_
  · simp only [b]
    split_ifs with hk
    · exact_mod_cast up k
    · exact_mod_cast not_lt.1 fun h => hk (t1 (mem_filter.2 ⟨mem_univ _, h⟩))
  rw [es_coeff, ← prod_mul_prod_compl T, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, bal]
  push_cast
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [← es_coeff, ← es_coeff, es_const (α := q + 1) fun k hk => if_pos hk,
    es_const (α := q) fun k hk => if_neg (mem_compl.1 hk), card_compl, t2, hS, Nat.add_sub_cancel_left]
/-- cov for l distinct strata, exactly: A - 1 points spread as evenly as integers allow. -/
theorem cov_int (h0 : 0 ≤ fac) (h : Near draw fac) (A q r s : ℕ) (hS : Fintype.card St = r + s)
    (hA : A ≤ q * (r + s) + r + 1) :
    Cov pt draw A (fac * (bal q r s l / ((r + s).choose l * (Fintype.card Pt : ℝ) ^ l))) := fun Gd hG => by
  refine (near_le h fun c => Opens pt c Gd).trans (mul_le_mul_of_nonneg_left ?_ h0)
  let c : St → ℕ := fun i => #{p | Gd (pt (i, p))}
  have sc : ∑ i, c i = #{a ∈ univ.map pt | Gd a} := by
    rw [filter_map, card_map, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by simp [c]
  rw [Pr_prod, Fintype.card_finset_len, hS, mul_comm, ← div_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (div_le_div_of_nonneg_right (es_int q r s l hS _ c rfl (by omega))
    (by positivity))) (by positivity)
  rw [es, sum_subtype (powersetCard l univ) (p := fun T => #T = l) (by simp), sum_div]
  refine sum_le_sum fun T _ => (Pr_pi fun i (p : Pt) => i ∈ T.1 → Gd (pt (i, p))).trans_le ?_
  rw [show (Fintype.card Pt : ℝ) ^ l = ∏ _i ∈ T.1, (Fintype.card Pt : ℝ) by rw [prod_const, T.2], ← prod_div_distrib,
    ← univ_inter T.1, ← prod_ite_mem, univ_inter]
  refine prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun i _ => ?_
  split_ifs with hi
  · exact Pr_mono (F := fun p => Gd (pt (i, p))) fun p hp => hp hi
  · exact Pr_le_one _
end cov
end LoggedLedger.ApprovalProof
