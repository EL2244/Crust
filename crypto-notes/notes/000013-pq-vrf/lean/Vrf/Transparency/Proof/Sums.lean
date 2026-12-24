import Vrf.Transparency.Proof.Binding
/-! # Sums -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal
variable {F Sh G H : Type}

theorem onto_hits [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (φ : G →+ H) (s : Function.Surjective φ) (c : H) :
    mean (unif G) (fun v => ind (φ v = c)) ≤ (card H : ℝ≥0∞)⁻¹ := by
  simpa [AddMonoidHom.range_eq_top.2 s] using Ideal.hom_hits φ c
theorem mass_eq (p : PMF G) (T : G → Prop) : mass p {a | T a} = (mean p fun a => ind (T a)).toReal := by rw [mass, mean_ind]
/-- A bound that holds once the points `xs` are read. -/
theorem read_many [Fintype F] (f : Equiv.Perm F → ℝ≥0∞) (c : ℝ≥0∞) (xs : List F) : ∀ L : List (F × F),
    (∀ M : List (F × F), M.map (·.1) = xs.reverse → part (M ++ L) f ≤ c * weight (M ++ L)) → part L f ≤ c * weight L := by
  induction xs with
  | nil => exact fun L h => h [] rfl
  | cons x xs ih =>
    intro L h
    rw [part_read L (true, x) fun _ => f, ← weight_read L (true, x), Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => ih _ fun M e => by simpa [entry] using h (M ++ [(x, v)]) (by simp [e])

variable [Field F] [Fintype F] [AddCommGroup Sh] (short : F →+ Sh)
def form (c : Fin 4 → F) : (Fin 4 → F) →+ F := ⟨⟨fun γ => ∑ i, γ i * c i, by simp⟩, by simp [add_mul, Finset.sum_add_distrib]⟩
omit [Fintype F] in
theorem form_onto {c : Fin 4 → F} {i} (h : c i ≠ 0) : Function.Surjective (form c) := fun y =>
  ⟨Pi.single i (y / c i), by simp [form, Pi.single_apply, h]⟩
def arg (γ : Fin 4 → F) (l : Anchored.Link F) : F := γ 0 * l.1 + γ 1 * l.2.1 + γ 2 * l.2.2 + γ 3
theorem arg_hits (l : Anchored.Link F) (x : F) : mean (unif _) (fun γ => ind (arg γ l = x)) ≤ (card F : ℝ≥0∞)⁻¹ := by
  simpa [form, Fin.sum_univ_four, arg] using onto_hits _ (form_onto (c := ![l.1, l.2.1, l.2.2, 1]) (i := 3) one_ne_zero) x
theorem arg_meets {l l' : Anchored.Link F} (h : l ≠ l') : mean (unif _) (fun γ => ind (arg γ l = arg γ l')) ≤ (card F : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi⟩ : ∃ i, ![l.1 - l'.1, l.2.1 - l'.2.1, l.2.2 - l'.2.2, 0] i ≠ 0 := by
    by_contra! e
    exact h (Prod.ext (sub_eq_zero.1 (e 0)) (Prod.ext (sub_eq_zero.1 (e 1)) (sub_eq_zero.1 (e 2))))
  refine (mean_ind_mono _ fun γ _ e => ?_).trans (onto_hits _ (form_onto hi) 0)
  simp only [form, Fin.sum_univ_four, arg] at e ⊢
  simp; linear_combination e
/-- The chance of a zero sum. -/
def zero (T : Finset (Anchored.Link F)) (P : Equiv.Perm F) : ℝ≥0∞ := mean (unif _) fun γ => ind (∑ l ∈ T, short (P (arg γ l)) = 0)
theorem moment {T : Finset (Anchored.Link F)} (hT : T.Nonempty) {n b : ℕ} (hn : T.card ≤ n) (hb : b < card F) (j : ℕ) :
    ∀ L : List (F × F), L.length + j * n ≤ b → part L (fun P => zero short T P ^ j) ≤
      ((b : ℝ≥0∞) / card F + (Nat.card short.ker : ℕ) / (card F - b : ℕ)) ^ j * weight L := by
  set ρ := (b : ℝ≥0∞) / card F + (Nat.card short.ker : ℕ) / (card F - b : ℕ)
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    intro L hL
    obtain ⟨l₀, h₀⟩ := hT
    have pos := Finset.card_pos.2 ⟨l₀, h₀⟩
    rw [add_mul, one_mul] at hL
    let Old (γ : Fin 4 → F) := (∃ e ∈ L.toFinset, arg γ l₀ = e.1) ∨ ∃ l ∈ T.erase l₀, arg γ l₀ = arg γ l
    have one : ∀ γ, part L (fun P => ind (∑ l ∈ T, short (P (arg γ l)) = 0) * zero short T P ^ j) ≤
        (ind (Old γ) + (Nat.card short.ker : ℕ) / (card F - b : ℕ)) * ρ ^ j * weight L := fun γ => by
      by_cases o : Old γ
      · refine le_trans (mean_mono _ fun P _ => ?_) ((ih L (by omega)).trans ?_)
        · gcongr; exact mul_le_of_le_one_left zero_le (ind_le_one _)
        · gcongr; exact le_mul_of_one_le_left zero_le (by simp [o])
      rw [ind_neg o, zero_add]
      refine read_many _ _ ((T.erase l₀).toList.map (arg γ)) L fun M e => ?_
      have len : M.length + 1 ≤ n := by have := congrArg List.length e; simp [h₀] at this; omega
      by_cases fit : ∃ P₀, Fits (M ++ L) P₀
      swap; · simp [part, fun P => ind_neg (not_exists.1 fit P)]
      obtain ⟨P₀, fit⟩ := fit
      let c := -∑ l ∈ T.erase l₀, short (P₀ (arg γ l))
      calc _ ≤ part (M ++ L) fun P => ind (short (P (arg γ l₀)) = c) * zero short T P ^ j := mean_mono _ fun P _ => by
            by_cases f : Fits (M ++ L) P
            swap; · simp [f]
            dsimp only; gcongr; refine ind_mono fun z => ?_
            rw [← Finset.add_sum_erase _ _ h₀, add_eq_zero_iff_eq_neg] at z
            refine z.trans (congrArg _ (Finset.sum_congr rfl fun l hl => ?_))
            obtain ⟨a, ha, e'⟩ := List.mem_map.1 (show arg γ l ∈ M.map (·.1) by
              rw [e, List.mem_reverse]; exact List.mem_map_of_mem (Finset.mem_toList.2 hl))
            rw [← e', f a (List.mem_append_left _ ha), fit a (List.mem_append_left _ ha)]
        _ ≤ ∑ v, ind (short v = c) * (ρ ^ j * (weight (M ++ L) / (card F - b : ℕ))) := by
            refine (part_read _ (true, arg γ l₀) fun v P => ind (short v = c) * zero short T P ^ j).trans_le
              (Finset.sum_le_sum fun v _ => ?_)
            simp only [part, mul_left_comm _ (ind (short v = c)), mean_mul]
            gcongr
            refine (ih _ (by simp; omega)).trans ?_
            gcongr
            rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt hb).ne')) (.inl (by simp)), mul_comm]
            refine le_trans ?_ (weight_le (e := entry (true, arg γ l₀) v) fun m => o ?_)
            · refine mul_le_mul_left (Nat.cast_le.2 ?_) _; simp; omega
            · rcases List.mem_append.1 m with m | m
              · have : arg γ l₀ ∈ M.map (·.1) := List.mem_map.2 ⟨_, m, rfl⟩
                rw [e, List.mem_reverse, List.mem_map] at this
                obtain ⟨l, hl, e⟩ := this; exact .inr ⟨l, Finset.mem_toList.1 hl, e.symm⟩
              · exact .inl ⟨_, List.mem_toFinset.2 m, rfl⟩
        _ ≤ _ := by
            rw [← Finset.sum_mul]
            have : ∑ v, ind (short v = c) ≤ (Nat.card short.ker : ℕ) := by simpa [ind] using fiber_le short c
            refine (mul_le_mul_left this _).trans_eq ?_
            simp only [div_eq_mul_inv]; ring
    have old : mean (unif _) (fun γ => ind (Old γ)) ≤ (b : ℝ≥0∞) / card F := by
      refine (mean_ind_or_le ..).trans ((add_le_add ((mean_ind_exists_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun e _ =>
        arg_hits l₀ _)) ((mean_ind_exists_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        arg_meets (Finset.ne_of_mem_erase hl).symm))).trans ?_)
      rw [← add_nsmul, nsmul_eq_mul, div_eq_mul_inv]; gcongr
      have := List.toFinset_card_le L; have := Finset.card_erase_le (s := T) (a := l₀); omega
    simp only [pow_succ', zero.eq_1 short T, ← mean_mul_const, part_mean]
    refine (mean_mono _ fun γ _ => one γ).trans ?_
    simp only [mean_mul_const, mean_add_const]; gcongr; exact add_le_add old le_rfl

theorem sums : Sums := by
  intro F K Sh _ _ _ _ _ inn out cut short share
  have main : ∀ (n t : ℕ) (ε : ℝ), 0 < ε → t * n < card F → share n ε ≤
      (card F ^ 3 + 1) ^ n * (((t * n : ℕ) / card F + Nat.card short.ker / (card F - (t * n : ℕ))) / ε) ^ t := by
    intro n t ε hε hb
    set ρ := ((t * n : ℕ) : ℝ≥0∞) / card F + (Nat.card short.ker : ℕ) / (card F - t * n : ℕ)
    have e0 : ENNReal.ofReal ε ≠ 0 := by simpa
    have t₁ : ((t * n : ℕ) : ℝ≥0∞) / card F ≠ ⊤ := ENNReal.div_ne_top (by simp [ENNReal.mul_eq_top]) (by simp)
    have t₂ : ((Nat.card short.ker : ℕ) : ℝ≥0∞) / (card F - t * n : ℕ) ≠ ⊤ :=
      ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt hb).ne')
    let set (g : Fin n → Option (Anchored.Link F)) := (Finset.univ.image g).eraseNone
    refine (mass_le (ε := ((card F ^ 3 + 1) ^ n : ℕ) * (ρ / .ofReal ε) ^ t) (ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨t₁, t₂⟩) e0))) ?_).trans_eq ?_
    swap
    · rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_add t₁ t₂, ENNReal.toReal_div,
        ENNReal.toReal_div, ENNReal.toReal_ofReal hε.le]
      simp only [ENNReal.toReal_natCast, Nat.cast_sub hb.le]; push_cast; rfl
    calc _ ≤ mean (unif (Equiv.Perm F)) fun P => ind (∃ g ∈ Finset.univ, (set g).Nonempty ∧
          .ofReal ε ^ t ≤ zero short (set g) P ^ t) := mean_ind_mono _ fun P _ h => by
          simp only [Anchored.Cipher.Sums, not_forall, not_le, mass_eq] at h
          obtain ⟨T, h₁, h₂, h₃⟩ := h
          have : set (fun i => T.toList[i.val]?) = T := by
            ext l; simp only [set, Finset.mem_eraseNone, Finset.mem_image, Finset.mem_univ, true_and]
            rw [← Finset.mem_toList, List.mem_iff_getElem?]
            exact ⟨fun ⟨i, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ =>
              ⟨⟨i, ((List.getElem?_eq_some_iff.1 h).1.trans_eq T.length_toList).trans_le h₂⟩, h⟩⟩
          refine ⟨fun i => T.toList[i.val]?, Finset.mem_univ _, ?_⟩
          rw [this]; exact ⟨h₁, pow_le_pow_left' (ENNReal.ofReal_le_of_le_toReal h₃.le) t⟩
      _ ≤ _ := by
          refine (mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun g _ => ?_).trans_eq
            (by rw [nsmul_eq_mul]; congr; simp; ring))
          by_cases ne : (set g).Nonempty
          swap; · simp [ne]
          simp only [ne, true_and]
          rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
            ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero _ e0)) (.inl (by simp)), mul_comm]
          refine (markov ..).trans ?_
          simpa only [part_nil, mean_const, mul_one] using moment short ne (n := n) (b := t * n)
            (Finset.card_eraseNone_le _ |>.trans (Finset.card_image_le.trans (by simp))) hb t [] (by simp)
  refine ⟨main, fun hF hk => (main _ (2 * (962 * 2 ^ 40)) _ (by positivity) (by rw [hF]; norm_num)).trans ?_⟩
  have fin : ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → x ≤ 2 ^ 961 → y ^ 2 ≤ 1 / 2 → x ^ n * y ^ (2 * (962 * n)) ≤ 1 / 2 ^ n := fun n x y a b c => by
    calc x ^ n * y ^ (2 * (962 * n)) ≤ (2 ^ 961) ^ n * ((1 / 2) ^ 962) ^ n := by rw [pow_mul, ← pow_mul (1 / 2 : ℝ)]; gcongr
      _ = 1 / 2 ^ n := by rw [← mul_pow, ← one_div_pow]; norm_num
  refine fin _ _ _ (by positivity) ?_ ?_ <;> simp only [hF, hk] <;> norm_num

theorem inverseSums : InverseSums := by
  intro L W _ _ _ _ _ _ T n ⟨l₀, h₀⟩ hn ε
  have pos := Finset.card_pos.2 ⟨l₀, h₀⟩
  have main : ε ≤ (3 * n - 2) / card W := by
    refine (mass_le (ε := (3 * n - 2 : ℕ) / card W) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)) ?_).trans_eq
      (by rw [ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]; simp)
    have meet : ∀ l ∈ T.erase l₀, mean (unif (L →ₗ[ZMod 2] W)) (fun M => ind (M l = M l₀)) ≤ (card W : ℝ≥0∞)⁻¹ := fun l hl => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) L, f (l - l₀) = 1 := by
        by_contra! e
        exact sub_ne_zero.2 (Finset.ne_of_mem_erase hl) ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 fun f => by
          by_contra z; exact e ((f (l - l₀))⁻¹ • f) (by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ z]))
      simpa [sub_eq_zero] using onto_hits (LinearMap.applyₗ (R := ZMod 2) (M₂ := W) (l - l₀)).toAddMonoidHom
        (fun w => ⟨f.smulRight w, by simp [hf, -map_sub]⟩) 0
    have zeros : ∀ M : L →ₗ[ZMod 2] W, (∀ l ∈ T.erase l₀, M l ≠ M l₀) →
        mean (unif W) (fun b => ind (∑ l ∈ T, (M l + b)⁻¹ = 0)) ≤ (2 * n - 1 : ℕ) / card W := fun M hM => by
      let p : Polynomial W := ∑ l ∈ T, ∏ l' ∈ T.erase l, (Polynomial.C (M l') + Polynomial.X)
      have ev : ∀ b, p.eval b = ∑ l ∈ T, ∏ l' ∈ T.erase l, (M l' + b) := fun b => by
        simp [p, Polynomial.eval_finsetSum, Polynomial.eval_prod]
      have p0 : p ≠ 0 := fun z => by
        have := ev (-M l₀)
        rw [z, Polynomial.eval_zero, Finset.sum_eq_single_of_mem l₀ h₀ fun l _ ne =>
          Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h₀⟩) (by simp)] at this
        exact Finset.prod_ne_zero_iff.2 (fun l hl => by simpa [add_neg_eq_zero] using hM l hl) this.symm
      have deg : p.natDegree ≤ n - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl =>
        (Polynomial.natDegree_prod_le ..).trans ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by compute_degree).trans
          (by simp [hl]; omega))
      refine (mean_ind_mono _ fun b _ z => ?_).trans
        (mean_unif_set (↑(p.roots.toFinset ∪ T.image fun l => -M l) : Set W) _ ?_)
      · by_contra n
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots p0,
          Finset.mem_image, not_or, not_exists, not_and, Polynomial.IsRoot.def] at n
        refine n.1 ?_
        rw [ev, ← mul_zero (∏ l ∈ T, (M l + b)), ← z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.prod_erase_mul _ _ hl, mul_inv_cancel_right₀ fun e => n.2 l hl (neg_eq_of_add_eq_zero_right e)]
      · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
        have := Finset.card_union_le p.roots.toFinset (T.image fun l => -M l)
        have := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
        have := Finset.card_image_le (s := T) (f := fun l => -M l)
        omega
    rw [mean_unif_prod]
    refine (mean_le_add_bad _ (B := fun M => ∃ l ∈ T.erase l₀, M l = M l₀) (fun _ => mean_ind_le_one ..)
      fun M _ h => zeros M (by simpa using h)).trans ?_
    rw [mean_const]
    refine (add_le_add le_rfl ((mean_ind_exists_le ..).trans (Finset.sum_le_card_nsmul _ _ _ meet))).trans ?_
    rw [nsmul_eq_mul, div_eq_mul_inv, ← add_mul, ← Nat.cast_add, div_eq_mul_inv, Finset.card_erase_of_mem h₀]
    gcongr; omega
  refine ⟨main, fun hW h => main.trans_lt ?_⟩
  have : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast h
  rw [hW]; push_cast; linarith
end Vrf.Transparency.Ideal
