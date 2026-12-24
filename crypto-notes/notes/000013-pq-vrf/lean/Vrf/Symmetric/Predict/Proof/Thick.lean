import Vrf.Symmetric.Predict.Proof.Relay
import Vrf.Select.Proof.Chernoff
import Vrf.Vole.AesHide.Proof.Quantum.Throng
/-! # Checks pass for few keys -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Predict
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K A Pk α : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {Seen : Pk → Type}
  {see : Option (M.Key × A) → (p : Pk) → Seen p} {m j n : ℕ}

theorem some_le {β ι : Type} [Fintype ι] (p : PMF β) (E : ι → β → Prop) {ε : ℝ≥0∞} (h : ∀ i, mean p (fun a => ind (E i a)) ≤ ε) :
    mean p (fun a => ind (∃ i, E i a)) ≤ card ι * ε := Cipher.mean_exists_le p E h
def Thin (m : ℕ) (P : Equiv.Perm M.X) (f : M.Key → M.X) : Prop := ∀ h y, {k | P (h + M.inn k) = y + f k}.ncard ≤ m
theorem thin_le (inj : Injective M.inn) (f) : mean (unif (Equiv.Perm M.X)) (fun P => ind (¬ Thin m P f)) ≤
    card M.X ^ 2 * card M.Key ^ (m + 1) * ((card M.X).descFactorial (m + 1) : ℝ≥0∞)⁻¹ := by
  refine (mean_ind_mono _ (E' := fun P => ∃ x : (M.X × M.X) × (Fin (m + 1) → M.Key), Injective x.2 ∧
    (fun i => P (x.1.1 + M.inn (x.2 i))) = fun i => x.1.2 + f (x.2 i)) fun P _ h => ?_).trans ((some_le _ _ fun x => ?_).trans_eq
      (b := card ((M.X × M.X) × (Fin (m + 1) → M.Key)) * ((card M.X).descFactorial (m + 1) : ℝ≥0∞)⁻¹) (by simp [sq]))
  · simp only [Thin, not_forall, not_le] at h
    obtain ⟨a, y, h⟩ := h
    obtain ⟨e⟩ : Nonempty (Fin (m + 1) ↪ {k | P (a + M.inn k) = y + f k}) := Function.Embedding.nonempty_of_card_le (by
      rw [card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact h)
    exact ⟨((a, y), fun i => e i), Subtype.val_injective.comp e.injective, funext fun i => (e i).2⟩
  · by_cases i : Injective x.2
    · refine (mean_ind_mono _ fun P _ h => h.2).trans ((Select.perm_at (fun a b h => i (inj (add_left_cancel h))) _).trans ?_)
      rw [card_fin]; exact mul_le_of_le_one_left' (ind_le_one _)
    · simp [i]
def Meets (P : Equiv.Perm M.X) (h : M.X) (e : M.In × M.X × M.X) : Prop := ∃ k, P (h + M.inn k) + M.out k = e.2.2
theorem few_le {Pe : Type} {Sn : Pe → Type} {sight : Option M.Key → (p : Pe) → Sn p} (g pt P) {p : Prog _ (Rep M No Sn) α} (hp : Law.Calls req p n) :
    mean (fixed g (p.serve (below M nans pt sight P none) ([], []))) (fun r => ind (∃ h, j < r.2.1.countP (Meets P h ·))) ≤
      card M.X * (n.choose (j + 1) * (card M.Key / card M.X) ^ (j + 1)) := by
  refine some_le _ (fun h (r : α × St M No Sn) => j < r.2.1.countP (Meets P h ·)) fun h => ?_
  set γ : ℝ≥0∞ := card M.Key / card M.X
  let Ψ (r : ℕ) (s : St M No Sn) := Moves.ahead γ j r (s.1.countP (Meets P h ·))
  have mono (r i s) : Ψ r s ≤ Ψ (r + i) s := mul_le_mul_left (Nat.cast_le.2 (Nat.choose_le_choose _ (Nat.le_add_right ..))) _
  refine potential g (Inv := fun _ => True) (Ψ := Ψ) (φ := fun s => ind (j < s.1.countP (Meets P h ·))) (fun r s => ?_)
    (fun _ _ _ _ _ => trivial) (fun x s r _ => ?_) hp trivial
  · by_cases a : j < s.1.countP (Meets P h ·)
    · simp [Ψ, Moves.ahead, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt a), ind_le_one]
    · simp [ind_neg a]
  refine step nans sight g _ P x s (Ψ r) (mono ..) (fun _ _ => mono ..) (fun _ _ _ => mono ..) ?_
  rintro a u rfl -
  by_cases c : s.1.countP (Meets P h ·) ≤ j
  · refine le_trans (mean_mono _ (g' := fun y => Ψ r s + Moves.ahead γ j r (s.1.countP (Meets P h ·) + 1) * ind (Meets P h (a, u, y)))
      fun y _ => ?_) ?_
    · by_cases b : Meets P h (a, u, y)
      · exact le_add_left (by simp [Ψ, b])
      · exact le_add_right (by simp [Ψ, b])
    · rw [mean_add, mean_const, mean_mul, mul_comm]
      refine (add_le_add_right (mul_le_mul_left (mean_unif_set (Set.range fun k => P (h + M.inn k) + M.out k) (card M.Key) ?_) _) _).trans_eq
        (Moves.ahead_step γ r c)
      rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
  · refine mean_le _ fun y _ => le_of_eq ?_
    simp only [Ψ, Moves.ahead, List.countP_append]
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]; simp
variable [Fintype A] [Nonempty A]
theorem spoilt {η : ℝ} (h₁ : ∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ η) (h₂ : ((j + 2) * m : ℝ) / card M.Key ≤ η)
    {P : Unit → Equiv.Perm M.X} {c t y} {e : List (M.In × M.X × M.X)}
    (h : (probes M see).Spoilt (unif _) η P (widen M (first M (c, t, y) :: e.map (logged M y)))) :
    (¬ Thin m (P ()) (- M.out ·) ∨ ¬ Thin m (P ()) t) ∨ ∃ h, j < e.countP (Meets (shift M (P ()) y) h ·) := by
  by_contra no
  simp only [not_or, not_not, not_exists, not_lt] at no
  obtain ⟨l, x, pre, um, big⟩ := h
  refine absurd big (not_lt.2 ?_)
  rcases x with p | ⟨h, v⟩
  · refine le_trans (le_of_eq ?_) (h₁ p)
    simp [Keyed.Probes.at, probes]
  let hits := e.filter (Meets (shift M (P ()) y) h ·)
  have one (w f) (b : Thin m (P ()) f) : mean (unif (M.Key × A)) (fun s => ind (P () (h + M.inn s.1) = w + f s.1)) ≤ m / card M.Key := by
    rw [mean_unif_prod]; simp only [mean_const]
    exact mean_unif_set {k | P () (h + M.inn k) = w + f k} m (by rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]; exact_mod_cast b h w)
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_ind _ _).ge.trans ((mean_ind_mono _ (E' := fun s =>
    (P () (h + M.inn s.1) = v + - M.out s.1 ∨ P () (h + M.inn s.1) = y + t s.1) ∨ ∃ a ∈ hits, P () (h + M.inn s.1) = a.2.2 + y + - M.out s.1)
      fun s _ b => ?_).trans ?_))) h₂
  · rcases b with b | ⟨-, r, hr, b⟩
    · simp only [Keyed.Probes.at, Option.bind_some, if_neg um] at b
      exact .inl (.inl (by simpa [probes, Keyed.entry, eq_add_neg_iff_add_eq] using b))
    obtain ⟨r', m', rfl⟩ := List.mem_map.1 (pre.subset hr)
    rcases b with b | b
    · refine (um ⟨_, hr, funext fun s' => ?_⟩).elim
      have := one_eq.1 b
      rcases List.mem_cons.1 m' with rfl | m'
      · exact congrArg (· + _) (add_right_cancel this)
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 m'; exact congrArg (· + _) (add_right_cancel this)
    have b := (one_eq.1 b).symm
    rcases List.mem_cons.1 m' with rfl | m'
    · exact .inl (.inr (b.trans (sub_neg_eq_add ..)))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m'
      have b : P () (h + M.inn s.1) = a.2.2 + y + - M.out s.1 := b.trans (by simp only [logged, wide, Equiv.refl_symm, Equiv.refl_apply]; abel)
      exact .inr ⟨a, List.mem_filter.2 ⟨ha, decide_eq_true ⟨s.1, by simp [shift, b]; abel⟩⟩, b⟩
  · refine (mean_ind_or_le ..).trans ((add_le_add ((mean_ind_or_le ..).trans (add_le_add (one _ _ no.1.1) (one _ _ no.1.2)))
      ((mean_mono _ fun s _ => Modes.ind_list _ _).trans ((Modes.mean_list _ _ fun (a : M.In × M.X × M.X) (s : M.Key × A) =>
        ind (P () (h + M.inn s.1) = a.2.2 + y + - M.out s.1)).trans_le ((Modes.list_le _ fun a _ => one _ _ no.1.1).trans
          (mul_le_mul_left (Nat.cast_le.2 ((List.countP_eq_length_filter ..).ge.trans (no.2 h))) _))))).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_two]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv]; ring
omit [Nonempty A] in
theorem bad_widen [Nonempty A] {Q ε} {s : M.Key × A} {l} (h : Keyed.Bad (unif _) Q ε s (widen M l)) : Keyed.Bad (unif _) Q ε s.1 l := by
  have e {β : Type} (f : M.Key → β) : (unif (M.Key × A)).map (fun s => f s.1) = (unif M.Key).map f :=
    ext_mean fun φ => by simp only [mean_map, mean_unif_prod, mean_const]
  have e1 (r : (c : Keyed.Req (One M) M.Key) × One M c.key) := e fun k => (⟨r.1.key, r.1.z k⟩ : Sigma (One M))
  have e2 (r : (c : Keyed.Req (One M) M.Key) × One M c.key) := e fun k => (⟨r.1.key, (r.1.turn k).symm (r.2 - r.1.lam k)⟩ : Sigma (One M))
  simpa only [Keyed.Bad, Keyed.loadIn, Keyed.loadOut, widen, wide, List.map_map, List.length_map, comp_def, e1, e2] using h
end Vrf.Symmetric.Ideal.Predict
