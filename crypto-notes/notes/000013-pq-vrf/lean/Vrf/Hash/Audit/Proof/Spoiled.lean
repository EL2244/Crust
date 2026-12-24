import Vrf.Hash.Audit.Proof.Hashed
/-! Spoiled salts: what the points under a salt can cost if the registrar draws it later. -/
noncomputable section
namespace Vrf.Hash.Audit.Registry
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Msg : Type} {k : Kind} (e : Pt k Half Msg ↪ X)
abbrev spot (s : Half) (z : Addr × Node) : X := e (.narrow s z.1 z.2)
def under' : (Unit × Half) × Addr × Node ↪ X :=
  ⟨fun u => spot e u.1.2 u.2, fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h => by cases e.injective h; rfl⟩
abbrev μ₁ : ℝ≥0∞ := .ofReal (1 / 2 ^ 128)
abbrev μ₂ : ℝ≥0∞ := .ofReal (1 / 2 ^ 64)
theorem μ_le {n : ℕ} (h : n ≤ 2 ^ 64) : n * μ₁ ≤ μ₂ := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  exact ENNReal.ofReal_le_ofReal (by linarith)
/-- The number of points under s. -/
def load (s : Half) (T : Tb X Node) : ℕ := (held (under' e) s T).ncard
theorem load_eq (s T) : (held (under' e) s T).encard = load e s T := (Set.toFinite _).cast_ncard_eq.symm
abbrev Spoiled (s : Half) (T : Tb X Node) : Prop := Coll (under' e) (cut 16 ·) s T
/-- At least 1 for a spoiled salt. A query under s adds at most 3/2^64 in the mean. -/
def weight (s : Half) (T : Tb X Node) : ℝ≥0∞ := ind (Spoiled e s T ∧ load e s T ≤ 2 ^ 64) + load e s T * (2 * μ₂)
theorem weight_congr {s T T'} (h : ∀ z, T' (spot e s z) = T (spot e s z)) : weight e s T' = weight e s T := by
  have h' (z : Unit × Addr × Node) : T' (under' e ((z.1, s), z.2)) = T (under' e ((z.1, s), z.2)) := h z.2
  simp only [weight, load, Coll, held, h']
theorem one_le_weight {s T} (h : Spoiled e s T) : 1 ≤ weight e s T := by
  by_cases c : load e s T ≤ 2 ^ 64
  · rw [weight, ind_pos ⟨h, c⟩]; exact le_self_add
  · refine le_trans ?_ le_add_self
    calc (1 : ℝ≥0∞) ≤ (2 ^ 64 : ℕ) * μ₂ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; norm_num
      _ ≤ _ := by gcongr; exacts [by omega, le_mul_of_one_le_left' one_le_two]
theorem weight_step (s x T) : mean (ro (fun _ => unif Node) x T) (fun y => weight e s y.2) ≤
    weight e s T + ind (∃ z, spot e s z = x) * (3 * μ₂) := by
  by_cases c : ∃ z, spot e s z = x; swap
  · exact mean_le _ fun y hy => (weight_congr e fun z => by rw [(mem_ro _ hy).1, update_of_ne fun q => c ⟨z, q⟩]).le.trans le_self_add
  have b (y) (hy : y ∈ (ro (fun _ => unif Node) x T).support) : load e s T ≤ load e s y.2 ∧ load e s y.2 ≤ load e s T + 1 := by
    obtain ⟨z₀, rfl⟩ := c
    refine ⟨Set.ncard_le_ncard fun z hz => ?_, (Set.ncard_le_ncard (t := insert ((), z₀) (held (under' e) s T)) fun z hz => ?_).trans
      (Set.ncard_insert_le ..)⟩
    · obtain ⟨v, t⟩ := Option.ne_none_iff_exists'.1 hz
      exact Option.ne_none_iff_exists'.2 ⟨v, ro_le _ hy _ _ t⟩
    · refine or_iff_not_imp_left.2 fun n => ?_
      have : y.2 (spot e s z.2) ≠ none := hz
      have ne : spot e s z.2 ≠ spot e s z₀ := fun q =>
        n (Prod.ext rfl (Prod.ext (Pt.narrow.inj (e.injective q)).2.1 (Pt.narrow.inj (e.injective q)).2.2))
      rwa [(mem_ro _ hy).1, update_of_ne ne] at this
  rw [ind_pos c, one_mul]
  simp only [weight, mean_add]
  rw [show 3 * μ₂ = μ₂ + 2 * μ₂ by ring, add_add_add_comm]
  refine add_le_add ?_ (mean_le _ fun y hy => by rw [← add_one_mul]; gcongr; exact_mod_cast (b y hy).2)
  by_cases l : load e s T ≤ 2 ^ 64; swap
  · exact mean_le _ fun y hy => (ind_neg fun a => l ((b y hy).1.trans a.2)).le.trans zero_le
  refine (mean_ind_mono _ fun y _ a => .inl a.1).trans ((coll_step (under' e) (cut 16 ·) (fun _ => cut_le) s (load e s T) x T).trans
    (add_le_add (ind_mono fun a => ⟨a.resolve_right (by rw [load_eq]; exact lt_irrefl _), l⟩) (μ_le l)))
theorem half_le (s : Half) : unif Half s ≤ μ₁ := le_of_spread (spread_unif _ (by rw [card_str, one_div])) s
/-- The mean weight of the salts outside S. -/
def risk (S : Set Half) (T : Tb X Node) : ℝ≥0∞ := mean (unif Half) fun s => ind (s ∉ S) * weight e s T
theorem risk_step (S x T) : mean (ro (fun _ => unif Node) x T) (fun y => risk e S y.2) ≤ risk e S T + μ₁ * (3 * μ₂) := by
  unfold risk
  rw [mean_comm]
  refine le_trans (mean_mono _ fun s _ => ?_) ((mean_add _ _ fun s => ind (s ∈ {s | ∃ z, spot e s z = x}) * (3 * μ₂)).trans_le
    (add_le_add le_rfl ?_))
  · rw [mean_mul]
    refine (mul_le_mul_right (weight_step e s x T) _).trans ?_
    rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' (ind_le_one _))
  · rw [mean_mul_const]
    refine mul_le_mul_left ((mean_ind_mem_le _ half_le {s | ∃ z, spot e s z = x} 1 (Set.encard_le_one_iff.2 fun s s' ⟨_, a⟩ ⟨_, b⟩ =>
      (Pt.narrow.inj (e.injective (a.trans b.symm))).1)).trans (by simp)) _
/-- What the tree under the salt s adds to the table. -/
theorem tree_adds {s v T r} (hr : r ∈ (lawWith (ro fun _ => unif Node) (root (th (oracle e) s) join k.h v) T).support) :
    ∃ l : List (Addr × Node), (l.map Prod.fst).Nodup ∧ ∀ x y, r.2 x = some y → T x = some y ∨ ∃ z ∈ l, spot e s z = x := by
  obtain ⟨g, ag⟩ := agree_fill r.2
  exact ⟨_, nodup_points _ _ _ _ (h_le k), (sim_root (simRo _ (spot e s) g) (simRo_call _ (spot e s) _ g) join k.h v T r hr ag).2.2⟩
theorem tree_other {s v T r} (hr : r ∈ (lawWith (ro fun _ => unif Node) (root (th (oracle e) s) join k.h v) T).support)
    {s'} (n : s' ≠ s) (z) : r.2 (spot e s' z) = T (spot e s' z) := by
  obtain ⟨l, -, a⟩ := tree_adds e hr
  cases t : r.2 (spot e s' z) with
  | some y => exact ((a _ _ t).resolve_right fun ⟨_, _, c⟩ => n (Pt.narrow.inj (e.injective c)).1.symm).symm
  | none =>
    cases t' : T (spot e s' z) with
    | none => rfl
    | some y => exact t.symm.trans (run_le _ _ hr _ _ t')
/-- The tree under a new salt splits with at most the weight of the salt. -/
theorem tree_split (s v T) : mean (lawWith (ro fun _ => unif Node) (root (th (oracle e) s) join k.h v) T)
    (fun r => ind (Split join k.h (seen (spot e s) (cut 16 ·) r.2) r.1)) ≤ weight e s T := by
  by_cases sp : Spoiled e s T
  · exact (mean_ind_le_one ..).trans (one_le_weight e sp)
  let W (x : X) (y : Node) : Prop := T x = none ∧ ∃ z ∈ (held (under' e) s T).toFinite.toFinset,
    some (cut 16 y) = (T (spot e s z.2)).map (cut 16 ·)
  have c : Law.Calls All (root (th (oracle e) s) join k.h v) (2 ^ 64) := Law.calls_mono ((Cost.calls (Nodes X) All).node (a := 1) (b := 1)
    (fun _ _ _ _ => Law.calls_map.2 (calls_call (R := Nodes X) All _))
    (fun _ => Law.calls_map.2 (calls_call (R := Nodes X) All _)) _ _) (by
      have : 2 ^ k.h ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (h_le k)
      omega)
  have := ro_rare (fun _ : X => unif Node) (W := W) (ε := load e s T * μ₁) (fun x => ?_) _ c T
  · rw [ind_neg (fun ⟨x, y, a, b, _⟩ => by rw [a] at b; cases b), zero_add, mul_left_comm] at this
    refine (mean_ind_mono _ fun r hr ⟨l', j, x₁, x₂, m, d, _, q₁, q₂⟩ => ?_).trans (this.trans (le_add_left
      (mul_le_mul_right ((μ_le le_rfl).trans (le_mul_of_one_le_left' one_le_two)) _)))
    obtain ⟨y₁, q₁, r₁⟩ := Option.map_eq_some_iff.1 q₁
    obtain ⟨y₂, q₂, r₂⟩ := Option.map_eq_some_iff.1 q₂
    obtain ⟨l, nd, add⟩ := tree_adds e hr
    have old {z y} (a : r.2 (spot e s z) = some y) : T (spot e s z) = some y ∨ (T (spot e s z) = none ∧ z ∈ l) := by
      cases t : T (spot e s z) with
      | some y' => exact .inl ((run_le _ _ hr _ _ t).symm.trans a)
      | none => exact .inr ⟨rfl, ((add _ _ a).resolve_left (by simp [t])).elim fun ⟨_, _⟩ c => by cases e.injective c.2; exact c.1⟩
    rcases old q₁ with a | a <;> rcases old q₂ with b | b
    · exact (sp ⟨((), _, x₁), ((), _, x₂), y₁, y₂, by simpa using d, a, b, r₁.trans r₂.symm⟩).elim
    · exact ⟨_, y₂, q₂, b.1, ((), _, x₁), (Set.Finite.mem_toFinset _).2 (Option.ne_none_iff_exists'.2 ⟨_, a⟩), by rw [a, r₂, ← r₁]; rfl⟩
    · exact ⟨_, y₁, q₁, a.1, ((), _, x₂), (Set.Finite.mem_toFinset _).2 (Option.ne_none_iff_exists'.2 ⟨_, b⟩), by rw [b, r₁, ← r₂]; rfl⟩
    · exact (d (congrArg Prod.snd (List.inj_on_of_nodup_map nd a.2 b.2 rfl))).elim
  · refine (mean_ind_mono _ fun y _ a => a.2).trans ((mean_ind_exists_le ..).trans
      ((Finset.sum_le_sum (g := fun _ => μ₁) fun z _ => ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, load, Set.ncard_eq_toFinset_card _ (Set.toFinite _)])))
    cases T (spot e s z.2) with
    | none => simp
    | some u => simpa only [Option.map_some, Option.some.injEq] using cut_le (cut 16 u)
end Vrf.Hash.Audit.Registry
