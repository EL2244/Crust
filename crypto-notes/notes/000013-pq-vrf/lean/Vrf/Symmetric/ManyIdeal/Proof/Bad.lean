import Vrf.Symmetric.ManyIdeal.Proof.Worlds
import Vrf.Select.Proof.Chernoff
/-! # Loads for many owners, and the events that bound them -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K α β γ : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m : ℕ}

theorem unif_eq [Fintype α] [Nonempty α] : unif (Fin m → α) = @unif _ (@Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _) _ := by
  congr; exact Subsingleton.elim _ _
/-- More than t places have a value that fits one b. -/
def Pile (E : Fin m → β → α → Prop) (t : ℕ) (v : Fin m → α) : Prop := ∃ b, t < (Finset.univ.filter fun i => E i b (v i)).card
theorem pile_le [Fintype α] [Nonempty α] [Fintype β] (E : Fin m → β → α → Prop) (t : ℕ) {p : ℝ≥0∞}
    (h : ∀ i b, mean (unif α) (fun a => ind (E i b a)) ≤ p) :
    mean (unif _) (fun v => ind (Pile E t v)) ≤ m.choose (t + 1) * card β * p ^ (t + 1) := by
  refine (mean_ind_mono _ (E' := fun v => ∃ c ∈ Finset.univ.powersetCard (t + 1) ×ˢ (Finset.univ : Finset β), ∀ i ∈ c.1, E i c.2 (v i))
    fun v _ ⟨b, u⟩ => ?_).trans ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (p ^ (t + 1)) fun c hc => ?_).trans ?_))
  · obtain ⟨s, hs, e⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt u)
    exact ⟨(s, b), by simp [e], fun i hi => (Finset.mem_filter.1 (hs hi)).2⟩
  · rw [← (Finset.mem_powersetCard.1 (Finset.mem_product.1 hc).1).2, unif_eq]
    exact Select.pi_all (fun i => E i c.2) (h · c.2) c.1
  · simp [mul_assoc]
theorem spread {l : List α} (nd : l.Nodup) (f : α → β) {r μ : ℕ} (fib : ∀ z (s : Finset α), (∀ x ∈ s, x ∈ l ∧ f x = z) → s.card ≤ r)
    (h : r * μ < l.length) : ∃ u : Fin (μ + 1) → α, (∀ i, u i ∈ l) ∧ Injective (f ∘ u) := by
  have := Finset.card_le_mul_card_image (f := f) l.toFinset r fun z _ => fib z _ (by simp)
  rw [List.toFinset_card_of_nodup nd] at this
  obtain ⟨s, hs, e⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (lt_of_mul_lt_mul_left (h.trans_le this) r.zero_le))
  let j := (Finset.equivFinOfCardEq e).symm
  choose u hu hf using fun i => Finset.mem_image.1 (hs (j i).2)
  exact ⟨u, fun i => List.mem_toFinset.1 (hu i), fun a b ab => j.injective (Subtype.ext ((hf a).symm.trans (ab.trans (hf b))))⟩
theorem mean_coord [Fintype α] [Nonempty α] (u : Fin m) (φ : α → ℝ≥0∞) : mean (unif (Fin m → α)) (fun s => φ (s u)) = mean (unif α) φ := by
  rw [Modes.unif_update u]; simp only [update_self, mean_const]
theorem marginal (u : Fin m) (g : M.Key → β) (a) : (unif (Sec M m)).map (fun s => g (s u)) a = (unif M.Key).map g a := by
  rw [Modes.map_eq_mean, Modes.map_eq_mean]; exact mean_coord u fun k => ind (g k = a)

/-- A call is for a public key or for a value. -/
abbrev Name (M : Mode V RG K) (m : ℕ) := Fin m ⊕ Fin m × M.In
abbrev Cache (M : Mode V RG K) (m : ℕ) := List ((Fin m × M.In) × M.X × M.X)
def Name.own : Name M m → Fin m := Sum.elim id Prod.fst
variable (pk : Pks M m)
def Name.at : Name M m → Z := Sum.elim (fun i => M.seedAt (pk i).1) (pts pk)
def calls (c : Fin m → M.X) (l : Cache M m) : List (Name M m × M.X) := List.ofFn (fun i => (.inl i, c i)) ++ l.map fun x => (.inr x.1, x.2.1)
def points (c : Fin m → M.X) (l : Cache M m) : List (Z × M.X) := (calls c l).map fun x => (x.1.at pk, x.2)
def input (x : Name M m × M.X) (k : M.Key) : Sigma (One M) := ⟨(), x.2 + M.inn k⟩
def Seeds (r : ℕ) : Prop := Pile (fun _ a (y : M.S × M.R) => y.1 = a) r pk
def Piled (g : Table (Two V RG)) (t : ℕ) : Prop := Pile (fun _ b y => ∃ k, val g (M.target y) k = b) t pk
/-- Calls of two owners meet, while loads on inputs are small. -/
def Clash (ε : ℝ) (l : List (Name M m × M.X)) (k : Sec M m) : Prop :=
  (∀ a, (l.map fun x => ((unif (Sec M m)).map (fun s => input x (s x.1.own)) a).toReal).sum ≤ ε) ∧
    ∃ x' ∈ l, ∃ x ∈ l, x.1.own ≠ x'.1.own ∧ input x (k x.1.own) = input x' (k x'.1.own)
theorem clash_le (ε : ℝ) (l : List (Name M m × M.X)) : mean (unif _) (fun k => ind (Clash ε l k)) ≤ l.length * .ofReal ε := by
  by_cases h : ∀ a, (l.map fun x => ((unif (Sec M m)).map (fun s => input x (s x.1.own)) a).toReal).sum ≤ ε
  · refine (mean_mono _ fun _ _ => ind_mono And.right).trans ?_
    rw [unif_eq] at h ⊢; exact Modes.clash l (·.1.own) input h
  · exact mean_le _ fun _ _ => (ind_neg fun u => h u.1).trans_le zero_le
theorem names_nodup (c) {l : Cache M m} (nd : (l.map (·.1)).Nodup) : ((calls c l).map (·.1)).Nodup := by
  simp only [calls, List.map_append, List.map_ofFn, List.map_map, List.nodup_append, List.nodup_ofFn]
  refine ⟨Sum.inl_injective, by simpa [comp_def] using nd.map Sum.inr_injective, fun a ha b hb => ?_⟩
  obtain ⟨_, rfl⟩ := List.mem_ofFn.1 ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; nofun
variable {pk}
theorem same_at (ap : M.Apart) {x y : Name M m} (h : x.at pk = y.at pk) : (pk x.own).1 = (pk y.own).1 ∧ (x.own = y.own → x = y) := by
  rcases x with i | x <;> rcases y with j | y
  · exact ⟨ap.seeds h, congrArg _⟩
  · exact absurd h.symm (ap.kinds _ _ _)
  · exact absurd h (ap.kinds _ _ _)
  · have := Prod.mk.inj (ap.inputs (a₁ := (pk x.1, x.2)) (a₂ := (pk y.1, y.2)) h)
    exact ⟨congrArg Prod.fst this.1, fun e => congrArg _ (Prod.ext e this.2)⟩
variable {ν : (z : Z) → PMF (V z)}
theorem bad_cases (ok : M.Ok ν) (ap : M.Apart) {μ r t f n : ℕ} {ε : ℝ} (hε : M.LoadAny μ r t f ε) (e : M.R ≃ M.X) (g) {k} {l : Cache M m}
    (len : l.length ≤ n) (nd : (l.map (·.1)).Nodup) : let y := seen g fun i => (pk i).1
    Keyed.Bad (unif _) (n + m) ε k (firsts e y (fun i => e (pk i).2) ++ l.map logged) →
    Has (Crowd M (μ + 1)) (points pk y.1 l) ∨ Has (Twin M) (points pk y.1 l) ∨ Shared (pool M m) l ∨
      (∃ i, Fat M f (val g (M.target (pk i)))) ∨ Seeds pk r ∨ Piled pk g t ∨ Clash ε (calls y.1 l) k := by
  intro y h
  by_contra no
  simp only [not_or, Seeds, Piled, Pile, Shared, not_not, Fat, not_exists, not_lt] at no
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := no
  have N : (0 : ℝ) < card M.Key := by exact_mod_cast card_pos
  have nd' := names_nodup y.1 nd
  have e1 (a) : Keyed.loadIn (unif _) (firsts e y (fun i => e (pk i).2) ++ l.map logged) a =
      ((calls y.1 l).map fun x => ((unif (Sec M m)).map (fun s => input x (s x.1.own)) a).toReal).sum := by
    simp only [Keyed.loadIn, firsts, calls, List.map_append, List.map_ofFn, List.map_map]; rfl
  have hin (a) : Keyed.loadIn (unif _) (firsts e y (fun i => e (pk i).2) ++ l.map logged) a ≤ ε := by
    obtain ⟨⟨⟩, a⟩ := a
    refine (e1 _).trans_le ((sum_le_count _ (fun x => ∃ k, x.2 + M.inn k = a) (c := 1 / card M.Key) fun x => ?_).trans (.trans ?_ hε.2.1))
    · rw [marginal]
      split
      · rename_i u
        obtain ⟨k, rfl⟩ := u
        simpa using share (m := 1) (input x) ⟨(), x.2 + M.inn k⟩ (by simp [input, ok.inn.eq_iff])
      · rename_i u
        simpa using share (m := 0) (input x) ⟨(), a⟩
          ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun k v => u ⟨k, one_eq.1 v⟩)).le
    rw [mul_one_div, div_le_div_iff_of_pos_right N, ← Nat.cast_mul, Nat.cast_le]
    by_contra c
    have nf := nd'.sublist ((List.filter_sublist (p := fun x => @decide (∃ k, x.2 + M.inn k = a) (propDecidable _))).map _)
    refine (spread nf.of_map (fun x => x.1.at pk) (r := r) (fun z s hs => ?_) (not_le.1 c)).elim fun u ⟨hu, inj⟩ =>
      n1 ⟨fun i => ((u i).1.at pk, (u i).2), fun i => List.mem_map_of_mem (List.mem_filter.1 (hu i)).1, inj, a,
        fun i => by simpa using (List.mem_filter.1 (hu i)).2⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
    · exact r.zero_le
    exact (Finset.card_le_card_of_injOn (·.1.own) (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (same_at ap ((hs x hx).2.trans (hs _ h₀).2.symm)).1⟩) fun x hx x' hx' o => List.inj_on_of_nodup_map nf (hs x hx).1 (hs x' hx').1
        ((same_at ap ((hs x hx).2.trans (hs x' hx').2.symm)).2 o)).trans (n5 (pk x₀.1.own).1)
  rcases h with h | ⟨a, h⟩ | ⟨⟨⟨⟩, a⟩, h⟩ | h
  · simp [firsts] at h; omega
  · exact h.not_ge (hin a)
  · have h1 (i) : ((unif (Sec M m)).map (fun s => (⟨(), (twist e (y.2 i) (s i)).symm (e (pk i).2 - 0)⟩ : Sigma (One M))) ⟨(), a⟩).toReal ≤
        if ∃ k, val g (M.target (pk i)) k = a then (f / card M.Key : ℝ) else 0 := by
      have (k : M.Key) : (twist e (y.2 i) k).symm (e (pk i).2 - 0) = val g (M.target (pk i)) k := by
        rw [twist_eq e (T := y.2 i) (ok.onto g (pk i).1 k), sub_zero]; exact congrArg (fun r => y.2 i r k) (e.symm_apply_apply _)
      simp only [this]
      rw [marginal i fun k => (⟨(), val g (M.target (pk i)) k⟩ : Sigma (One M))]
      split
      · exact share _ _ (le_trans (le_of_eq (congrArg _ (Set.ext fun k => one_eq))) (n4 i a))
      · rename_i u
        simpa using share (m := 0) (fun k => (⟨(), val g (M.target (pk i)) k⟩ : Sigma (One M))) ⟨(), a⟩
          ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun k v => u ⟨k, one_eq.1 v⟩)).le
    have h2 := sum_le_count l (fun x => x.2.2 - a ∈ M.out.range) (c := Nat.card M.out.ker / card M.Key)
      (f := fun x => ((unif (Sec M m)).map (fun k => (⟨(), x.2.2 - M.out (k x.1.1)⟩ : Sigma (One M))) ⟨(), a⟩).toReal) fun x => by
      rw [marginal x.1.1 fun k => (⟨(), x.2.2 - M.out k⟩ : Sigma (One M))]
      refine (share _ _ (le_trans (le_of_eq (congrArg _ (Set.ext fun k => ?_))) (fibre (x.2.2 - a)))).trans (le_of_eq ?_)
      · exact one_eq.trans ⟨fun u => show _ = _ by rw [← u]; abel, fun u => by rw [show M.out k = _ from u]; abel⟩
      · split <;> simp
    have h3 (p : _ → Bool) (hp : ∀ x, p x → x.2.2 - a ∈ M.out.range) : (l.filter p).length ≤ 1 := by
      have := n3.filter p
      have mem : ∀ x ∈ l.filter p, p x := fun x h => (List.mem_filter.1 h).2
      generalize l.filter _ = l at this mem
      rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
      iterate 2 simp
      refine absurd ?_ ((List.pairwise_cons.1 this).1 v (by simp))
      simpa using M.out.range.sub_mem (hp _ (mem u (by simp))) (hp _ (mem v (by simp)))
    have e2 : Keyed.loadOut (unif _) (firsts e y (fun i => e (pk i).2) ++ l.map logged) ⟨(), a⟩ ≤
        t * (f / card M.Key) + 1 * (Nat.card M.out.ker / card M.Key) := by
      simp only [Keyed.loadOut, firsts, List.map_append, List.map_map, List.sum_append, List.map_ofFn, List.sum_ofFn]
      refine add_le_add ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
        (h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h3 _ fun _ => by simp) (by positivity)))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast n6 a) (by positivity)
    have := hε.2.2
    rw [add_div, mul_div_assoc] at this
    linarith
  · have e3 : (firsts e y (fun i => e (pk i).2) ++ l.map logged).map (fun r => (⟨r.1.key, r.1.z k⟩ : Sigma (One M))) =
        (calls y.1 l).map fun x => input x (k x.1.own) := by
      simp only [firsts, calls, List.map_append, List.map_ofFn, List.map_map]; rfl
    refine h ?_
    rw [e3, List.Nodup, List.pairwise_map]
    refine (List.pairwise_map.1 nd').imp_of_mem fun {x x'} hx hx' ne eq => ?_
    by_cases o : x.1.own = x'.1.own
    · have d : x.1.at pk ≠ x'.1.at pk := fun u => ne ((same_at ap u).2 o)
      refine n2 ⟨![(x.1.at pk, x.2), (x'.1.at pk, x'.2)], fun i => ?_, fun i j ij => ?_, ?_⟩
      · fin_cases i <;> exact List.mem_map_of_mem ‹_›
      · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd ij d | exact absurd ij.symm d
      · rw [o] at eq; exact add_right_cancel (one_eq.1 eq)
    · exact n7 ⟨fun a => e1 a ▸ hin a, x', hx', x, hx, o, eq⟩
end Vrf.Symmetric.Ideal.Many
