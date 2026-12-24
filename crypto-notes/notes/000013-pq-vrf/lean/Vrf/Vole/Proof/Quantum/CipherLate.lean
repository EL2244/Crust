import Vrf.Math.Late.Main
import Vrf.Vole.Proof.Hide.CountCrowd
import Vrf.Vole.Proof.Hide.Lazy
/-! # The engine at a desk, for events that read the cells, and rare events at a desk -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
variable {G Z St P K A α : Type} {RG : G → Type} {V : Z → Type} {C : K → Type} {side : Table RG} {once : Prop} {rep : A → Option P}
  {look : Notes St A → Table V} (ν : (k : K) → PMF (C k)) {sv : St → Notes St A → Prog K C A} {Inv : Notes St A → Over C → Prop} [Fintype K]
theorem eager_clerk (p : Asker RG V St Unit P α) (φ : α × Notes St A → Table C → ℝ≥0∞) :
    mean (pi ν) (fun c => mean (lawWith (counter side once rep look fun s l => fixed c (sv s l)) p []) fun r => φ r c) =
      mean (lawWith (under (rand ν) (clerk side once rep look sv)) p ([], fun _ => none)) fun r =>
        mean (pi ν) fun c => φ (r.1, r.2.1) (fill r.2.2 c) := by
  simp only [← fixed_clerk, eager_host ν _ p [] φ]
omit [Fintype K] in
theorem clerk_inv (start : Inv [] fun _ => none)
    (keeps : ∀ s l T, New once s l → Inv l T → ∀ r ∈ (lawWith (rand ν) (sv s l) T).support, Inv ((s, r.1) :: l) r.2) (p : Asker RG V St Unit P α) :
    ∀ r ∈ (lawWith (under (rand ν) (clerk side once rep look sv)) p ([], fun _ => none)).support, Inv r.2.1 r.2.2 :=
  lawWith_inv (Inv := fun u : Notes St A × Over C => Inv u.1 u.2) (fun x u i r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact clerk_keeps ν keeps x _ _ i y hy) p start
theorem clerk_late' (early : Notes St A → Table C → Table V) {bad : Notes St A → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (start : Inv [] fun _ => none)
    (keeps : ∀ s l T, New once s l → Inv l T → ∀ r ∈ (lawWith (rand ν) (sv s l) T).support, Inv ((s, r.1) :: l) r.2)
    (stays : ∀ y l, bad l → bad (y :: l))
    (rare : ∀ z l T, Inv l T → ¬ bad l → mean (pi ν) (fun c => ind (early l (fill T c) z ≠ look l z)) ≤ .ofReal ε)
    (p : Asker RG V St Unit P α) {j q d h : ℕ} (cnt : Plays j q d h p) (out : Table C → α → Notes St A → Prop) :
    mean (pi ν) (fun c => mean (lawWith (counter side once rep look fun s l => fixed c (sv s l)) p []) fun r => ind (out c r.1 r.2 ∧ ¬ bad r.2)) ≤
      mean (pi ν) (fun c => mean (lawWith (counter side once rep (early · c) fun s l => fixed c (sv s l)) p [])
        fun r => ind (out c r.1 r.2 ∧ ¬ bad r.2)) + .ofReal √(Core.work (j * q) d h * ε) := by
  let ans (g : Table V) : (c : Ask G Z St Unit) → c.Reply RG V P
    | .other x => side x | .hash z => g z | .prove .. => none
  have e (c) (lk : Notes St A → Table V) : host oracles (fun x l => ans (lk l) x) (counter side once rep look fun s l => fixed c (sv s l)) =
      counter side once rep lk fun s l => fixed c (sv s l) := by
    funext x l; cases x <;> rfl
  have := core' (pi ν) [] (fun c x l => ans (if bad l then look l else early l c) x) (fun _ x l => ans (look l) x)
    (fun c => counter side once rep look fun s l => fixed c (sv s l)) p (fun c y l => out c y l ∧ ¬ bad l) hε
    (fun c x l hx ho => by cases x <;> first | rfl | exact (ho rfl).elim) (fun P => ?_) cnt.counted
  · simp only [e] at this
    rw [abs_sub_comm] at this
    refine le_trans ?_ (add_le_add (mean_mono _ fun c _ => ?_ : mean (pi ν) (fun c => mean (lawWith (counter side once rep
      (fun l => if bad l then look l else early l c) fun s l => fixed c (sv s l)) p []) fun r => ind (out c r.1 r.2 ∧ ¬ bad r.2)) ≤ _) le_rfl)
    · rw [← ENNReal.ofReal_toReal (mean_ne_top (pi ν) fun _ => mean_ind_le_one _ _),
        ← ENNReal.ofReal_toReal (mean_ne_top (pi ν) (g := fun c => mean (lawWith (counter side once rep
          (fun l => if bad l then look l else early l c) _) p []) _) fun _ => mean_ind_le_one _ _),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (_ - _ : ℝ) |>.trans this])
    · refine le_trans (mean_mono _ fun r _ => ?_) (below id (Inv := fun _ => True) (bad := bad)
        (fun x t _ r hr => ⟨trivial, fun b => ?_⟩) (fun x t _ b ψ => ?_) p _ _ trivial)
      · rw [← ind_and]; exact ind_mono fun e => ⟨e, e.2⟩
      · rcases mem_counter hr with e | ⟨s, y, -, -, e⟩ <;> rw [e]
        exacts [b, stays _ _ b]
      · refine (mean_mono _ fun r _ => mul_le_of_le_one_right' (ind_le_one _)).trans_eq ?_
        cases x <;> simp only [counter, if_neg b, id]
  · simp only [e]
    rw [eager_clerk ν P fun r c => ind (oracles r.1 ∧ hashes r.1 ∧ ans (if bad r.2 then look r.2 else early r.2 c) r.1 ≠ ans (look r.2) r.1)]
    refine mean_le _ fun r hr => ?_
    obtain ⟨x, l, T⟩ := r
    by_cases b : bad l
    · simp [b]
    · cases x with
      | hash z => exact (mean_ind_mono _ fun c _ h => by simpa [b, ans] using h.2.2).trans (rare z l T (clerk_inv ν start keeps P _ hr) b)
      | _ => simp [hashes]
omit [Fintype K] in
/-- A potential that reads the number of requests left. -/
theorem left_le {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} (Ψ : ℕ → σ → ℝ≥0∞) (f : σ → ℝ≥0∞)
    (last : ∀ m s, f s ≤ Ψ m s) (step : ∀ x s m, mean (h x s) (fun r => Ψ m r.2) ≤ Ψ (m + (o x).toNat) s) {p : Prog Q R α} {n}
    (hp : Law.Calls o p n) (s) : mean (lawWith h p s) (fun r => f r.2) ≤ Ψ n s := by
  induction p generalizing s n with
  | ret a => exact (mean_pure _ _).trans_le (last ..)
  | draw l k ih => exact (mean_bind _ _ _).trans_le (mean_le _ fun b hb => ih b (hp b hb) s)
  | ask x k ih =>
    refine (mean_bind _ _ _).trans_le ((mean_mono _ fun r _ => ih r.1 (hp.2 _) r.2).trans ((step x s _).trans_eq ?_))
    rw [Nat.sub_add_cancel hp.1]
open Vole in
omit [Fintype K] in
theorem sets_mono (ρ c k) {m m' : ℕ} (h : m ≤ m') : sets ρ c m k ≤ sets ρ c m' k := by
  induction h with
  | refl => rfl
  | step _ ih => cases k <;> [simp only [sets_zero, le_refl]; exact ih.trans le_self_add]
open Vole in
omit [Fintype K] in
/-- Each note adds at most b values, each of which is a given one with chance 1/|Y| at most. -/
theorem many_rare {Y : Type} [Fintype Y] [Nonempty Y] {sv : St → Notes St A → PMF A} (vals : A → List Y) (b t : ℕ)
    (hs : ∀ s l y c m k, mean (sv s l) (fun a => sets (Fintype.card Y)⁻¹ (c + (vals a).count y) m k) ≤ sets (Fintype.card Y)⁻¹ c (m + b) k)
    {o : Ask G Z St Unit → Bool} (ho : ∀ s u, o (.prove s u)) {p : Asker RG V St Unit P α} {n} (hp : Law.Calls o p n) :
    mean (lawWith (counter side once rep look sv) p []) (fun r => ind (∃ y, t < (r.2.flatMap (vals ·.2)).count y)) ≤
      (b * n).choose (t + 1) * (Fintype.card Y : ℝ≥0∞)⁻¹ ^ t := by
  refine (left_le (fun m (l : Notes St A) => ∑ y, sets (Fintype.card Y)⁻¹ ((l.flatMap (vals ·.2)).count y) (b * m) (t + 1))
    (fun l => ind (∃ y, t < (l.flatMap (vals ·.2)).count y)) (fun m l => ?_) (fun x l m => ?_) hp []).trans_eq ?_
  · by_cases e : ∃ y, t < (l.flatMap (vals ·.2)).count y
    · obtain ⟨y, e⟩ := e
      refine (ind_le_one _).trans (le_trans ?_ (Finset.single_le_sum (f := fun y => sets (Fintype.card Y)⁻¹
        ((l.flatMap (vals ·.2)).count y) (b * m) (t + 1)) (fun _ _ => zero_le) (Finset.mem_univ y)))
      exact le_trans (by exact_mod_cast Nat.choose_pos e) (choose_le_sets ..)
    · simp [e]
  · have same : ∑ y, sets (Fintype.card Y)⁻¹ ((l.flatMap (vals ·.2)).count y) (b * m) (t + 1) ≤
        ∑ y, sets (Fintype.card Y)⁻¹ ((l.flatMap (vals ·.2)).count y) (b * (m + (o x).toNat)) (t + 1) :=
      Finset.sum_le_sum fun y _ => sets_mono _ _ _ (Nat.mul_le_mul_left _ le_self_add)
    cases x with
    | prove s u =>
      simp only [counter]
      cases List.find? (fun y => decide (once ∧ y.1 = s)) l with
      | some y => exact (mean_pure ..).trans_le same
      | none =>
        simp only [Option.elim_none, mean_map, mean_sum, List.flatMap_cons, List.count_append, ho, Bool.toNat_true, mul_add_one]
        exact Finset.sum_le_sum fun y _ => (congrArg _ (funext fun a => by rw [add_comm])).trans_le (hs s l y _ _ _)
    | _ => exact (mean_pure ..).trans_le same
  · simp only [List.flatMap_nil, List.count_nil, sets_start, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
    rw [mul_comm, mul_assoc, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
open Vole in
omit [Fintype K] in
theorem sets_places {I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y] {l : List I} (n : l.Nodup) (y c m k) :
    mean (unif (I → Y)) (fun ω => sets (Fintype.card Y)⁻¹ (c + (l.map ω).count y) m k) ≤ sets (Fintype.card Y)⁻¹ c (m + l.length) k := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    rw [mean_unif_update a]
    refine le_trans (mean_mono _ fun ω _ => ?_) ((ih n2 (m + 1)).trans_eq (by rw [List.length_cons]; congr 1; omega))
    have e (v) : (a :: l).map (update ω a v) = v :: l.map ω := by
      rw [List.map_cons, update_self, List.map_congr_left fun b mb => update_of_ne (fun e : b = a => n1 (e ▸ mb)) ..]
    simp only [e]
    rcases k with _ | k
    · simp [sets_zero]
    · refine (mean_mono _ (g' := fun v => sets (Fintype.card Y)⁻¹ (c + (l.map ω).count y) m (k + 1) +
        ind (v = y) * sets (Fintype.card Y)⁻¹ (c + (l.map ω).count y) m k) fun v _ => ?_).trans_eq ?_
      · by_cases e : v = y
        · subst e; rw [List.count_cons_self, ← add_assoc, sets_succ, ind_pos rfl, one_mul]
        · rw [List.count_cons_of_ne e]; exact le_self_add
      · rw [mean_add, mean_const, mean_mul_const, mean_ind_eq, unif_apply]; rfl
end Vrf.Late
