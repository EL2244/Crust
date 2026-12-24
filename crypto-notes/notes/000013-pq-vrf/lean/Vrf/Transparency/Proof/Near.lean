import Vrf.Transparency.Proof.WeakPrf
/-! # Points under hidden keys

Lists of points come in groups, and each group is shifted by the image of a uniform key of its own. The chance that the shifted
points meet a given point, or each other, is bounded by counts of points that differ by an image of a key. -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal
variable {B K X Y : Type} [AddCommGroup B] (H : AddSubgroup B)

/-- The number of points in the class of `c`, and the number of pairs in one class. -/
def near (c : B) (l : List B) : ℝ≥0∞ := (l.map fun w => ind (c - w ∈ H)).sum
def pairs : List B → ℝ≥0∞ | [] => 0 | w :: l => near H w l + pairs l
@[simp] theorem near_nil (c : B) : near H c [] = 0 := rfl
@[simp] theorem near_cons (c w : B) (l) : near H c (w :: l) = ind (c - w ∈ H) + near H c l := by simp [near]
theorem near_append (c : B) (l l') : near H c (l ++ l') = near H c l + near H c l' := by simp [near]
theorem near_congr {c c' : B} (h : c - c' ∈ H) (l) : near H c l = near H c' l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [near_cons, near_cons, ih, ind_congr (p' := c' - w ∈ H)]
    exact ⟨fun g => by convert sub_mem g h using 1; abel, fun g => by convert add_mem g h using 1; abel⟩
theorem pairs_append (b l : List B) : pairs H (b ++ l) = pairs H b + (b.map (near H · l)).sum + pairs H l := by
  induction b with
  | nil => simp [pairs]
  | cons w b ih => simp only [List.cons_append, pairs, ih, near_append, List.map_cons, List.sum_cons]; ring
theorem repeat_le (l : List B) : ind (¬ l.Nodup) ≤ pairs ⊥ l := by
  induction l with
  | nil => simp
  | cons w l ih =>
    refine (ind_mono (p' := w ∈ l ∨ ¬ l.Nodup) (by rw [List.nodup_cons]; tauto)).trans ((ind_or_le ..).trans (add_le_add ?_ ih))
    by_cases h : w ∈ l
    · rw [ind_pos h]; exact List.single_le_sum (by simp) _ (List.mem_map.2 ⟨w, h, by simp⟩)
    · simp [h]
/-- New points that are spread out, and spread out against each other, add few pairs. -/
theorem pairs_step {ρ : ℝ≥0∞} (p : PMF X) (l : List B) : ∀ gs : List (X → B),
    (∀ g ∈ gs, ∀ c, mean p (fun x => ind (g x - c ∈ H)) ≤ ρ) → gs.Pairwise (fun g g' => mean p (fun x => ind (g x - g' x ∈ H)) ≤ ρ) →
    mean p (fun x => pairs H (gs.map (· x) ++ l)) ≤ pairs H l + (gs.length * l.length + gs.length.choose 2 : ℕ) * ρ := by
  intro gs h₁ h₂
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have a : mean p (fun x => near H (g x) l) ≤ l.length * ρ := by
      clear ih
      induction l with
      | nil => simp
      | cons w l ih =>
        simp only [near_cons, mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul]
        rw [add_comm]; exact add_le_add ih (h₁ g (.head _) w)
    have b : ∀ t : List (X → B), (∀ g' ∈ t, mean p (fun x => ind (g x - g' x ∈ H)) ≤ ρ) →
        mean p (fun x => near H (g x) (t.map (· x))) ≤ t.length * ρ := fun t ht => by
      induction t with
      | nil => simp
      | cons w t ih =>
        simp only [List.map_cons, near_cons, mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul]
        rw [add_comm]; exact add_le_add (ih fun g h => ht g (.tail _ h)) (ht w (.head _))
    simp only [List.map_cons, List.cons_append, pairs, near_append, mean_add, List.length_cons]
    refine (add_le_add (add_le_add (b gs fun _ h => List.rel_of_pairwise_cons h₂ h) a)
      (ih (fun g h => h₁ g (.tail _ h)) h₂.of_cons)).trans_eq ?_
    rw [Nat.choose_succ_succ' _ 1]; simp only [Nat.choose_one_right]; push_cast; ring

variable [AddCommGroup K] [Fintype K]
/-- Each group is moved by a key of its own. -/
def spread (f : K → X → X) : List (List X) → PMF (List X)
  | [] => .pure []
  | b :: W => (unif K).bind fun k => (spread f W).map (b.map (f k) ++ ·)
theorem spread_map (f : K → X → X) (f' : K → Y → Y) (π : X → Y) (h : ∀ k x, π (f k x) = f' k (π x)) (W : List (List X)) :
    ∀ ψ : List Y → ℝ≥0∞, mean (spread f W) (fun p => ψ (p.map π)) = mean (spread f' (W.map (·.map π))) ψ := by
  induction W with
  | nil => simp [spread]
  | cons b W ih =>
    intro ψ
    simp only [spread, mean_bind, mean_map, List.map_cons, List.map_append, List.map_map, ← ih, Function.comp_def, h]
variable (g : K →+ B)
local notation "ρ" => (Nat.card g.range : ℝ≥0∞)⁻¹
theorem hit_le (c : B) (W : List (List B)) :
    mean (spread (fun k w => w + g k) W) (fun p => ind (c ∈ p)) ≤ near g.range c W.flatten * ρ := by
  induction W with
  | nil => simp [spread]
  | cons b W ih =>
    have one : mean (unif K) (fun k => ind (c ∈ b.map (· + g k))) ≤ near g.range c b * ρ := by
      induction b with
      | nil => simp
      | cons w b ib =>
        simp only [List.map_cons, List.mem_cons, near_cons, add_mul]
        refine (mean_ind_or_le ..).trans (add_le_add ?_ ib)
        by_cases h : c - w ∈ g.range
        · rw [ind_pos h, one_mul]; exact (mean_ind_mono _ fun k _ e => by simp [e]).trans (Ideal.hom_hits g (c - w))
        · exact ((mean_ind_eq_zero ..).2 fun k _ e => h ⟨k, by simp [e]⟩).trans_le zero_le
    simp only [spread, mean_bind, mean_map, List.mem_append, List.flatten_cons, near_append, add_mul]
    refine (mean_mono _ (g' := fun k => ind (c ∈ b.map (· + g k)) + near g.range c W.flatten * ρ) fun k _ =>
      (mean_ind_or_le ..).trans (add_le_add (mean_const ..).le ih)).trans ?_
    rw [mean_add_const]; gcongr
theorem meet_le (W : List (List B)) : mean (spread (fun k w => w + g k) W) (fun p => ind (¬ p.Nodup)) ≤
    pairs ⊥ W.flatten + pairs g.range W.flatten * ρ := by
  induction W with
  | nil => simp [spread]
  | cons b W ih =>
    simp only [spread, mean_bind, mean_map, List.flatten_cons]
    refine mean_le _ fun k _ => ?_
    have cross : mean (spread (fun k w => w + g k) W) (fun p => ind (∃ w ∈ b, w + g k ∈ p)) ≤
        (b.map (near g.range · W.flatten)).sum * ρ := by
      induction b with
      | nil => simp
      | cons w b ib =>
        simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons, add_mul]
        exact (mean_ind_or_le ..).trans (add_le_add ((hit_le g ..).trans_eq (by rw [near_congr (c' := w) _ (by simp)])) ib)
    calc _ ≤ mean _ fun p => ind (¬ b.Nodup) + (ind (∃ w ∈ b, w + g k ∈ p) + ind (¬ p.Nodup)) := mean_mono _ fun p _ =>
          (ind_mono (by
            rw [List.nodup_append, List.nodup_map_iff (add_left_injective _)]
            simp only [List.mem_map]; grind)).trans ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..)))
      _ ≤ pairs ⊥ b + ((b.map (near g.range · W.flatten)).sum * ρ + (pairs ⊥ W.flatten + pairs g.range W.flatten * ρ)) := by
          rw [mean_add, mean_add, mean_const]; gcongr; exact repeat_le b
      _ ≤ _ := by
          rw [pairs_append, pairs_append, add_mul, add_mul]
          generalize pairs ⊥ b = x; generalize pairs ⊥ W.flatten = y; generalize _ * ρ = z; generalize _ * ρ = t
          calc _ = x + y + (z + t) := by ring
            _ ≤ _ := by gcongr <;> first | exact le_self_add | exact le_add_self
end Vrf.Transparency.Ideal
