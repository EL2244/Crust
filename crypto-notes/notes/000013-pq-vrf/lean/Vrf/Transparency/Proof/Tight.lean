import Vrf.Transparency.Proof.Load
import Vrf.Transparency.Statement.Tight
/-! # Batches of points under new keys, by loads

An entry of `P` that was read rules out one key for each point in its class, on either side. The larger of the two shares is bounded
by the loads. The smaller one is at most that of the side which the answer gave, and answers are new uniform values. -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal
variable {B K Q C T α σ : Type} {A : Q → Type} {ι R : C → Type} [AddCommGroup B]

/-- The share of keys that move one of the points `l` to `c`. -/
def tested (H : AddSubgroup B) (c : B) (l : List B) : ℝ≥0∞ := near H c l * (Nat.card H : ℝ≥0∞)⁻¹
/-- The smaller shares, over the entries that were read. -/
def lesser (H H' : AddSubgroup B) (L W : List (B × B)) : ℝ≥0∞ :=
  ∑ e ∈ L.toFinset, min (tested H e.1 (W.map Prod.fst)) (tested H' e.2 (W.map Prod.snd))
variable [Fintype B]
theorem card_mul_inv (H : AddSubgroup B) : (Nat.card H : ℝ≥0∞) * (Nat.card H : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Nat.card_pos.ne') (by simp)
theorem share_mul (H : AddSubgroup B) : share H * (Nat.card H : ℝ≥0∞)⁻¹ = (card B : ℝ≥0∞)⁻¹ := by
  rw [share, div_eq_mul_inv, mul_right_comm, card_mul_inv, one_mul]
theorem sum_tested (H : AddSubgroup B) (l : List B) : ∑ v, tested H v l ≤ l.length := by
  have : Nonempty B := ⟨0⟩
  induction l with
  | nil => simp [tested]
  | cons w l ih =>
    simp only [tested, near_cons, add_mul, Finset.sum_add_distrib, List.length_cons, Nat.cast_succ] at ih ⊢
    rw [add_comm]; gcongr
    have := mean_class H w
    rw [mean_unif, ENNReal.div_le_iff (by simp) (by simp), ENNReal.div_mul_cancel (by simp) (by simp)] at this
    rw [← Finset.sum_mul, ← card_mul_inv H]; gcongr

namespace Batch
variable [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)] (b : Batch B C T ι R) (h : Host A σ)
/-- What a call draws in the ideal world, and the point that index `i` gets on the side `π`. -/
def draws (c : C) : PMF (T × (ι c → B)) := (b.law c).bind fun t => (unif (ι c → B)).map (t, ·)
def side (π : B × B → B) (c : C) (i : ι c) (x : T × (ι c → B)) : B := π (entry (b.dir c i, b.pt c i x.1) (x.2 i))
def IsSide (π : B × B → B) : Prop := π = Prod.fst ∨ π = Prod.snd
variable {π : B × B → B} (hπ : IsSide π)
omit [∀ c, DecidableEq (ι c)] in
theorem rows_side (c : C) (t v) : (b.rows c t v).map π = (Finset.univ.toList.map (b.side π c)).map (· (t, v)) := by
  simp [rows, side, Function.comp_def]
theorem mean_ideal (P : Equiv.Perm B) (c : C) (s) (ψ) : mean (b.ideal h P (.inr (.inr c)) s) ψ =
    mean (b.draws c) fun x => ψ (b.wrap c x.1 x.2, (s.1.1, b.rows c x.1 x.2 :: s.1.2), s.2) := by simp [ideal, draws]
include hπ
omit [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)] in
theorem side_cases (c i) : (b.side π c i = fun x => b.pt c i x.1) ∨ b.side π c i = fun x => x.2 i := by
  rcases hπ with rfl | rfl <;> cases e : b.dir c i <;> simp [side, entry, e, funext_iff]
theorem side_flat (H : AddSubgroup B) (c i x) : mean (b.draws c) (fun ω => ind (b.side π c i ω - x ∈ H)) ≤ share H := by
  rcases b.side_cases hπ c i with e | e <;> simp only [e, draws, mean_bind, mean_map, mean_const]
  · exact b.flat ..
  · exact mean_coord H i (fun _ => x) fun _ _ => rfl
theorem side_apart (H : AddSubgroup B) (c) {i j} (ne : i ≠ j) :
    mean (b.draws c) (fun ω => ind (b.side π c i ω - b.side π c j ω ∈ H)) ≤ share H := by
  have sy : ∀ x y : B, x - y ∈ H ↔ y - x ∈ H := fun x y => by rw [← neg_sub, neg_mem_iff]
  rcases b.side_cases hπ c i with e | e <;> rcases b.side_cases hπ c j with e' | e' <;>
    simp only [e, e', draws, mean_const, mean_bind, mean_map]
  · exact b.apart _ _ _ _ ne
  · exact mean_le _ fun t _ => by simp only [sy (b.pt ..)]; exact mean_coord H j (fun _ => _) fun _ _ => rfl
  · exact mean_le _ fun t _ => mean_coord H i (fun _ => _) fun _ _ => rfl
  · exact mean_coord H i (· j) fun _ _ => Function.update_of_ne ne.symm ..
theorem tested_rows (H : AddSubgroup B) (c) (x : B) :
    mean (b.draws c) (fun ω => tested H x ((b.rows c ω.1 ω.2).map π)) ≤ card (ι c) * (card B : ℝ≥0∞)⁻¹ := by
  have := cross_le H (b.draws c) [fun _ => x] (Finset.univ.toList.map (b.side π c)) (ρ := share H) (by
    simp only [List.forall_mem_map, List.forall_mem_singleton]
    exact fun i _ => by simpa only [← neg_sub x, neg_mem_iff] using b.side_flat hπ H c i x)
  simp only [tested, mean_mul_const, rows_side, ← share_mul H, ← mul_assoc]; gcongr
  simpa [cross] using this
/-- One call, with marked indices `mk` and the others `fr`. -/
theorem mixed_rows (H : AddSubgroup B) (c) {mk fr : List (ι c)} (e : Finset.univ.toList.Perm (mk ++ fr)) (g f : List B) :
    mean (b.draws c) (fun ω => mixed H ((mk.map (b.side π c)).map (· ω) ++ g) ((fr.map (b.side π c)).map (· ω) ++ f)) ≤ mixed H g f +
      (mk.length * (g.length + f.length) + mk.length * (mk.length + fr.length) + g.length * fr.length : ℕ) * share H := by
  simpa only [List.length_map] using mixed_step H (b.draws c) g f (mk.map (b.side π c)) (fr.map (b.side π c)) (ρ := share H)
    (by rw [← List.map_append, List.forall_mem_map]; exact fun i _ => b.side_flat hπ H c i)
    (by rw [← List.map_append, List.pairwise_map]; exact (e.nodup_iff.1 (Finset.nodup_toList _)).imp fun ne => b.side_apart hπ H c ne)
/-- The mean excess when each call has at most `d` marked indices and `m` free ones. -/
theorem excess_le (H : AddSubgroup B) {L d m : ℕ} (hL : 1 ≤ L) (mk fr : (c : C) → List (ι c))
    (e : ∀ c, Finset.univ.toList.Perm (mk c ++ fr c)) (hd : ∀ c, (mk c).length ≤ d) (hm : ∀ c, (fr c).length ≤ m)
    (free : ∀ c, Free H (b.draws c) ((fr c).map (b.side π c))) (P : Equiv.Perm B) (D : Prog _ (Two (fun _ : Bool × B => B) (Two A R)) α) :
    ∀ n t g f, Law.Calls (· matches .inr (.inr _)) D n → (t.1.2.flatten.map π).Perm (g ++ f) →
    mean (lawWith (b.ideal h P) D t) (fun u => excess H L (u.2.1.2.flatten.map π)) ≤ crowded H L f (m * n) + (mixed H g f +
      (d * n * (g.length + f.length + (d + m) * n) + g.length * (m * n) : ℕ) * share H) := by
  induction D with
  | ret a => intro n t g f _ p; simp only [lawWith, mean_pure]
             exact (Ideal.excess_le H hL p).trans (add_le_add (crowded_mono H L (fun _ => le_rfl) (Nat.zero_le _)) le_self_add)
  | draw l k ih => intro n t g f c p; simp only [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b n t g f (c b hb) p
  | ask x κ ih =>
    intro n t g f cn p
    rcases x with z | x | c <;> simp only [lawWith, mean_bind]
    · simp only [ideal, mean_pure]; exact ih _ n _ g f (cn.2 _) p
    · simp only [ideal, mean_map]; exact mean_le _ fun r _ => ih _ n _ g f (cn.2 _) p
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel cn.1).symm⟩
    rw [mean_ideal]
    refine (mean_mono _ fun ω _ => ih _ n _ (((mk c).map (b.side π c)).map (· ω) ++ g) (((fr c).map (b.side π c)).map (· ω) ++ f)
      (cn.2 _) ?_).trans ?_
    · simp only [List.flatten_cons, List.map_append, rows_side]
      refine ((((e c).map _).map _).append p).trans ?_
      simp only [List.map_append, List.append_assoc]
      exact .append_left _ (List.perm_append_comm_assoc ..)
    simp only [mean_add, mean_const, List.length_append, List.length_map]
    refine add_le_add ((crowded_step H _ (free c) ..).trans (crowded_mono H L (fun _ => le_rfl) ?_))
      ((add_le_add (b.mixed_rows hπ H c (e c) g f) le_rfl).trans ?_)
    · simpa [mul_add] using hm c
    rw [add_assoc, ← add_mul, ← Nat.cast_add]
    refine add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 ?_) _)
    have := hd c; have := hm c
    calc _ ≤ d * (g.length + f.length) + d * (d + m) + g.length * m +
          (d * n * (d + g.length + (m + f.length) + (d + m) * n) + (d + g.length) * (m * n)) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (d * d * n)]
omit hπ
theorem lesser_le (H H' : AddSubgroup B) {q r : ℕ} (hr : ∀ c, card (ι c) ≤ r) (hq : q < card B)
    (D : Prog _ (Two (fun _ : Bool × B => B) (Two A R)) α) : ∀ m n L W s, Law.Calls Sum.isLeft D m →
    Law.Calls (· matches .inr (.inr _)) D n → L.length + m ≤ q →
    part L (fun P => mean (lawWith (b.ideal h P) D ((L, W), s)) fun u => lesser H H' u.2.1.1 u.2.1.2.flatten) ≤
      (lesser H H' L W.flatten + (2 * (m * (W.flatten.length + r * n) + L.length * (r * n)) : ℕ) * ((card B - q : ℕ) : ℝ≥0∞)⁻¹) *
        weight L := by
  induction D with
  | ret a => intro m n L W s _ _ _; simp only [lawWith, mean_pure]; rw [part_const]; gcongr; exact le_self_add
  | draw l k ih =>
    intro m n L W s c c' e; simp only [lawWith, mean_bind, part_mean]; exact mean_le _ fun b hb => ih b m n L W s (c b hb) (c' b hb) e
  | ask x k ih =>
    intro m n L W s cm cn e
    rcases x with z | x | c <;> simp only [lawWith, mean_bind]
    · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel cm.1).symm⟩
      simp only [ideal, mean_pure]
      rw [part_read L z fun v P => mean (lawWith (b.ideal h P) (k v) ((entry z v :: L, W), s)) _]
      refine (Finset.sum_le_sum fun v _ => ih v m n _ W s (cm.2 v) (cn.2 v) (by simp; omega)).trans ?_
      have q0 : ((card B - q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt hq).ne'
      have one (v) : lesser H H' (entry z v :: L) W.flatten * weight (entry z v :: L) ≤ lesser H H' L W.flatten * weight (entry z v :: L) +
          (if z.1 then tested H' v (W.flatten.map Prod.snd) else tested H v (W.flatten.map Prod.fst)) *
            (((card B - q : ℕ) : ℝ≥0∞)⁻¹ * weight L) := by
        by_cases o : entry z v ∈ L
        · simp [lesser, Finset.insert_eq_of_mem (List.mem_toFinset.2 o)]
        rw [lesser, List.toFinset_cons, Finset.sum_insert (by simpa using o), add_mul, add_comm]
        refine add_le_add le_rfl (mul_le_mul' ?_ ?_)
        · rcases z with ⟨_ | _, x⟩ <;> simp [entry]
        · rw [ENNReal.mul_le_iff_le_inv q0 (by simp) |>.symm]
          exact le_trans (by gcongr; omega) (weight_le o)
      have two : ∑ v, (if z.1 then tested H' v (W.flatten.map Prod.snd) else tested H v (W.flatten.map Prod.fst)) ≤ W.flatten.length := by
        split_ifs <;> exact (sum_tested ..).trans_eq (by rw [List.length_map])
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, weight_read, List.length_cons]
      refine (add_le_add (Finset.sum_le_sum fun v _ => one v) le_rfl).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, weight_read, add_assoc]
      refine add_le_add le_rfl ((add_le_add (mul_le_mul_left two _) le_rfl).trans ?_)
      rw [mul_assoc, ← add_mul, ← Nat.cast_add, mul_assoc]; gcongr; nlinarith
    · simp only [ideal, mean_map, part_mean]; exact mean_le _ fun r _ => ih r.1 m n L W r.2 (cm.2 _) (cn.2 _) e
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel cn.1).symm⟩
    conv_lhs => enter [2, P]; rw [mean_ideal]
    rw [part_mean]
    refine (mean_mono _ fun ω _ => ih _ m n L _ s (cm.2 _) (cn.2 _) e).trans ?_
    have len (ω : T × (ι c → B)) : (b.rows c ω.1 ω.2).length = card (ι c) := by simp [rows]
    simp only [mean_mul_const, mean_add_const, List.flatten_cons, List.length_append, len]; gcongr ?_ * _
    have step : mean (b.draws c) (fun ω => lesser H H' L (b.rows c ω.1 ω.2 ++ W.flatten)) ≤
        lesser H H' L W.flatten + (L.length * (2 * r) : ℕ) * ((card B - q : ℕ) : ℝ≥0∞)⁻¹ := by
      simp only [lesser, mean_sum]
      refine (Finset.sum_le_sum (g := fun e => min (tested H e.1 (W.flatten.map Prod.fst)) (tested H' e.2 (W.flatten.map Prod.snd)) +
        (2 * r : ℕ) * ((card B - q : ℕ) : ℝ≥0∞)⁻¹) fun e _ => ?_).trans ?_
      · refine (mean_mono _ (g' := fun ω => min (tested H e.1 (W.flatten.map Prod.fst)) (tested H' e.2 (W.flatten.map Prod.snd)) +
          (tested H e.1 ((b.rows c ω.1 ω.2).map Prod.fst) + tested H' e.2 ((b.rows c ω.1 ω.2).map Prod.snd))) fun ω _ => ?_).trans ?_
        · simp only [tested, List.map_append, near_append, add_mul, ← min_add_add_right]
          refine min_le_min ?_ ?_ <;> rw [add_comm] <;> gcongr
          exacts [le_self_add, le_add_self]
        · rw [mean_add, mean_add, mean_const, two_mul, Nat.cast_add, add_mul]
          have := hr c
          gcongr <;> refine (b.tested_rows (by simp [IsSide]) ..).trans ?_ <;> gcongr <;> omega
      · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul L.length, mul_assoc]
        gcongr; exact List.toFinset_card_le _
    refine (add_le_add step le_rfl).trans ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add]
    refine add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 ?_) _)
    have := Nat.mul_le_mul_left m (hr c)
    nlinarith

variable [AddCommGroup K] [Fintype K] (inn out : K →+ B)
omit [Fintype B] in
theorem bad_load (l l' : ℕ) (L : List (B × B)) (W : List (List (B × B))) :
    mean (spread (point inn out) W) (fun p => ind (¬ Good L p)) ≤
      L.length * (max (l * (Nat.card inn.range : ℝ≥0∞)⁻¹) (l' * (Nat.card out.range : ℝ≥0∞)⁻¹) +
        (excess inn.range l (W.flatten.map Prod.fst) * (Nat.card inn.range : ℝ≥0∞)⁻¹ +
          excess out.range l' (W.flatten.map Prod.snd) * (Nat.card out.range : ℝ≥0∞)⁻¹)) + lesser inn.range out.range L W.flatten +
      ((pairs ⊥ (W.flatten.map Prod.fst) + pairs inn.range (W.flatten.map Prod.fst) * (Nat.card inn.range : ℝ≥0∞)⁻¹) +
        (pairs ⊥ (W.flatten.map Prod.snd) + pairs out.range (W.flatten.map Prod.snd) * (Nat.card out.range : ℝ≥0∞)⁻¹)) := by
  have neg : (-out).range = out.range := AddSubgroup.ext fun x => ⟨fun ⟨k, e⟩ => ⟨-k, by simpa using e⟩,
    fun ⟨k, e⟩ => ⟨-k, by simpa using e⟩⟩
  have s₁ := spread_map (point inn out) (fun k w => w + inn k) Prod.fst (fun _ _ => rfl) W
  have s₂ := spread_map (point inn out) (fun k w => w + (-out) k) Prod.snd (fun _ _ => by simp [point, sub_eq_add_neg]) W
  have a := meet_le inn (W.map (·.map Prod.fst)); have a' := meet_le (-out) (W.map (·.map Prod.snd))
  have c := fun x => hit_le inn x (W.map (·.map Prod.fst)); have c' := fun x => hit_le (-out) x (W.map (·.map Prod.snd))
  simp only [← s₁, ← s₂, neg, ← List.map_flatten] at a a' c c'
  refine le_trans (mean_ind_mono _ (E' := fun p => (∃ e ∈ L.toFinset, e.1 ∈ p.map Prod.fst ∨ e.2 ∈ p.map Prod.snd) ∨
    ¬ (p.map Prod.fst).Nodup ∨ ¬ (p.map Prod.snd).Nodup) fun p _ n => ?_) ((mean_ind_or_le ..).trans
      (add_le_add ((mean_ind_exists_le ..).trans ?_) ((mean_ind_or_le ..).trans (add_le_add a a'))))
  · by_contra! g
    simp only [List.Nodup, List.pairwise_map, List.mem_map, List.mem_toFinset, not_exists, not_and] at g
    exact n ⟨g.2.1.and g.2.2, fun w hw e he => ⟨fun q => (g.1 e he).1 w hw q.symm, fun q => (g.1 e he).2 w hw q.symm⟩⟩
  refine (Finset.sum_le_sum fun e _ => ((mean_ind_or_le ..).trans (add_le_add (c e.1) (c' e.2))).trans_eq
    (max_add_min ..).symm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ((Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_).trans
    (by rw [nsmul_eq_mul]; gcongr; exact List.toFinset_card_le _)) le_rfl
  refine max_le ((mul_le_mul_left (near_le_excess _ l ..) _).trans ?_) ((mul_le_mul_left (near_le_excess _ l' ..) _).trans ?_) <;>
    rw [add_mul] <;> gcongr
  exacts [le_max_left .., le_self_add, le_max_right .., le_add_self]
theorem gap_load (D : Prog _ (Two (fun _ : Bool × B => B) (Two A R)) α) {q n r l l' d : ℕ} (hr : ∀ c, card (ι c) ≤ r) (hq : q < card B)
    (cq : Law.Calls Sum.isLeft D q) (cn : Law.Calls (· matches .inr (.inr _)) D n) (φ : α → ℝ≥0∞) (hφ : ∀ a, φ a ≤ 1) (s : σ)
    (ex : ∀ π, IsSide π → ∀ H L, L = l ∨ L = l' → ∀ P, mean (lawWith (b.ideal h P) D (([], []), s))
      (fun u => excess H L (u.2.1.2.flatten.map π)) ≤ (r * n).choose (L + 1) * share H ^ L + (d * (r * n) : ℕ) * share H) :
    mean (unif _) (fun P => Early.out (b.ideal h P) D (([], []), s) φ) ≤
      mean (unif _) (fun P => Early.out (b.real inn out h P) D s φ) +
      (q * max (l * (Nat.card inn.range : ℝ≥0∞)⁻¹) (l' * (Nat.card out.range : ℝ≥0∞)⁻¹) +
        q * ((r * n).choose (l + 1) * share inn.range ^ l * (Nat.card inn.range : ℝ≥0∞)⁻¹ +
          (r * n).choose (l' + 1) * share out.range ^ l' * (Nat.card out.range : ℝ≥0∞)⁻¹) +
        (2 * (r * n) * (r * n + (d + 1) * q) : ℕ) * ((card B - q : ℕ) : ℝ≥0∞)⁻¹) := by
  calc _ ≤ mean (unif _) fun P => mean (lawWith (b.ideal h P) D (([], []), s)) fun u =>
        mean (spread (point inn out) u.2.1.2) (fun p => φ u.1 * ind (Good u.2.1.1 p)) +
          mean (spread (point inn out) u.2.1.2) fun p => ind (¬ Good u.2.1.1 p) :=
        mean_mono _ fun P _ => mean_mono _ fun u _ => by
          rw [← mean_add]; refine le_mean _ fun p _ => ?_
          by_cases g : Good u.2.1.1 p <;> simp [g, hφ]
    _ ≤ _ := by
        simp only [mean_add]; gcongr
        · simpa [part_nil, spread] using ideal_le_real b inn out h φ D [] [] s
        have len (P) := lawWith_grows (h := b.ideal h P) (μ := fun t => t.1.1.length) (k := 1) (o := Sum.isLeft) (by
          rintro (z | c | _) t r hr <;>
            simp only [ideal, PMF.mem_support_pure_iff, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
          · subst hr; simp
          · obtain ⟨_, -, rfl⟩ := hr; simp
          · obtain ⟨_, -, _, -, rfl⟩ := hr; simp) cq (([], []), s)
        have meet (π : B × B → B) (hπ : IsSide π) (H : AddSubgroup B) (P) : mean (lawWith (b.ideal h P) D (([], []), s)) (fun u =>
            pairs ⊥ (u.2.1.2.flatten.map π) + pairs H (u.2.1.2.flatten.map π) * (Nat.card H : ℝ≥0∞)⁻¹) ≤
            (2 * (r * n).choose 2 : ℕ) * (card B : ℝ≥0∞)⁻¹ := by
          have x := pairs_le b h π hπ ⊥ hr P D n (([], []), s) cn
          have y := pairs_le b h π hπ H hr P D n (([], []), s) cn
          simp only [List.flatten_nil, List.map_nil, pairs, List.length_nil, mul_zero, zero_add, AddSubgroup.card_bot] at x y
          rw [mean_add, mean_mul_const]
          refine (add_le_add x (mul_le_mul_left y _)).trans_eq ?_
          rw [mul_assoc, share_mul]; simp [two_mul, add_mul]
        have less := b.lesser_le h inn.range out.range hr hq D q n [] [] s cq cn (by simp)
        simp only [part_nil, mean_const, lesser, List.toFinset_nil, Finset.sum_empty, List.flatten_nil, List.length_nil, zero_add,
          zero_mul, add_zero, mul_one] at less
        refine (mean_mono _ fun P _ => mean_mono _ fun u hu => (bad_load inn out l l' _ _).trans (add_le_add (add_le_add
          (mul_le_mul_left (show (u.2.1.1.length : ℝ≥0∞) ≤ q by simpa using len P u hu) _) le_rfl) le_rfl)).trans ?_
        simp only [mean_add _ (fun u : α × _ => _ + lesser _ _ _ _), mean_add _ _ fun u : α × _ => lesser _ _ _ _]
        rw [mean_add, mean_add]
        have first (P) := mul_le_mul_right (add_le_add (le_refl (max (l * (Nat.card inn.range : ℝ≥0∞)⁻¹) (l' * (Nat.card out.range : ℝ≥0∞)⁻¹)))
          (add_le_add (mul_le_mul_left (ex _ (.inl rfl) inn.range l (.inl rfl) P) (Nat.card inn.range : ℝ≥0∞)⁻¹)
            (mul_le_mul_left (ex _ (.inr rfl) out.range l' (.inr rfl) P) (Nat.card out.range : ℝ≥0∞)⁻¹))) q
        refine (add_le_add (add_le_add (mean_le _ fun P _ => le_of_eq_of_le ?_ (first P)) less) (mean_le _ fun P _ => (mean_add ..).trans_le
          (add_le_add (meet _ (.inl rfl) _ P) (meet _ (.inr rfl) _ P)))).trans ?_
        · simp only [mean_mul, mean_add, mean_const, mean_mul_const]
        have w : (card B : ℝ≥0∞)⁻¹ ≤ ((card B - q : ℕ) : ℝ≥0∞)⁻¹ := by gcongr; omega
        have c : 2 * (r * n).choose 2 ≤ r * n * (r * n) := by
          rw [Nat.choose_two_right]; exact (Nat.mul_div_le ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
        simp only [add_mul, mul_assoc _ (share _), share_mul]
        refine (add_le_add (add_le_add (mul_le_mul_right (add_le_add le_rfl (add_le_add (add_le_add le_rfl (mul_le_mul_right w _))
          (add_le_add le_rfl (mul_le_mul_right w _)))) _) le_rfl)
          (add_le_add (mul_le_mul' (Nat.cast_le.2 c) w) (mul_le_mul' (Nat.cast_le.2 c) w))).trans_eq ?_
        generalize ((card B - q : ℕ) : ℝ≥0∞)⁻¹ = x
        push_cast; ring
def adv (E : Env Q A) (P : Equiv.Perm B) (D : Prog (Q ⊕ C) (Two A R) Prop) : ℝ :=
  E.Pr (D.via fun | .inl c => call c | .inr c => sample (b.realLaw inn out P c)) -
    E.Pr (D.via fun | .inl c => call c | .inr c => sample (b.idealLaw c))
/-- From the two worlds to the advantage. -/
theorem bound_of (E : Env Q A) (D : Prog _ (Two (fun _ : Bool × B => B) (Two A R)) Prop) {ε : ℝ≥0∞} (top : ε ≠ ⊤)
    (gap : ∀ φ : Prop → ℝ≥0∞, (∀ a, φ a ≤ 1) → ∀ s ∈ E.start.support,
      mean (unif _) (fun P => Early.out (b.ideal E.answer P) D (([], []), s) φ) ≤
        mean (unif _) (fun P => Early.out (b.real inn out E.answer P) D s φ) + ε) :
    |ideally fun P => b.adv inn out E P (fixing P D)| ≤ ε.toReal := by
  have : Nonempty B := ⟨0⟩
  let x (φ : Prop → ℝ≥0∞) := mean E.start fun s => mean (unif _) fun P => Early.out (b.real inn out E.answer P) D s φ
  let y (φ : Prop → ℝ≥0∞) := mean E.start fun s => mean (unif _) fun P => Early.out (b.ideal E.answer P) D (([], []), s) φ
  refine le_of_eq_of_le (b := |(x ind).toReal - (y ind).toReal|) ?_ ?_
  · simp only [adv, ideally_sub, pr_eq_out]
    rw [ideally_toReal _ fun P => mean_le_one _ fun s => out_le_one .., ideally_toReal _ fun P => mean_le_one _ fun s =>
      out_le_one .., mean_comm, mean_comm (unif _)]
    congr 3 <;> refine mean_congr _ fun s _ => mean_congr _ fun P _ => ?_
    · rw [out_via, out_fixing]; congr 1; funext c t
      rcases c with z | c | _ <;> simp [beside, real, lawWith_call, lawWith_sample]
    · rw [out_via, out_fixing]
      refine abs (h := b.ideal E.answer P) Prod.snd (fun _ => True) (by simp) ?_ D _ (([], []), s) trivial
      rintro (z | c | _) t - ψ <;> simp [beside, ideal, idealLaw, lawWith_call, lawWith_sample]
  have g : ∀ φ : Prop → ℝ≥0∞, (∀ a, φ a ≤ 1) → (y φ).toReal ≤ (x φ).toReal + ε.toReal := fun φ hφ =>
    toReal_le_add (mean_ne_top _ fun s => mean_le_one _ fun P => mean_le_one _ fun r => hφ _) top
      ((mean_mono E.start (gap φ hφ)).trans_eq (mean_add_const ..))
  have co : ∀ x y : ℝ≥0∞, x + y = 1 → y.toReal = 1 - x.toReal := fun x y h => by
    have hx : x ≠ ⊤ := by rintro rfl; simp at h
    have hy : y ≠ ⊤ := by rintro rfl; simp at h
    rw [← ENNReal.toReal_one, ← h, ENNReal.toReal_add hx hy]; ring
  have g₂ := g (fun p => ind (¬ p)) fun _ => ind_le_one _
  rw [co (x ind) (x _) (by simp [x, Early.out, ← mean_add, ind_add_ind_not]),
    co (y ind) (y _) (by simp [y, Early.out, ← mean_add, ind_add_ind_not])] at g₂
  rw [abs_le]; constructor <;> linarith [g ind ind_le_one]
/-- The bound by loads, from a bound on the mean excess in the ideal world. -/
theorem load_bound (E : Env Q A) (D : Prog _ (Two (fun _ : Bool × B => B) (Two A R)) Prop) {q n r d : ℕ} (hr : ∀ c, card (ι c) ≤ r)
    (cq : Law.Calls Sum.isLeft D q) (cn : Law.Calls (· matches .inr (.inr _)) D n)
    (ex : ∀ s ∈ E.start.support, ∀ π, IsSide π → ∀ H L, 1 ≤ L → ∀ P, mean (lawWith (b.ideal E.answer P) D (([], []), s))
      (fun u => excess H L (u.2.1.2.flatten.map π)) ≤ (r * n).choose (L + 1) * share H ^ L + (d * (r * n) : ℕ) * share H)
    (l l' : ℕ) (hl : 1 ≤ l) (hl' : 1 ≤ l') (hq : q < card B) :
    |ideally fun P => b.adv inn out E P (fixing P D)| ≤ loadBound inn out q (r * n) d l l' := by
  have pos (H : AddSubgroup B) : (Nat.card H : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have q0 : ((card B - q : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt hq).ne')
  have sh (H : AddSubgroup B) := (share_ne H).2
  have t₁ (H : AddSubgroup B) (l : ℕ) := ENNReal.mul_ne_top (ENNReal.natCast_ne_top l) (pos H)
  have t₂ (H : AddSubgroup B) (l : ℕ) : (r * n).choose (l + 1) * share H ^ l * (Nat.card H : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (sh H))) (pos H)
  have u₁ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (max_ne_top (t₁ inn.range l) (t₁ out.range l'))
  have u₂ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.add_ne_top.2 ⟨t₂ inn.range l, t₂ out.range l'⟩)
  have u₃ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * (r * n) * (r * n + (d + 1) * q))) q0
  refine (b.bound_of inn out E D (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨u₁, u₂⟩, u₃⟩) fun φ hφ s hs =>
    b.gap_load _ inn out D hr hq cq cn φ hφ s fun π hπ H L e => ex s hs π hπ H L (by rcases e with rfl | rfl <;> assumption)).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨u₁, u₂⟩) u₃, ENNReal.toReal_add u₁ u₂, ENNReal.toReal_mul,
    ENNReal.toReal_max (t₁ _ _) (t₁ _ _), ENNReal.toReal_mul (a := q), ENNReal.toReal_add (t₂ _ _) (t₂ _ _)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, share, ENNReal.toReal_div, loadBound, crowd, Nat.cast_sub hq.le, div_eq_mul_inv]
  push_cast; rfl
end Batch
end Vrf.Transparency.Ideal
