import Vrf.Transparency.Proof.Near
import Vrf.Transparency.Proof.Binding
import Vrf.Transparency.Statement.Many
/-! # Batches of points under new keys

Each call draws points, and gets their values under a new key, or uniform values. A view whose points fall on new entries of the
permutation is at least as likely in the real world as in the ideal one, where all keys are drawn at the end. -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal

/-- A call `c` draws `t`, which fixes the point `pt c i t` for each index `i`, read in the direction `dir c i`. -/
structure Batch (B C T : Type) (ι R : C → Type) [AddCommGroup B] [Fintype B] where
  (law : C → PMF T) (dir : (c : C) → ι c → Bool) (pt : (c : C) → ι c → T → B) (wrap : (c : C) → T → (ι c → B) → R c)
  flat : ∀ c i x (H : AddSubgroup B), mean (law c) (fun t => ind (pt c i t - x ∈ H)) ≤ (Nat.card H : ℕ) / card B
  apart : ∀ c i j (H : AddSubgroup B), i ≠ j → mean (law c) (fun t => ind (pt c i t - pt c j t ∈ H)) ≤ (Nat.card H : ℕ) / card B

variable {B K Q C T α σ : Type} {A : Q → Type} {ι R : C → Type} [Fintype B] [AddCommGroup B]
theorem mean_class (H : AddSubgroup B) (c : B) : mean (unif B) (fun a => ind (a - c ∈ H)) ≤ (Nat.card H : ℕ) / card B := by
  have : Nonempty B := ⟨0⟩
  rw [← mean_unif_equiv (Equiv.addRight c)]
  simpa using mean_unif_set (H : Set B) (Nat.card H) (Set.Finite.cast_ncard_eq (Set.toFinite _)).ge
theorem mean_coord {J : Type} [Fintype J] [DecidableEq J] (H : AddSubgroup B) (i : J) (f : (J → B) → B) (hf : ∀ v x, f (Function.update v i x) = f v) :
    mean (unif (J → B)) (fun v => ind (v i - f v ∈ H)) ≤ (Nat.card H : ℕ) / card B := by
  have : Nonempty B := ⟨0⟩
  rw [Vrf.Ideal.mean_table_update i, mean_comm]
  exact mean_le _ fun v _ => by simpa [hf] using mean_class H (f v)

namespace Batch
variable [AddCommGroup K] [Fintype K] [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)] (b : Batch B C T ι R) (inn out : K →+ B) (h : Host A σ)
local notation "Rep" => Two (fun _ : Bool × B => B) (Two A R)
def realLaw (P : Equiv.Perm B) (c : C) : PMF (R c) :=
  (unif K).bind fun k => (b.law c).map fun t => b.wrap c t fun i => both (keyed inn out P k) (b.dir c i, b.pt c i t)
def idealLaw (c : C) : PMF (R c) := (b.law c).bind fun t => (unif (ι c → B)).map (b.wrap c t)
def real (P : Equiv.Perm B) : Host Rep σ
  | .inl z, s => .pure (both P z, s)
  | .inr (.inl c), s => h c s
  | .inr (.inr c), s => (b.realLaw inn out P c).map (·, s)
def rows (c : C) (t : T) (v : ι c → B) : List (B × B) := Finset.univ.toList.map fun i => entry (b.dir c i, b.pt c i t) (v i)
/-- The ideal world, with the entries that were read and the groups of pairs that were given. -/
def ideal (P : Equiv.Perm B) : Host Rep ((List (B × B) × List (List (B × B))) × σ)
  | .inl z, s => .pure (both P z, (entry z (both P z) :: s.1.1, s.1.2), s.2)
  | .inr (.inl c), s => (h c s.2).map fun r => (r.1, s.1, r.2)
  | .inr (.inr c), s => (b.law c).bind fun t => (unif (ι c → B)).map fun v => (b.wrap c t v, (s.1.1, b.rows c t v :: s.1.2), s.2)
def Good (L p : List (B × B)) : Prop := p.Pairwise Apart ∧ ∀ w ∈ p, ∀ e ∈ L, Apart e w

omit [AddCommGroup B] in
theorem good_weight (L p : List (B × B)) (g : Good L p) : weight L ≤ card B ^ p.length * weight (p ++ L) := by
  induction p with
  | nil => simp
  | cons w p ih =>
    refine (ih ⟨g.1.of_cons, fun w hw => g.2 w (.tail _ hw)⟩).trans ?_
    rw [List.length_cons, pow_succ, mul_assoc]; gcongr
    refine le_weight fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · simpa [Apart, eq_comm] using List.rel_of_pairwise_cons g.1 ha
    · exact g.2 w (.head _) a ha
omit [Fintype K] in
theorem part_rows (k : K) (c : C) (t : T) (L : List (B × B)) (F : (ι c → B) → Equiv.Perm B → ℝ≥0∞) :
    part L (fun P => F (fun i => both (keyed inn out P k) (b.dir c i, b.pt c i t)) P) =
      ∑ v, part ((b.rows c t v).map (point inn out k) ++ L) (F v) := by
  have e : ∀ v P, Fits ((b.rows c t v).map (point inn out k) ++ L) P ↔
      Fits L P ∧ (fun i => both (keyed inn out P k) (b.dir c i, b.pt c i t)) = v := fun v P => by
    simp only [Fits, rows, List.map_map, List.forall_mem_append, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_imp_iff, funext_iff, Function.comp]
    refine and_comm.trans (and_congr_right fun _ => forall_congr' fun i => ?_)
    cases b.dir c i <;> simp [entry, point, both, Equiv.symm_apply_eq, eq_sub_iff_add_eq, eq_comm (a := b.pt c i t)]
  simp only [part, ← mean_sum, e]
  refine mean_congr _ fun P _ => ?_
  rw [Finset.sum_eq_single (fun i => both (keyed inn out P k) (b.dir c i, b.pt c i t)) (fun v _ h => by simp [h.symm]) (by simp)]
  simp
theorem ideal_le_real (φ : α → ℝ≥0∞) (D : Prog _ Rep α) : ∀ L W s,
    part L (fun P => mean (lawWith (b.ideal h P) D ((L, W), s)) fun r =>
      mean (spread (point inn out) r.2.1.2) fun p => φ r.1 * ind (Good r.2.1.1 p)) ≤
    mean (spread (point inn out) W) fun p => card B ^ p.length * part (p ++ L) fun P => Early.out (b.real inn out h P) D s φ := by
  have : Nonempty B := ⟨0⟩
  induction D with
  | ret a =>
    intro L W s
    simp only [lawWith, mean_pure, out_ret]; rw [part_const, ← mean_mul_const]
    refine mean_mono _ fun p _ => ?_
    rw [part_const _ (φ a), mul_left_comm, mul_assoc]
    refine mul_le_mul_right ?_ _
    by_cases g : Good L p
    · simpa [g] using good_weight L p g
    · simp [g]
  | draw l k ih =>
    intro L W s; simp only [lawWith, mean_bind, out_draw, part_mean, ← mean_mul]; rw [mean_comm]
    exact mean_mono _ fun b _ => ih b L W s
  | ask x κ ih =>
    intro L W s
    rcases x with z | c | c <;>
      simp only [lawWith, mean_bind, out_ask, ideal, real, realLaw, mean_pure, mean_map, part_mean, ← mean_mul]
    · rw [part_read L z fun v P => mean (lawWith (b.ideal h P) (κ v) ((entry z v :: L, W), s)) _]
      simp only [fun p => part_read (p ++ L) z fun v P => Early.out (b.real inn out h P) (κ v) s φ, Finset.mul_sum, mean_sum]
      exact Finset.sum_le_sum fun v _ => (ih v _ W s).trans_eq (mean_congr _ fun p _ =>
        congrArg _ (part_congr (fun _ => List.perm_middle.mem_iff) _))
    · rw [mean_comm]; exact mean_mono _ fun r _ => ih r.1 L W r.2
    · refine (mean_mono _ fun t _ => mean_mono _ fun v _ => ih _ L _ s).trans_eq ?_
      simp only [spread, mean_bind, mean_map]
      simp only [mean_comm _ (spread (point inn out) W)]; simp only [mean_comm _ (unif K)]
      refine mean_congr _ fun k _ => mean_congr _ fun p _ => mean_congr _ fun t _ => ?_
      rw [part_rows b inn out k c t _ fun v P => Early.out (b.real inn out h P) (κ (b.wrap c t v)) s φ]
      simp only [List.length_append, List.length_map, rows, Finset.length_toList, Finset.card_univ, List.append_assoc]
      rw [mean_mul, mean_unif, pow_add, mul_comm (_ ^ _), mul_assoc, card_fun, Nat.cast_pow,
        ENNReal.mul_div_cancel (by simp) (by simp)]

/-- The expected number of pairs in one class, on the side `π`. -/
theorem pairs_le (π : B × B → B) (hπ : π = Prod.fst ∨ π = Prod.snd) (H : AddSubgroup B) {r : ℕ} (hr : ∀ c, card (ι c) ≤ r)
    (P : Equiv.Perm B) (D : Prog _ Rep α) : ∀ m t, Law.Calls (· matches .inr (.inr _)) D m →
    mean (lawWith (b.ideal h P) D t) (fun u => pairs H (u.2.1.2.flatten.map π)) ≤ pairs H (t.1.2.flatten.map π) +
      (r * m * t.1.2.flatten.length + (r * m).choose 2 : ℕ) * ((Nat.card H : ℕ) / card B) := by
  have : Nonempty B := ⟨0⟩
  induction D with
  | ret a => intro m t _; simp [lawWith]
  | draw l k ih => intro m t c; simp only [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b m t (c b hb)
  | ask x κ ih =>
    intro m t cm
    rcases x with z | x | c <;> simp only [lawWith, mean_bind, ideal, mean_pure, mean_map]
    · exact ih _ m _ (cm.2 _)
    · exact mean_le _ fun r _ => ih _ m _ (cm.2 _)
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel cm.1).symm⟩
    refine (mean_mono _ fun w _ => mean_mono _ fun v _ => ih _ m _ (cm.2 _)).trans ?_
    let g (i : ι c) (x : T × (ι c → B)) := π (entry (b.dir c i, b.pt c i x.1) (x.2 i))
    have hg : ∀ i, (g i = fun x => b.pt c i x.1) ∨ g i = fun x => x.2 i := fun i => by
      rcases hπ with rfl | rfl <;> cases e : b.dir c i <;> simp [g, entry, e]
    have sy : ∀ x y : B, x - y ∈ H ↔ y - x ∈ H := fun x y => by rw [← neg_sub, neg_mem_iff]
    have key := pairs_step H ((b.law c).bind fun t => (unif (ι c → B)).map (t, ·)) (t.1.2.flatten.map π)
      (ρ := (Nat.card H : ℕ) / card B) (Finset.univ.toList.map g) (by
        simp only [List.mem_map, forall_exists_index, and_imp, mean_bind, mean_map]
        rintro _ i - rfl x
        rcases hg i with e | e <;> simp only [e, mean_const]
        · exact b.flat ..
        · exact mean_coord H i (fun _ => x) fun _ _ => rfl) (by
        rw [List.pairwise_map]
        refine (Finset.nodup_toList _).imp fun {i j} ne => ?_
        rcases hg i with e | e <;> rcases hg j with e' | e' <;> simp only [e, e', mean_const, mean_bind, mean_map]
        · exact b.apart _ _ _ _ ne
        · exact mean_le _ fun t _ => by simp only [sy (b.pt ..)]; exact mean_coord H j (fun _ => _) fun _ _ => rfl
        · exact mean_le _ fun t _ => mean_coord H i (fun _ => _) fun _ _ => rfl
        · exact mean_coord H i (· j) fun _ _ => Function.update_of_ne ne.symm ..)
    simp only [mean_bind, mean_map, List.map_map, List.length_map, Finset.length_toList, Finset.card_univ] at key
    simp only [List.flatten_cons, List.map_append, List.length_append, rows, List.map_map, List.length_map, Finset.length_toList,
      Finset.card_univ, mean_add_const]
    refine (add_le_add key le_rfl).trans ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add]
    refine add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 ?_) _)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hr c)
    generalize card (ι c) = n; generalize t.1.2.flatten.length = l
    have e : ∀ x y : ℕ, (x + y).choose 2 = x.choose 2 + y.choose 2 + x * y := fun x y => by
      induction y with
      | zero => simp
      | succ y ih => rw [← add_assoc, Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' y 1, ih]; simp; ring
    rw [mul_add_one, e, e n d]; nlinarith [Nat.zero_le (d * l), Nat.zero_le ((n + d) * m * d), Nat.zero_le (d.choose 2), Nat.zero_le (n * d)]
end Batch
end Vrf.Transparency.Ideal
