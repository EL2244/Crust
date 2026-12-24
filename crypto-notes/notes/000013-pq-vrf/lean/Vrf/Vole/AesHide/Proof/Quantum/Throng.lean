import Vrf.Vole.AesHide.Proof.Quantum.Desk
import Vrf.Vole.AesHide.Proof.Meet
/-! # More than ν requests with one mark, and desks that forget their notes -/
noncomputable section
namespace Vrf.Vole.Moves
open Classical Common Nizk Qrom Function
open scoped ENNReal
variable {G Z St Pf A Ω X α : Type} {RG : G → Type} {V : Z → Type} {side : Table RG} {tab : Ω → Table V} {rep : A → Option Pf}
  {K : St → Ω → PMF (A × Ω)}

def requested : Ask G Z St Unit → Bool | .prove .. => true | _ => false
def ahead (ε : ℝ≥0∞) (ν r c : ℕ) : ℝ≥0∞ := r.choose (ν + 1 - c) * ε ^ (ν + 1 - c)
theorem ahead_step (ε : ℝ≥0∞) {ν c : ℕ} (r) (h : c ≤ ν) : ahead ε ν r c + ε * ahead ε ν r (c + 1) = ahead ε ν (r + 1) c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [ahead, show c + j + 1 - c = j + 1 by omega, show c + j + 1 - (c + 1) = j by omega, Nat.choose_succ_succ, Nat.cast_add]
  ring
theorem count_le (S : A → Prop) {ε : ℝ≥0∞} (ν : ℕ) (h : ∀ s u, mean (K s u) (fun r => ind (S r.1)) ≤ ε)
    (p : Asker RG V St Unit Pf α) {n : ℕ} (hn : Law.Calls requested p n) (t) :
    mean (lawWith (stand side tab rep K) p t) (fun r => ind (ν < r.2.1.countP (S ·.2))) ≤ ahead ε ν n (t.1.countP (S ·.2)) := by
  by_cases full : ν < t.1.countP (S ·.2)
  · exact (mean_le _ fun _ _ => ind_le_one _).trans (by simp [ahead, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt full)])
  induction p generalizing t n with
  | ret a => simp [lawWith, ind_neg full]
  | draw ω k ih => simp only [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b (hn b hb) t full
  | ask x k ih =>
    cases x with
    | prove s _ =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hn.1; simp [requested] at this; omega⟩
      simp only [lawWith, stand]
      rw [← ahead_step ε n (not_lt.1 full)]
      rcases t.1.find? _ with _ | y
      · simp only [Option.elim_none, mean_bind, mean_map]
        refine le_trans (mean_mono _ (g' := fun r : A × Ω => ahead ε ν n (t.1.countP (S ·.2)) +
          ahead ε ν n (t.1.countP (S ·.2) + 1) * ind (S r.1)) fun r _ => ?_) ?_
        · by_cases a : S r.1
          · rw [ind_pos a, mul_one]
            by_cases b : ν < t.1.countP (S ·.2) + 1
            · exact (mean_le _ fun _ _ => ind_le_one _).trans (le_add_left (by simp [ahead, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt b)]))
            · exact le_add_left ((ih _ (hn.2 _) _ (by simpa [a] using b)).trans_eq (by simp [a, requested]))
          · exact le_add_right ((ih _ (hn.2 _) _ (by simpa [a] using full)).trans_eq (by simp [a, requested]))
        · rw [mean_add, mean_const, mean_mul, mul_comm ε]
          exact add_le_add le_rfl (mul_le_mul_right (h ..) _)
      · simp only [Option.elim_some, PMF.pure_bind]; exact le_add_right (ih _ (hn.2 _) t full)
    | _ => simp only [lawWith, stand, PMF.pure_bind]; exact ih _ (hn.2 _) t full
theorem throng_le [Fintype X] (S : A → X → Prop) {ε : ℝ≥0∞} (ν : ℕ) (h : ∀ s u x, mean (K s u) (fun r => ind (S r.1 x)) ≤ ε)
    (p : Asker RG V St Unit Pf α) {n : ℕ} (hn : Law.Calls requested p n) (u) :
    mean (lawWith (stand side tab rep K) p ([], u)) (fun r => ind (∃ x, ν < r.2.1.countP (S ·.2 x))) ≤
      Fintype.card X * (n.choose (ν + 1) * ε ^ (ν + 1)) :=
  Cipher.mean_exists_le _ (fun x (r : α × List (St × A) × Ω) => ν < r.2.1.countP (S ·.2 x)) fun x =>
    count_le (S · x) ν (h · · x) p hn ([], u)
theorem forget (p : Asker RG V St Unit Pf α) (u) (φ : α → ℝ≥0∞) : mean (lawWith (stand side tab rep K) p ([], u)) (fun r => φ r.1) =
    mean (lawWith (stand side tab id fun s u => (K s u).map fun r => (rep r.1, r.2)) p ([], u)) fun r => φ r.1 := by
  refine Late.through (fun t : List (St × A) × Ω => (t.1.map (Prod.map id rep), t.2)) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun x t _ ψ => ?_) p (fun r => φ r.1) ([], u) trivial
  cases x with
  | prove s _ =>
    simp only [stand, List.find?_map, comp_def, Prod.map_fst, id]
    rcases t.1.find? _ with _ | y <;> simp [mean_map]
  | _ => simp [stand]
end Vrf.Vole.Moves
