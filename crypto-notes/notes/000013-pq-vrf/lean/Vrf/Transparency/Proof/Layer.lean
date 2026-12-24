import Vrf.Transparency.Statement.ListProof
import Vrf.Transparency.Proof.Circuit
/-! Step 1 and the last claim: moving weights keeps a claim's truth. -/
noncomputable section
namespace Vrf.Transparency
open Classical Function Finset Vrf.Vole Vrf.Math.Sumcheck
theorem sum_getElem? {α M : Type} [AddCommMonoid M] (φ : α → M) : ∀ (l : List α) (N : ℕ), l.length ≤ N →
    ∑ i : Fin N, (l[i.val]?).elim 0 φ = (l.map φ).sum
  | [], _, _ => by simp
  | a :: l, N + 1, h => by
    rw [Fin.sum_univ_succ]; simp [sum_getElem? φ l N (by simpa using h)]
namespace Circuit
variable {R J W K : Type} [Fintype W] [Field K] (C : Circuit R J W)
def IsXor (n : W) : Prop := ∃ l, C.gate n = .xor l
def IsAnd (n : W) : Prop := ∃ a b, C.gate n = .and a b
/-- No gate deeper than `d`. -/
def Low (d : ℕ) (n : W) : Prop := C.IsXor n ∨ C.IsAnd n → C.depth n ≤ d
def Supp (d : ℕ) (w : W → K) : Prop := ∀ n, w n ≠ 0 → C.Low d n
omit [Fintype W] in
theorem expand_xor {d : ℕ} {n : W} {l : List W} (h : C.gate n = .xor l) (e : C.depth n = d) :
    (C.expand d n : W → K) = (l.map (C.expand d)).sum := by
  rw [expand]; split
  · rename_i l' h'; cases h.symm.trans h'; simp [e]
  · rename_i h'; exact absurd h (h' l)
omit [Fintype W] in
theorem expand_other {d : ℕ} {n : W} (h : ¬ (C.IsXor n ∧ C.depth n = d)) : (C.expand d n : W → K) = Pi.single n 1 := by
  rw [expand]; split
  · rename_i l h'; rw [if_neg fun e => h ⟨⟨l, h'⟩, e⟩]
  · rfl
theorem list_dot (f : W → W → K) (v : W → K) (l : List W) : (l.map f).sum ⬝ᵥ v = (l.map fun a => f a ⬝ᵥ v).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
variable (key : J → K) (row : R → K)
theorem expand_dot (d : ℕ) (n : W) : C.expand d n ⬝ᵥ C.val key row = C.val key row n := by
  induction n using C.induct with
  | step n hx _ =>
    by_cases h : C.IsXor n ∧ C.depth n = d
    · obtain ⟨⟨l, g⟩, e⟩ := h
      rw [C.expand_xor g e, list_dot, C.val_xor key row g, List.map_congr_left (hx l g)]
    · simp [C.expand_other h]
theorem pass_dot (d : ℕ) (w : W → K) : C.pass d w ⬝ᵥ C.val key row = w ⬝ᵥ C.val key row := by
  simp only [pass, sum_dotProduct, smul_dotProduct, expand_dot, smul_eq_mul]; rfl
omit [Fintype W] in
theorem expand_supp (d e : ℕ) (n m : W) (low : C.Low e n) (h : (C.expand d n : W → K) m ≠ 0) :
    C.Low e m ∧ ¬ (C.IsXor m ∧ C.depth m = d) := by
  induction n using C.induct with
  | step n hx _ =>
    by_cases x : C.IsXor n ∧ C.depth n = d
    · obtain ⟨⟨l, g⟩, x⟩ := x
      rw [C.expand_xor g x] at h
      have : ∃ a ∈ l, (C.expand d a : W → K) m ≠ 0 := by
        by_contra c; push Not at c
        apply h; rw [Pi.list_sum_apply]
        exact List.sum_eq_zero fun y hy => by
          simp only [List.map_map, List.mem_map] at hy; obtain ⟨a, ha, rfl⟩ := hy; exact c a ha
      obtain ⟨a, ha, h⟩ := this
      exact hx l g a ha (fun _ => (C.depth_xor n l g a ha).trans (low (.inl ⟨l, g⟩))) h
    · rw [C.expand_other x] at h
      obtain rfl : m = n := by by_contra c; exact h (Pi.single_eq_of_ne c _)
      exact ⟨low, x⟩
theorem pass_supp {d : ℕ} {w : W → K} (h : C.Supp d w) {m : W} (hm : C.pass d w m ≠ 0) :
    C.Low d m ∧ ¬ (C.IsXor m ∧ C.depth m = d) := by
  simp only [pass, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
  obtain ⟨n, _, hn⟩ := exists_ne_zero_of_sum_ne_zero hm
  exact C.expand_supp d d n m (h n (left_ne_zero_of_mul hn)) (right_ne_zero_of_mul hn)
theorem rest_supp {d : ℕ} {w : W → K} (h : C.Supp (d + 1) w) : C.Supp d (C.rest (d + 1) w) := fun m hm g => by
  unfold rest at hm
  split_ifs at hm with a
  · exact absurd rfl hm
  obtain ⟨low, x⟩ := C.pass_supp h hm
  have := low g
  by_contra c
  have e : C.depth m = d + 1 := by omega
  exact g.elim (fun g => x ⟨g, e⟩) fun g => a ((C.mem_ands _ _).2 ⟨g, e⟩)
theorem factors_supp (d : ℕ) (w : W → K) (i : ℕ) :
    C.Supp d (C.factors (d + 1) w i).1 ∧ C.Supp d (C.factors (d + 1) w i).2 := by
  unfold factors
  split
  · rename_i g hg
    have e := ((C.mem_ands _ _).1 (List.mem_of_getElem? hg)).2
    split
    · rename_i a b h
      have := C.depth_and g a b h
      constructor <;> intro m hm _
      · obtain rfl : m = a := by by_contra c; exact hm (Pi.single_eq_of_ne c _)
        omega
      · obtain rfl : m = b := by by_contra c; exact hm (Pi.single_eq_of_ne c _)
        omega
    · constructor <;> intro m hm <;> exact absurd rfl hm
  · constructor <;> intro m hm <;> exact absurd rfl hm
theorem factors_dot (d : ℕ) (w : W → K) (i : ℕ) :
    ((C.factors d w i).1 ⬝ᵥ C.val key row) * ((C.factors d w i).2 ⬝ᵥ C.val key row) =
      ((C.ands d)[i]?).elim 0 fun g => C.pass d w g * C.val key row g := by
  unfold factors
  split
  · rename_i g hg
    obtain ⟨a, b, h⟩ := ((C.mem_ands _ _).1 (List.mem_of_getElem? hg)).1
    simp [hg, h, C.val_and key row h, mul_assoc]
  · rename_i hg; simp [hg]
/-- Step 1 on one row. -/
theorem split_dot (d : ℕ) (w : W → K) {m : ℕ} (hm : (C.ands d).length ≤ 2 ^ m) :
    w ⬝ᵥ C.val key row = ∑ i : Fin m → Bool, ((C.factors d w (num i)).1 ⬝ᵥ C.val key row) *
      ((C.factors d w (num i)).2 ⬝ᵥ C.val key row) + C.rest d w ⬝ᵥ C.val key row := by
  simp only [factors_dot]
  rw [Equiv.sum_comp num fun i : Fin (2 ^ m) => ((C.ands d)[i.val]?).elim 0 fun g => C.pass d w g * C.val key row g,
    sum_getElem? _ _ _ hm, ← List.sum_toFinset _ (C.ands_nodup d), ← C.pass_dot key row d w, dotProduct, dotProduct,
    ← sum_filter_add_sum_filter_not univ (· ∈ C.ands d)]
  congr 1
  · exact sum_congr (by ext; simp) fun _ _ => rfl
  · rw [sum_filter]; exact sum_congr rfl fun n _ => by unfold rest; split_ifs <;> simp_all
variable {ι : Type} [Fintype ι] [DecidableEq ι] (rows : (ι → Bool) → R → K)
theorem dot_ext (w : W → K) (r : ι → K) : w ⬝ᵥ C.ext key rows r = mle (fun i => w ⬝ᵥ C.val key (rows i)) r := by
  simp only [dotProduct, mle_sum, mle_mul, ext]
omit [Fintype W] in
theorem ext_vertex (i : ι → Bool) : C.ext key rows (vertex i) = C.val key (rows i) := funext fun _ => mle_vertex _ _
theorem degEach_dot (w : W → K) : DegEach 1 fun r => w ⬝ᵥ C.ext key rows r := by
  simp only [dot_ext]; exact degEach_mle _
/-- At depth 0 the weights reach the inputs. -/
theorem pass_input {w : W → K} (h : C.Supp 0 w) (r : ι → K) :
    C.pass 0 w ⬝ᵥ C.input key rows r = w ⬝ᵥ C.ext key rows r := by
  rw [dot_ext]
  simp only [← C.pass_dot key _ 0 w]
  rw [← dot_ext]
  refine sum_congr rfl fun n _ => ?_
  by_cases z : C.pass 0 w n = 0
  · simp [z]
  obtain ⟨low, x⟩ := C.pass_supp h z
  congr 1
  unfold input ext
  cases g : C.gate n with
  | row j => simp only [C.val_row key _ g]
  | key j => simp only [C.val_key key _ g, mle_const]
  | one => simp only [C.val_one key _ g, mle_const]
  | xor l => exact absurd ⟨⟨l, g⟩, Nat.le_zero.1 (low (.inl ⟨l, g⟩))⟩ x
  | and a b => have := low (.inr ⟨a, b, g⟩); have := (C.depth_and n a b g).1; omega
end Circuit
end Vrf.Transparency
