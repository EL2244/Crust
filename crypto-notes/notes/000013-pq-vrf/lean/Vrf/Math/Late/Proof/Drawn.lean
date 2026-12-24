import Vrf.Math.Late.Proof.Planted
import Vrf.Math.Late.Proof.Overwrite
/-! # Prefixes on a tape, and the table that holds fresh values under them -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
open Vrf.Math (fixed_pure fixed_seq fixed_call fixed_sample)
attribute [-instance] instDecidableEqSum
variable {G Z St P K A D α : Type} {RG : G → Type} {V : Z → Type}
namespace Drawn
/-- A prefix for each request, and a table for each prefix. -/
abbrev Cell (V : Z → Type) (D : Type) (n : ℕ) : Fin n ⊕ D → Type := Two (fun _ => D) fun _ => Table V
variable [Fintype Z] [Fintype D] [Nonempty D] (ν : (z : Z) → PMF (V z)) (n : ℕ)
def cells : (c : Fin n ⊕ D) → PMF (Cell V D n c) | .inl _ => unif D | .inr _ => pi ν
/-- The prefix of request number m. -/
def next (V : Z → Type) (m : ℕ) : Prog (Fin n ⊕ D) (Cell V D n) D :=
  if h : m < n then call (R := Cell V D n) (.inl ⟨m, h⟩) else sample (unif D)
def opened (m : ℕ) (y : D) (T : Over (Cell V D n)) : Over (Cell V D n) := if h : m < n then update T (.inl ⟨m, h⟩) (some y) else T
variable {n}
theorem next_law {m : ℕ} {T : Over (Cell V D n)} (h : ∀ i : Fin n, m ≤ i → T (.inl i) = none) (f : D → Prog _ (Cell V D n) α) :
    lawWith (rand (cells ν n)) (next n V m >>= f) T = (unif D).bind fun y => lawWith (rand (cells ν n)) (f y) (opened n m y T) := by
  unfold next opened; split_ifs with lt
  · have := take_law (cells ν n) (used := False) (k := .inl ⟨m, lt⟩) (fun _ => h _ le_rfl) f
    simpa only [take, if_false, cells] using this
  · rfl
omit [Fintype Z] [Fintype D] [Nonempty D] in
theorem opened_inr (m y) (T : Over (Cell V D n)) (y') : opened n m y T (.inr y') = T (.inr y') := by
  unfold opened; split_ifs
  exacts [update_of_ne (by simp) .., rfl]
omit [Fintype Z] [Fintype D] [Nonempty D] in
theorem opened_inl (m y) (T : Over (Cell V D n)) (i : Fin n) : opened n m y T (.inl i) = if i = m then some y else T (.inl i) := by
  unfold opened; split_ifs with lt e e
  · subst e; exact update_self ..
  · exact update_of_ne (by simpa [Fin.ext_iff] using e) ..
  · exact (lt (e ▸ i.2)).elim
  · rfl
/-- The kernel on a tape of prefixes. -/
def onTape (ys : Fin n → D) (f : D → PMF A) (m : ℕ) : PMF A := (if h : m < n then .pure (ys ⟨m, h⟩) else unif D).bind f
omit [Fintype Z] in
theorem fixed_next (c : Table (Cell V D n)) (m : ℕ) (f : D → Prog _ (Cell V D n) α) :
    fixed c (next n V m >>= f) = onTape (fun i => c (.inl i)) (fun y => fixed c (f y)) m := by
  rw [fixed_seq]; unfold next onTape; split_ifs
  exacts [rfl, by rw [fixed_sample]]
theorem tape_eq (side : Table RG) (once : Prop) (g : Table V) (f : St → D → PMF (Out V P K)) (p : Asker RG V St Unit P α) (φ) :
    mean (pi (cells (D := D) ν n)) (fun c => mean (lawWith (counter side once (·.reply) (view · g)
      fun s l => onTape (fun i => c (.inl i)) (f s) l.length) p []) φ) =
      mean (lawWith (desk side once g fun s => (unif D).bind (f s)) p []) φ := by
  rw [desk_eq, ← tape_fresh (cells ν n) (sv := fun s l => next n V l.length >>= fun y => sample (f s y))
    (Inv := fun l T => ∀ i : Fin n, l.length ≤ i → T (.inl i) = none) (fun _ _ => rfl) (fun s l T _ i r hr j hj => ?_)
    fun s l T _ i ψ => ?_]
  · simp only [fixed_next, fixed_sample]
  · rw [next_law ν i] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [List.length_cons] at hj
    rw [(mem_lawWith_sample.1 hr).2, opened_inl, if_neg (by omega), i j (by omega)]
  · simp only [next_law ν i, mean_bind, mean_lawWith_sample]

variable (pre : Z → Option D)
/-- The table with new values under the prefixes in S that the tape holds. -/
def newOn (S : D → Prop) (c : Table (Cell V D n)) (g : Table V) : Table V := fun z =>
  (pre z).elim (g z) fun y => if S y ∧ ∃ i, c (.inl i) = y then c (.inr y) z else g z
theorem law_on (S : Finset D) (F : (Fin n → D) → Table V → ℝ≥0∞) :
    mean (pi ν) (fun g => mean (pi (cells (D := D) ν n)) fun c => F (fun i => c (.inl i)) (newOn pre (· ∈ S) c g)) =
      mean (pi ν) fun g => mean (pi (cells (D := D) ν n)) fun c => F (fun i => c (.inl i)) g := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have this (c : Table (Cell V D n)) (g) : newOn pre (fun _ => False) c g = g :=
      funext fun z => by unfold newOn; cases pre z <;> simp
    simp [this]
  | insert y S hy ih =>
    let F' (B : Table V) (ys : Fin n → D) (g : Table V) := F ys (patch (fun z => pre z = some y ∧ ∃ i, ys i = y) B g)
    have step (B c g) : F (fun i => update c (.inr y) B (.inl i)) (newOn pre (· ∈ insert y S) (update c (.inr y) B) g) =
        F' B (fun i => c (.inl i)) (newOn pre (· ∈ S) c g) := by
      simp only [F', update_of_ne (Sum.inl_ne_inr)]
      congr 1; funext z
      unfold newOn patch
      cases h : pre z with
      | none => simp [h]
      | some y' =>
        by_cases e : y' = y
        · subst e; simp [hy, h]
        · simp [e, h]
    calc _ = mean (pi ν) fun B => mean (pi ν) fun g => mean (pi (cells (D := D) ν n)) fun c => F' B (fun i => c (.inl i)) g := by
          simp only [← ih, ← step]
          exact (congrArg _ (funext fun g => Tape.pi_update (cells ν n) (.inr y) _)).trans (mean_comm ..)
      _ = _ := by
          rw [mean_comm]
          simp only [mean_comm (pi ν) (pi (cells (D := D) ν n))]
          exact congrArg _ (funext fun c => mean_patch ν _ _)
theorem one_of (k : Option D) : mean (unif D) (fun y => ind (y ∈ k)) ≤ .ofReal (1 / Fintype.card D) := by
  cases k with
  | none => simp [ind]
  | some k =>
    simp only [Option.mem_def, Option.some.injEq, eq_comm (a := k), mean_ind_eq, unif_apply]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
theorem on_tape (y : D) : mean (pi (cells (D := D) ν n)) (fun c => ind (∃ i, c (.inl i) = y)) ≤ .ofReal (n / Fintype.card D) := by
  refine (mean_ind_mono _ fun c _ ⟨i, e⟩ => ⟨i, Finset.mem_univ i, e⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (1 / Fintype.card D)) fun i _ => ?_).trans_eq ?_
  · rw [Tape.pi_update _ (.inl i)]
    simpa [eq_comm, cells] using one_of (some y)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
end Drawn
end Vrf.Late
