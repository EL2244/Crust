import BraidConjugacy.Algorithms.Step
import BraidConjugacy.Braids.Cable

/-!
# Relaxing a simple loop until it is round

Look at the first letter of the loop, make the move that it asks for, and repeat until the loop is a run. The moves
spell a braid that takes a round loop to the given one. This is the counterpart of the paper's Proposition 18.2, and the
move resembles that of its Lemma B.1.

The loop may be exponentially long, and may be only a part of the loops that we hold. So the procedure is given a way to
read the first few letters of the loop after any braid.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {lo hi m n t N : ℕ} {read : Word → Word} {γ v : Word} {s x : F}

/-- `read γ` gives the first `m` letters of the loop `s` after the braid `γ` has been undone. -/
def Reads (lo hi m : ℕ) (read : Word → Word) (s : F) : Prop :=
  ∀ γ, OnStrands lo hi γ → read γ = ((braid γ)⁻¹ • s).toWord.take m

/-- Add one move to the braid `γ`, unless the loop has become a run. -/
def relaxStep (lo hi : ℕ) (read : Word → Word) (γ : Word) : Word :=
  let a := (read γ).headD (0, true)
  if a.1 < hi ∧ read γ ≠ run lo hi (gap a) a.2 then γ ++ move lo hi a else γ

/-- Make up to `t` moves. If the resulting run lies at the right end of the row, slide it to the left end. -/
def relax (lo hi t : ℕ) (read : Word → Word) : LoopCode :=
  let γ := (relaxStep lo hi read)^[t] []
  let k := (read γ).length
  if read γ = invRev (aroundWord lo (lo + k)) then (γ, read γ)
  else (γ ++ invRev (crossWord lo k (hi - lo - k)), aroundWord lo (lo + k))

/-- `v` is the round loop around the first few of the pegs `lo, …, hi - 1`, in either direction. -/
def IsStandard (lo hi : ℕ) (v : Word) : Prop :=
  ∃ k, lo < k ∧ k ≤ hi ∧ (v = aroundWord lo k ∨ v = invRev (aroundWord lo k))

theorem IsStandard.mk_eq (h : IsStandard lo hi v) : 0 < v.length ∧ lo + v.length ≤ hi ∧
    (mk v = around lo (lo + v.length) ∨ mk v = (around lo (lo + v.length))⁻¹) := by
  obtain ⟨k, h₁, h₂, eq⟩ := h
  have len : v.length = k - lo := by rcases eq with rfl | rfl <;> simp
  rw [show lo + v.length = k by omega]
  exact ⟨by omega, h₂, eq.imp (congrArg mk) (congrArg mk)⟩

variable (reads : Reads lo hi m read s) (hm : hi < m) (simple : Simple s) (mem : s ∈ Fr lo hi) (ne : s ≠ 1)
include reads hm simple mem ne

/-- Either the loop is a run and nothing happens, or one move is added and a simple lasso disappears. -/
theorem relaxStep_spec (hγ : OnStrands lo hi γ) (few : FewLassos lo hi N ((braid γ)⁻¹ • s)) :
    IsRun lo hi ((braid γ)⁻¹ • s).toWord ∧ relaxStep lo hi read γ = γ ∨
      OnStrands lo hi (relaxStep lo hi read γ) ∧ (relaxStep lo hi read γ).length ≤ γ.length + hi ∧
        ∃ N' < N, FewLassos lo hi N' ((braid (relaxStep lo hi read γ))⁻¹ • s) := by
  have mem' := smul_mem_Fr (inv_mem hγ.mem) mem
  obtain ⟨a, w, first⟩ := List.exists_cons_of_ne_nil (l := ((braid γ)⁻¹ • s).toWord)
    (by rwa [Ne, toWord_eq_nil_iff, inv_smul_eq_iff, smul_one])
  have ha := mem_Fr_iff.1 mem' a (by simp [first])
  have head : (read γ).headD (0, true) = a := by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [reads γ hγ, first]
    rfl
  simp only [relaxStep, head]
  by_cases isRun : IsRun lo hi ((braid γ)⁻¹ • s).toWord
  · refine .inl ⟨isRun, ite_eq_right fun h => h.2 ?_⟩
    rw [reads γ hγ, List.take_of_length_le (isRun.length_le.trans hm.le), first]
    exact (first ▸ isRun).of_cons.1
  · have moves : read γ ≠ run lo hi (gap a) a.2 := fun eq => isRun <| by
      have : IsRun lo hi (read γ) := ⟨gap a, a.2, ha.1.trans (le_gap a), (gap_le a).trans ha.2, eq⟩
      have len := this.length_le
      rw [reads γ hγ] at this len
      rwa [List.take_of_length_le (by rw [List.length_take] at len; omega)] at this
    rw [ite_eq_left ⟨ha.2, moves⟩]
    refine .inr ⟨onStrands_append.2 ⟨hγ, onStrands_move ha.1 ha.2⟩, by simpa using length_move_le ha.2, ?_⟩
    rw [braid_append, mul_inv_rev, mul_smul]
    exact few.move ((Braid.simple_smul _).2 simple) mem' first isRun

/-- The loop becomes a run after at most as many moves as it has simple lassos. -/
theorem iterate_relaxStep (hγ : OnStrands lo hi γ) (few : FewLassos lo hi N ((braid γ)⁻¹ • s)) (ht : N ≤ t) :
    ∃ γ', (relaxStep lo hi read)^[t] γ = γ' ∧ OnStrands lo hi γ' ∧ IsRun lo hi ((braid γ')⁻¹ • s).toWord ∧
      γ'.length ≤ γ.length + N * hi := by
  induction N using Nat.strong_induction_on generalizing γ t with
  | _ N ih =>
    rcases relaxStep_spec reads hm simple mem ne hγ few with ⟨isRun, fixed⟩ | ⟨hγ', len, N', lt, few'⟩
    · exact ⟨γ, Function.iterate_fixed fixed t, hγ, isRun, Nat.le_add_right ..⟩
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      obtain ⟨γ', eq, on, isRun, len'⟩ := ih N' lt (t := t) hγ' few' (by omega)
      have := Nat.mul_le_mul_right hi (Nat.succ_le_of_lt lt)
      exact ⟨γ', eq, on, isRun, by rw [Nat.succ_mul] at this; omega⟩

/-- **Relaxation finds a code for the loop,** with about one move for each simple lasso. -/
theorem relax_spec (ht : simpleLassos 1 s.toWord ≤ t) :
    loop (relax lo hi t read) = s ∧ OnStrands lo hi (relax lo hi t read).1 ∧ IsStandard lo hi (relax lo hi t read).2 ∧
      (relax lo hi t read).1.length ≤ (simpleLassos 1 s.toWord + hi) * hi := by
  have le : lo ≤ hi := by have := dir_of_mem_Fr mem; have := mt dir_eq_zero.1 ne; omega
  obtain ⟨γ, eq, hγ, isRun, len⟩ := iterate_relaxStep (γ := []) reads hm simple mem ne onStrands_nil
    ⟨s.toWord, [], ⟨hi, true, le, le_rfl, by simp [run, aroundWord]⟩,
      by rw [braid_nil, inv_one, one_smul, mk_toWord]; exact (mul_one s).symm, le_rfl⟩ ht
  have whole : read γ = ((braid γ)⁻¹ • s).toWord := by
    rw [reads γ hγ, List.take_of_length_le (isRun.length_le.trans hm.le)]
  have value : braid γ • mk (read γ) = s := by rw [whole, mk_toWord, smul_inv_smul]
  have pos : 0 < (read γ).length := List.length_pos_iff.2 fun h => ne (by rw [← value, h]; exact smul_one _)
  rw [← whole] at isRun
  simp only [relax, eq, Nat.add_mul]
  rw [List.length_nil, Nat.zero_add] at len
  obtain ⟨k, e, h₁, h₂, hv⟩ := isRun
  have size : (read γ).length = cond e (hi - k) (k - lo) := by rw [hv]; cases e <;> simp [run]
  split
  next standard =>
    exact ⟨value, hγ, ⟨_, by omega, by cases e <;> simp at size <;> omega, .inr standard⟩,
      len.trans (Nat.le_add_right ..)⟩
  next other =>
    cases e <;> simp only [Bool.cond_true, Bool.cond_false] at size
    · exact (other (by rw [size, Nat.add_sub_cancel' h₁, hv]; rfl)).elim
    -- The run goes around the pegs `k, …, hi - 1`. Cross these over the others.
    rw [size, show hi - lo - (hi - k) = k - lo by omega]
    have slide : braid (crossWord lo (hi - k) (k - lo)) • around k hi = around lo (lo + (hi - k)) := by
      have := smul_around_of_forall (β := braid (crossWord lo (hi - k) (k - lo))) (p := k) (q := lo) (k := hi - k)
        (c := 1) fun j hj => by simpa [Nat.add_sub_cancel' h₁] using (crossWord_smul lo (hi - k) (k - lo)).2 j hj
      simpa [Nat.add_sub_cancel' h₂] using this
    refine ⟨?_, onStrands_append.2 ⟨hγ, onStrands_invRev.2 (onStrands_crossWord.mono le_rfl (by omega))⟩,
      ⟨_, by omega, by omega, .inl rfl⟩, ?_⟩
    · rw [loop, braid_append, braid_invRev, mul_smul, ← around, ← slide, inv_smul_smul, ← value, hv]
      rfl
    · have : (crossWord lo (hi - k) (k - lo)).length = (k - lo) * (hi - k) := by
        simp [crossWord, passWord, List.length_flatMap]
      have le := Nat.mul_le_mul (show k - lo ≤ hi by omega) (Nat.sub_le hi k)
      simp only [List.length_append, invRev_length, this]
      omega

omit reads hm simple mem ne

/-- **Change of coordinates.** Every simple loop is the image of a round loop under a braid. -/
theorem Simple.exists_braid (simple : Simple x) (mem : x ∈ Fr lo hi) (ne : x ≠ 1) :
    ∃ β ∈ Br lo hi, ∃ k, lo < k ∧ k ≤ hi ∧ (x = β • around lo k ∨ x = (β • around lo k)⁻¹) := by
  obtain ⟨value, on, ⟨k, h₁, h₂, eq⟩, -⟩ := relax_spec (fun _ _ => rfl) hi.lt_succ_self simple mem ne le_rfl
  refine ⟨_, on.mem, k, h₁, h₂, eq.imp (fun eq => ?_) fun eq => ?_⟩ <;> refine value.symm.trans ?_ <;> rw [loop, eq]
  exacts [rfl, smul_inv' _ (around lo k)]

theorem IsLoop.exists_braid (h : IsLoop n x) :
    ∃ β ∈ Br 0 n, ∃ k, 0 < k ∧ k ≤ n ∧ (x = β • around 0 k ∨ x = (β • around 0 k)⁻¹) :=
  h.simple.exists_braid h.mem h.ne_one

/-- A simple loop winds once around each peg inside it, and there is at least one. -/
theorem IsLoop.wind_ne_zero (h : IsLoop n x) : wind x ≠ 0 := by
  obtain ⟨β, -, k, _, _, rfl | rfl⟩ := h.exists_braid <;> simp <;> omega

theorem IsLoop.abs_wind_le (h : IsLoop n x) : |wind x| ≤ n := by
  obtain ⟨β, -, k, _, _, rfl | rfl⟩ := h.exists_braid <;> simpa

end BraidConjugacy
