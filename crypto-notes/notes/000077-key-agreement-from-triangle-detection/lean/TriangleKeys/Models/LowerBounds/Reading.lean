import TriangleKeys.Cost.Writing
import TriangleKeys.Definitions.Problems
import Shared.Complexity.WordRAM.Basic
import Shared.Probability.Basic

/-!
# An algorithm must read its input

Once its coins are fixed, an algorithm of cost `t` looks at no more than `2 t` bits of the input, apart from those that
a circuit copies to its output. So it cannot notice each of many changes that are made in different places. This is the
usual lower bound by block sensitivity.
-/

noncomputable section
namespace TriangleKeys.LowerBounds
open Complexity Filter Finset

section
variable {X Y : Type} [Written X] [Written Y]

/-- On each input, any `k` bits of the result of `g` are determined by `t + k` bits of the input. -/
def ReadsAtMost (t : ℕ) (g : X → List F2) : Prop :=
  ∀ x (K : Finset ℕ), ∃ R : Finset ℕ, #R ≤ t + #K ∧
    ∀ x', (∀ k ∈ R, bit x' k = bit x k) → ∀ k ∈ K, (g x').getD k 0 = (g x).getD k 0

theorem ReadsAtMost.mono {t t' : ℕ} {g : X → List F2} (h : ReadsAtMost t g) (le : t ≤ t') : ReadsAtMost t' g :=
  fun x K => (h x K).imp fun _ => And.imp_left (·.trans (Nat.add_le_add_right le _))

/-! ## Circuits -/

/-- The gates see only the inputs to which they are wired. -/
private theorem value_congr {ι κ : Type} {s : ℕ} (C : Gates ι κ s) {x x' : ι → F2}
    (same : ∀ g i, C.left g = .inl i ∨ C.right g = .inl i → x' i = x i) (g : Fin s) : C.value x' g = C.value x g := by
  have earlier : (fun g' => if g' < g then C.value x' g' else 0) = fun g' => if g' < g then C.value x g' else 0 :=
    funext fun g' => ite_congr rfl (fun _ => value_congr C same g') fun _ => rfl
  rw [Gates.value, Gates.value]
  simp only [earlier]
  congr 1
  · rcases wire : C.left g with i | _
    exacts [same g i (.inl wire), rfl]
  · rcases wire : C.right g with i | _
    exacts [same g i (.inr wire), rfl]
termination_by g

theorem readsAtMost_gates {c s : ℕ} (C : Gates (Fin (length X) ⊕ Fin c) (Fin (length Y)) s) (coins : Str c) :
    ReadsAtMost (2 * s) fun x : X => List.ofFn (C.run (Sum.elim (fun k => bit x k) coins)) := fun x K => by
  let place : (Fin (length X) ⊕ Fin c) ⊕ F2 ⊕ Fin s → ℕ := Sum.elim (Sum.elim Fin.val 0) 0
  refine ⟨(univ : Finset (Fin s ⊕ Fin s)).image (place ∘ Sum.elim C.left C.right) ∪
    K.image fun k => if lt : k < length Y then place (C.out ⟨k, lt⟩) else 0,
    (card_union_le ..).trans (add_le_add (card_image_le.trans (by simp [two_mul])) card_image_le), fun x' same k mem => ?_⟩
  have input (i) (same : bit x' (place (.inl i)) = bit x (place (.inl i))) :
      Sum.elim (fun k : Fin (length X) => bit x' k) coins i = Sum.elim (fun k : Fin (length X) => bit x k) coins i := by
    rcases i with _ | _
    exacts [same, rfl]
  have gates := funext <| value_congr C fun g i wired => input i <| same _ <| mem_union_left _ <| mem_image.2 <|
    wired.elim (fun wire => ⟨.inl g, mem_univ _, congrArg place wire⟩) fun wire => ⟨.inr g, mem_univ _, congrArg place wire⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Gates.run, gates]
  split_ifs with lt
  · rcases wire : C.out ⟨k, lt⟩ with i | _
    exacts [input i (same _ (mem_union_right _ (mem_image.2 ⟨k, mem, by rw [dite_eq_left lt, wire]⟩))), rfl]
  · rfl

/-! ## Programs -/

open WordRAM

/-- A step reads at most one word of the input. -/
private theorem next_congr {w : ℕ} (p : Program) (c : Config w) :
    ∃ k, ∀ x x' : List ℕ, x'.length = x.length → x'.getD k 0 = x.getD k 0 → p.next x' c = p.next x c := by
  unfold Program.next
  rcases p[c.pc]? with _ | i
  · exact ⟨0, fun _ _ _ _ => rfl⟩
  cases i
  case input d a => exact ⟨(c.reg a).toNat, fun _ _ _ same => by simp only [Instr.exec, same]⟩
  all_goals exact ⟨0, fun _ _ same _ => by simp only [Instr.exec, same]⟩

private theorem run_congr (p : Program) (w : ℕ) (x r : List ℕ) (t : ℕ) : ∃ R : Finset ℕ, #R ≤ t ∧
    ∀ x' : List ℕ, x'.length = x.length → (∀ k ∈ R, x'.getD k 0 = x.getD k 0) → p.run w x' r t = p.run w x r t := by
  induction t with
  | zero => exact ⟨∅, le_rfl, fun _ _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨R, few, before⟩ := ih
    obtain ⟨k, step⟩ := next_congr p (p.run w x r t)
    refine ⟨insert k R, (card_insert_le ..).trans (Nat.succ_le_succ few), fun x' long same => ?_⟩
    rw [forall_mem_insert] at same
    rw [Program.run_succ, Program.run_succ, before x' long same.2, step x x' long same.1]

/-- All inputs of one size give the same length of words. -/
private theorem scale_words (n : ℕ) (x : X) : scale (n :: words x) = max n (length X + 1) := by
  rw [scale, words, List.length_cons, List.length_map, length_write, List.foldr_cons]
  congr 1
  induction write x with
  | nil => rfl
  | cons b l ih =>
    have := b.val_lt
    rw [List.map_cons, List.foldr_cons, ih]
    omega

theorem readsAtMost_run (p : Program) (w n : ℕ) (r : List ℕ) (t : ℕ) :
    ReadsAtMost t fun x : X => (p.run w (n :: words x) r t).output.map Nat.cast := fun x K => by
  obtain ⟨R, few, run⟩ := run_congr p w (n :: words x) r t
  refine ⟨R.image (· - 1), (card_image_le.trans few).trans (Nat.le_add_right ..), fun x' same _ _ => ?_⟩
  have agree : ∀ k ∈ R, (n :: words x').getD k 0 = (n :: words x).getD k 0
    | 0, _ => rfl
    | k + 1, mem => by simp only [List.getD_cons_succ, getD_words, same k (mem_image_of_mem (· - 1) mem)]
  simp only [run (n :: words x') (by simp [words]) agree]

/-! ## Many changes that matter -/

/-- Some input can be changed in `N` ways, no two of which touch the same bit, and each change shows in one of `k` fixed
bits of the answer. -/
def Sensitive (f : X → Y) (N k : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (x : X) (changed : J → X) (K : Finset ℕ), Fintype.card J = N ∧ #K ≤ k ∧
    (∀ i j j', bit (changed j) i ≠ bit x i → bit (changed j') i ≠ bit x i → j = j') ∧
    ∀ j, ∃ i ∈ K, bit (f (changed j)) i ≠ bit (f x) i

/-- Each change is noticed with probability at least 1/3, and no choice of the coins notices more than `t + k` of them. -/
theorem Sensitive.le {f : X → Y} {N k t : ℕ} (h : Sensitive f N k) {A : X → Law Y} (solves : Solves A f)
    {G : Law (X → List F2)} (reads : ∀ g ∈ G.support, ReadsAtMost t g) (runs : ∀ x, G.map (· x) = (A x).map write) :
    N ≤ 3 * (t + k) := by
  classical
  obtain ⟨J, _, x, changed, K, rfl, few, apart, shows⟩ := h
  let Notices (j : J) (g : X → List F2) := ∃ i ∈ K, (g (changed j)).getD i 0 ≠ (g x).getD i 0
  have right (x : X) : 2 / 3 ≤ G.pr (· x = write (f x)) :=
    ((solves x).trans ((A x).pr_mono fun _ => congrArg write)).trans_eq (congrArg (·.pr (· = write (f x))) (runs x).symm)
  have likely (j : J) : 1 / 3 ≤ G.pr (Notices j) := by
    have both : (G.pr fun g => g (changed j) = write (f (changed j)) ∧ g x = write (f x)) ≤ G.pr (Notices j) :=
      G.pr_mono fun g eq => by simpa only [Notices, eq.1, eq.2, bit] using shows j
    linarith [G.le_pr_and (· (changed j) = write (f (changed j))) (· x = write (f x)), right x, right (changed j)]
  have rare (g) (mem : g ∈ G.support) : #{j | Notices j g} ≤ t + k := by
    obtain ⟨R, small, determined⟩ := reads g mem x K
    have read : ∀ j, Notices j g → ∃ i ∈ R, bit (changed j) i ≠ bit x i := fun j ⟨i, mem, differs⟩ => by
      by_contra! same
      exact differs (determined _ same i mem)
    exact (card_le_card_of_forall_subsingleton _ (fun j hj => read j (mem_filter.1 hj).2)
      fun i _ j hj j' hj' => apart i j j' hj.2 hj'.2).trans (by omega)
  have total : (Fintype.card J : ℝ) / 3 ≤ (t + k : ℕ) := calc
    _ = ∑ _ : J, (1 / 3 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ j, G.pr (Notices j) := sum_le_sum fun j _ => likely j
    _ = G.ex fun g => #{j | Notices j g} := (G.ex_card_filter univ Notices).symm
    _ ≤ _ := G.ex_le_const_support fun g mem => Nat.cast_le.2 (rare g mem)
  exact_mod_cast (div_le_iff₀' three_pos).1 total

end

variable {m : Model} {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {T : ℕ → ℝ} {A : ∀ n, X n → Law (Y n)}

/-- In every model, an algorithm is a random choice of a function that reads few bits. -/
theorem reads_of_hasCost (h : HasCost m T A) : ∀ᶠ n in atTop, ∃ G : Law (X n → List F2),
    (∀ g ∈ G.support, ReadsAtMost (2 * ⌊T n⌋₊) g) ∧ ∀ x, G.map (· x) = (A n x).map write := by
  cases m with
  | circuits explicit =>
    obtain ⟨C, -, computes⟩ := h
    filter_upwards [computes] with n ⟨size, output⟩
    refine ⟨law fun (coins : Str (C n).1) x => List.ofFn ((C n).2.2.run (Sum.elim (fun k => bit x k) coins)),
      fun g mem => ?_, output⟩
    obtain ⟨coins, -, rfl⟩ := Law.mem_support_map.1 mem
    exact (readsAtMost_gates _ coins).mono (Nat.mul_le_mul_left 2 ((Nat.le_add_left ..).trans (Nat.le_floor size)))
  | programs =>
    obtain ⟨M, computes⟩ := h
    filter_upwards [computes] with n output
    obtain ⟨w, word⟩ : ∃ w, ∀ x : X n, M.wordLength (n :: words x) = w :=
      ⟨_, fun x => by rw [WordRAM.Machine.wordLength, scale_words]⟩
    refine ⟨law fun (r : Fin ⌊T n⌋₊ → Fin (2 ^ w)) x =>
      (M.program.run w (n :: words x) (List.ofFn fun i => (r i).val) ⌊T n⌋₊).output.map Nat.cast,
      fun g mem => ?_, fun x => ?_⟩
    · obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 mem
      exact (readsAtMost_run _ w n _ _).mono (Nat.le_mul_of_pos_left _ two_pos)
    · refine (congrArg (Law.map · (List.map (Nat.cast : ℕ → F2))) (word x ▸ (output x).2)).trans ?_
      simp [Law.map_map, words, Function.comp_def]

/-- The cost of a sensitive problem. -/
theorem sensitive_le_of_hasCost (h : HasCost m T A) :
    ∀ᶠ n in atTop, ∀ {f N k}, Sensitive f N k → Solves (A n) f → N ≤ 3 * (2 * ⌊T n⌋₊ + k) :=
  (reads_of_hasCost h).mono fun _ ⟨_, reads, runs⟩ _ _ _ sensitive solves => sensitive.le solves reads runs

end TriangleKeys.LowerBounds
