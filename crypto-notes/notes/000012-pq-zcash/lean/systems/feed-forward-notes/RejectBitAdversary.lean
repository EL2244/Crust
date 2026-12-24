import Mathlib
open Finset Matrix
namespace SketchChecks
/-- Adversary that sees only accept/reject bits. -/
inductive FT (Qy : Type*) where
  | leaf : FT Qy
  | ask : Qy → FT Qy → FT Qy → FT Qy

section
variable {Qy Ω : Type*} (wrong : Qy → Prop) (acc : Qy → Ω → Prop)
/-- Some wrong query is accepted along the run against the secret w. -/
def FT.wins (w : Ω) : FT Qy → Prop
  | .leaf => False
  | .ask y a r => (wrong y ∧ acc y w) ∨ (acc y w ∧ a.wins w) ∨ (¬ acc y w ∧ r.wins w)

/-- At most q wrong queries on every path; true queries are free. -/
def FT.wrongLE : FT Qy → ℕ → Prop
  | .leaf, _ => True
  | .ask y a r, q => (wrong y ∧ 0 < q ∧ a.wrongLE (q - 1) ∧ r.wrongLE (q - 1)) ∨
      (¬ wrong y ∧ a.wrongLE q ∧ r.wrongLE q)

open Classical in
theorem feedback [Fintype Ω] (c N : ℕ) (h1 : ∀ y w, ¬ wrong y → acc y w)
    (h2 : ∀ y, wrong y → (univ.filter (acc y)).card * c ≤ N) (t : FT Qy) :
    ∀ q, t.wrongLE wrong q → (univ.filter fun w => t.wins wrong acc w).card * c ≤ q * N := by
  induction t with
  | leaf =>
    intro q _
    rw [filter_eq_empty_iff.mpr, card_empty, zero_mul]
    · exact Nat.zero_le _
    · exact fun w _ h => h
  | ask y a r iha ihr =>
    rintro q (⟨hw, hq, _, hr⟩ | ⟨hw, ha, _⟩)
    · have hs : (univ.filter fun w => (FT.ask y a r).wins wrong acc w) ⊆
          univ.filter (acc y) ∪ univ.filter fun w => r.wins wrong acc w := by
        intro w h
        rcases (mem_filter.mp h).2 with h | h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.2⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h.2⟩)
      have h3 := Nat.mul_le_mul_right c ((card_le_card hs).trans (card_union_le _ _))
      have h4 := ihr _ hr
      have h5 := h2 y hw
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel] at h4
      rw [add_mul] at h3 ⊢
      omega
    · refine le_trans (Nat.mul_le_mul_right c (card_le_card ?_)) (iha _ ha)
      intro w h
      rcases (mem_filter.mp h).2 with h | h | h
      · exact absurd h.1 hw
      · exact mem_filter.mpr ⟨mem_univ _, h.2⟩
      · exact absurd (h1 y w hw) h.1
end

variable {K n m : Type*} [Field K] [Fintype K] [Fintype n] [DecidableEq n] [Fintype m]

open Classical in
theorem hyper (e : n → K) (he : e ≠ 0) :
    (univ.filter fun s : n → K => s ⬝ᵥ e = 0).card * Fintype.card K ≤ Fintype.card (n → K) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  rw [← card_univ, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => p.1 + Pi.single i p.2) (fun _ _ => by simp) ?_
  rintro ⟨s, c⟩ h ⟨s', c'⟩ h' hh
  have hs : s ⬝ᵥ e = 0 := by simpa using h
  have hs' : s' ⬝ᵥ e = 0 := by simpa using h'
  have h3 := congrArg (· ⬝ᵥ e) hh
  simp only [add_dotProduct, single_dotProduct, hs, hs', zero_add] at h3
  have : c = c' := mul_right_cancel₀ hi h3
  subst this
  exact Prod.ext (add_right_cancel hh) rfl

/-- A posting: current table M, public tensor rho, posted vector F. -/
abbrev Post (K n m : Type*) := Matrix n m K × (m → K) × (n → K)
def fWrong (y : Post K n m) : Prop := y.2.2 ≠ y.1 *ᵥ y.2.1
/-- Accept iff <s,F> = <S,rho> with the sketch S = s^T M. -/
def fAcc (y : Post K n m) (s : n → K) : Prop := s ⬝ᵥ y.2.2 = (s ᵥ* y.1) ⬝ᵥ y.2.1

omit [Fintype K] [DecidableEq n] in
theorem true_passes (y : Post K n m) (s : n → K) (h : ¬ fWrong y) : fAcc y s := by
  unfold fWrong at h; unfold fAcc
  rw [not_not.mp h, dotProduct_mulVec]

open Classical in
/-- Tables, coins and vectors adaptive in the accept bits, any number of true postings, at most q wrong
ones: a wrong one passes for a fraction at most q/|K| of the keys s. -/
theorem freivalds (t : FT (Post K n m)) (q : ℕ) (hq : t.wrongLE fWrong q) :
    (univ.filter fun s : n → K => t.wins fWrong fAcc s).card * Fintype.card K ≤ q * Fintype.card (n → K) := by
  have := feedback fWrong fAcc (Fintype.card K) (Fintype.card (n → K)) true_passes (fun y hy => by
    have h := hyper _ (sub_ne_zero.mpr hy)
    convert h using 3
    ext s
    simp [fAcc, dotProduct_sub, dotProduct_mulVec, sub_eq_zero]) t q hq
  convert this

omit [Fintype K] [Fintype m] in
/-- Streaming: adding r to row x of the table adds s_x r to the sketch (and subtracting undoes it). -/
theorem stream (s : n → K) (M : Matrix n m K) (x : n) (r : m → K) :
    s ᵥ* (M + Matrix.of (Pi.single x r)) = s ᵥ* M + s x • r := by
  rw [vecMul_add]; congr 1
  funext j
  simp only [vecMul, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single x] <;> simp +contextual

section CheatCount
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
/-- After coin w some live set missing ≤ b slots holds a cheating slot and all its cheating slots pass. -/
def Cheat (b : ℕ) (Bad : Finset I) (pass : I → Finset Ω) (w : Ω) : Prop :=
  ∃ live : Finset I, liveᶜ.card ≤ b ∧ (∃ i ∈ live, i ∈ Bad) ∧ ∀ i ∈ live, i ∈ Bad → w ∈ pass i

open Classical in
theorem cheat_upper (b e : ℕ) (Bad : Finset I) (pass : I → Finset Ω) (h : ∀ i ∈ Bad, (pass i).card ≤ e) :
    (univ.filter (Cheat b Bad pass)).card ≤ (b + 1) * e := by
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (min_le_right (b + 1) Bad.card)
  refine le_trans (card_le_card ?_) ((card_biUnion_le_card_mul B pass e fun i hi => h i (hB hi)).trans
    (Nat.mul_le_mul_right e (by omega)))
  intro w hw
  obtain ⟨live, h1, ⟨i, hi, hib⟩, h3⟩ := (mem_filter.mp hw).2
  by_cases hle : Bad.card ≤ b + 1
  · have : B = Bad := eq_of_subset_of_card_le hB (by omega)
    exact mem_biUnion.mpr ⟨i, this ▸ hib, h3 i hi hib⟩
  · obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card (s := liveᶜ) (t := B) (by omega)
    exact mem_biUnion.mpr ⟨j, hj, h3 j (by simpa using hj') (hB hj)⟩

open Classical in
/-- Attained: b+1 cheating slots with disjoint guesses, among any number of other slots. -/
theorem cheat_tight (b e : ℕ) (Bad : Finset I) (pass : I → Finset Ω) (hB : Bad.card = b + 1)
    (h : ∀ i ∈ Bad, (pass i).card = e) (hd : ∀ i ∈ Bad, ∀ j ∈ Bad, i ≠ j → Disjoint (pass i) (pass j)) :
    (univ.filter (Cheat b Bad pass)).card = (b + 1) * e := by
  refine le_antisymm (cheat_upper b e Bad pass fun i hi => (h i hi).le) ?_
  have : (Bad.biUnion pass).card = (b + 1) * e := by
    rw [card_biUnion (fun i hi j hj hij => hd i hi j hj hij), sum_congr rfl h, sum_const, hB, smul_eq_mul]
  rw [← this]
  apply card_le_card
  intro w hw
  obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
  refine mem_filter.mpr ⟨mem_univ _, (Bad.erase i)ᶜ, ?_, ⟨i, by simp, hi⟩, fun j hj hjb => ?_⟩
  · rw [compl_compl, card_erase_of_mem hi]; omega
  · have : j = i := by
      by_contra hne
      exact (mem_compl.mp hj) (mem_erase.mpr ⟨hne, hjb⟩)
    exact this ▸ hwi
end CheatCount

section AdaptiveView
variable {A M : Type*}
/-- Inputs chosen by the adaptive adversary along a message list (newest first). -/
def ins (adv : List M → A) : List M → List A
  | [] => []
  | _ :: ms => adv ms :: ins adv ms
/-- Honest messages on a FIXED input list; h is causal by its type. -/
def msgs (h : List A → M) : List A → List M
  | [] => []
  | a :: as => h (a :: as) :: msgs h as
/-- The adaptive interaction for n rounds. -/
def view (adv : List M → A) (h : List A → M) : ℕ → List M
  | 0 => []
  | n + 1 => h (adv (view adv h n) :: ins adv (view adv h n)) :: view adv h n

theorem view_iff (adv : List M → A) (h : List A → M) (ms : List M) :
    view adv h ms.length = ms ↔ msgs h (ins adv ms) = ms := by
  induction ms with
  | nil => simp [view, ins, msgs]
  | cons m ms ih =>
    simp only [List.length_cons, view, ins, msgs, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, ih.mp h2⟩
    · rintro ⟨h1, h2⟩; rw [ih.mpr h2]; exact ⟨h1, rfl⟩

theorem view_length (adv : List M → A) (h : List A → M) (n : ℕ) : (view adv h n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [view, ih]

theorem ins_length (adv : List M → A) (ms : List M) : (ins adv ms).length = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [ins, ih]

open Classical in
/-- Equal laws on every fixed input list of length n give equal laws of the n-round adaptive view
(arbitrary weights on the honest coins of the two worlds). -/
theorem adaptive_view_eq {W W' : Type*} [Fintype W] [Fintype W'] (p : W → ℝ) (p' : W' → ℝ)
    (h : W → List A → M) (h' : W' → List A → M) (n : ℕ)
    (hfix : ∀ as ms, as.length = n → ∑ w ∈ univ.filter fun w => msgs (h w) as = ms, p w
      = ∑ w ∈ univ.filter fun w => msgs (h' w) as = ms, p' w) (adv : List M → A) (ms : List M) :
    ∑ w ∈ univ.filter fun w => view adv (h w) n = ms, p w
      = ∑ w ∈ univ.filter fun w => view adv (h' w) n = ms, p' w := by
  by_cases hl : ms.length = n
  · have := hfix (ins adv ms) ms (by rw [ins_length, hl])
    subst hl
    simpa only [view_iff] using this
  · have : ∀ g : List A → M, ¬ view adv g n = ms := fun g e => hl (e ▸ view_length adv g n)
    simp [this]
end AdaptiveView
end SketchChecks
#print axioms SketchChecks.feedback
#print axioms SketchChecks.true_passes
#print axioms SketchChecks.freivalds
#print axioms SketchChecks.stream
#print axioms SketchChecks.cheat_upper
#print axioms SketchChecks.cheat_tight
#print axioms SketchChecks.adaptive_view_eq
