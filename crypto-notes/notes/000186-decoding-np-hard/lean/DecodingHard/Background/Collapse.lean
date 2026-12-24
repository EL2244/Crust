import DecodingHard.Background.Randomized
import Shared.Complexity.Circuit.CookLevin

/-!
# What follows if a hard problem is easy

Ko's theorem: if NP ⊆ BPP, then witnesses can be found bit by bit. They can then be checked, so NP = RP.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem

variable {X : Type} [Coded X] {A : PromiseProblem X}

section Search
variable {n : ℕ}

/-- Some witness agrees with `x` up to and including the position `i`. -/
def Extends (ok : Word n → Prop) (i : Fin n) (x : Word n) : Prop := ∃ y, ok y ∧ ∀ j, j ≤ i → y j = x j

open Classical in
/-- Choose the bit at the position `k`: it is 0 if we are told that this still leads to a witness. -/
def nextBit (ask : Fin n → Word n → Prop) (k : ℕ) (x : Word n) : Word n :=
  fun i => if i.val = k then if ask i (Function.update x i 0) then 0 else 1 else x i

/-- Choose the first `k` bits. -/
def search (ask : Fin n → Word n → Prop) : ℕ → Word n
  | 0 => 0
  | k + 1 => nextBit ask k (search ask k)

theorem search_finds {ok : Word n → Prop} (h : ∃ y, ok y) : ok (search (Extends ok) n) := by
  suffices ∀ k ≤ n, ∃ y, ok y ∧ ∀ j : Fin n, j.val < k → y j = search (Extends ok) k j from
    let ⟨y, hy, agree⟩ := this n le_rfl; funext (fun j => agree j j.2) ▸ hy
  intro k
  induction k with
  | zero => exact fun _ => h.imp fun y hy => ⟨hy, fun j lt => absurd lt (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro lt
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.val = k := ⟨⟨k, lt⟩, rfl⟩
    simp only [search, nextBit, Fin.val_inj]
    generalize search (Extends ok) i = x at ih
    by_cases zero : Extends ok i (Function.update x i 0)
    · refine Exists.imp (fun y ⟨hy, agree⟩ => ⟨hy, fun j le => (agree j (Nat.le_of_lt_succ le)).trans ?_⟩) zero
      by_cases eq : j = i <;> simp [eq, zero]
    · obtain ⟨y, hy, agree⟩ := ih (Nat.le_of_succ_le lt)
      have before {j} (le : j ≤ i) (ne : j ≠ i) : y j = x j := agree j (Nat.lt_of_le_of_ne le (Fin.val_injective.ne ne))
      have one : y i = 1 := F2.eq_one_of_ne_zero fun h => zero ⟨y, hy, fun j le => by
        by_cases eq : j = i
        · simp [eq, h]
        · simp [eq, before le eq]⟩
      refine ⟨y, hy, fun j le => ?_⟩
      by_cases eq : j = i
      · simp [eq, zero, one]
      · simp [eq, before (Nat.le_of_lt_succ le) eq]

end Search

/-- If NP ⊆ BPP, then a probabilistic polynomial-time algorithm finds a witness whenever there is one. -/
theorem exists_finder (easy : NP ⊆ BPP) {n : X → ℕ} {ok : ∀ a, Word (n a) → Prop} (hn : PTime enc n)
    (hok : PDec (ext enc fun a => Word (n a)) fun x => ok x.1 x.2) :
    ∃ (find : ∀ x : X × List Bool, Word (n x.1)) (c : ℕ), PolyTime find ∧
      ∀ a, (∃ y, ok a y) → ∀ N, poly c (codeLength a) ≤ N → 2 / 3 ≤ coinProb N fun r => ok a (find (a, r)) := by
  classical
  obtain ⟨L, hL, query, hquery, spec⟩ : PIn (ext enc fun a => Fin (n a) × Word (n a)) (fun x => Extends (ok x.1) x.2.1 x.2.2) NP :=
    PIn.exists_bounded (C := P) (β := fun x : Σ a, Fin (n a) × Word (n a) => Word (n x.1))
      (q := fun x y => ok x.1 y ∧ ∀ j, j ≤ x.2.1 → y j = x.2.2 j) (PDec.pIn (by polytime)) (by polytime) (by polytime)
  obtain ⟨O, c, hO, error⟩ := exists_oracle (inBPP_iff.1 (easy hL)) (fun a (b : Fin (n a) × Word (n a)) => query ⟨a, b⟩)
    (by polytime) hquery (.const 3) fun _ => by decide
  replace hO := (pIn_P.1 hO).polyDecidable
  replace hn := hn.polyTime
  replace hquery : PolyTime query := PTime.polyTime hquery
  let ask (x : X × List Bool) (i : Fin (n x.1)) (y : Word (n x.1)) := (x.1, query ⟨x.1, i, y⟩, x.2) ∈ O
  refine ⟨fun x => search (ask x) (n x.1), c, ?_, fun a some N enough => ?_⟩
  · exact (PTime.recurrence (σ := fun x => search (ask x)) (f := fun x => nextBit (ask x)) (by polytime) (fun _ _ _ => rfl)
      (by polytime) (show PTime enc fun x : X × List Bool => (0 : Word (n x.1)) by polytime) (by polytime)).polyTime
  · refine le_trans ?_ (coinProb_sub_le (F := fun _ => True) (error a N enough) fun r right _ => ?_)
    · rw [coinProb_eq_one fun _ => trivial]
      norm_num
    · have : ask (a, r) = Extends (ok a) := funext₂ fun i y => propext <|
        Iff.trans ⟨fun h => not_not.1 fun out => (right (i, y)).2 out h, (right (i, y)).1⟩ (spec ⟨a, i, y⟩).symm
      exact (congrArg (fun ask => ok a (search ask (n a))) this).mpr (search_finds some)

theorem RP_subset_NP : RP ⊆ NP := by
  rintro L ⟨V, c, hV, yes, no⟩
  refine mem_iff_pIn.2 <| (PIn.exists_length_le (C := P) (q := fun x r => (x, r) ∈ V) (PTime.self.codeLength.poly c)
    (PDec.pIn (by polytime))).congr fun x => ⟨fun h => ?_, fun ⟨r, _, accepts⟩ => not_not.1 fun out => no x out r accepts⟩
  obtain ⟨r, length, accepts⟩ := exists_not_of_coinProb_lt (m := poly c (codeLength x)) (F := fun r => ¬(x, r) ∈ V)
    (by rw [coinProb_not]; linarith [yes x h])
  exact ⟨r, length.le, not_not.1 accepts⟩

theorem RP_subset_BPP : RP ⊆ BPP := fun _ ⟨V, c, hV, yes, no⟩ => inBPP_iff.2 <|
  .of_gap (fun a r => (a, r) ∈ V) (PDec.pIn (by polytime)) (PTime.self.codeLength.poly c) (.const 2) (.const 0)
    (fun _ => Nat.two_pos) (fun a h => le_trans (by norm_num) (yes a h))
    fun a h => (coinProb_eq_zero (no a h)).trans_le (by norm_num)

/-- **Ko's theorem.** -/
theorem NP_eq_RP_of_subset_BPP (easy : NP ⊆ BPP) : NP = RP := by
  refine Set.Subset.antisymm (fun L hL => ?_) RP_subset_NP
  obtain ⟨n, circuit, hn, hcircuit, spec⟩ := (mem_iff_pIn.1 hL).exists_netlist
  have check : PDec (ext enc fun x => Word (n x)) fun p => (circuit p.1).run p.2 () = 1 := by ptime
  obtain ⟨find, c, hfind, finds⟩ := exists_finder (ok := fun x y => (circuit x).run y () = 1) easy hn check
  exact ⟨{x | (circuit x.1).run (find x) () = 1}, c,
    (PDec.substAlong (p := fun x y => (circuit x).run y () = 1) check Prod.fst PTree.self.fst hfind.ptime).polyDecidable,
    fun x h => le_trans (by norm_num) (finds x ((spec x).1 h) _ le_rfl), fun x h r accepts => h ((spec x).2 ⟨_, accepts⟩)⟩

/-- The Cook–Levin theorem, in the language of promise problems. -/
theorem npHard_circuitSAT : (ofSet CircuitSAT).NPHard := npHard_ofSet.2 hardFor_NP_circuitSAT

/-- The second part of Theorem 1.2 follows from the first, for any problem. -/
theorem NPHardUnderRandomizedReductions.NP_eq_RP (hard : NPHardUnderRandomizedReductions A) (easy : A.InBPP) : NP = RP :=
  NP_eq_RP_of_subset_BPP fun L hL => (npHard_circuitSAT L hL).inBPP (OneSidedReduces.inBPP hard easy)

/-- So does the third part. -/
theorem NPHardUnderRandomizedReductions.NP_subset_PPoly (hard : NPHardUnderRandomizedReductions A)
    (easy : HasSmallCircuits A) : NP ⊆ PPoly :=
  PPoly_eq_withAdvice ▸ npHard_circuitSAT.subset (hasSmallCircuits_iff.1 (OneSidedReduces.hasSmallCircuits hard easy))

end DecodingHard
