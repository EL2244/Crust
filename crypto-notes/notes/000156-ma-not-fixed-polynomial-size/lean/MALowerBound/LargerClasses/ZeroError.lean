import MALowerBound.Definitions.Classes
import MALowerBound.Background.MerlinArthur

/-!
# MA ⊆ ZPP with two nonadaptive queries to NP

The paper quotes a pseudorandom generator for this. We need none. The algorithm draws a sample of strings of coins.
Its first query asks whether, for some witness, adding one fixed string to all of them changes the number of accepted
ones by much. That is unlikely, by Hoeffding's inequality and a union bound. If it is not so, then the sample is a good
one for every witness, because the average over all shifts is the true probability. The second query, whether some
witness is accepted on more than half of the sample, then decides the input.
-/

noncomputable section

namespace MALowerBound

open Complexity Finset Classical

section Samples

variable {l T : ℕ} (F : List Bool → Prop)

/-- The string `r` shifted by `u`. -/
def shift (u : List Bool) (r : List Bool) (l : ℕ) : List Bool := .ofFn fun t : Fin l => r.getD t false ^^ u.getD t false

/-- The number of strings of the sample `z` that have the property `F` after a shift by `u`. -/
def hits (l : ℕ) {N : ℕ} (z : Fin N → List Bool) (u : List Bool) : ℕ := ∑ j, if F (shift u (z j) l) then 1 else 0

/-- The shift by `u` changes that number by at least a sixth of the sample. -/
def Upsets (l : ℕ) (z : Fin (6 * T) → List Bool) (u : List Bool) : Prop :=
  hits F l z [] + T ≤ hits F l z u ∨ hits F l z u + T ≤ hits F l z []

theorem upsets_iff {z : Fin (6 * T) → List Bool} {u : List Bool} :
    Upsets F l z u ↔ T ≤ |(hits F l z u : ℝ) - hits F l z []| := by
  rw [le_abs, neg_sub, le_sub_iff_add_le', le_sub_iff_add_le', Upsets]
  norm_cast

/-- A uniform string remains uniform when it is shifted. -/
theorem ex_shift (u : List Bool) :
    ((unif (Fin l → Bool)).ex fun r => if F (shift u (.ofFn r) l) then 1 else 0) = coinProb l F := by
  have involutive : Function.Involutive fun (r : Fin l → Bool) t => r t ^^ u.getD t false := fun r => by simp
  rw [coinProb_eq_pr, ← pr_unif_comp (law_bijective involutive.bijective), Law.pr_eq]
  simp [shift]

/-- A sample that no shift upsets has about the right number of hits. -/
theorem abs_hits_sub_lt {z : Fin (6 * T) → List Bool} (steady : ∀ u, u.length ≤ l → ¬Upsets F l z u) :
    |6 * T * coinProb l F - hits F l z []| < T := by
  have mean : ((unif (Fin l → Bool)).ex fun u => (hits F l z (.ofFn u) : ℝ)) = 6 * T * coinProb l F := by
    have swap (u r : List Bool) : shift u r l = shift r u l := by simp only [shift, Bool.xor_comm]
    simp [hits, Law.ex_sum, swap (.ofFn _), ex_shift, -sum_boole]
  obtain ⟨u, -, le⟩ := (unif (Fin l → Bool)).exists_mem_ex_le fun u => |(hits F l z (.ofFn u) : ℝ) - hits F l z []|
  refine lt_of_le_of_lt (le_trans ?_ ((Law.abs_ex_le _ _).trans le))
    (not_le.1 (mt (upsets_iff F).2 (steady _ (by simp))))
  rw [Law.ex_sub, mean, Law.ex_const]

/-- A given shift is unlikely to upset a random sample. -/
theorem coinProb_upsets_le {N k : ℕ} (pos : 0 < k) (le : 6 * (12 * k) * l ≤ N) (u : List Bool) :
    (coinProb N fun r => Upsets (T := 12 * k) F l (fun j => coinBlock l j r) u) ≤ 2 / 2 ^ k := by
  let X (r : Fin l → Bool) : ℝ := (if F (shift u (.ofFn r) l) then 1 else 0) - if F (shift [] (.ofFn r) l) then 1 else 0
  have hoeffding := Law.hoeffding_centered_abs (μ := fun _ : Fin (6 * (12 * k)) => unif (Fin l → Bool)) (S := univ)
    (X := fun _ => X) (c := fun _ => 1) (v := 6 * (12 * k)) (t := 12 * k) (by simp only [X, Law.ex_sub, ex_shift]; simp)
    (fun _ _ r => by simp only [X]; split_ifs <;> norm_num) (by simp) (by positivity)
  rw [coinProb_blocks le fun z => Upsets F l z u]
  refine le_trans (Law.pr_mono _ fun z h => ?_) (hoeffding.trans ?_)
  · simpa [X, hits, sum_sub_distrib, -sum_boole] using (upsets_iff F).1 h
  · have : (0 : ℝ) < k := by exact_mod_cast pos
    rw [show ((12 * k) ^ 2 / (2 * (6 * (12 * k))) : ℝ) = k * 1 by field_simp; ring, Real.exp_neg, Real.exp_nat_mul,
      ← div_eq_mul_inv]
    gcongr
    exact Real.exp_one_gt_two.le

end Samples

/-- Two questions in NP are asked in one round. -/
theorem parallelNP_of_two_queries {α β : Type} [Coded α] [Coded β] {p q : α → Prop} (hp : PIn enc p NP)
    (hq : PIn enc q NP) (g : Bool → Bool → β) : ParallelNP fun a => g (p a) (q a) := by
  obtain ⟨O, hO, iff⟩ := (Robust.cases (e := (enc : Bool × α → Tree)) (PDec.eq PTime.self.fst (.const true))
    (hp.pull Prod.snd PTree.self.snd) (hq.pull Prod.snd PTree.self.snd)).exists_lang
  refine ⟨O, hO, fun a => [encode (true, a), encode (false, a)], fun t => g (t.2.getD 0 false) (t.2.getD 1 false),
    by polytime, PTime.polyTime ?_, fun a => by simp [encode, ← iff]⟩
  exact PTime.constCases (f := fun (b : Bool × Bool) _ => g b.1 b.2)
    (i := fun t : α × List Bool => (t.2.getD 0 false, t.2.getD 1 false)) (fun _ => .const _) (by ptime)

namespace Protocol

variable {L : Lang} (V : Protocol P L)

/-- The sample that is cut from the coins `r`. -/
def sample (x r : List Bool) (j : Fin (6 * (12 * (2 * V.length x + 4)))) : List Bool := coinBlock (V.length x) j r

/-- The first query: is the sample upset by some shift, for some witness? -/
def BadSample (x r : List Bool) : Prop :=
  ∃ w, w.length ≤ V.length x ∧ ∃ u, u.length ≤ V.length x ∧ Upsets (V.Accepts x w) (V.length x) (V.sample x r) u

/-- The second query: is some witness accepted on more than half of the sample? -/
def Convinced (x r : List Bool) : Prop :=
  ∃ w, w.length ≤ V.length x ∧ 3 * (12 * (2 * V.length x + 4)) < hits (V.Accepts x w) (V.length x) (V.sample x r) []

theorem convinced_iff {x r : List Bool} (good : ¬V.BadSample x r) : V.Convinced x r ↔ x ∈ L := by
  have close (w) (short : w.length ≤ V.length x) :=
    abs_lt.1 (abs_hits_sub_lt (V.Accepts x w) fun u hu upsets => good ⟨w, short, u, hu, upsets⟩)
  have nonneg := Nat.cast_nonneg (α := ℝ) (12 * (2 * V.length x + 4))
  simp only [Convinced, ← Nat.cast_lt (α := ℝ), Nat.cast_mul 3, Nat.cast_ofNat]
  refine ⟨fun ⟨w, short, many⟩ => not_not.1 fun hx => ?_, fun hx => (V.complete x hx).imp fun w h => ⟨h.1, ?_⟩⟩
  · linarith [(close w short).1, mul_le_mul_of_nonneg_left (V.sound x hx w) nonneg]
  · linarith [(close w h.1).2, mul_le_mul_of_nonneg_left h.2 nonneg]

theorem coinProb_badSample_le {x : List Bool} {N : ℕ} (le : 6 * (12 * (2 * V.length x + 4)) * V.length x ≤ N) :
    coinProb N (V.BadSample x) ≤ 1 / 2 := by
  refine (coinProb_exists_le _ fun w _ => coinProb_exists_le _ fun u _ =>
    coinProb_upsets_le (V.Accepts x w) (by omega) le u).trans_eq ?_
  field_simp
  ring

end Protocol

theorem MA_subset_ZPPParallelNP : MA ⊆ ZPPParallelNP := fun L hL => by
  obtain ⟨V⟩ := mem_MA_iff.1 hL
  have first : PIn enc (fun p : List Bool × List Bool => V.BadSample p.1 p.2) NP :=
    .mono (.exists_length_le (C := NP) (by ptime) (.exists_length_le (C := P) (by ptime) (pIn_P.2 (by polytime))))
      (withWitness_withWitness (C := P)).subset
  have second : PIn enc (fun p : List Bool × List Bool => V.Convinced p.1 p.2) NP :=
    .exists_length_le (C := P) (by ptime) (pIn_P.2 (by polytime))
  obtain ⟨c, le⟩ := PBound.le_poly_length (x := fun x => x) (n := fun x => 6 * (12 * (2 * V.length x + 4)) * V.length x)
    (PTime.pbound (e := enc) (by ptime))
  refine ⟨_, c, parallelNP_of_two_queries first second fun bad verdict => if bad then none else some verdict,
    fun x => ⟨fun r b _ answer => ?_, ?_⟩⟩
  · obtain ⟨good, rfl⟩ : ¬V.BadSample x r ∧ decide (V.Convinced x r) = b := by simpa using answer
    simpa using V.convinced_iff good
  · have := V.coinProb_badSample_le (le x)
    refine le_trans ?_ (coinProb_mono (F := fun r => ¬V.BadSample x r) fun r _ good => by simpa using good)
    rw [coinProb_not]
    linarith

end MALowerBound
