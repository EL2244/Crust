import LossyFunctions.Setting.Obfuscation
import LossyFunctions.Setting.Passage
import Shared.Cryptography.PublicKey.Padding
import Shared.LinearAlgebra.Limits

/-!
# Writing a program as a circuit

A program that runs in polynomial time is written as a circuit and padded. The circuit is made for the given values of
`n`, `k` and `r`, so the padding that it needs does not depend on how long these take to compute.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

theorem pairwise_allOf (β : Type) [Finite β] [Coded β] : (allOf β).Pairwise fun a b => enc a ≤ enc b := by
  let _ := codeOrder β
  exact Finset.pairwise_sort _ (· ≤ ·)

theorem allOf_fin (n : ℕ) : allOf (Fin n) = List.finRange n := by
  have step (m : ℕ) : (enc m).word < (enc (m + 1)).word := by
    induction m with
    | zero => exact List.Lex.rel (by decide : false < true)
    | succ m ih => exact List.Lex.cons (List.Lex.cons ih)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => enc_injective (le_antisymm h h')) (pairwise_allOf _)
    ((List.pairwise_le_finRange n).imp fun h => (strictMono_nat_of_lt_succ (f := fun m : ℕ => enc m) step).monotone h)
    ((List.perm_ext_iff_of_nodup nodup_allOf (List.nodup_finRange n)).2 (by simp))

theorem run_padded {a b s size : ℕ} (C : Gates (Fin a) (Fin b) s) (le : s ≤ size) :
    (Padding.circuit size C).run = widen size C.run := by
  have position (j : Fin a) : Padding.position j = j := by
    have found {ι : Type} [Coded ι] [Finite ι] (j : ι) : (allOf ι)[Padding.position j]? = some j := by
      classical
      exact List.getElem?_idxOf (mem_allOf j)
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 (found j)
    simpa [allOf_fin] using congrArg Fin.val e
  funext z j
  have read : (Padding.read z : Str a) = fit a z := funext fun j => by simp only [Padding.read, position, fit]
  rw [Padding.run_circuit le, read]
  by_cases lt : j.val < b <;> simp [Padding.write, widen, fit_apply (m := size), allOf_fin, lt]

/-- Any polynomial in `n`, `k` and `r ≤ n` is below the padded size, if that is large enough. -/
theorem Sizes.eventually_le {f : ℕ × ℕ × ℕ → ℕ} (hf : PBound enc f) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ n, ∀ r ≤ n, f (n, S.k n, r) ≤ S.size n := by
  obtain ⟨c, hc⟩ := hf
  filter_upwards [eventually_gt_atTop (4 * c)] with d large S exceeds n r le
  have long : n + 2 ≤ S.k n := by simpa using (exceeds.mono (d := 1) (by omega) n).1
  refine (hc _).trans (le_trans ?_ (exceeds.mono large.le n).2)
  rw [pow_mul]
  refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right (S.k n) (Nat.pow_le_pow_left (show 2 ≤ S.k n by omega) 3))) c
  show (enc n).size + ((enc (S.k n)).size + (enc r).size + 1) + 1 + 1 ≤ _
  simp only [size_enc_nat]
  omega

theorem Sizes.eventually_compile {K : ℕ → Type} [∀ k, Coded (K k)] {a b : ℕ → ℕ} (f : ∀ n k, ℕ → K k → Str (a n) → Str (b n))
    (hf : Efficient fun p : ℕ × ℕ × ℕ => uncurry (f p.1 p.2.1 p.2.2)) (hK : Bounded enc fun p : ℕ × ℕ × ℕ => K p.2.1)
    (ha : PTime enc a) (hb : PTime enc b) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ r : ℕ → ℕ, PTime enc r → (∀ n, r n ≤ n) →
      ∃ C : ∀ n, K (S.k n) → Gates (Fin (S.size n)) (Fin (S.size n)) (S.size n), Efficient C ∧
        ∀ n key, (C n key).run = widen (S.size n) (f n (S.k n) (r n) key) := by
  obtain ⟨C, hC, runs⟩ := PTime.exists_netlist (e := ext enc fun p : ℕ × ℕ × ℕ => K p.2.1)
    (f := fun q => f q.1.1 q.1.2.1 q.1.2.2 q.2)
    ((efficient_iff.1 hf).pull (fun q : Σ q : (Σ p : ℕ × ℕ × ℕ, K p.2.1), Str (a q.1.1) => ⟨q.1.1, q.1.2, q.2⟩)
      (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))) (by ptime [called ha]) (by ptime [called hb])
  obtain ⟨c, few⟩ := PTime.pbound (n := fun q => (C q).1) (PTree.fst hC)
  obtain ⟨B, hB, short⟩ := hK
  filter_upwards [Sizes.eventually_le (f := fun p => ((enc p).size + B p + 2) ^ c)
    ((((PBound.add ⟨1, fun _ => by simp⟩ hB)).add (.const 2)).pow c)] with d fits S exceeds r hr le
  have hk := S.k_polyTime.ptime
  have hsize := S.size_polyTime.ptime
  have given := hC.pull (e' := ext enc fun n => K (S.k n)) (fun q : Σ n, K (S.k n) => ⟨(q.1, S.k q.1, r q.1), q.2⟩)
    (PTree.node (by ptime : PTime (ext enc fun n => K (S.k n)) fun q => (q.1, S.k q.1, r q.1)) PTree.self.snd)
  refine ⟨fun n key => Padding.circuit (S.size n) (C ⟨(n, S.k n, r n), key⟩).2,
    efficient_iff.2 (Padding.ptime_circuit (by ptime) (by ptime) (PTree.fst given) hsize.weaken (PTree.snd given)), fun n key => ?_⟩
  refine (run_padded _ ((few _).trans (le_trans (Nat.pow_le_pow_left ?_ c) (fits S exceeds n _ (le n))))).trans (congrArg _ (runs _))
  have := short (n, S.k n, r n) key
  show (enc (n, S.k n, r n)).size + (enc key).size + 1 + 1 ≤ _
  omega

theorem Sizes.exists_exceed (d : ℕ) : ∃ S : Sizes, S.Exceed d :=
  ⟨⟨fun n => (n + 2) ^ d, fun n => ((n + 2) ^ d) ^ d, by efficient, by efficient⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩

/-! ## The paper's programs -/

namespace PermutableFamily
variable (P : PermutableFamily) {β : Type} {e : β → Tree} {k m : β → ℕ} {K : ∀ b, Str (k b)} {x : ∀ b, Str (m b)}

@[ptime] theorem ptime_perm (hk : PTime e k) (hm : PTime e m) (hK : PTime e K) (hx : PTime e x) :
    PTime e fun b => P.perm (k b) (m b) (K b) (x b) :=
  (efficient_iff.1 P.perm_efficient).pull (fun b => ⟨(k b, m b), K b, x b⟩) (PTree.node (hk.pair hm) (hK.pair hx))

@[ptime] theorem ptime_inverse (hk : PTime e k) (hm : PTime e m) (hK : PTime e K) (hx : PTime e x) :
    PTime e fun b => (P.perm (k b) (m b) (K b)).symm (x b) :=
  (efficient_iff.1 P.inverse_efficient).pull (fun b => ⟨(k b, m b), K b, x b⟩) (PTree.node (hk.pair hm) (hK.pair hx))

end PermutableFamily

theorem compiles {a b : ℕ → ℕ} (program : Program a b) (h : Efficient fun p : ℕ × ℕ × ℕ => uncurry (program p.1 p.2.1))
    (ha : PTime enc a) (hb : PTime enc b) : ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → Nonempty (Compiled S program) := by
  filter_upwards [Sizes.eventually_compile (K := fun k => Str k × Str k) (fun n k _ => program n k) h (by ptime) ha hb]
    with d h S exceeds
  obtain ⟨C, hC, runs⟩ := h S exceeds (fun _ => 0) (by ptime) Nat.zero_le
  exact ⟨C, hC, fun n K => congrFun (runs n K)⟩

theorem keeping_compiles (P : PermutableFamily) :
    ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ r : ℕ → ℕ, PolyTime r → Nonempty (Compiled S (keeping P r)) := by
  filter_upwards [Sizes.eventually_compile (K := fun k => Str k × Str k) (a := fun n => n) (b := fun n => 2 * n)
    (fun n k r => keeping P (fun _ => r) n k) (by unfold keeping; efficient) (by ptime) (by ptime) (by ptime)] with d h S exceeds r hr
  obtain ⟨C, hC, runs⟩ := h S exceeds (fun n => min (r n) n) (by ptime [hr.ptime]) fun _ => min_le_right _ _
  refine ⟨C, hC, fun n K x => ?_⟩
  have same (y : Str n) : fit (2 * n) (fit (min (r n) n) y) = fit (2 * n) (fit (r n) y) := by
    funext j
    simp only [fit]
    split_ifs <;> first | rfl | omega
  simp only [runs, widen, keeping, same]

/-! ## Public keys -/

namespace PerfectObfuscator
variable (O : PerfectObfuscator) {S : Sizes} {a b : ℕ → ℕ} {program : Program a b}

theorem samplable_publish (C : Compiled S program) : Samplable (O.publish C) := by
  unfold publish
  efficient [O.efficient.obf.call, C.efficient.call, S.k_polyTime.ptime, S.size_polyTime.ptime]

theorem run_publish (C : Compiled S program) {n : ℕ} (ha : a n ≤ S.size n) (hb : b n ≤ S.size n) {key : Str (O.length (S.size n))}
    (mem : key ∈ (O.publish C n).support) : ∃ K, O.run (S.size n) (a n) (b n) key = program n (S.k n) K :=
  let ⟨K, _, mem⟩ := Law.mem_support_bind.1 mem
  ⟨K, O.run_of_mem_support (funext (C.computes n K)) ha hb mem⟩

end PerfectObfuscator

/-! ## The number of kept bits -/

theorem MayKeep.isRoot {r : ℕ → ℕ} (h : MayKeep r) : IsRoot r := by
  obtain ⟨-, ε, pos, bounds⟩ := h
  obtain ⟨e, he⟩ := exists_nat_ge (1 / ε)
  refine ⟨e, (bounds.and (eventually_ge_atTop 1)).mono fun n ⟨h, one⟩ => ⟨h.2.le, ?_⟩⟩
  have : (n : ℝ) ≤ r n ^ e := calc
    _ ≤ (n : ℝ) ^ (ε * e) := Real.self_le_rpow_of_one_le (mod_cast one) ((div_le_iff₀' pos).1 he)
    _ ≤ _ := by rw [Real.rpow_mul_natCast n.cast_nonneg]; exact pow_le_pow_left₀ (by positivity) h.1 e
  exact_mod_cast this

theorem kept_le (ε : ℚ) (n : ℕ) : kept ε n ≤ (n : ℝ) ^ (ε : ℝ) := by
  have := Nat.floor_le (show 0 ≤ (n : ℝ) ^ (ε : ℝ) / 2 by positivity)
  rw [kept]
  push_cast
  linarith

theorem kept_eq {ε : ℚ} (pos : 0 < ε) (n : ℕ) : kept ε n = 2 * (Nat.nthRoot ε.den (n ^ ε.num.toNat) / 2) := by
  have nonneg : 0 ≤ (n : ℝ) ^ (ε : ℝ) := by positivity
  have exponent : (ε : ℝ) * ε.den = ε.num.toNat := by
    rw [← Int.cast_natCast ε.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 pos.le)]
    exact_mod_cast ε.mul_den_eq_num
  rw [kept, Nat.floor_div_ofNat]
  congr 2
  refine eq_of_forall_le_iff fun m => ?_
  rw [Nat.le_floor_iff nonneg, Nat.le_nthRoot_iff ε.den_nz, ← pow_le_pow_iff_left₀ m.cast_nonneg nonneg ε.den_nz,
    ← Real.rpow_mul_natCast n.cast_nonneg, exponent, Real.rpow_natCast]
  norm_cast

theorem mayKeep_kept {ε : ℚ} (pos : 0 < ε) (lt : ε < 1) : MayKeep (kept ε) := by
  have half : (0 : ℝ) < ε / 2 := half_pos (by exact_mod_cast pos)
  refine ⟨by rw [funext (kept_eq pos)]; efficient, _, half, ?_⟩
  filter_upwards [((tendsto_rpow_atTop half).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 1] with n (two : 2 ≤ (n : ℝ) ^ (ε / 2 : ℝ)) one
  constructor
  · have square := mul_le_mul_of_nonneg_left two (zero_le_two.trans two)
    rw [← Real.rpow_add (Nat.cast_pos.2 (by omega)), add_halves] at square
    have := Nat.lt_floor_add_one ((n : ℝ) ^ (ε : ℝ) / 2)
    rw [kept]
    push_cast
    linarith
  · exact_mod_cast (kept_le ε n).trans_lt (Real.rpow_lt_self_of_one_lt (mod_cast one) (mod_cast lt))

end LossyFunctions
