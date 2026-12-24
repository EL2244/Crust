import ApproximateObfuscation.Limits.Examples
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# If `P = NP`, then circuits can be learned from examples

Find a short description of a circuit that fits all the examples. There are too few short descriptions for a bad one to fit by
chance.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

variable {α : Type} {e : α → Tree}

/-- If `P = NP`, then a string that can be checked can be found. -/
theorem exists_search (collapse : P = NP) {n : α → ℕ} (q : α → List Bool → Prop) (hn : PTime e n)
    (hq : PDec (ext e fun _ => List Bool) fun x => q x.1 x.2) :
    ∃ w : α → List Bool, PTime e w ∧ ∀ a, (w a).length = n a ∧ ∀ v, v.length = n a → q a v → q a (w a) := by
  classical
  have hard : HardFor NP {true} := fun L hL =>
    ⟨fun x => decide (x ∈ L), mem_P_iff.1 (collapse ▸ hL), fun x => by simp⟩
  obtain ⟨w, hw, first⟩ := hard.exists_first hn hq.pIn
  exact ⟨w, hw.ptime (PTime.var.congr fun _ => by simp),
    fun a => ⟨(first a).1, fun v length solves => ((first a).2 v length solves).1⟩⟩

/-- The circuits of one shape are described by the strings of one polynomial length. -/
theorem exists_decoder {a b s : α → ℕ} (ha : PTime e a) (hb : PTime e b) (hs : PTime e s) :
    ∃ (n : α → ℕ) (decode : ∀ p, List Bool → Gates (Fin (a p)) (Fin (b p)) (s p)), PTime e n ∧
      PTime (ext e fun _ => List Bool) (fun x => decode x.1 x.2) ∧ ∀ p C, ∃ w, w.length = n p ∧ decode p w = C := by
  obtain ⟨_, bound, short⟩ : Bounded e fun p => Gates (Fin (a p)) (Fin (b p)) (s p) := by ptime
  obtain ⟨n, hn, le⟩ := bound.exists_ptime
  refine ⟨n, fun p w => (ofPrefix _ w).getD
    ⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩, hn, by ptime,
    fun p C => ⟨encode C ++ List.replicate (n p - codeLength C) false, ?_, by simp⟩⟩
  have := (codeLength_eq C).trans_le ((short p C).trans (le p))
  rw [List.length_append, List.length_replicate]
  exact Nat.add_sub_cancel' this

/-- If `P = NP`, then polynomially many random examples of a circuit give, in polynomial time, a circuit of the same shape
that is close to it. -/
theorem exists_learner (collapse : P = NP) {ε : ℝ} (hε : 0 < ε) {a b s : α → ℕ} (ha : PTime e a) (hb : PTime e b)
    (hs : PTime e s) :
    ∃ (m : α → ℕ) (learn : ∀ p, (Fin (m p) → Str (a p) × Str (b p)) → Gates (Fin (a p)) (Fin (b p)) (s p)), PTime e m ∧
      PTime (ext e fun p => Fin (m p) → Str (a p) × Str (b p)) (fun x => learn x.1 x.2) ∧
      ∀ p (C : Gates (Fin (a p)) (Fin (b p)) (s p)), ((examples (m p) C.run).ex fun E => distance (learn p E).run C.run) ≤ ε := by
  obtain ⟨δ, pos, half, twice⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ + δ ≤ ε :=
    ⟨min (1 / 2) (ε / 2), by positivity, min_le_left .., by linarith [min_le_right (1 / 2) (ε / 2)]⟩
  obtain ⟨k, rare⟩ := exists_pow_lt_of_lt_one pos (sub_lt_self 1 pos)
  obtain ⟨n, decode, hn, hdecode, onto⟩ := exists_decoder ha hb hs
  obtain ⟨w, hw, finds⟩ := exists_search collapse (e := ext e fun p => Fin (k * (n p + 1)) → Str (a p) × Str (b p))
    (fun x w => ∀ i, (decode x.1 w).run (x.2 i).1 = (x.2 i).2) hn.weaken (by ptime)
  refine ⟨fun p => k * (n p + 1), fun p E => decode p (w ⟨p, E⟩), by ptime,
    hdecode.substAlong (f := decode) _ ptree_ext hw, fun p C => ?_⟩
  have occam := pr_far_fits_le (fun v : Fin (n p) → Bool => (decode p (List.ofFn v)).run) C.run (δ := δ) (by linarith)
    (k * (n p + 1))
  have few : Fintype.card (Fin (n p) → Bool) * (1 - δ) ^ (k * (n p + 1)) ≤ δ :=
    have nonneg : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
    calc _ = (2 * (1 - δ) ^ k) ^ n p * (1 - δ) ^ k := by simp [pow_mul, pow_succ, mul_pow, mul_assoc]
      _ ≤ δ := (mul_le_of_le_one_left nonneg (pow_le_one₀ (by linarith) (by linarith))).trans rare.le
  refine (Law.ex_le_add_pr _ pos.le (fun _ => Law.pr_le_one _ _) fun _ => not_lt.1).trans (le_trans ?_ twice)
  refine add_le_add le_rfl (((unif _).pr_mono fun x far => ?_).trans (occam.trans few))
  obtain ⟨length, fits⟩ := finds ⟨p, fun i => (x i, C.run (x i))⟩
  obtain ⟨v, hv, rfl⟩ := onto p C
  have table {l : List Bool} {n : ℕ} (h : l.length = n) : ∃ u : Fin n → Bool, List.ofFn u = l := h ▸ ⟨_, List.ofFn_getElem⟩
  obtain ⟨u, hu⟩ := table length
  exact ⟨u, by rw [hu]; exact ⟨far, fits v hv fun _ => rfl⟩⟩

end ApproximateObfuscation
