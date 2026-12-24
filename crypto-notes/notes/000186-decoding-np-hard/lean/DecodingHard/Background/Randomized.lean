import DecodingHard.Definitions
import Shared.Complexity.Circuit.PPoly
import Shared.Complexity.Classes.Randomized
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# One-sided reductions preserve BPP and P/poly

Everything rests on one form of amplification. The error of an algorithm can be made so small that a single random string
very probably gives the right answer on all short instances at once. Such a string serves as an oracle.

The two classes are treated together: `A.InBP C` says that `A` has a bounded-error algorithm in the class `C`.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem

variable {X Y Z : Type} [Coded X] [Coded Y] [Coded Z] {A : PromiseProblem X} {B : PromiseProblem Y} {B' : PromiseProblem Z}
  {C : Set Lang}

/-! ## Reductions -/

theorem OneSidedReduces.trans (h : OneSidedReduces A B) (h' : B.ReducesTo B') : OneSidedReduces A B' :=
  h.imp fun _ h => h.trans h'

theorem poly_codeLength_pos (c : ℕ) (a : X) : 0 < poly c (codeLength a) :=
  Nat.add_pos_left (Nat.pow_pos (codeLength_pos a)) c

/-- A reduction may draw a uniform element of any space of polynomially many bits. -/
theorem OneSidedReduces.of_uniform {Ω : X → Type} [∀ a, AddCommGroup (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Bits (Ω a)]
    [∀ a, LinearBits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] (f : ∀ a, Ω a → Y) (d : X → ℕ) (hΩ : PSpace enc Ω)
    (hf : PTime (ext enc Ω) fun x => f x.1 x.2) (hd : PTime enc d) (pos : ∀ a, 0 < d a)
    (yes : ∀ a ∈ A.yes, 1 / d a ≤ (unif (Ω a)).pr fun ω => f a ω ∈ B.yes) (no : ∀ a ∈ A.no, ∀ ω, f a ω ∈ B.no) :
    OneSidedReduces A B := by
  obtain ⟨c, enough⟩ := (PTime.fintypeCard hΩ.idx).pbound.le_poly_size
  obtain ⟨c', often⟩ := hd.pbound.le_poly_size
  obtain ⟨place, hplace, distinct⟩ : ∃ place : ∀ a, Idx (Ω a) → Fin (Fintype.card (Idx (Ω a))),
      PTime enc place ∧ ∀ a, Function.Injective (place a) :=
    let ⟨φ, hφ, _⟩ := hΩ.idx.exists_equivFin; ⟨_, hφ, fun a => (φ a).injective⟩
  replace hplace := hplace.pull (e' := (enc : X × List Bool → Tree)) Prod.fst PTree.self.fst
  have := hplace.listed
  let draw (x : X × List Bool) : Ω x.1 := (bitsEquiv (Ω x.1)).symm fun i => F2.ofBool (x.2.getD (place x.1 i) false)
  have hdraw : PTime enc draw := .bitsEquiv_symm (hΩ.pull Prod.fst PTree.self.fst) (by ptime)
  refine ⟨c', fun x => f x.1 (draw x), c, (PTime.substAlong (e' := enc) (f := f) hf Prod.fst PTree.self.fst hdraw).polyTime,
    fun a h => ?_, fun a h => (coinProb_eq_one fun _ => no a h _).ge⟩
  let toF2 : Bool ≃ F2 := ⟨F2.ofBool, F2.toBool, F2.toBool_ofBool, F2.ofBool_toBool⟩
  let read := (Equiv.piCongrRight fun _ : Idx (Ω a) => toF2).trans (bitsEquiv (Ω a)).symm.toEquiv
  calc (1 : ℝ) / poly c' (codeLength a) ≤ 1 / d a := one_div_le_one_div_of_le (Nat.cast_pos.2 (pos a)) (Nat.cast_le.2 (often a))
    _ ≤ (unif (Idx (Ω a) → Bool)).pr fun r => f a (read r) ∈ B.yes := (yes a h).trans (pr_unif_equiv read _).ge
    _ = _ := (coinProb_select (fun i => (place a i).val) (Fin.val_injective.comp (distinct a))
      (fun i => (place a i).2.trans_le (enough a)) _).symm

/-! ## Amplification -/

/-- The answer is right if the instance satisfies the promise. -/
def Right (A : PromiseProblem X) (a : X) (answer : Prop) : Prop := (a ∈ A.yes → answer) ∧ (a ∈ A.no → ¬answer)

/-- Except with probability `2⁻ˢ`, a random string gives the right answers on all instances of length at most `s`. -/
theorem all_at_once [Thresholds C] (h : A.InBP C) : ∃ (q : ℕ × X → List Bool → Prop) (M : ℕ → ℕ),
    PIn enc (fun x : (ℕ × X) × List Bool => q x.1 x.2) C ∧ PolyTime M ∧
      ∀ s N, M s ≤ N → (coinProb N fun r => ¬∀ a, codeLength a ≤ s → Right A a (q (s, a) r)) ≤ 1 / 2 ^ s := by
  -- Give `s` to the algorithm as part of its input, and make the error `2 ^ -(2s + 1)`.
  let padded : PromiseProblem (ℕ × X) := ⟨Prod.snd ⁻¹' A.yes, Prod.snd ⁻¹' A.no, fun x => A.disjoint x.2⟩
  have unpad : padded.ReducesTo A := ⟨Prod.snd, by polytime, fun _ => id, fun _ => id⟩
  obtain ⟨q, m, hq, hm, error⟩ := (unpad.inBP h).amplified (t := fun x => 2 * x.1 + 1) (by ptime)
  obtain ⟨b, hb, le⟩ := PBound.uniform (e := enc) (m := fun (s : ℕ) (a : X) => m (s, a))
    (hm.pull (fun x : Σ _ : ℕ, X => (x.1, x.2)) .self).pbound PTime.self.pbound
  obtain ⟨M, hM, le'⟩ := hb.exists_ptime
  refine ⟨q, M, hq.pull (fun x : (ℕ × X) × List Bool => ⟨x.1, x.2⟩) .self, hM.polyTime, fun s N enough => ?_⟩
  have rare (a : X) (short : codeLength a ≤ s) : (coinProb N fun r => ¬Right A a (q (s, a) r)) ≤ 1 / 2 ^ (2 * s + 1) := by
    obtain ⟨accepts, rejects⟩ := error (s, a) N ((le s a (codeLength_eq a ▸ short)).trans ((le' s).trans enough))
    by_cases hy : a ∈ A.yes
    · simp only [Right, hy, A.disjoint a hy, true_imp_iff, false_imp_iff, and_true, coinProb_not]
      exact sub_le_comm.1 (accepts hy)
    by_cases hn : a ∈ A.no
    · simp only [Right, hy, hn, true_imp_iff, false_imp_iff, true_and, not_not]
      exact rejects hn
    · exact (coinProb_eq_zero fun r => by simp [Right, hy, hn]).trans_le (by positivity)
  calc _ ≤ coinProb N fun r => ∃ w : List Bool, w.length ≤ s ∧ ∃ a, encode a = w ∧ ¬Right A a (q (s, a) r) :=
        coinProb_mono fun r _ h => not_not.1 fun none => h fun a short => not_not.1 fun wrong => none ⟨_, short, a, rfl, wrong⟩
    _ ≤ 2 ^ (s + 1) * (1 / 2 ^ (2 * s + 1)) := coinProb_exists_le s fun w short => by
        by_cases code : ∃ a : X, encode a = w
        · obtain ⟨a, rfl⟩ := code
          exact (coinProb_mono fun r _ ⟨a', eq, wrong⟩ => encode_injective eq ▸ wrong).trans (rare a short)
        · exact (coinProb_eq_zero fun r ⟨a, eq, _⟩ => code ⟨a, eq⟩).trans_le (by positivity)
    _ = 1 / 2 ^ s := by field_simp; ring

/-- So a random string answers all the queries `f a b` that an algorithm might ask on the input `a`, except with any given
inverse-polynomial probability. -/
theorem exists_oracle [Thresholds C] (h : B.InBP C) {β : X → Type} [∀ a, Coded (β a)] (f : ∀ a, β a → Y) {d : X → ℕ}
    (hβ : Bounded enc β) (hf : PTime (ext enc β) fun x => f x.1 x.2) (hd : PTime enc d) (pos : ∀ a, 0 < d a) :
    ∃ (O : Set (X × Y × List Bool)) (c : ℕ), PIn enc (· ∈ O) C ∧ ∀ a N, poly c (codeLength a) ≤ N →
      (coinProb N fun r => ¬∀ b, Right B (f a b) ((a, f a b, r) ∈ O)) ≤ 1 / d a := by
  obtain ⟨q, M, hq, hM, error⟩ := all_at_once h
  obtain ⟨b, hb, le⟩ := hf.codeLength.pbound.exists_forall_le hβ
  obtain ⟨s, hs, large⟩ := (hb.add hd.pbound).exists_ptime
  obtain ⟨c, enough⟩ := (hM.ptime.pull s hs).pbound.le_poly_size
  have := hs.polyTime
  refine ⟨{x | q (s x.1, x.2.1) x.2.2}, c,
    hq.pull _ (show PTime enc fun x : X × Y × List Bool => ((s x.1, x.2.1), x.2.2) by polytime), fun a N hN => ?_⟩
  refine (coinProb_mono fun r _ => mt fun all x => all _ ((le ⟨a, x⟩).trans (le_of_add_le_left (large a)))).trans
    ((error (s a) N ((enough a).trans hN)).trans (one_div_le_one_div_of_le (Nat.cast_pos.2 (pos a)) ?_))
  exact_mod_cast (le_of_add_le_right (large a)).trans Nat.lt_two_pow_self.le

/-- An event is at least as likely as one that implies it, less the chance that something goes wrong. -/
theorem coinProb_sub_le {N : ℕ} {F G good : List Bool → Prop} {ε : ℝ} (rare : (coinProb N fun r => ¬good r) ≤ ε)
    (h : ∀ r, good r → F r → G r) : coinProb N F - ε ≤ coinProb N G := by
  have : coinProb N F ≤ coinProb N fun r => G r ∨ ¬good r :=
    coinProb_mono fun r _ hF => (Classical.em (good r)).imp_left fun k => h r k hF
  linarith [this.trans coinProb_or_le]

/-- Run the reduction, and put its output to the oracle. The same coins serve for both, since the oracle is very probably right
on every output that the reduction can produce. -/
theorem OneSidedReduces.inBP [Thresholds C] (h : OneSidedReduces A B) (hB : B.InBP C) : A.InBP C := by
  obtain ⟨k, f, c, hf, yes, no⟩ := h
  let m (a : X) := poly c (codeLength a)
  let d (a : X) := 3 * poly k (codeLength a)
  have pos (a) : 0 < d a := Nat.mul_pos (by decide) (poly_codeLength_pos k a)
  obtain ⟨O, c', hO, error⟩ := exists_oracle hB (fun a (r : Fin (m a) → Bool) => f (a, List.ofFn r)) (by polytime) (by polytime)
    (by polytime) pos
  let N (a : X) := m a + poly c' (codeLength a)
  let output (a : X) (r : List Bool) := f (a, List.ofFn fun i : Fin (m a) => r.getD i false)
  have same (a) (S : Set Y) : (coinProb (N a) fun r => output a r ∈ S) = coinProb (m a) fun r => f (a, r) ∈ S :=
    coinProb_coinBlock (Nat.le_add_right ..) fun r => f (a, r) ∈ S
  replace error (a) := error a (N a) (Nat.le_add_left ..)
  refine .of_gap (m := N) (d := d) (fun a r => (a, output a r, r) ∈ O)
    (hO.pull _ (show PTime (ext enc fun _ : X => List Bool) fun x => (x.1, output x.1 x.2, x.2) by polytime)) (by polytime)
    (by polytime) (.const 1) pos (fun a h => ?_) fun a h => ?_
  · refine le_trans ?_ (coinProb_sub_le (F := fun r => output a r ∈ B.yes) (error a) fun r right => (right _).1)
    rw [same, le_sub_iff_add_le]
    refine le_trans (le_of_eq ?_) (yes a h)
    simp only [d]
    push_cast
    ring
  · have rejects := coinProb_sub_le (F := fun r => output a r ∈ B.no) (G := fun r => ¬(a, output a r, r) ∈ O) (error a)
      fun r right => (right _).2
    rw [same, coinProb_not] at rejects
    rw [Nat.cast_one]
    linarith [show (1 : ℝ) ≤ coinProb (m a) fun r => f (a, r) ∈ B.no from no a h]

theorem OneSidedReduces.inBPP (h : OneSidedReduces A B) (hB : B.InBPP) : A.InBPP := inBPP_iff.2 (h.inBP (inBPP_iff.1 hB))

/-! ## Circuits -/

/-- One string of advice serves for polynomially many runs. -/
instance : Thresholds (withAdvice P) where
  atLeast {α e k θ r} hk hθ h := by
    obtain ⟨V, hV, τ, size, eq⟩ := h.advised
    have := ptime_size (e := e)
    refine .of_advice τ size (n := fun a => (e a).size + 2 * k a + 2) (by ptime) <| PIn.congr
      (Thresholds.atLeast (r := fun a (i : Fin (k a)) => encode ((e a, i), τ ((e a).size + 2 * k a + 2)) ∈ V)
        (hk.pull (fun a => a) PTree.self.fst) (hθ.pull (fun a => a) PTree.self.fst)
        (.of_mem hV (PTime.encode ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd))))
      fun a => exists_congr fun S => and_congr_right fun _ => forall₂_congr fun i _ => eq ⟨a, i⟩ _ ?_
    change (e a).size + (enc i.val).size + 1 ≤ _
    rw [size_enc_nat]
    omega

/-- Two strings of advice can be given as one. -/
theorem withAdvice_withAdvice_subset [Robust C] : withAdvice (withAdvice C) ⊆ withAdvice C := fun L hL => by
  obtain ⟨V, hV, τ, size, eq⟩ := (mem_iff_pIn.1 hL).advised
  obtain ⟨V', hV', τ', size', eq'⟩ := (PIn.of_mem (e := (enc : Complexity.Tree × List Bool → _)) hV PTime.self.encode).advised
  obtain ⟨b, hb, large⟩ := ((PTime.self.pbound.add size).add (.const 1)).exists_ptime
  exact Robust.mem <| .of_advice (fun N => (τ N, τ' (b N))) (size.pair (PBound.pull size' b hb)) ptime_size
    ⟨V', hV', fun x => encode (enc (enc x, τ (enc x).size), τ' (b (enc x).size)),
      PTime.encode ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd),
      fun x => (eq x _ le_rfl).trans (eq' _ _ (large (enc x).size))⟩

theorem hasSmallCircuits_iff : HasSmallCircuits A ↔ A.SeparatedIn (withAdvice P) := by
  rw [HasSmallCircuits, PPoly_eq_withAdvice]
  refine ⟨fun ⟨L, hL, right⟩ => ⟨_, .of_mem hL PTime.self.encode, right⟩, fun ⟨p, hp, yes, no⟩ => ?_⟩
  obtain ⟨L, hL, eq⟩ := hp.exists_lang
  exact ⟨L, hL, fun a h => (eq a).1 (yes a h), fun a h => mt (eq a).2 (no a h)⟩

/-- The reduction gives randomized circuits, and by Adleman's argument their random bits can be fixed. -/
theorem OneSidedReduces.hasSmallCircuits (h : OneSidedReduces A B) (hB : HasSmallCircuits B) : HasSmallCircuits A :=
  hasSmallCircuits_iff.2 ((h.inBP (hasSmallCircuits_iff.1 hB).inBP).separatedIn_withAdvice.mono withAdvice_withAdvice_subset)

end DecodingHard
