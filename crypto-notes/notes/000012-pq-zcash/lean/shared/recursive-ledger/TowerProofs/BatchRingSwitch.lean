import TowerProofs.PinnedCommitment
import RingSwitch
/-! Batching of pending claims and the ring switch. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K)
def Bit (x : K) : Prop := x = 0 ∨ x = 1
theorem Bit.mul {x y : K} (a : Bit x) (b : Bit y) : Bit (x * y) := by rcases a with rfl | rfl <;> simp [Bit] <;> exact b
theorem Bit.add {x y : K} (a : Bit x) (b : Bit y) : Bit (x + y) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp [Bit, CharTwo.add_self_eq_zero]
theorem Bit.sum {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i ∈ s, Bit (f i)) : Bit (∑ i ∈ s, f i) :=
  sum_induction f Bit (fun _ _ => Bit.add) (.inl rfl) h
theorem Bit.pow {x : K} (h : Bit x) (j) : x ^ 2 ^ j = x := LeafProofGame.bit_pow h j
theorem fr_sum {ι : Type} (s : Finset ι) (f : ι → K) (j) : (∑ i ∈ s, f i) ^ 2 ^ j = ∑ i ∈ s, f i ^ 2 ^ j := sum_pow_char_pow 2 j s f
theorem sum_split {M : Type} [AddCommMonoid M] (a n : ℕ) (f : ℕ → M) : ∑ x ∈ range (a * n), f x = ∑ j ∈ range n, ∑ i ∈ range a, f (i + a * j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp only [add_comm (a * n)]
theorem mle_add {K : Type} [Field K] (rs) (f g : ℕ → K) : folds rs (fun i => f i + g i) 0 = folds rs f 0 + folds rs g 0 := by
  simpa [mle] using mle_lin rs f g 1 1
/-- challenges in K behind g ground bits -/
structure Src (K Cell : Type) where
  ch : ℕ → Cell → Option K
  chv : ℕ → (n : ℕ) → Cell → Option (Fin n → K)
def Src.OK [Fintype Cell] (s : Src K Cell) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ g ≤ 8, Draw ε (2 ^ g / Fintype.card K) (s.ch g) ∧ ∀ n ≤ 64, Draw ε (2 ^ g / Fintype.card K) (s.chv g n)
/-- how the 2048 bits of a block, in round order, split into symbol g < 64 and coordinate c < 32 -/
structure Split (K : Type) [Field K] where
  (ug uc : ℕ → ℕ)
  (xg xc : List K → List K)
  eq : ∀ r : List K, r.length = 11 → ∀ F : ℕ → ℕ → K, mle r (fun u => F (ug u) (uc u)) = ∑ c ∈ range 32, eqT (xc r) c * ∑ g ∈ range 64, eqT (xg r) g * F g c
/-- a pending pair: claim number, form on the 2048 bits, weight on the blocks -/
structure Pair (K : Type) where
  c : ℕ
  (U w : ℕ → K)
  /-- public part of the folded table, added by the verifier -/
  pb : ℕ → K
/-- fold of the bit table under a weight -/
def Sf (nJ : ℕ) (W : ℕ → ℕ → K) (w : ℕ → K) (u : ℕ) : K := ∑ J ∈ range (2 ^ nJ), w J * W J u
variable (s : Src K Cell) (sp : Split K) (TF : ℕ → K)
noncomputable def batch (nc np : ℕ) (CL : ℕ → K) (P : ℕ → Pair K) : IP Msg Cell ((ℕ → K) × K) :=
  chal (s.ch 3) fun mu => (qrounds dK (s.ch 1) 11 (∑ c ∈ range nc, mu ^ c * CL c)).bind fun r => send (16 * np) fun a =>
  check (r.2 = ∑ k ∈ range np, mu ^ (P k).c * (mle r.1 (P k).U * (dK a k + mle r.1 (P k).pb))) <| chal (s.ch 3) fun nu => send 512 fun m =>
  check (∑ k ∈ range np, nu ^ k * dK a k = ∑ c ∈ range 32, eqT (sp.xc r.1) c * dK m c) <| chal (s.chv 0 32) fun sg =>
  .ret (fun i => ∑ j, sg j * ((∑ k ∈ range np, nu ^ k * (P k).w (i / 64)) * eqT (sp.xg r.1) (i % 64)) ^ 2 ^ (j : ℕ),
    ∑ j, sg j * ∑ c ∈ range 32, TF c * dK m c ^ 2 ^ (j : ℕ))
/-- subset sums of TF are distinct -/
def Indep (TF : ℕ → K) : Prop := Function.Injective fun T : Finset (Fin 32) => ∑ i ∈ T, TF i
theorem moore {TF : ℕ → K} (h : Indep TF) {e : ℕ → K} (n : ∃ c < 32, e c ≠ 0) : ∃ j < 32, ∑ c ∈ range 32, TF c * e c ^ 2 ^ j ≠ 0 := by
  by_contra x; push Not at x
  obtain ⟨c, hc, n⟩ := n
  choose γ hγ using fun (j i : Fin 32) => (Finite.surjective_of_injective (LeafProofGame.frob_inj (F := K) j)) (TF i)
  refine n (congrFun (LeafProofGame.moore_inj 31 (fun i => TF i) h γ hγ (fun i => e i) fun j => ?_) ⟨c, hc⟩)
  apply LeafProofGame.frob_inj (j : ℕ)
  have := x j j.2
  rw [← Fin.sum_univ_eq_sum_range (fun c => TF c * e c ^ 2 ^ (j : ℕ))] at this
  simp only at hγ
  simp only [fr_sum, mul_pow, hγ, this]; exact (zero_pow (by positivity)).symm
variable [Fintype Cell] {ε : ℝ} {s}
theorem Src.OK.d (h : s.OK ε) (g : ℕ) {a : ℝ} (l : g ≤ 8 := by norm_num) (e : a ≤ 2 ^ g := by norm_num) : Draw ε (a / Fintype.card K) (s.ch g) :=
  (h.2 g l).1.le (by gcongr)
theorem Src.OK.v (h : s.OK ε) (g : ℕ) {n} {a : ℝ} (m : n ≤ 64) (e : a ≤ 2 ^ g) (l : g ≤ 8 := by norm_num) : Draw ε (a / Fintype.card K) (s.chv g n) :=
  ((h.2 g l).2 n m).le (by gcongr)
theorem pow_ne {n : ℕ} {a b : ℕ → K} (h : ∃ i < n, a i ≠ b i) {m : ℝ} (l : n ≤ m + 1) :
    (pr fun x : K => ∑ i ∈ range n, x ^ i * a i = ∑ i ∈ range n, x ^ i * b i) ≤ m / Fintype.card K := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine le_trans (pr_mono fun x e => ?_) ((pow_pr n (fun i => a i - b i) ⟨i, by omega, sub_ne_zero.mpr h⟩).trans ?_)
  · simp only [mul_sub, sum_sub_distrib, e, sub_self]
  · gcongr; push_cast at l; linarith
theorem ex_ne {n : ℕ} {a b : ℕ → K} {F : ℕ → K → K} (h : ∑ i ∈ range n, F i (a i) ≠ ∑ i ∈ range n, F i (b i)) : ∃ i < n, a i ≠ b i := by
  by_contra x; push Not at x; exact h (sum_congr rfl fun i hi => by rw [x i (mem_range.mp hi)])
/-- batching and the ring switch: a false pending claim leaves a false linear claim on the symbols -/
theorem batch_safe (hs : s.OK ε) (hT : Indep TF) {nc np nJ CL} {P : ℕ → Pair K} (h1 : nc ≤ 9) (h2 : np ≤ 9) (hP : ∀ k < np, (P k).c < nc)
    {B : ℕ → ℕ → ℕ → K} (hB : ∀ J g c, Bit (B J g c)) {f : ℕ → K} (hf : ∀ i, f i = ∑ c ∈ range 32, TF c * B (i / 64) (i % 64) c)
    (h : ∃ c < nc, CL c ≠ ∑ k ∈ range np with (P k).c = c, ip 11 (P k).U fun u => Sf nJ (fun J u => B J (sp.ug u) (sp.uc u)) (P k).w u + (P k).pb u) :
    Safe ε (fun o => o.2 ≠ ip (6 + nJ) o.1 f) (batch dK s sp TF nc np CL P) := by
  set S := fun k => Sf nJ (fun J u => B J (sp.ug u) (sp.uc u)) (P k).w
  refine safe_chal (hs.d 3) _ (pow_ne h (m := 8) (by exact_mod_cast h1)) fun mu x => ?_
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ k ∈ range np, mu ^ (P k).c * ip n (folds rs (P k).U) (folds rs fun u => S k u + (P k).pb u))
    (fun n rs => Deg.sum _ fun k _ => Deg.cmul _ (by simpa using ip_deg _ _ _))
    (fun n rs => by simp only [folds_snoc, ip_succ n, mul_add, sum_add_distrib]) (fun e => x ?_)).bind fun r y a => safe_check fun c1 => ?_
  · rw [e, ← sum_fiberwise_of_maps_to (g := fun k => (P k).c) (t := range nc) fun k hk => mem_range.mpr (hP k (mem_range.mp hk))]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]; rfl
  have : ∃ k < np, dK a k ≠ mle r.1 (S k) := ex_ne (F := fun k x => mu ^ (P k).c * (mle r.1 (P k).U * (x + mle r.1 (P k).pb))) (by
    rw [← c1]; simpa [ip, ← mle_add, mle] using y.1)
  refine safe_chal (hs.d 3) _ (pow_ne this (m := 8) (by exact_mod_cast h2)) fun nu x m => safe_check fun c2 => ?_
  set w := fun J => ∑ k ∈ range np, nu ^ k * (P k).w J
  let t := fun c => ∑ g ∈ range 64, eqT (sp.xg r.1) g * ∑ J ∈ range (2 ^ nJ), w J * B J g c
  have : ∃ c < 32, dK m c ≠ t c := ex_ne (F := fun c x => eqT (sp.xc r.1) c * x) (by
    rw [← c2, ← sp.eq r.1 y.2 fun g c => ∑ J ∈ range (2 ^ nJ), w J * B J g c]
    refine fun e => x (e.trans ?_)
    rw [mle]; simp only [mle, ← folds_sum]; congr; funext u
    simp only [S, Sf, w, mul_sum, sum_mul, mul_assoc]; rw [sum_comm])
  refine safe_chal (hs.v 0 (by norm_num) le_rfl) _ (by simpa using (aff_pr 32 0 (fun j => ∑ c ∈ range 32, TF c * (dK m c - t c) ^ 2 ^ j)
    (.inr (moore hT (this.imp fun c h => ⟨h.1, sub_ne_zero.mpr h.2⟩))))) fun sg x e => x ?_
  simp only [sub_pow_char_pow, mul_sub, sum_sub_distrib, sub_eq_zero]
  refine e.trans ?_
  simp only [ip, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← mul_sum]; congr 1
  rw [pow_add, sum_split]
  simp only [t, fr_sum (range 64), fr_sum (range (2 ^ nJ)), mul_pow, (hB _ _ _).pow, mul_sum, hf]
  rw [sum_comm (s := range 32), sum_comm]
  refine sum_congr rfl fun g hg => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun J _ => ?_
  have := mem_range.mp hg
  rw [show (g + 2 ^ 6 * J) / 64 = J by omega, show (g + 2 ^ 6 * J) % 64 = g by omega]
  simp only [← mul_assoc, ← sum_mul, mul_pow, w]; ring
/-- weights by places; an absent place reads 0 -/
noncomputable def push {ι : Type} (I : Finset ι) (co : ι → K) (pl : ι → Option ℕ) (J : ℕ) : K := ∑ x ∈ I, if pl x = some J then co x else 0
def rd (nJ : ℕ) (W : ℕ → ℕ → K) : Option ℕ → ℕ → K
  | none, _ => 0
  | some J, u => if J < 2 ^ nJ then W J u else 0
theorem Sf_push {ι : Type} (I : Finset ι) (co : ι → K) (pl nJ W u) : Sf nJ W (push I co pl) u = ∑ x ∈ I, co x * rd nJ W (pl x) u := by
  simp only [Sf, push, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  cases pl x <;> simp [rd]
theorem rd_bit {nJ} {W : ℕ → ℕ → K} (h : ∀ J u, Bit (W J u)) (p u) : Bit (rd nJ W p u) := by
  cases p <;> simp only [rd]
  · exact .inl rfl
  · split_ifs; exacts [h _ _, .inl rfl]
#print axioms batch_safe
end TowerProofs
