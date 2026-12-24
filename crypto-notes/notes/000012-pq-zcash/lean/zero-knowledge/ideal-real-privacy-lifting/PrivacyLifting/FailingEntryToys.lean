import PrivacyLifting.EntryPassBound
import PrivacyLifting.ThreeSwapLift
import PrivacyLifting.ComposedSearchToys
/-! Toys and mutants for the statements on entries that may fail, Keep and the three swaps. Each `Dial` definition is the statement with one constant or hypothesis made a parameter. -/
open Finset Classical
noncomputable section
namespace SearchSampler
variable {X Y : Type}
theorem pr_and [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ) (F : Y → Prop) (G : X → Prop) :
    pr (both p q) (fun e => F e.2 ∧ G e.1) = pr p G * pr q F := by
  simp only [pr_eq, both, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by by_cases a : F y <;> by_cases b : G x <;> simp [ind, a, b]
theorem pr_fst' [Fintype X] [Fintype Y] (p : X → ℝ) {q : Y → ℝ} (hq : IsLaw q) (G : X → Prop) : pr (both p q) (fun e => G e.1) = pr p G := by
  simp only [pr_eq, both, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by rw [← sum_mul, ← mul_sum, hq.2, mul_one]
theorem pr_snd' [Fintype X] [Fintype Y] {p : X → ℝ} (hp : IsLaw p) (q : Y → ℝ) (F : Y → Prop) : pr (both p q) (fun e => F e.2) = pr q F := by
  rw [pr_both]; simp only []; rw [← sum_mul, hp.2, one_mul]
def Tw : Wd → ℝ := fun _ => 1 / 1024
theorem lawT : IsLaw Tw := ⟨fun _ => by norm_num [Tw], by simp [Tw]⟩
theorem law3 : IsLaw (both Tw (both Tw Tw)) := law_both lawT (law_both lawT lawT)
theorem last3 (v : Wd) : pr (both Tw (both Tw Tw)) (fun t => t.2.2 = v) = 1 / 1024 := by simp only [pr_both, pr_point]; simp [Tw]
def bit (p : ℝ) (y : Bool) : ℝ := if y then p else 1 - p
theorem law_bit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLaw (bit p) := ⟨fun y => by cases y <;> simp [bit, h0, h1], by simp [bit]⟩

def PassAnyDial (φ : Prop → Prop) : Prop := ∀ (W V E A Ω : Type) [Fintype W] [Fintype V] [Fintype E] [Fintype Ω] (h : W × W × W → V) (ν : E → ℝ) (t : E → W × W × W) (pass : A → E → Prop) (Q : W × W → ℝ) (μ : Ω → ℝ)
  (N N' n ρ : ℕ) (w : Ω → Fin ρ → W) (a : Ω → Fin ρ → A) (εR ε' : ℝ), IsLaw ν → IsLaw Q → IsLaw μ → 2 * √N' + 1 ≤ n → let δ : ℝ := 1 / Fintype.card V; let π := fun a v => pr ν (fun e => φ (pass a e) ∧ h (t e) = v)
  pr μ (fun ω => ∃ r, 1 / 8 < pr Q (fun u => π (a ω r) (h (w ω r, u)) < δ / 2)) ≤ εR → (∀ r, pr (both μ (iid Q n)) (fun z => Rep fun i => h (w z.1 r, z.2 i)) ≤ ε') →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => ∃ r, MissP (fun i => h (w z.1 r, z.2.1 r i)) (fun j => h (t (z.2.2 j))) (fun j => pass (a z.1 r) (z.2.2 j))) ≤ εR + ρ * (Real.exp (-N' / 32) + 5 * ε' + Real.exp (-δ * N * N' / 4))
theorem dial_passAny : PassAnyDial id ↔ PassAny := Iff.rfl
/-- Toy: 1024 words, half the entries fail, every upload is spread, bound 0.93. -/
theorem toy_passAny : pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid Qu 16) 1) (iid (both (both Tw (both Tw Tw)) (bit (1 / 2))) 4096)))
    (fun z => ∃ r, MissP (fun i => (z.2.1 r i).2) (fun j => (z.2.2 j).1.2.2) (fun j => (z.2.2 j).2 = true)) ≤ 93 / 100 := by
  have p : ∀ v, pr (both (both Tw (both Tw Tw)) (bit (1 / 2))) (fun e => e.2 = true ∧ e.1.2.2 = v) = 1 / 2048 := fun v => by
    rw [pr_and _ _ (· = true) (fun t : Wd × Wd × Wd => t.2.2 = v), last3, pr_point]; norm_num [bit]
  have := passAny Wd Wd _ Unit Unit (fun t => t.2.2) _ Prod.fst (fun _ e => e.2 = true) Qu (fun _ => 1) 4096 16 9 1 (fun _ _ => 0) (fun _ _ => ()) 0 (81 / 2048)
    (law_both law3 (law_bit (p := 1 / 2) (by norm_num) (by norm_num))) lawQ unit_law sq16
    (by simp only [p]; norm_num [pr]) (fun _ => repQ (fun x => x) fun _ _ e => e)
  refine this.trans (le_trans (le_of_eq ?_) nums)
  simp; norm_num
/-- Mutant: spread read on all entries, passing or not. -/
theorem mutant_spread_ignores_pass : ¬ PassAnyDial (fun _ => True) := fun hm => by
  have := hm Wd Wd _ Unit Unit (fun t => t.2.2) _ (fun t => t) (fun _ _ => False) Qu (fun _ => 1) 4096 16 9 1 (fun _ _ => 0) (fun _ _ => ()) 0 (81 / 2048)
    law3 lawQ unit_law sq16 (by simp only [true_and, last3]; norm_num [pr]) (fun _ => repQ (fun x => x) fun _ _ e => e)
  rw [pr_all (law_both unit_law (law_both (law_iid (law_iid lawQ 16) 1) (law_iid law3 4096))) fun z => ⟨0, fun _ _ c => c.elim⟩] at this
  have := this.trans (le_trans (le_of_eq (by simp; norm_num)) nums)
  norm_num at this

def PassFixedDial (c : ℝ) : Prop := ∀ (W V E : Type) [Fintype W] [Fintype V] [Fintype E] (h : W × W × W → V) (T : W → ℝ) (ν : E → ℝ) (t : E → W × W × W) (pass : E → Prop) (N N' n : ℕ) (τ : ℝ),
  IsLaw T → IsLaw ν → 0 ≤ τ → 2 * √N' + 1 ≤ n → let U := both T T; (∀ x, pr ν (fun e => t e = x) = both T U x) → let ε' := pr (both T (iid U n)) (fun z => Rep fun i => h (z.1, z.2 i))
  pr (both T (both (iid U N') (iid ν N))) (fun z => MissP (fun i => h (z.1, z.2.1 i)) (fun j => h (t (z.2.2 j))) (fun j => pass (z.2.2 j))) ≤ 4 * τ + 5 * ε' + Real.exp (-τ * (1 / Fintype.card V) * N * N' / 2) + c * pr ν (fun e => ¬ pass e)
theorem dial_passFixed : PassFixedDial 4 ↔ PassFixed := Iff.rfl
theorem numsFixed : 4 * (1 / 16 : ℝ) + 5 * pr (both Tw (iid (both Tw Tw) 9)) (fun z => Rep fun i => (z.2 i).2) +
    Real.exp (-(1 / 16) * (1 / Fintype.card Wd) * (8192 : ℕ) * (16 : ℕ) / 2) ≤ 13 / 20 := by
  have e : both Tw Tw = Qu := by funext u; norm_num [both, Tw, Qu]
  have r := repQ (fun x => x) fun _ _ e => e
  rw [pr_snd' unit_law _ (fun b : Fin 9 → Wd × Wd => Rep fun i => (b i).2)] at r
  rw [e, pr_snd' lawT _ (fun b : Fin 9 → Wd × Wd => Rep fun i => (b i).2)]
  have x : (-(1 / 16 : ℝ) * (1 / Fintype.card Wd) * (8192 : ℕ) * (16 : ℕ) / 2) = -4 := by simp; norm_num
  have b := exp_neg_le (y := 4) (by norm_num)
  rw [x]; norm_num at b ⊢; linarith
/-- Toy: entries fail with chance 1/16, bound 0.9. -/
theorem toy_passFixed : pr (both Tw (both (iid (both Tw Tw) 16) (iid (both (both Tw (both Tw Tw)) (bit (15 / 16))) 8192)))
    (fun z => MissP (fun i => (z.2.1 i).2) (fun j => (z.2.2 j).1.2.2) (fun j => (z.2.2 j).2 = true)) ≤ 9 / 10 := by
  have hb := law_bit (p := 15 / 16) (by norm_num) (by norm_num)
  have := passFixed Wd Wd _ (fun t => t.2.2) Tw _ Prod.fst (fun e => e.2 = true) 8192 16 9 (1 / 16) lawT (law_both law3 hb) (by norm_num) sq16
    (fun x => by rw [pr_fst' _ hb (· = x), pr_point])
  have p : pr (both (both Tw (both Tw Tw)) (bit (15 / 16))) (fun e => ¬ e.2 = true) = 1 / 16 := by
    rw [pr_snd' law3 _ (fun b => ¬ b = true)]; simp [pr, bit]; norm_num
  refine this.trans ?_
  rw [p]; linarith [numsFixed]
/-- Mutant: no term for failing entries. -/
theorem mutant_no_fail_term : ¬ PassFixedDial 0 := fun hm => by
  have := hm Wd Wd _ (fun t => t.2.2) Tw _ (fun t => t) (fun _ => False) 8192 16 9 (1 / 16) lawT law3 (by norm_num) sq16 (fun x => pr_point _ x)
  simp only [zero_mul, add_zero] at this
  rw [pr_all (law_both lawT (law_both (law_iid (law_both lawT lawT) 16) (law_iid law3 8192))) (by intro z _ _ c; exact c.elim)] at this
  linarith [numsFixed]

def StopDial (φ : Prop → Prop) (m : ∀ {X Y : Type}, (X → ℝ) → (Y → ℝ) → X ⊕ Y → ℝ) : Prop := ∀ (W V E Ω : Type) [Fintype W] [Fintype E] [Fintype Ω] (h : W × W × W → V) (ν : E → ℝ) (t : E → W × W × W) (Q : W × W → ℝ) (μ : Ω → ℝ) (N N' J k n ρ : ℕ) (w : Ω → Fin ρ → W) (ε : ℝ),
  IsLaw ν → IsLaw Q → IsLaw μ → 0 < J → φ (N * N' ≤ k * J) → 2 * √k + 1 ≤ n → (∀ r, pr (both μ (iid (m Q ν) n)) (fun z => Rep fun i => h ((z.2 i).elim (fun u => (w z.1 r, u)) t)) ≤ ε) →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => J ≤ (univ.filter fun x : Fin ρ × Fin N' × Fin N => h (w z.1 x.1, z.2.1 x.1 x.2.1) = h (t (z.2.2 x.2.2))).card) ≤ 5 * ρ * ε
theorem dial_stop : StopDial id @coin ↔ Stop := Iff.rfl
/-- Toy: 16 tries, 16 entries, cap 16, 1024 values: bound 1/5. -/
theorem toy_stop : pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid Qu 16) 1) (iid Qu 16)))
    (fun z => 16 ≤ (univ.filter fun x : Fin 1 × Fin 16 × Fin 16 => (z.2.1 x.1 x.2.1).2 = (z.2.2 x.2.2).2).card) ≤ 1 / 5 := by
  have hC := law_coin lawQ lawQ
  let F : (Wd × Wd) ⊕ (Wd × Wd) → Wd := fun x => (x.elim (fun u => ((0 : Wd), u)) (fun u => ((0 : Wd), u))).2.2
  have q : ∀ v : Wd, ∑ u, Qu u * ind (v = u.2) = 1 / 1024 := fun v => by simp [ind, Qu, Fintype.sum_prod_type]; norm_num
  have a : ∀ v, pr (coin Qu Qu) (fun y => v = F y) = 1 / 1024 := fun v => by
    rw [pr_eq, avg_coin]; simp only [F, Sum.elim_inl, Sum.elim_inr, q]; norm_num
  have := stopBound Wd Wd _ Unit (fun t => t.2.2) Qu (fun u => (0, u)) Qu (fun _ => 1) 16 16 16 16 9 1 (fun _ _ => 0) (81 / 2048)
    lawQ lawQ unit_law (by norm_num) le_rfl sq16 (fun _ => by
      rw [pr_snd' unit_law _ (fun b : Fin 9 → _ => Rep fun i => F (b i))]
      refine (rep_le hC F 9).trans (le_of_eq ?_)
      rw [pr_both]; simp only [a]; rw [← sum_mul, hC.2]; norm_num)
  refine le_trans (by convert this) (by norm_num : (5 : ℝ) * (1 : ℕ) * (81 / 2048) ≤ 1 / 5)
/-- Mutant: the number of draws is not tied to NN'/J. -/
theorem mutant_no_link : ¬ StopDial (fun _ => True) @coin := fun hm => by
  have u2 := law_both unit_law unit_law
  have := hm Unit Unit Unit Unit (fun _ => ()) _ (fun _ => ((), (), ())) _ _ 1 1 1 0 1 1 (fun _ _ => ()) 0 unit_law u2 unit_law one_pos trivial (by simp)
    (fun _ => by simp [pr, Rep])
  rw [pr_all (law_both unit_law (law_both (law_iid (law_iid u2 1) 1) (law_iid unit_law 1))) fun z => by simp] at this
  norm_num at this

/-- Toy: after the one planted meeting, Keep takes the word 4 out of the list named for 1, 2, 3. -/
theorem toy_keep : Keep Hone (L Hone [1, 2, 3]) 4 (L Hone [4]) := (keepMet ℕ Hone 1 2 3 4 5 6 (by norm_num) (Or.inl hone_meet)).1
/-- Mutants: no meeting; the word 0. -/
theorem mutant_keep_no_meeting : ¬ Keep Hinj (L Hinj [1, 2, 3]) 4 (L Hinj [4]) := by
  rintro ⟨-, ⟨d, r, -, p, e⟩, -⟩
  simp only [L, show Hinj.ls = Nat.pair from rfl, Nat.pair_eq_pair] at e
  obtain ⟨rfl, e⟩ := e
  cases p with | chunk c _ m =>
  have e : [1, 2, 3] ++ List.replicate 13 0 = c := Encodable.encode_injective e
  subst e
  simp at m
theorem mutant_keep_zero : ¬ ∀ (W : Type) [Zero W] (H : Hs W) (x y z w u v : W),
    hch H [x, y, z] = hch H [w, u, v] → Keep H (L H [x, y, z]) w (L H [w]) := fun hm => (hm ℕ Hinj 0 0 0 0 0 0 rfl).1 rfl

def Lift3Dial (c : ℝ) : Prop := ∀ (S X Y : Type) [Fintype S] [Fintype Y] (μ μ' : S → ℝ) (next next' : S → Y → S) (halt flag out fail up halt' flag' out' : S → Prop) (hdr hdr' : S → X) (D : X → Y → ℝ) (K KS K' : S → Y → ℝ) (δ ξ : ℝ) (R : ℕ),
  0 ≤ δ → IsLaw μ → IsLaw μ' → (∀ x, IsLaw (D x)) → (∀ s, IsLaw (K s) ∧ IsLaw (KS s) ∧ IsLaw (K' s)) → let C := fun p q : Y → ℝ => (∀ y, q y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / q y) ≤ δ; let G := play R μ next; let G' := play R μ' next'
  (∀ s, ¬ (halt s ∨ fail s ∨ flag s) → if up s then C (K s) (D (hdr s)) ∧ C (KS s) (D (hdr s)) else KS s = K s) → (∀ s, ¬ halt' s → C (K' s) (D (hdr' s))) → G (halt ⊔ fail) flag out KS ≤ G' halt' flag' out' K' + ξ →
  G halt flag out K ≤ G' ⊥ ⊥ out' (fun s => D (hdr' s)) + (G halt fail ⊥ K + c * √(R * δ / 2) + ξ + G' halt' flag' ⊥ K')     -- p(β) + P_S + 3η + Zε + (φ + ζ1)
theorem dial_lift3 : Lift3Dial 3 ↔ Lift3 := Iff.rfl
theorem klb {p q : ℝ} (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) (h : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) ≤ 1 / 24) :
    (∀ y, bit q y = 0 → bit p y = 0) ∧ ∑ y, bit p y * Real.log (bit p y / bit q y) ≤ 1 / 24 := by
  refine ⟨fun y e => by cases y <;> simp [bit] at e <;> linarith, ?_⟩
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos p0 q0)) p0.le
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr p1) (sub_pos.mpr q1))) (sub_pos.mpr p1).le
  simp only [Fintype.sum_bool, bit, if_true, Bool.false_eq_true, if_false]
  linarith
/-- One upload; real 0.7, its law 0.6, sampler 0.5, last law 0.4; δ = 1/24. All premises hold, the gap is 0.3. -/
theorem inst_lift3 {c : ℝ} (hm : Lift3Dial c) : (7 / 10 : ℝ) ≤ 2 / 5 + c * √(1 / 48) := by
  have hb := law_bit (p := 1 / 2) (by norm_num) (by norm_num)
  have := hm Bool Bool Bool (bit (1 / 2)) (bit (1 / 2)) (fun _ y => y) (fun _ y => y) ⊥ ⊥ (· = true) ⊥ (fun _ => True) ⊥ ⊥ (· = true) (fun _ => true) (fun _ => false)
    (fun x => bit (bit (3 / 5) x)) (fun _ => bit (7 / 10)) (fun _ => bit (1 / 2)) (fun _ => bit (1 / 2)) (1 / 24) 0 1 (by norm_num) hb hb
    (fun x => by cases x <;> exact law_bit (by norm_num [bit]) (by norm_num [bit]))
    (fun _ => ⟨law_bit (by norm_num) (by norm_num), hb, hb⟩)
    (fun _ _ => by
      rw [if_pos trivial]
      exact ⟨klb (by norm_num) (by norm_num) (by norm_num [bit]) (by norm_num [bit]) (by norm_num [bit]),
        klb (by norm_num) (by norm_num) (by norm_num [bit]) (by norm_num [bit]) (by norm_num [bit])⟩)
    (fun _ _ => klb (by norm_num) (by norm_num) (by norm_num [bit]) (by norm_num [bit]) (by norm_num [bit])) (by simp)
  rw [show ((1 : ℕ) : ℝ) * (1 / 24) / 2 = 1 / 48 by norm_num] at this
  generalize √(1 / 48 : ℝ) = r at this ⊢
  simp [play, run, bit] at this
  linarith
theorem r48 : √(1 / 48 : ℝ) < 3 / 20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
/-- The instance of inst_lift3: the three divergences, the first and the last play, and the bound between them, below 1. -/
theorem toy_lift3 : let C := fun p q : Bool → ℝ => (∀ y, q y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / q y) ≤ 1 / 24
    let G := fun p => play 1 (bit (1 / 2)) (fun _ y => y) ⊥ ⊥ (· = true) (fun _ => bit p)
    (C (bit (7 / 10)) (bit (3 / 5)) ∧ C (bit (1 / 2)) (bit (3 / 5)) ∧ C (bit (1 / 2)) (bit (2 / 5))) ∧
    G (7 / 10) = 7 / 10 ∧ G (2 / 5) = 2 / 5 ∧ G (7 / 10) ≤ G (2 / 5) + 3 * √(1 / 48) ∧ G (2 / 5) + 3 * √(1 / 48) < 1 := by
  intro C G
  have g : ∀ p, G p = p := fun p => by simp [G, play, run, bit]; ring
  simp only [g]
  exact ⟨⟨klb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), klb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    klb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩, trivial, trivial, inst_lift3 lift3, by linarith [r48]⟩
/-- Mutant: 2η in place of 3η (false for Lift3, where the hops may change headers). -/
theorem mutant_two_eta : ¬ Lift3Dial 2 := fun hm => by linarith [inst_lift3 hm, r48]
end SearchSampler
