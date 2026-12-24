-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthFloors
import SignatureFloors.ReplayTokens
import SignatureFloors.ReplayScales
import SignatureFloors.AdaptiveLengthStatement
/-! The parameters of the forger for adaptive verifiers. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma af_B {n l v k J : ℕ} {η γ w T N g p z : ℝ} (hn : n ≤ 2 ^ (l + 1)) (η0 : 0 < η) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    (w0 : 0 < w) (T0 : 0 < T) (hT : T ≤ N) (p1 : 1 ≤ p) (z0 : 0 ≤ z) (hz : z ≤ p) (hg : (2 : ℝ) ^ γ ≤ g)
    (hl : l + 1 + v * Real.logb 2 w + Real.logb 2 (32 / η) ≤ J * k * (γ - 2 * Real.logb 2 N)) :
    n * (w ^ v * (T ^ (2 * k) * (1 / (g * p ^ 2) ^ k * z)) ^ J) ≤ η / 32 * (1 / p) := by
  have N0 : 0 < N := T0.trans_le hT
  have G0 : (0 : ℝ) < 2 ^ γ := by positivity
  have a : (n : ℝ) * w ^ v * (32 / η) ≤ (2 ^ γ / N ^ 2) ^ (k * J) := by
    have e : ∀ x : ℝ, 0 < x → ∀ m : ℕ, (2 : ℝ) ^ (m * Real.logb 2 x) = x ^ m := fun x hx m => by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num) hx, Real.rpow_natCast]
    calc _ ≤ (2 : ℝ) ^ (l + 1) * w ^ v * (32 / η) := by gcongr; exact_mod_cast hn
      _ = 2 ^ ((l : ℝ) + 1 + v * Real.logb 2 w + Real.logb 2 (32 / η)) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, e w w0,
            Real.rpow_logb two_pos (by norm_num) (by positivity), ← Real.rpow_natCast 2]; push_cast; rfl
      _ ≤ 2 ^ ((γ - (2 : ℕ) * Real.logb 2 N) * (k * J : ℕ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = _ := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_sub two_pos, e N N0]
  generalize (2 : ℝ) ^ γ = G at *
  have g0 : 0 < g := G0.trans_le hg
  have b : T ^ (2 * k) * (1 / (g * p ^ 2) ^ k * z) ≤ 1 / (G / N ^ 2) ^ k * (1 / p) := by
    calc _ ≤ N ^ (2 * k) * (1 / (G * p ^ 2) ^ k * p) := by gcongr
      _ = 1 / (G / N ^ 2) ^ k * (p / (p ^ 2) ^ k) := by rw [div_pow, mul_pow, pow_mul]; field_simp
      _ ≤ 1 / (G / N ^ 2) ^ k * (p / p ^ 2) := by gcongr; exact le_self_pow₀ (one_le_pow₀ p1) (by omega)
      _ = _ := by field_simp
  calc _ ≤ n * (w ^ v * (1 / (G / N ^ 2) ^ k * (1 / p)) ^ J) := by gcongr
    _ = n * w ^ v / (G / N ^ 2) ^ (k * J) * (1 / p) ^ J := by rw [mul_pow, one_div_pow, ← pow_mul]; ring
    _ ≤ _ := by
        refine mul_le_mul ?_ (pow_le_of_le_one (by positivity) ((div_le_one (by linarith)).2 p1) (by omega))
          (by positivity) (by positivity)
        rw [← mul_div_assoc, div_le_iff₀ η0] at a
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

section
variable {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y]
/-- the cells that t reads on some oracle with property P -/
def Q.reach {α : Type} (t : Q X Y α) (P : (X → Y) → Prop) : Finset X := univ.filter fun x => ∃ g, P g ∧ x ∈ t.calls g
lemma Q.mem_reach {α : Type} {t : Q X Y α} {P : (X → Y) → Prop} {x : X} :
    x ∈ t.reach P ↔ ∃ g, P g ∧ x ∈ t.calls g := by simp [Q.reach]
lemma Q.reach_card {α : Type} (V : X → Finset Y) {B : ℕ} (hB : 1 ≤ B) : ∀ (t : Q X Y α) (n : ℕ)
    (P : (X → Y) → Prop), t.Depth n → (∀ g, P g → (∀ x, g x ∈ V x) ∧ ∀ x ∈ t.calls g, (V x).card ≤ B) →
    (t.reach P).card ≤ n * B ^ n
  | .ret _, _, _, _, _ => by simp [Q.reach, Q.calls]
  | .ask _ _, 0, _, h, _ => absurd h.1 (by omega)
  | .ask x k, n + 1, P, h, hP => by
      by_cases e : ∃ g, P g
      swap
      · rw [eq_empty_of_forall_notMem fun _ c => e ((Q.mem_reach.1 c).imp fun _ => And.left)]; simp
      obtain ⟨g0, e⟩ := e
      have a : (Q.ask x k).reach P ⊆ insert x ((V x).biUnion fun y => (k y).reach fun g => P g ∧ g x = y) :=
        fun z hz => by
          obtain ⟨g, h1, hg⟩ := Q.mem_reach.1 hz
          exact mem_insert.2 ((List.mem_cons.1 hg).imp id fun c => mem_biUnion.2 ⟨g x, (hP g h1).1 x,
            Q.mem_reach.2 ⟨g, ⟨h1, rfl⟩, c⟩⟩)
      have b := (card_le_card a).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
        (card_biUnion_le_card_mul _ _ _ fun y _ => Q.reach_card V hB (k y) n _ (h.2 y) fun g H =>
          ⟨(hP g H.1).1, fun z hz => (hP g H.1).2 z (List.mem_cons_of_mem _ (by rw [H.2]; exact hz))⟩)))
      have c : 1 ≤ B ^ (n + 1) := Nat.one_le_pow _ _ hB
      have d := Nat.mul_le_mul_right (n * B ^ n) ((hP g0 e).2 x List.mem_cons_self)
      rw [pow_succ] at c ⊢; nlinarith

/-- reject at the first impossible answer -/
def Q.strict (μ : X → Law Y) : Q X Y Bool → Q X Y Bool
  | .ret a => .ret a
  | .ask x k => .ask x fun y => if (μ x).p y ≠ 0 then (k y).strict μ else .ret false
variable (μ : X → Law Y)
lemma Q.strict_depth : ∀ (t : Q X Y Bool) (n : ℕ), t.Depth n → (t.strict μ).Depth n
  | .ret _, _, _ => trivial
  | .ask _ k, _, h => ⟨h.1, fun y => by
      beta_reduce; split_ifs
      exacts [Q.strict_depth (k y) _ (h.2 y), trivial]⟩
lemma Q.strict_run (f : X → Y) : ∀ t : Q X Y Bool, ((t.strict μ).run f = true → t.run f = true) ∧
    ((∀ x, (μ x).p (f x) ≠ 0) → (t.strict μ).run f = t.run f)
  | .ret _ => ⟨id, fun _ => rfl⟩
  | .ask x k => by
      simp only [Q.strict, Q.run]; split_ifs with e
      exacts [Q.strict_run f _, ⟨by simp [Q.run], fun h => absurd (h x) e⟩]
lemma Q.strict_calls {f g : X → Y} (h : ∀ x, (μ x).p (g x) ≠ 0 → f x = g x) {z : X} :
    ∀ t : Q X Y Bool, z ∈ (t.strict μ).calls g → z ∈ t.calls f
  | .ret _ => id
  | .ask x k => by
      simp only [Q.strict, Q.calls, List.mem_cons]
      refine Or.imp_right ?_
      split_ifs with e
      exacts [h x e ▸ Q.strict_calls h _, by simp [Q.calls]]

variable [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)
def strict : Scheme X Y M R0 R SK PK S := { sc with Ver := fun k m s => (sc.Ver k m s).strict sc.μ }
lemma strict_late (pk : PK) (ms : List M) : ∀ (a : Late X Y M S) f, sc.strict.winLate pk ms a f ≤ sc.winLate pk ms a f
  | .giveup, _ => le_rfl
  | .out _ _, f => ind_mono fun H => ⟨H.1, (Q.strict_run _ f _).1 H.2⟩
  | .query x k, f => strict_late pk ms (k (f x)) f
  | .sample _ _, _ => Law.E_mono _ fun _ => strict_late pk ms _ _
  | @Late.coin _ _ _ _ _ _ _ _, _ => Law.E_mono _ fun _ => strict_late pk ms _ _
lemma strict_early (sk pk f) : ∀ (a : Early X Y M S) ms, sc.strict.winEarly sk pk f a ms ≤ sc.winEarly sk pk f a ms
  | .late a, ms => sc.strict_late pk ms a f
  | .query x k, ms => strict_early sk pk f (k (f x)) ms
  | .sign _ _, _ => Law.E_mono _ fun _ => strict_early sk pk f _ _
  | @Early.coin _ _ _ _ _ _ _ _, _ => Law.E_mono _ fun _ => strict_early sk pk f _ _

/-- Under (Ans) we may assume that Ver can read few cells, whatever the answers. -/
lemma exists_strict [Fintype S] {Q0 qS v a : ℕ} (hb : sc.Bounds Q0 qS v) (ha : sc.Ans a) (η : ℝ) :
    ∃ sc' : Scheme X Y M R0 R SK PK S, sc'.Bounds Q0 qS v ∧ sc.prGoodWorld η ≤ sc'.prGoodWorld η ∧
      (∀ A, sc'.adv A ≤ sc.adv A) ∧ ∀ pk, (sc'.RV pk).card
        ≤ Fintype.card M * Fintype.card S * (v * (2 ^ a) ^ v) * 2 ^ a := by
  refine ⟨sc.strict, ⟨hb.gen, hb.sign, fun _ _ _ => Q.strict_depth _ _ _ (hb.ver ..)⟩,
    Law.E_mono _ fun r => Law.E_mono_supp _ fun f hf => ind_mono fun H => H.trans (Law.E_mono _ fun ρ =>
      ind_mono fun c => ((Q.strict_run _ f _).2 fun x => prod_ne_zero_iff.1 hf x (mem_univ _)).trans c),
    fun A => Law.E_mono _ fun _ => Law.E_mono _ fun _ => sc.strict_early .., fun pk => ?_⟩
  let V : X → Finset Y := fun x => univ.filter fun y => (sc.μ x).p y ≠ 0
  have ex : ∀ x, ∃ y, (sc.μ x).p y ≠ 0 := fun x => by
    by_contra e; push Not at e; simpa [e] using (sc.μ x).sum_one
  choose d hd using ex
  let T := (univ : Finset (M × S)).biUnion fun z =>
    (sc.Ver pk z.1 z.2).reach fun g => ∀ x, (sc.μ x).p (g x) ≠ 0
  have cT : T.card ≤ Fintype.card M * Fintype.card S * (v * (2 ^ a) ^ v) :=
    (card_biUnion_le_card_mul _ _ _ fun z _ => Q.reach_card V Nat.one_le_two_pow _ v _ (hb.ver pk z.1 z.2)
      fun g hg => ⟨fun x => mem_filter.2 ⟨mem_univ _, hg x⟩, ha _ _ _ g hg⟩).trans_eq (by simp)
  refine le_trans (card_le_card (t := T.biUnion fun x => (V x).image (x, ·)) fun z hz => ?_)
    ((card_biUnion_le_card_mul _ _ (2 ^ a) fun x hx => card_image_le.trans ?_).trans (Nat.mul_le_mul_right _ cT))
  · obtain ⟨h1, h2⟩ : z.1 ∈ sc.strict.RR pk ∧ (sc.μ z.1).p z.2 ≠ 0 := (mem_filter.1 hz).2
    obtain ⟨m, s, g, h⟩ := sc.strict.mem_RR.1 h1
    refine mem_biUnion.2 ⟨z.1, mem_biUnion.2 ⟨(m, s), mem_univ _, Q.mem_reach.2
      ⟨fun x => if (sc.μ x).p (g x) ≠ 0 then g x else d x, fun x => ?_, Q.strict_calls _ (fun x c => if_pos c) _ h⟩⟩,
      mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h2⟩)⟩
    beta_reduce; split_ifs with e
    exacts [e, hd x]
  · obtain ⟨z, -, h⟩ := mem_biUnion.1 hx
    obtain ⟨g, h1, h2⟩ := Q.mem_reach.1 h
    exact ha _ _ _ g h1 x h2
end Scheme
end

set_option maxHeartbeats 800000 in
theorem adaptiveFloorSingle : AdaptiveFloorSingle := by
  refine ⟨7000, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc0 Q0 qS v q a b k J l η δ γ P N0 hb0 ha hS hq h2 b1 hY η0 η1 δ0 δ1
    hk hJ hγ hP hN hl hM hδ
  obtain ⟨sc, hb, s1, s2, s3⟩ := sc0.exists_strict hb0 ha η
  replace hδ := hδ.trans s1
  have qb : q ≤ q * b := Nat.le_mul_of_pos_right _ b1
  have bq : 2 * b ≤ q * b := Nat.mul_le_mul_right _ h2
  obtain ⟨p, g, R0', -, P16, pP, f1, f2, f3, f4, g1, g2, g3, f5, f6⟩ :=
    lf_setup (Q0 := Q0) (h2.trans qb) η0 η1 δ0 δ1 hk hJ hγ
  rw [← hP] at P16 pP
  clear hP
  have qk : 8 * (q * b) * k ≤ p := (Nat.le_mul_of_pos_right _ hJ).trans f1
  have q16 : 8 * (q * b) * 2 ≤ 8 * (q * b) * k := Nat.mul_le_mul_left _ hk
  have qk' : 8 * q * k ≤ p := (Nat.mul_le_mul_right _ (by omega)).trans qk
  have k16 : 8 * 2 * k ≤ 8 * q * k := Nat.mul_le_mul_right _ (by omega)
  have Jp : 32 * J ≤ p := (Nat.mul_le_mul_right _ (by omega)).trans f1
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have ed : η * δ ≤ 1 / 4 := by nlinarith
  have p512 : (512 : ℝ) ≤ p := by nlinarith [mul_le_mul_of_nonneg_right ed (Nat.cast_nonneg (α := ℝ) p)]
  have hp : 512 ≤ p := by exact_mod_cast p512
  have pw : ∀ a b : ℕ, 3 * a ≤ b → (p : ℝ) ^ a ≤ P ^ b := fun a b hab =>
    calc (p : ℝ) ^ a ≤ (P ^ 3) ^ a := by gcongr
      _ = P ^ (3 * a) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hab
  have G1 : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) (by linarith)
  have hg : 1 ≤ g := by exact_mod_cast G1.trans g1
  have pp : p ≤ p ^ 26 := Nat.le_self_pow (by norm_num) _
  have pp2 : p ≤ p ^ 52 := Nat.le_self_pow (by norm_num) _
  obtain ⟨R', hR⟩ : ∃ R', 1 + R' = p ^ 26 := ⟨p ^ 26 - 1, by omega⟩
  have t0a : p ^ 52 ≤ (1 + Q0) * p ^ 52 := Nat.le_mul_of_pos_left _ (by omega)
  have t0b : 1 + Q0 ≤ (1 + Q0) * p ^ 52 := Nat.le_mul_of_pos_right _ (by positivity)
  have tJ : (1 + Q0) * p ^ 52 * (1 + R') ^ J = (1 + Q0) * p ^ (26 * J + 52) := by rw [hR]; ring
  have TN : (((1 + Q0) * p ^ (26 * J + 52) : ℕ) : ℝ) * p ≤ N0 := by
    rw [hN]; push_cast; rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by positivity)
  set t0 := (1 + Q0) * p ^ 52 with ht0
  set el := 1 / ((g : ℝ) * p ^ 2) ^ k with hel
  have hA := sc.oddA_mean t0 R' (2 * k) (2 * k * q) el hb (q := q) (by omega) (by omega)
    (Nat.mul_pos (by omega) (by omega)) (by positivity) J
  replace hA := hA.trans (af_B (N := N0) (p := p) hS η0 (by omega) hJ (by positivity) (by positivity)
    (by rw [tJ]; exact (le_mul_of_one_le_right (by positivity) (by linarith)).trans TN) (by linarith)
    (by positivity) (by exact_mod_cast (show 3 * (2 * k * q + 1) ≤ p by nlinarith)) g1
    (le_trans (le_of_eq (by congr 4; push_cast; ring)) hl))
  have G0 : ∀ t u r f, 0 ≤ sc.oddG (2 * k) (2 * k * q) el t u r f := fun t u r f =>
    sc.iid_nonneg fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
  have hsum : 63 / 64 * η * sc.prGoodWorld η ≤ sc.EW (sc.oddA t0 R' (2 * k) (2 * k * q) el J) + ∑ j ∈ range J,
      sc.EW (sc.oddG (2 * k) (2 * k * q) el (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R')) := by
    simp only [Scheme.prGoodWorld, Scheme.EW, ← Law.E_mul, ← Law.E_sum, ← Law.E_add]
    refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
    by_cases h : η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)
    · have a := sc.odd_world t0 R' (2 * k) (2 * k * q) el hb (by omega) (by omega) r f J
      have b : (J : ℝ) * ((qS + 1) / R') ≤ J * ((q * b : ℕ) / R0') := by
        gcongr
        · exact_mod_cast (show qS + 1 ≤ q * b by omega)
        · omega
      rw [ind_pos h]; linarith
    · rw [ind_neg h, mul_zero]
      exact add_nonneg (sc.iid_nonneg fun _ => Law.E_nonneg _ fun _ => ind_nonneg _) (sum_nonneg fun _ _ => G0 ..)
  obtain ⟨j, hj, hγj⟩ := exists_le_of_sum_le (s := range J) (f := fun _ => 1 / (p : ℝ))
    (g := fun j => sc.EW (sc.oddG (2 * k) (2 * k * q) el (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R')))
    ⟨0, mem_range.2 hJ⟩ (by
      rw [sum_const, card_range, nsmul_eq_mul]
      have a : 128 * (J * (1 / (p : ℝ))) ≤ η * δ := by
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]; exact f6
      have ip : 0 < 1 / (p : ℝ) := by positivity
      have b := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 63 / 64 * η by positivity)
      have c := mul_le_mul_of_nonneg_right (show η / 32 ≤ J by linarith) ip.le
      have d := mul_pos (show (0 : ℝ) < J by linarith) ip
      linarith)
  have tt : t0 ≤ t0 * (1 + R') ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have tB : t0 * (1 + R') ^ j * (1 + R') ≤ (1 + Q0) * p ^ (26 * J + 52) := by
    rw [← tJ, mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (mem_range.1 hj))
  generalize t0 * (1 + R') ^ j = t1 at hγj tt tB
  have tu : t1 ≤ t1 * R' := Nat.le_mul_of_pos_right _ (by omega)
  have et : t1 * (1 + R') = t1 + t1 * R' := by ring
  have t2 : t1 + t1 * R' ≤ p ^ (3 * p) := (et ▸ tB).trans ((Nat.mul_le_mul_right _ f5).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)))
  have hn := num_parL (Q0 := Q0) (qS := qS) (v := v + 1) (q := q) (k0 := k) (t := t1 + t1 * R') (u := t1 * R')
    (g := g) (p := p) (by omega) (by omega) (by omega) (by omega) (by linarith) (by omega) (by omega) t2 hg g3
    (le_trans (by omega) (Nat.mul_le_mul_right _ (show 2 ≤ p by omega))) (ad := True) (ha := p * (p * t1))
    (by positivity) (by
      rw [← et, hR]; push_cast
      calc _ ≤ (p : ℝ) * (p * (p * t1)) * p ^ 23 := by gcongr; linarith
        _ = _ := by ring)
  have hh := sc.fin_hyp hn ⟨hb.gen, hb.sign, fun a m s => (hb.ver a m s).mono (Nat.le_succ v)⟩ hq fun _ =>
    ⟨show 2 * k ≤ t1 * R' by omega, Nat.le_add_left _ _, fun pk => by
      have a : (sc.RV pk).card + 2 ≤ 2 ^ p := by
        have c := s3 pk
        have d := Nat.mul_le_mul (show v ≤ 2 ^ q from (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right two_pos (by omega)))) hY
        have e : 2 ^ (q + b + 1) ≤ 2 ^ p := Nat.pow_le_pow_right two_pos (by omega)
        have e' : 2 ^ 1 ≤ 2 ^ (q + b) := Nat.pow_le_pow_right two_pos (by omega)
        rw [← pow_add 2] at d
        rw [pow_succ] at d e
        linarith
      have c : Q0 + (q + 1) * (t1 + t1 * R' - t1 * R') ≤ p * t1 := by
        rw [Nat.add_sub_cancel]
        exact le_trans (b := (q + 2) * t1) (by rw [add_mul _ 2, add_mul]; omega) (Nat.mul_le_mul_right _ (by omega))
      calc _ ≤ (Real.exp 1 ^ p) ^ (p * t1) := by
            refine (pow_le_pow_right₀ (one_le_two.trans (le_add_of_nonneg_left (by positivity))) c).trans (pow_le_pow_left₀ (by positivity) ?_ _)
            exact le_trans (by exact_mod_cast a) (pow_le_pow_left₀ zero_le_two
              (by linarith [Real.add_one_le_exp (1 : ℝ)]) p)
        _ = _ := by rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; exact mul_one _⟩
  have hgam := hγj.trans_eq ((congrArg (fun t => sc.EW (sc.oddG (2 * k) (2 * k * q) el t (t1 * R')))
    (Nat.add_sub_cancel ..).symm).trans (sc.odd_bridge (parL Q0 qS (v + 1) q k (t1 + t1 * R') (t1 * R') g p True
      (p * (p * t1))) trivial (Nat.le_add_left _ _)).symm)
  have e1 : (parL Q0 qS (v + 1) q k (t1 + t1 * R') (t1 * R') g p True (p * (p * t1))).t = t1 + t1 * R' := rfl
  have e2 : (parL Q0 qS (v + 1) q k (t1 + t1 * R') (t1 * R') g p True (p * (p * t1))).k = 2 * k := rfl
  have had : (parL Q0 qS (v + 1) q k (t1 + t1 * R') (t1 * R') g p True (p * (p * t1))).ad := trivial
  generalize parL Q0 qS (v + 1) q k (t1 + t1 * R') (t1 * R') g p True (p * (p * t1)) = pa at hn hgam hh e1 e2 had
  rw [et] at tB
  generalize t1 + t1 * R' = t at hn e1 tB
  have IB : ((pa.t + pa.nw : ℕ) : ℝ) ≤ N0 := by
    have := hn.nwt
    have tB' : (pa.t : ℝ) ≤ ((1 + Q0) * p ^ (26 * J + 52) : ℕ) := by rw [e1]; exact_mod_cast tB
    have := mul_le_mul tB' (show (2 : ℝ) ≤ p by linarith) (by norm_num) (by positivity)
    rw [Nat.cast_add]; linarith
  obtain ⟨T, A, hT, hA, hw⟩ := sc.fin_core hn hgam (fun tok => ⟨sc.hit_sum_bound hh tok, sc.jump_bound hh tok,
    sc.replay_tokens hh had tok, Scheme.cond_density_bound hh, Scheme.smoothing_bound hh, sc.lR hh⟩)
    ((mul_le_mul IB (pw _ _ (by omega)) (by positivity) ((Nat.cast_nonneg _).trans IB)).trans hM)
  refine ⟨_, T, A, IB, hT.trans ?_, hA,
    le_trans (one_div_le_one_div_of_le (by positivity) (pw _ _ (by omega))) (hw.trans (s2 A))⟩
  have tI : (t : ℝ) ≤ (pa.t + pa.nw : ℕ) := Nat.cast_le.2 (by omega)
  generalize pa.t + pa.nw = N at tI
  rw [e2]; push_cast
  calc _ ≤ (N : ℝ) * (p * 2 ^ γ * N * p ^ (120 * k + 59) * p ^ (1000 * (2 * k) + 7)) := by
        gcongr _ * (?_ * ?_ * _ * _)
        exact g2.trans (by gcongr; linarith)
    _ = N ^ 2 * 2 ^ γ * p ^ (2120 * k + 67) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by positivity)
end PlainSigFloors
#print axioms PlainSigFloors.adaptiveFloorSingle
