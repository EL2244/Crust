import WideSignerLink.SearchDensity
import HashSignerSecurity.SignerCorrect
import HashSignerSecurity.DerivedSeeds
/-! What the game of eufW gives the attacker: the signer answers, a signer whose digest drops a word of the message loses, and queries in superposition work. -/
open Classical Finset BigOperators
namespace WideSignerLink
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds HashSigs.QuantumForgery QuantumVerifier
open ChainSigSet (kL ad)
open WordSigSet (L Sig lo std)
theorem pr_all {X Y ι : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype ι] {n : Fintype (X → Y)} {φ : ι → X} (h : Function.Injective φ) (E : Y → Prop) :
    pr (fun f : X → Y => ∀ i, E (f (φ i))) = pr E ^ Fintype.card ι := by
  let l : Lens (X → Y) (ι → Y) := ⟨(· ∘ φ), fun f v => Function.extend φ v f, fun _ _ => Function.extend_comp h .., fun f v => funext fun x => by
    by_cases e : ∃ i, φ i = x
    · obtain ⟨i, rfl⟩ := e; exact h.extend_apply ..
    · rw [Function.extend_apply' _ _ _ e, Function.extend_apply' _ _ _ e]⟩
  have := l.expect_get fun v => ∏ i, if E (v i) then (1 : ℝ) else 0
  rw [ex_pi fun _ y => if E y then (1 : ℝ) else 0, prod_const, card_univ] at this
  rw [pr, pr, ← this]; exact expect_congr rfl fun f _ => by simp [prod_boole, l]
theorem pow_half {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1 - 1 / 2 ^ 11) (n) : x ^ (2 ^ 11 * n) ≤ (1 / 2) ^ n := by
  rw [pow_mul]; refine pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ a (b.trans (Real.one_sub_le_exp_neg _)) _).trans ?_) n
  rw [← Real.exp_nat_mul, show ((2 ^ 11 : ℕ) : ℝ) * -(1 / 2 ^ 11) = -1 by norm_num]; exact Real.exp_neg_one_lt_d9.le.trans (by norm_num)
theorem grind_none {p} : ∀ n i, ChainSigSet.grind p n i = none → ∀ t, i ≤ t → t < i + n → ¬ p (n64 t)
  | 0, _, _, _, _, _ => by omega
  | n + 1, i, h, t, a, b => by
    rw [ChainSigSet.grind] at h; split at h; cases h
    rcases a.eq_or_lt with rfl | a; assumption; exact grind_none n _ h t a (by omega)
variable (c : Cf)
/-- the input of try t at type 4 -/
def try4 (x : K × Fin 12 × Dg × K × K) (t : ℕ) : List K := x.1 :: (ad (kL c) 4 x.2.1 0 ^^^ n64 t <<< (32 : ℕ)) :: (x.2.2.1.l ++ [x.2.2.2.1, x.2.2.2.2])
variable {c}
attribute [local irreducible] ChainSigSet.grind WordSigSet.sumOk WordSigSet.win WordSigSet.slack WordSigSet.cut
theorem ctr_none {k l bs x} (g : ctr c k 77 84 l bs x = none) (t) (a : t < 2 ^ 24) : ¬ fits (k (WordSigSet.msgI (kL c) l bs x (n64 t <<< (32 : ℕ)))) := by
  rw [ctr, WordSigSet.grind, Option.map_eq_none_iff] at g
  simpa only [fits, msg] using grind_none _ _ g t (Nat.zero_le _) (by omega)
attribute [local irreducible] fits ctr zero
theorem signL_none {k z} : ∀ hs bs x, hs.length ≤ 12 → (∀ h ∈ hs, 0 < h) → List.length x = 8 → signL c k z 77 84 hs bs x = none → ∃ y, ∀ t < 2 ^ 24, ¬ fits (k (try4 c y t))
  | [], _, _, _, _, _, e => by cases e
  | h :: r, bs, [a, b, x0, x1, x2, x3, x4, x5], l, p, _, e => by
    rw [signL, Option.bind_eq_none_iff] at e
    by_cases g : ctr c k 77 84 r.length bs [a, b, x0, x1, x2, x3, x4, x5] = none
    · exact ⟨((kL c).n 0 bs, ⟨r.length, l⟩, ⟨x0, x1, x2, x3⟩, x4, x5), ctr_none g⟩
    obtain ⟨t, g⟩ := Option.ne_none_iff_exists'.1 g
    obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (p h (.head _)).ne'
    exact signL_none r _ _ (Nat.le_of_succ_le l) (fun _ m => p _ (.tail _ m)) (by rw [QuantumVerifier.node]; rfl) (Option.map_eq_none_iff.1 (e t g))
/-- the numbers of the set std -/
structure Std (S : WordSigSet.Set) : Prop where
  (v : S.v = 77) (d : S.d = 84) (k : S.k = 26) (a : S.a = 8) (z : S.z = 11) (hs : S.hs.reverse = [6, 5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5])
theorem std_Std (ctx) : Std (WordSigSet.Set.of c ctx std) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
variable {S : WordSigSet.Set} (σ : Std S)
include σ in
theorem sign_none {z O p R m} (h : sign c z S O p R m = none) :
    (∀ t < 2 ^ 24, ¬ zero S (O p (digI m (tr R (n64 t))))) ∨ ∃ y, ∀ t < 2 ^ 24, ¬ fits (O p (try4 c y t)).1 := by
  rw [sign, Option.bind_eq_none_iff] at h
  by_cases g : first S R (fun r => O p (digI m r)) = none
  · rw [first, Option.map_eq_none_iff] at g; exact .inl fun t a => grind_none _ _ g t (Nat.zero_le _) (by omega)
  obtain ⟨x, g⟩ := Option.ne_none_iff_exists'.1 g
  have := h x g; rw [sgn, Option.map_eq_none_iff, σ.v, σ.d, σ.hs] at this
  exact .inr (signL_none _ _ _ (by decide) (by decide) (by rw [halves]; rfl) this)
theorem pr_not {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) : pr (fun ω => ¬ E ω) = 1 - pr E := by
  rw [pr, pr, eq_sub_iff_add_eq, ← expect_add_distrib, ← Fintype.expect_const (ι := Ω) (1 : ℝ)]
  exact expect_congr rfl fun ω _ => by by_cases h : E ω <;> simp [h]
theorem pr_true {Ω : Type} [Fintype Ω] [Nonempty Ω] : pr (fun _ : Ω => True) = 1 := by simp [pr]
include σ in
/-- a uniform digest passes with chance 2^-11 -/
theorem pr_passes [F : Fact (Fit S)] : pr (zero S · = true) = 1 / 2 ^ 11 := by
  have n : S.z ≤ 256 - S.k * S.a := by have := F.out.fb; omega
  have a := pr_all (n := inferInstance) (φ := Fin.castLE n) (Fin.castLE_injective _) (· = false)
  have b := pr_prod (fun _ : Dig S => True) fun z : Zs S => (∀ i, z.1 (Fin.castLE n i) = false) ∧ True
  rw [pr_prod (fun f : Fin (256 - S.k * S.a) → Bool => ∀ i, f (Fin.castLE n i) = false) fun _ : L K => True, a, pr_true, pr_true, pr_eq, Fintype.card_fin] at b
  refine .trans ?_ (b.trans (by rw [σ.z]; simp [crd]))
  refine Fintype.expect_equiv (spE S) _ _ fun y => congrArg ind (propext ?_)
  show zero S y = true ↔ True ∧ (∀ i, (sp S y).2.1 (Fin.castLE n i) = false) ∧ True
  rw [zero_sp, decide_eq_true_eq, true_and, and_true]; exact ⟨fun h i => h _ i.2, fun h n a => h ⟨n, a⟩⟩
theorem shl_inj {a b : ℕ} (x : a < 2 ^ 24) (y : b < 2 ^ 24) (h : n64 a <<< (32 : ℕ) = n64 b <<< (32 : ℕ)) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [n64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at this; omega
variable {U : Type}
/-- the world in which H reads its words through ρ -/
def via (ρ : Pt → Pt) (w : W1 U) : W1 U := (w.1, w.2.1, fun x => w.2.2 (x.1, ρ x.2))
theorem pr_fix {A B : Type} [Fintype A] [Nonempty A] [Fintype B] {E : A × B → Prop} {b : ℝ} (h : ∀ s, pr (fun H => E (s, H)) ≤ b) : pr E ≤ b := by
  rw [pr, ex_prod]; exact expect_le univ_nonempty fun s _ => h s
/-- the two functions -/
abbrev BH := (Dg × Xb → Dg × Dg) × (Dg × Pt → Dg × Dg)
variable (c S) in
/-- randomizer j of key u on m, as a cell of the world -/
noncomputable def cellR (s : U → Dg) (u : U) (m : Dg) (j : Fin (2 ^ 11)) : Lens BH (L K) :=
  have a : ∀ (x : BH) k y, W1.sub c S (s, Function.update x.1 (k, ⟨0, 12, 0, 0⟩, m, n64 j) y, x.2) u 0 = W1.sub c S (s, x) u 0 := fun w k y =>
    Function.update_of_ne (by simp [ad, kL, n64]) ..
  { get x := lo (W1.B (s, x) (W1.sub c S (s, x) u 0).2 0 12 m j).1
    set x v := let k := (W1.sub c S (s, x) u 0).2; let y := W1.B (s, x) k 0 12 m j; (Function.update x.1 (k, ⟨0, 12, 0, 0⟩, m, n64 j) (join (v, y.1.d), y.2), x.2)
    gs w v := by simp only [a, W1.B, Function.update_self]; rfl
    sg w v := by simp only [a, W1.B, Function.update_self, Function.update_idem]; exact Prod.ext (Function.update_eq_self ..) rfl }
theorem fail4 (p y n) (h : 2 ^ 11 * n ≤ 2 ^ 24) : pr (fun H : Dg × Pt → Dg × Dg => ∀ t : Fin (2 ^ 11 * n), ¬ fits (H (p, pt (try4 c y t))).1) ≤ (1 / 2) ^ n := by
  refine (pr_all (φ := fun t : Fin (2 ^ 11 * n) => (p, pt (try4 c y t))) (fun t t' e => ?_) fun o : Dg × Dg => ¬ fits o.1).trans_le ?_
  · have e := congrArg (·.2.1) e
    simp only [pt, try4, List.take_succ_cons, List.cons.injEq, BitVec.xor_right_inj] at e
    exact Fin.ext (shl_inj (by omega) (by omega) e.2.1)
  · have := pr_prod (fun o : Dg => ¬ fits o) fun _ : Dg => True
    rw [pr_true, mul_one] at this; rw [Fintype.card_fin]
    exact pow_half (pr_nonneg _) ((pr_le' fun _ h => ⟨h, trivial⟩).trans (this.trans_le pr_unfit)) _
set_option exponentiation.threshold 2000 in
theorem fail4' (p) : pr (fun H : Dg × Pt → Dg × Dg => ∃ y, ∀ t : Fin (2 ^ 11 * 1024), ¬ fits (H (p, pt (try4 c y t))).1) ≤ 1 / 2 ^ 256 := by
  refine (pr_exists _).trans ((sum_le_card_nsmul _ _ ((1 / 2) ^ 1024) fun y _ => ?_).trans ?_)
  · exact fail4 p y 1024 (by norm_num)
  · simp only [card_univ, Fintype.card_prod, card_K, card_D, Fintype.card_fin, nsmul_eq_mul]; norm_num
include σ in
theorem fails_le [Fact (Fit S)] (ρ : Pt → Pt) (s : U → Dg) (u : U) (m : Dg) (h8 : ∀ R t, ρ (pt (digI m (tr R t))) = pt (digI m (tr R t))) (h4 : ∀ y t, ρ (pt (try4 c y t)) = pt (try4 c y t)) :
    pr (fun x : BH => (via ρ (s, x)).sg c S u m = none) ≤ 1 / 2 ^ 170 := by
  let R := fun (w : BH) (j : ℕ) => lo (W1.B (s, w) (W1.sub c S (s, w) u 0).2 0 12 m j).1
  let I := fun w => Function.Injective fun j => (cellR c S s u m j).get w
  have a : pr (¬ I ·) ≤ _ := birthday (cellR c S s u m) fun j k w v n => by
    have a : ∀ k y, W1.sub c S (s, Function.update w.1 (k, ⟨0, 12, 0, 0⟩, m, n64 j) y, w.2) u 0 = W1.sub c S (s, w) u 0 := fun k y => Function.update_of_ne (by simp [ad, kL, n64]) ..
    simp only [cellR, a, W1.B]; rw [Function.update_of_ne]
    intro e; simp only [Prod.mk.injEq, true_and] at e
    exact n (Fin.ext (shl_inj (a := k) (b := j) (by omega) (by omega) (by rw [e])))
  have b : pr (fun w : BH => I w ∧ ∀ t : Fin (2 ^ 11 * 256), ¬ zero S (w.2 ((W1.sub c S (s, w) u 1).1, pt (digI m (tr (R w) (n64 t)))))) ≤ (1 / 2) ^ 256 := pr_fix fun B => by
    let w : BH := (B, fun _ => (Z, Z))
    by_cases i : I w; swap
    · exact (pr_false fun H h => i h.1).trans_le (by positivity)
    refine (pr_mono fun H h => h.2).trans ((pr_all (φ := fun t : Fin (2 ^ 11 * 256) => ((W1.sub c S (s, w) u 1).1, pt (digI m (tr (R w) (n64 t))))) (fun t t' e => ?_) (¬ zero S · = true)).trans_le ?_)
    · have e := congrArg (·.2.1) e
      have n : ∀ t : Fin (2 ^ 11 * 256), (n64 t).toNat = t ∧ n64 t &&& 255 = n64 (t % 256) := fun t => ⟨Nat.mod_eq_of_lt (by omega), BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_and, show (255 : K).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp only [n64, BitVec.toNat_ofNat]; omega)⟩
      simp only [pt, digI, tr, n, List.take_succ_cons, List.cons.injEq, BitVec.xor_right_inj] at e
      have x := shl_inj (a := t % 256) (b := t' % 256) (by omega) (by omega) e.2.1
      have y := @i ⟨t / 256, by omega⟩ ⟨t' / 256, by omega⟩ (Prod.ext e.1 (Prod.ext e.2.2.1 e.2.2.2.1))
      exact Fin.ext (by have := congrArg (·.1) y; simp only at this; omega)
    · rw [Fintype.card_fin]; exact pow_half (pr_nonneg _) (by rw [pr_not, pr_passes σ]) _
  have d : pr (fun w : BH => ∃ y, ∀ t : Fin (2 ^ 11 * 1024), ¬ fits (w.2 ((W1.sub c S (s, w) u 1).1, pt (try4 c y t))).1) ≤ 1 / 2 ^ 256 := pr_fix fun B => fail4' (W1.sub c S (s, B, fun _ => (Z, Z)) u 1).1
  refine (pr_mono fun w h => ?_).trans ((pr_or _ _).trans ((add_le_add a ((pr_or _ _).trans (add_le_add b d))).trans (by simp only [crd, card_L, Fintype.card_fin]; norm_num)))
  refine or_iff_not_imp_left.2 fun i => (sign_none σ h).imp (fun e => ⟨not_not.1 i, fun t => ?_⟩) fun ⟨y, e⟩ => ⟨y, fun t => ?_⟩
  · rw [← h8]; exact e t (by omega)
  · rw [← h4]; exact e t (by omega)
variable (ctx : Dg)
local notation "S₀" => WordSigSet.Set.of c ctx std
/-- with random functions, for any seeds, key and message, the signer gives up with chance at most 2^-170 -/
theorem sign_fails (s : U → Dg) (u : U) (m : Dg) : pr (fun x : BH => W1.sg c S₀ (s, x) u m = none) ≤ 1 / 2 ^ 170 := fails_le (std_Std ctx) id s u m (fun _ _ => rfl) fun _ _ => rfl
/-- the message digest ignores the last word of the message -/
noncomputable def blind (x : Pt) : Pt := if isD x then ⟨x.1.set 7 0, by simpa using x.2⟩ else x
theorem blind_dig (x r : Dg) (a : r.d &&& 0xffffffff == 0) : blind (pt (digI x r)) = pt (digI { x with d := 0 } r) := if_pos (isD_b8 (y := (Z, join.symm r, x)) a)
include σ in
theorem blind_fails [Fact (Fit S)] (s : U → Dg) (u : U) (m0 m1 m2 : K) : pr (fun x : BH => (via blind (s, x)).sg c S u ⟨m0, m1, m2, 0⟩ = none) ≤ 1 / 2 ^ 170 := by
  refine fails_le σ blind s u ⟨m0, m1, m2, 0⟩ (fun R t => blind_dig ⟨m0, m1, m2, 0⟩ (tr R t) (WordSigSet.shl_low (t &&& 255))) fun y t => if_neg fun e => ?_
  have a := (WordSigSet.ady (c := c) (t := 4) (l := y.2.1) (r := 0) (by omega) (by omega) (by omega)).1
  rw [← WordSigSet.adc (c := c) _ (WordSigSet.shl_low (n64 t))] at a
  have b := e.2; simp only [pt, try4, List.take_succ_cons, List.getD_cons_succ, List.getD_cons_zero] at b
  exact absurd (a.symm.trans b) (by decide)
theorem blind_accepts [F : Fact (Fit S)] {w : W1 U} {u m0 m1 m2 g} (e : (via blind w).sg c S u ⟨m0, m1, m2, 0⟩ = some g) :
    verify c S (via blind w).H ((via blind w).ak c S u) ⟨m0, m1, m2, 1⟩ g := by
  have v := sg_ok F.out.toOk _ e
  have r : g.r.d &&& 0xffffffff == 0 := by simp only [verify, ver, Sig.ctrs, List.all_cons, Bool.and_eq_true] at v; exact v.1.1.2.1
  simpa only [verify, W1.H, via, blind_dig _ _ r] using v
theorem wins_ge {Ω : Type} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop} {f : Ω → ℝ} {b} (h : pr E ≤ b) (p : ∀ ω, 0 ≤ f ω) (g : ∀ ω, ¬ E ω → 1 ≤ f ω) : 1 - b ≤ 𝔼 ω, f ω := by
  refine (sub_le_sub_left h 1).trans ?_
  rw [← pr_not]; exact expect_le_expect fun ω _ => by split; exact g ω ‹_›; exact p ω
def sigIn : A1 → Sig K | .sig (some g) => g | _ => ⟨Z, Z, [], []⟩
/-- ask for a signature on m, and offer it for m' -/
def replay {G : QuantumForgery.Reg (Q1 U) A1} (u : U) (m m' : Dg) : QuantumForgery.Prog G (U × Dg × Sig K) := .ask (.sign u m) fun a => .done (u, m', sigIn a)
/-- against that digest one signature and no evaluation win the game of eufW, except with chance 2^-170 -/
theorem blind_loses [Fintype U] {G : QuantumForgery.Reg (Q1 U) A1} (u : U) (m0 m1 m2 : K) {ψ : G.St} (hψ : ‖ψ‖ = 1) : let p := replay (G := G) u ⟨m0, m1, m2, 0⟩ ⟨m0, m1, m2, 1⟩
    nq p 0 ∧ nc (·.isEval = true) p 0 ∧ 1 - 1 / 2 ^ 170 ≤ 𝔼 w : W1 U, prob (fun _ => (via blind w).ans c S₀) ((via blind w).Wins c S₀ fun _ => 1) p [] ψ := by
  have σ := std_Std (c := c) ctx; have F : Fact (Fit S₀) := inferInstance; generalize S₀ = S at σ F ⊢
  refine ⟨fun _ => trivial, ⟨0, by simp [Q1.isEval], fun _ => trivial⟩, wins_ge (E := fun w : W1 U => (via blind w).sg c S u ⟨m0, m1, m2, 0⟩ = none) (pr_fix fun s => blind_fails (c := c) σ s u m0 m1 m2) (fun _ => prob_nonneg ..) fun w e => ?_⟩
  obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.1 e
  simp only [replay, prob, tot, W1.ans, e, sigIn, hψ, Pi.zero_apply, zero_mul, zero_add, one_pow, mul_one]
  exact (ind_pos ⟨blind_accepts e, by simp [asked], by simp [asked], by simp [asked]⟩).ge
open SeedDerive in
/-- the same in the game of euf_seeds, for any law of the masters -/
theorem blind_loses_seeds (r : ℕ) {D C S0 Lab A B : Type} [Fintype D] [Fintype C] [Nonempty C] [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (law : D → C → S0) (d : D) (l : Lab) (m0 m1 m2 : K) : let G := ((base c S₀ 1).derive Dg Unit B 1).derive S0 Lab A (r + 1)
    let f := fun x : G.F => ((((x.1.1.1, fun y => x.1.1.2 (y.1, blind y.2)), x.1.2), x.2) : G.F)
    ∀ (R : QuantumForgery.Reg (Qy D G.X G.Y) (G.A ⊕ G.Sd)) (ψ : R.St), ‖ψ‖ = 1 →
    let p : QuantumForgery.Prog R (D × G.O) := .ask (.use d (l, (), some ⟨m0, m1, m2, 0⟩)) fun a => .done (d, l, (), ⟨m0, m1, m2, 1⟩, match a with | .inl (.inl (.inl (a, _), _)) => sigIn a | _ => ⟨Z, Z, [], []⟩)
    nq p 0 ∧ nc Qy.isEv p 0 ∧ 1 - 1 / 2 ^ 170 ≤ 𝔼 ω : G.F × (D → C), prob (fun _ => G.ans (f ω.1) fun u => law u (ω.2 u)) (G.Wins (f ω.1) fun u => law u (ω.2 u)) p [] ψ := by
  have σ := std_Std (c := c) ctx; have F : Fact (Fit S₀) := inferInstance; generalize S₀ = S at σ F ⊢
  intro G f R ψ hψ p
  let sd := fun ω : G.F × (D → C) => fun _ : Unit => (ω.1.1.2 ((ω.1.2 (law d (ω.2 d))).1 l)).1 ()
  have a : pr (fun ω : G.F × (D → C) => (via blind (sd ω, ω.1.1.1)).sg c S () ⟨m0, m1, m2, 0⟩ = none) ≤ 1 / 2 ^ 170 := by
    rw [pr, ex_prod, expect_comm]; refine expect_le univ_nonempty fun y _ => ?_
    erw [ex_prod]; rw [expect_comm]; refine expect_le univ_nonempty fun h _ => ?_
    erw [ex_prod]; rw [expect_comm]; refine expect_le univ_nonempty fun k _ => ?_
    exact (ex_le' fun _ => le_rfl).trans (blind_fails (c := c) σ (fun _ : Unit => (k ((h (law d (y d))).1 l)).1 ()) () m0 m1 m2)
  refine ⟨fun _ => trivial, ⟨0, by simp [Qy.isEv], fun _ => trivial⟩, wins_ge a (fun _ => prob_nonneg ..) fun ω e => ?_⟩
  obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.1 e
  have v := blind_accepts e
  simp only [p, prob, tot, hψ, Pi.zero_apply, zero_mul, zero_add, one_pow, mul_one]
  refine (ind_pos ⟨⟨⟨⟨?_, by simp [asked]⟩, by simp [asked]⟩, by simp [asked]⟩, by simp [asked], fun u => ⟨?_, fun l' => ⟨?_, fun _ => ?_⟩⟩, ?_⟩).ge
  · exact (congrArg (fun o => verify c S _ _ _ (sigIn (.sig o))) e).trans v
  · exact (Set.ncard_le_ncard (t := {l}) fun _ h => by obtain ⟨_, _, h⟩ := h; cases List.mem_singleton.1 h; rfl).trans (by simp)
  · exact (Set.ncard_le_card _).trans (by simp)
  · exact (Set.ncard_le_ncard (t := {⟨m0, m1, m2, 0⟩}) fun _ h => by obtain ⟨_, h⟩ := h; cases List.mem_singleton.1 h; rfl).trans (by simp)
  · intro η _ _ _ h
    obtain rfl : η = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ h.length_le))
    exact asked_nil _
/-- the oracles and the winning condition, written out -/
theorem game_text (w : W1 U) (S Q u m g x y θ) : w.ans c S (.pub u) = .pub (w.sub c S u 1).1 (w.ak c S u) ∧ w.ans c S (.corrupt u) = .seed (w.1 u) ∧
    w.ans c S (.evH x) = .out (w.2.2 x) ∧ w.ans c S (.evB y) = .out (w.2.1 y) ∧ (Q1.evH x : Q1 U).isEval ∧ (Q1.evB y : Q1 U).isEval ∧
    (w.Wins c S Q (u, m, g) θ ↔ verify c S w.H (w.ak c S u) m g ∧ (∀ a, (.corrupt u, a) ∉ θ) ∧ (∀ a, (.sign u m, a) ∉ θ) ∧ {m | ∃ a, (.sign u m, a) ∈ θ}.ncard ≤ Q u) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, and_congr_right fun _ => and_congr not_exists (and_congr_left' not_exists)⟩
/-! Deutsch's algorithm on one bit of H at two points. -/
def bit : A1 → Bool | .out y => y.1.a.getLsbD 0 | _ => false
@[reducible] noncomputable def two (U : Type) (x : Bool → Dg × Pt) : QuantumForgery.Reg (Q1 U) A1 where
  X := Bool
  Z := Bool
  pt b := .evH (x b)
  act _ a := if bit a then Equiv.swap false true else Equiv.refl _
noncomputable def half (x) (s : ℂ) : (two U x).St →ₗ[ℂ] (two U x).St where
  toFun φ := WithLp.toLp 2 fun i => (φ i + s * φ (!i.1, i.2)) / 2
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring
noncomputable def deutsch (x) : QuantumForgery.Prog (two U x) Bool := .qry (.meas 2 ![half x 1, half x (-1)] (fun φ => by
  simp [half, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Complex.sq_norm, Complex.normSq_apply]; exact le_of_eq (by ring)) fun i => .done (i = 1))
/-- one quantum query gives the xor of two answers with certainty -/
theorem deutsch_works (x) (F : Q1 U → A1) : let ψ : (two U x).St := WithLp.toLp 2 fun i => if i.2 then -1 / 2 else 1 / 2
    (∀ b, ((two U x).pt b).isEval) ∧ ‖ψ‖ = 1 ∧ nq (deutsch (U := U) x) 1 ∧ nc (·.isEval = true) (deutsch (U := U) x) 0 ∧
    prob (fun _ => F) (fun o _ => o = (bit (F (.evH (x false))) ^^ bit (F (.evH (x true))))) (deutsch x) [] ψ = 1 := by
  refine ⟨fun _ => rfl, ?_, ⟨0, rfl, fun _ => trivial⟩, fun _ => trivial, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]; simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; norm_num
  · cases a : bit (F (.evH (x false))) <;> cases b : bit (F (.evH (x true))) <;>
      simp [deutsch, prob, tot, mass, ind, half, orc, a, b, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] <;> norm_num
end WideSignerLink
#print axioms WideSignerLink.sign_fails
#print axioms WideSignerLink.blind_loses
#print axioms WideSignerLink.blind_loses_seeds
#print axioms WideSignerLink.game_text
#print axioms WideSignerLink.deutsch_works
