import Instances
import Closures
import LinkCounting
import LineDecoding
import Blinding
/-! Runs, wins and honest passes that fix the meaning of the games. -/
open Finset Polynomial QueryDatabase
namespace FeedForward
section Trees
variable {Y X : Type*} [DecidableEq Y]

/-- The tree that asks y, and then n - 1 times the input that the last answer names. -/
def walk (next : X → Y) : ℕ → Y → DT Y X
  | 0, _ => .leaf
  | n + 1, y => .query y fun x => walk next n (next x)

omit [DecidableEq Y] in
/-- An adaptive tree with n queries has depth n, and a run makes them all. -/
theorem walk_run (next : X → Y) (G : Y → X) (n : ℕ) : ∀ y l, (walk next n y).depthLE n ∧
    tr G (walk next n y) l = ((List.iterate (next ∘ G) y n).map fun z => (z, G z)).reverse ++ l := by
  induction n with
  | zero => exact fun _ _ => ⟨trivial, rfl⟩
  | succ n ih => exact fun y l => ⟨fun x => (ih _ []).1, by simp [walk, tr, (ih _ _).2, List.iterate]⟩

variable [Fintype Y] [Fintype X]
/-- One query returns a given answer with probability exactly 1/|X|. -/
theorem guess [Nonempty X] (y : Y) (c : X) (P : List (Y × X) → Prop) (hP : ∀ x, P [(y, x)] ↔ x = c) (e : ℝ) :
    PrLe (DT.query y fun _ : X => .leaf) P e ↔ 1 / Fintype.card X ≤ e := by
  classical
  have h : (univ.filter fun G : Y → X => G y = c).card * Fintype.card X = Fintype.card (Y → X) := by
    rw [← card_univ (α := X), ← card_product, ← card_univ]
    refine card_nbij' (fun p => Function.update p.1 y p.2) (fun G => (Function.update G y c, G y)) (by simp)
      (fun G _ => by simp) ?_ (fun G _ => by simp)
    rintro ⟨G, x⟩ hG
    have : G y = c := by simpa using hG
    simp [← this]
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card (Y → X) := by exact_mod_cast Fintype.card_pos
  have h' : ((univ.filter fun G : Y → X => G y = c).card : ℝ) = 1 / Fintype.card X * Fintype.card (Y → X) := by
    rw [← h]; push_cast; field_simp
  simp only [PrLe, tr, hP]
  rw [← mul_le_mul_iff_left₀ hG (b := 1 / _), ← h']

omit [Fintype Y] [Fintype X] in
/-- A candidate stays on record when other inputs are queried. -/
theorem Rec.later {H A : Type*} {q : H → Y} {C : List (Y × X) → H → Finset A} (hC : Stable q C) {l h x a}
    (r : Rec q C l h x a) (p : Y × X) (n : q h ≠ p.1) : Rec q C (p :: l) h x a := by
  have e : lg (p :: l) (q h) = some x := by rw [lg, Function.update_of_ne n, r.1]
  exact ⟨e, hC p l h (by simp [e]) ▸ r.2⟩
end Trees

section Supply
variable {K : Type} [Field K] [Fintype K]

/-- Every h has the one candidate (0, 1), and every ξ has the one line b. -/
noncomputable def small (b : K × K) := linear (K := K) (V := K) (H := Unit) (Dg := Unit) (P := Unit) id
  Function.injective_id (fun _ _ => True) (fun _ _ => True) (by simp) (by simp) (fun _ _ => {(0, 1)}) (fun _ _ => {b})
  1 1 1 (by simp) (by simp) (by simp)

/-- The trace has an extracted ledger with claims above the pool. -/
def Excess {Y X H Dg F U Cc : Type*} [DecidableEq Y] [Fintype X] [AddCommGroup F] (s : Setting Y X H Dg F U)
    (val : Cc → U → ℕ) (l : List (Y × X)) : Prop :=
  ∃ nI nO t, ∃ E : Extracted s val l nI nO t,
    ∑ k ∈ range t, E.iss k < ∑ i with t ≤ E.ti i, E.vi i + ∑ k ∈ range t, E.ex k

/-- Theorem 1 is attained at one query: a claim on a zero row wins with probability exactly γ Q (Q + 1) / 2|F|. -/
theorem pad_attack (b : K × K) (val : Unit → K → ℕ) (e : ℝ) :
    PrLe (DT.query (.inl ()) fun _ => .leaf) (Excess (small b) val) e ↔
      (small b).γ * (1 : ℕ) * ((1 : ℕ) + 1) / 2 * (small b).e ≤ e := by
  rw [guess _ (0 : K)]
  · simp [small, linear, Setting.γ]
  refine fun x => ⟨fun ⟨_, _, _, E, h⟩ => by_contra fun n => ?_, ?_⟩
  · refine absurd (accounting E ?_).2.2 (not_le.mpr h)
    simpa [small, Setting.Coincidence, Setting.Pad, Setting.Share, Setting.Meet, Rec, linear, lg, first] using n
  · rintro rfl
    exact ⟨1, 0, 0, {
      ti := fun _ => 0, tO := Fin.elim0, iss := fun _ => 0, ex := fun _ => 0, dg := Fin.elim0, z := Fin.elim0
      b := Fin.elim0, Z := Fin.elim0, c := Fin.elim0, nf := fun _ => (), x := fun _ => 0
      a := fun _ => (0, 1), vi := fun _ => 1, row := fun _ => none
      out_cand := fun o => o.elim0
      out_eq := fun o => o.elim0
      in_cand := by simp [small, Rec, linear, lg, first]
      in_pad := by simp [small, linear]
      in_row := by simp
      nf_inj := fun _ _ _ => Subsingleton.elim _ _
      bal := by simp }, by simp⟩

open Classical in
/-- Meet creates value: a row made on a line of value 1 is spent, on another line, for an exit of 5. -/
theorem meet_wins (χ : K) : (small (1 + χ, 0)).Meet [(.inr (.inl ()), χ), (.inl (), 1)] ∧
    ∃ E : Extracted (small (1 + χ, 0)) (fun (_ : Unit) u => if u = 0 then 1 else 5)
      [(.inr (.inl ()), χ), (.inl (), 1)] 1 1 2, E.tO 0 = 0 ∧ (E.b 0).2 = 0 ∧ E.ti 0 = 1 ∧ E.row 0 = some 0 ∧ E.vi 0 = 5 ∧
      ∑ k ∈ range 2, E.iss k = 1 ∧ ∑ k ∈ range 2, E.ex k = 5 :=
  ⟨⟨(), (), 1, χ, (0, 1), (1 + χ, 0), by simp [small, Rec, linear, lg, first]⟩,
   { ti := fun _ => 1, tO := fun _ => 0, iss := fun k => if k = 0 then 1 else 0, ex := fun k => if k = 0 then 0 else 5
     dg := fun _ => (), z := fun _ => χ, b := fun _ => (1 + χ, 0), Z := fun _ => 1 + χ, c := fun _ => ()
     nf := fun _ => (), x := fun _ => 1, a := fun _ => (0, 1), vi := fun _ => 5, row := fun _ => some 0
     out_cand := by simp [small, Rec, linear, lg, first]
     out_eq := by simp [small, linear]
     in_cand := by simp [small, Rec, linear, lg, first]
     in_pad := by simp
     in_row := by simp [small, linear]
     nf_inj := fun _ _ _ => Subsingleton.elim _ _
     bal := fun k hk => by interval_cases k <;> simp }, rfl, rfl, rfl, rfl, rfl, by simp [sum_range_succ],
   by simp [sum_range_succ]⟩
end Supply

set_option exponentiation.threshold 400 in
/-- Theorem 1 at the sizes of Section C at P1. -/
theorem supply_P1 {Y X H Dg F U Cc : Type*} [DecidableEq Y] [Fintype Y] [Fintype X] [AddCommGroup F]
    (s : Setting Y X H Dg F U) (hg : s.g = 16 * 15) (hL : s.gL = 16 * 15) (h' : s.g' = 15) (he : s.e = 1 / 2 ^ 272)
    (val : Cc → U → ℕ) (Q : ℕ) (T : DT Y X) (hQ : T.depthLE Q) :
    PrLe T (Excess s val) (Q * (Q + 1) / 2 ^ 257) := by
  have a := supply (s := s) (val := val) Q T hQ 0 (Excess s val) (fun _ => False) (by simp [PrLe]) fun _ h _ => h
  have b := single_P1 s hg hL h' he
  rw [prLe_iff] at *
  refine a.mono (fun _ h => h) ?_
  have : (0 : ℝ) ≤ Q * (Q + 1) := by positivity
  calc _ = Q * (Q + 1) * (s.γ / 2 * s.e) := by ring
    _ ≤ Q * (Q + 1) * (1 / 2 ^ 257) := mul_le_mul_of_nonneg_left b.le this
    _ = _ := by ring

namespace Rules
variable {Y X Cl Dg : Type*} [Fintype X] [DecidableEq Cl] [DecidableEq Y] {R : Rules Y X Cl Dg}

omit [DecidableEq Y] in
/-- A lucky answer makes a database bad, and so does a collision. -/
theorem bad_cases (lucky : Y → (Y → Option X) → X → Prop) (D : Y → Option X) :
    Bad (R := R) (luckyEdges lucky) D ↔
      (∃ y z c x x', y ≠ z ∧ R.cls y = some c ∧ R.cls z = some c ∧ D y = some x ∧ D z = some x' ∧ R.dig x = R.dig x') ∨
      ∃ y x, R.cls y = none ∧ D y = some x ∧ lucky y (R.closure D y) x := by
  refine or_congr Iff.rfl ⟨?_, fun ⟨y, x, hy, hx, h⟩ => ⟨_, ⟨y, hy, rfl⟩, fun _ => x, fun u => (congrArg D u.2).trans hx, h⟩⟩
  rintro ⟨_, ⟨y, hy, rfl⟩, a, ha, h⟩
  exact ⟨y, _, hy, ha ⟨y, rfl⟩, h⟩

/-- In a tree of depth 2, the closure of the challenge on the root holds both nodes of a path. -/
theorem merkle_closure (Dg : Type) [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] (a b d d' r : Dg) :
    let D := lg [(Sum.inl (0, a, b), d), (Sum.inl (1, d, d'), r)]
    (merkle 2 Dg).closure D (.inr r) (.inl (1, d, d')) = some r ∧
      (merkle 2 Dg).closure D (.inr r) (.inl (0, a, b)) = some d := by
  intro D
  have h1 : (merkle 2 Dg).Link D (.inr r) (.inl (1, d, d')) := ⟨2, r, rfl, by simp [D, lg], by simp [merkle]⟩
  have h0 : (merkle 2 Dg).Link D (.inl (1, d, d')) (.inl (0, a, b)) := ⟨1, d, rfl, by simp [D, lg], by simp [merkle]⟩
  exact ⟨by rw [closure, if_pos (.single h1)]; simp [D, lg], by rw [closure, if_pos (.tail (.single h1) h0)]; simp [D, lg]⟩
end Rules
end FeedForward

namespace QueryDatabase
/-- A commitment that opens a challenge's field, with a bad answer to the challenge, is a solution. -/
theorem sol_holds {X Dig : Type*} (dig : X → Dig) (Bad : (Unit → Unit × X) → Unit → X → Prop) (x z : X)
    (h : Bad (fun _ => ((), x)) () z) :
    Sol dig (fun _ _ => dig x) Bad (Sum.elim (fun _ => some x) fun _ => some z) :=
  ⟨(), z, _, rfl, fun _ => ⟨rfl, rfl⟩, h⟩
end QueryDatabase

namespace LaneOpening
/-- With honest wires and the committed μ, every difference of edge 3 vanishes. -/
theorem err_complete {L I J : Type*} [Field L] [Fintype I] [DecidableEq I] (pt : I → L) (x : J × Fin 1 → L)
    (s : J → I → Option (Fin 1 → L)) (Cc : J → Fin 1 → L) (μ : L[X])
    (h : ∀ j, μ.eval (x (j, 0)) = ∑ y, str (s j) y 0 + Cc j 0) (Δ : J → I) (j : J) :
    err pt x s Cc (fun j i => -∑ y, pt y * str (s j) y i) μ Δ j = 0 := by
  rw [err, q_eq pt fun y => str (s j) y 0, h, sub_self]
end LaneOpening

namespace LineDecoding
variable {L : Type*} [Field L] [DecidableEq L]
/-- Words that are polynomials outside s points are near at every challenge. -/
theorem near_line (k s : ℕ) (E B : Finset L) (hB : B.card ≤ s) (f g : L[X]) (hf : f.degree < k) (hg : g.degree < k)
    (F G : L → L) (h : ∀ x ∉ B, F x = f.eval x ∧ G x = g.eval x) (a : L) : Near k s E F G a (f + C a * g) := by
  refine ⟨by simpa using deg_lin hf hg 1 a, (card_le_card fun x hx => by_contra fun n => ?_).trans hB⟩
  exact (mem_filter.mp hx).2 (by simp [h x n])

omit [DecidableEq L] in
/-- Wires that satisfy the constraint have a polynomial P that passes the check at every challenge. -/
theorem check_complete {σ : Type*} (D : ℕ) (hD : 0 < D) (Cn : MvPolynomial σ L) (hC : Cn.totalDegree ≤ D)
    (m : ℕ → σ) (f g : σ → L) (hf : MvPolynomial.eval f Cn = 0) :
    ∃ P : L[X], P.natDegree < D ∧ ∀ a, Check D Cn P m a fun i => f i + a * g i := by
  have hl : ∀ i, (C (f i) + X * C (g i) : L[X]).natDegree ≤ 1 := fun i => by compute_degree
  refine ⟨divX (SessionBlindness.line f g Cn) + ∑ j ∈ range (D - 1), X ^ j * (C (f (m j)) + X * C (g (m j))),
    (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_), fun a => ?_⟩
  · have := MvPolynomial.aeval_natDegree_le Cn hC _ hl
    rw [natDegree_divX_eq_natDegree_tsub_one]; unfold SessionBlindness.line; omega
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := D - 1) fun j hj => natDegree_mul_le.trans ?_) (by omega)
    have := mem_range.mp hj
    have := hl (m j)
    rw [natDegree_X_pow]; omega
  · have h := congrArg (eval a) (divX_mul_X_add (SessionBlindness.line f g Cn))
    rw [coeff_zero_eq_eval_zero, SessionBlindness.line_eval, SessionBlindness.line_eval, zero_smul, add_zero, hf] at h
    rw [Check, show (fun i => f i + a * g i) = f + a • g from rfl, ← h]
    simp only [eval_add, eval_mul, eval_finsetSum, eval_pow, eval_X, eval_C, map_zero, eval_zero]
    ring
end LineDecoding

namespace SketchChecks
variable {Qy Ω : Type*} (wrong : Qy → Prop) (acc : Qy → Ω → Prop)
/-- The adversary that posts a list of claims, whatever the verdicts. -/
def FT.list : List Qy → FT Qy
  | [] => .leaf
  | y :: ys => .ask y (list ys) (list ys)

open Classical in
/-- It is charged for its false claims only, and wins when any of them passes. -/
theorem list_wins (ys : List Qy) : (FT.list ys).wrongLE wrong (ys.countP fun y => decide (wrong y)) ∧
    ∀ w, (FT.list ys).wins wrong acc w ↔ ∃ y ∈ ys, wrong y ∧ acc y w := by
  induction ys with
  | nil => simp [FT.list, FT.wrongLE, FT.wins]
  | cons y ys ih =>
    refine ⟨?_, fun w => ?_⟩
    · by_cases h : wrong y <;> simp [FT.list, FT.wrongLE, h, ih.1]
    · by_cases h : acc y w <;> simp [FT.list, FT.wins, h, ih.2]

/-- A false claim passes exactly when the key is orthogonal to its error. -/
theorem false_passes {K n m : Type*} [Field K] [Fintype n] [Fintype m] (y : Post K n m) (s : n → K) :
    fAcc y s ↔ s ⬝ᵥ (y.2.2 - y.1.mulVec y.2.1) = 0 := by
  simp [fAcc, dotProduct_sub, Matrix.dotProduct_mulVec, sub_eq_zero]
end SketchChecks

namespace SessionBlindness
variable {L σ Pg G0 Ge : Type*} [Field L] [DecidableEq L] [AddCommGroup Pg] [AddCommGroup G0] [AddCommGroup Ge]
  {T n : ℕ} {c : Coins L σ Pg G0 Ge T n}

/-- The view omits no free message: with the witness, it determines all the randomness. -/
theorem view_injective [Finite L] [Finite σ] [Finite Pg] [Finite G0] (w : Wit c) : w.view.Injective := by
  refine fun r r' h => (free_bij w).1 ?_
  simp only [Wit.view, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [Wit.free, Prod.mk.injEq]
  exact ⟨funext fun q => congrArg Prod.fst (congrFun h5 q), by rw [h3], h1, h4, h2⟩

/-- The columns in the view pass the two column checks. -/
theorem view_columns (w : Wit c) (r q) : let (_, z, _, u, col) := w.view r
    c.col u q = (col q).1 + c.al * (col q).2.1 ∧ c.ev q z = (col q).2.2 + c.comb q (col q).1 (col q).2.1 :=
  ⟨col_lin _ _ q, by simp only [map_add, c.loc]; rfl⟩

/-- The same session with another challenge ζ. -/
def Wit.at (w : Wit c) (a : Lˣ) : Wit { c with al := a, hal := a.ne_zero } := ⟨w.wit, w.s, w.sat⟩

/-- The wallet in two rounds: the padded messages, z and P, and then, for the challenge ζ, u and the columns. -/
noncomputable def Wit.wallet (w : Wit c) (r : Rnd L σ Pg G0 T n) :
    List Lˣ → (Pg × G0 × L[X]) ⊕ V L σ T n × (Fin T → L × L × Ge)
  | a :: _ :: _ => .inr ((w.at a).view r).2.2.2
  | _ => .inl ((w.view r).1, (w.view r).2.1, (w.view r).2.2.1)

open Classical in
/-- An instance of blind_adaptive: ζ is chosen after the first messages are seen. -/
theorem blind_wallet [Fintype L] [Fintype σ] [Fintype Pg] [Fintype G0] [DecidableEq σ] (w w' : Wit c) (adv ms) :
    (univ.filter fun r => SketchChecks.view adv (w.wallet r) 2 = ms).card =
      (univ.filter fun r => SketchChecks.view adv (w'.wallet r) 2 = ms).card := by
  have key : ∀ (w : Wit c) r (as : List Lˣ), as.length = 2 → SketchChecks.msgs (w.wallet r) as =
      (fun v => [.inr v.2.2.2, .inl (v.1, v.2.1, v.2.2.1)]) ((w.at (as.headD 1)).view r) := by
    rintro w r (_ | ⟨a, _ | ⟨b, _ | _⟩⟩) h <;> first | rfl | simp at h
  convert blind_adaptive (fun as => { c with al := (as.headD 1 : Lˣ), hal := Units.ne_zero _ })
    (fun as => w.at _) (fun as => w'.at _) (fun _ v => [.inr v.2.2.2, .inl (v.1, v.2.1, v.2.2.1)]) _ _ 2 (key w) (key w') adv ms

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- Toy challenges over GF(7), as a test with multipliers: two opened positions, and a column polynomial
whose coefficients of X² and X³ are the mask and the wire, which must be a bit. -/
noncomputable def bitCoins : Coins (ZMod 7) Unit (ZMod 7) (Fin (4 + 1) → ZMod 7) (ZMod 7) 2 1 :=
  multipliers (E := Unit) 4 1 (by decide)
    ((monomial 2 ∘ₗ LinearMap.proj 0).coprod (monomial 3 ∘ₗ LinearMap.proj ()))
    (fun _ => (degree_add_le _ _).trans_lt (max_lt ((degree_monomial_le _ _).trans_lt (by decide))
      ((degree_monomial_le _ _).trans_lt (by decide)))) 3 (by decide) ![1, 2] (by decide)
    (fun _ => MvPolynomial.X () * (MvPolynomial.X () - 1))
    (fun _ => (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (MvPolynomial.totalDegree_X _).le
      ((MvPolynomial.totalDegree_sub _ _).trans (by simp))))
    (fun _ => LinearMap.id) (fun _ => X) (fun _ => 1) (fun _ => degree_X_le) (fun _ => by simp)
/-- The witness whose wire and secret value are the bit b. -/
def bitWit (b : Bool) : Wit bitCoins :=
  ⟨fun _ _ => if b then 1 else 0, if b then 1 else 0, fun _ => by cases b <;> simp [bitCoins, multipliers]⟩

open Classical in
/-- The two witnesses differ, and every event of the view has the same count under both. -/
theorem bit_blind : (∀ p, (bitWit false).wit p ≠ (bitWit true).wit p) ∧ (bitWit false).s ≠ (bitWit true).s ∧ ∀ Ev : _ → Prop,
    (univ.filter fun r => Ev ((bitWit false).view r)).card = (univ.filter fun r => Ev ((bitWit true).view r)).card :=
  ⟨fun _ e => zero_ne_one (congrFun e ()), zero_ne_one, fun Ev => by convert blind_fixed (bitWit false) (bitWit true) Ev⟩
end SessionBlindness
#print axioms FeedForward.walk_run
#print axioms FeedForward.guess
#print axioms FeedForward.Rec.later
#print axioms FeedForward.pad_attack
#print axioms FeedForward.meet_wins
#print axioms FeedForward.supply_P1
#print axioms FeedForward.Rules.bad_cases
#print axioms FeedForward.Rules.merkle_closure
#print axioms QueryDatabase.sol_holds
#print axioms LaneOpening.err_complete
#print axioms LineDecoding.near_line
#print axioms LineDecoding.check_complete
#print axioms SketchChecks.list_wins
#print axioms SketchChecks.false_passes
#print axioms SessionBlindness.view_injective
#print axioms SessionBlindness.view_columns
#print axioms SessionBlindness.blind_wallet
#print axioms SessionBlindness.bit_blind
