import TowerZeroKnowledge.BuiltColumn
import TowerZeroKnowledge.TreeSaltZk
/-! Completeness, the prefix theorem, and zero knowledge with coset leaves and with tree salts, closed over Q at the built tables, key, column layout and tree, for every shape that passes nlX and hzOK. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 6000
namespace TowerProofs.CellTableRel
open TowerField PT CosetLeafHiding
attribute [local irreducible] instFintypeQ
abbrev Salt := Fin 5 → Q
/-- the key; its first part is the unread element that an odd number of cells leaves on the wire -/
abbrev Key (n : ℕ) := Q × (Fin (n + 3 + 5 - 1) → Q)
/-- the built coset map: cell i gains sum a_(i+k) s_k -/
noncomputable def Tk (n : ℕ) (a : Key n) (s : Salt) : (Fin (8 * n + 4 + 16) → F16) × fix Q 64 := Ec n (hank a.2 s)
/-- a hash of the wire form (cells + T s, s), read on columns -/
noncomputable def onCol {Z : Type} {n} (h : (Fin (n + 3) → Q) × Salt → Z) (p : ((Fin (8 * n + 4 + 16) → F16) × fix Q 64) × Salt) : Z := h ((Ec n).symm p.1, p.2)
theorem onCol_eq {Z : Type} {n} (h : (Fin (n + 3) → Q) × Salt → Z) (y a s) : onCol h (colm n y + Tk n a s, s) = h (cells n y + hank a.2 s, s) := by
  rw [onCol, Tk, ← Ec_cells, ← map_add, AddEquiv.symm_apply_apply]
theorem x01 : Q.of 2 ≠ 0 ∧ Q.of 2 ≠ 1 := ⟨fun e => X_out (by rw [e]; exact zero_mem _), fun e => X_out (by rw [e]; exact one_mem _)⟩
theorem card_salt : Fintype.card Salt = 2 ^ 640 := by rw [Fintype.card_fun, card_Q, Fintype.card_fin, ← pow_mul]
variable {Cell Msg S Z : Type} [Fintype Cell] [Fintype Z] (c c' : Coin Cell) (cb NI ZN H nr : ℕ) (inst : ℕ → ℕ) (G : ℕ → ℕ → ℕ → Lc) (o t nb r As gq mx j2 : ℕ) (mk : ℕ → ℕ → Prop)
/-- the hypotheses of nlZ on shape, circuit and mask set -/
structure Shp : Prop where
  k : nlX mx (t * 2 ^ nb) (8 * (nr * 2 ^ cb) + 4 + 16) H (r + 1) As t gq
  m : 8 ≤ c.n ∧ r < c'.n
  b : 0 < t ∧ t ≤ 32 ∧ nb ≤ 16 ∧ gq ≤ 128 ∧ 16 * H + max r 127 ≤ 2048
  z : hzOK cb NI ZN H nr t
  col : ∀ c, (∃ k s I, c ∈ (G k s I).map (·.1)) ∨ (o ≤ c ∧ c < o + 16) → c % 256 < 122 + 2 * nr
  j : j2 ≤ 24
  lo : ∀ i c, mkMin j2 (np cb NI) ZN t (8 * (nr * 2 ^ cb)) i c → mk i c
  hi : ∀ i c, mk i c → mkAll ZN (8 * (nr * 2 ^ cb)) i c
  x : mx ≤ 8
variable {c c' cb NI ZN H nr G o t nb r As gq mx j2 mk} {xq : ℕ} (dK : Msg → ℕ → Q) (dG : Msg → ℕ → TowerField.K) (dF : Msg → ℕ → F16) (dU : S → ℕ → F16) (d0 : S → fix Q 64)
section
variable (s : Shp c c' cb NI ZN H nr G o t nb r As gq mx j2 mk)
noncomputable abbrev Shp.P := spQ c c' dK dG dF dU d0 t nb (8 * (nr * 2 ^ cb) + 4 + 16) H r As gq mx s.k.2.2.1
theorem Shp.sp : (s.P dK dG dF dU d0).OK (1 / 2 ^ (132 + mx)) := sp_ok dK dG dF dU d0 s.k s.m s.x (by
  obtain ⟨-, -, -, a, -, _⟩ := s.z
  have : nr * 2 ^ cb ≤ nr * 2 ^ 1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos a)
  have := s.b; omega)
include s in
theorem Shp.nl : (nlQ c cb NI ZN H nr inst G o xq mx).OK (1 / 2 ^ (132 + mx)) := nl_ok s.m.1 s.x ⟨s.z.2.2.2.1, by have := s.z.2.2.1; omega⟩
variable {enc : List Q → Msg} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (eG eF : List Q → Msg) (eS : List Q → S)
include hd
/-- completeness at the built tables -/
theorem nlCmp (px St T) : let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := s.P dK dG dF dU d0
    (∀ g : ℕ → P.kk, ∀ i < P.K1, P.dG (eG (vec P.K1 (g ·))) i = g i) → (∀ g : ℕ → F16, ∀ i < 16 * P.H + 127, P.dF (eF (vec (16 * P.H + 127) fun i => algebraMap F16 Q (g i))) i = g i) →
    (∀ (e : ℕ → F16) (z : Q), z ∈ P.kk → P.d0 (eS (vec P.w (fun i => algebraMap F16 Q (e i)) ++ [z])) = z ∧ ∀ i < P.w, P.dU (eS (vec P.w (fun i => algebraMap F16 Q (e i)) ++ [z])) i = e i) →
    ∀ f u, N.Rel (N.bits P.w f) px → (∀ x : Fin P.n, T x = eS (P.colF N f u (P.pt x))) →
    Acp [enc, eG, eF] St T (P.prover N (Q.of 2) px (J1 cb nr) (range j2) (P.wire eG eF eS) f u) [] (P.V (N.front P.dK px)) := fun hG hF hS _ _ R hT =>
  SP.complete (s.sp dK dG dF dU d0) rfl (s.nl inst) x01 hd hG hF hS R hT
/-- the prefix theorem at the built tables -/
theorem nlP (px) : let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := s.P dK dG dF dU d0
    ∀ W U, N.Rel (N.bits P.w W) px → ∀ St v, Live (P.Gd N (Q.of 2) (J1 cb nr) (range j2) eG eF eS px) St v v.length →
    (pr fun ω : P.Mk N => v <+: trace St (P.prover N (Q.of 2) px (J1 cb nr) (range j2) (P.wire eG eF eS) (N.tab mk W ω) (U + ex0 ω.2)) []) =
      pr fun τ => v <+: trace St (P.simul N px enc dK (P.wire eG eF eS) (fun x => (finProdFinEquiv.symm x).1) τ) [] := fun W U R St v =>
  SP.prefix_law (s.sp dK dG dF dU d0) rfl (s.nl inst) x01 hd (hz s.z s.j s.lo) SP.wire_ok (fun _ _ => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)) W U (rel_tab s.z s.hi s.col R) St v
/-- n adaptive attempts on two valid tables, true coins, any functions; the words of aborted runs are shown too. -/
theorem nlC (hZ : Fintype.card Z = 2 ^ 256) : let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := s.P dK dG dF dU d0
    ∀ (px : List (Out (Fin P.n) Salt (Key (nr * 2 ^ cb)) Z (List (List Q))) → ℕ → Q) (W : Bool → List _ → ℕ → ℕ → F16) (U : Bool → List _ → ℕ → P.kk), (∀ b l, N.Rel (N.bits P.w (W b l)) (px l)) →
    ∀ (hs : List _ → Fin P.n → (Fin (nr * 2 ^ cb + 3) → Q) × Salt → Z) (St : List _ → _) (n : ℕ) (φ), (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => P.realC N (Q.of 2) (J1 cb nr) (range j2) eG eF eS mk (fun x => (finProdFinEquiv.symm x).1) (Tk (nr * 2 ^ cb)) (px l) (W b l) (U b l) (fun x => onCol (hs l x)) (St l)) n [] φ
    (∀ b, |re b - seq (fun l => P.idealC N (Q.of 2) (J1 cb nr) (range j2) enc dK eG eF eS (fun x => (finProdFinEquiv.symm x).1) (Tk (nr * 2 ^ cb)) (px l) (fun x => onCol (hs l x)) (St l)) n [] φ| ≤
      √(n * (t * 2 ^ nb / 2 ^ 385))) ∧ |re false - re true| ≤ 2 * √(n * (t * 2 ^ nb / 2 ^ 385)) := by
  intro N P px W U R hs St n φ a0 a1
  rw [← show (n : ℝ) * ((t * 2 ^ nb : ℕ) * (Fintype.card Z / Fintype.card Salt)) / 2 = n * (t * 2 ^ nb / 2 ^ 385) by rw [hZ, card_salt]; push_cast; ring]
  have du := du_snd (X := Q) (hank_du (M := P.Col) (e := 5) (Ec (nr * 2 ^ cb)).toAddMonoidHom (Ec (nr * 2 ^ cb)).surjective)
  exact SP.coset_many (P := P) (N := N) (s.sp dK dG dF dU d0) rfl (hz s.z s.j s.lo) (s.nl inst) x01 hd (fun _ _ => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)) s.b.1 du px W U
    (fun b l => rel_tab s.z s.hi s.col (R b l)) (fun l x => onCol (hs l x)) St n φ a0 a1
end
abbrev P4 := Fin 4 × Fin 4
abbrev R4 (Z : Type) := (Fin 3 → Z) × (Fin 3 → Z)
/-- a node of the built tree, any function; siblings x^1, x^2, x^3; the pair of tops -/
noncomputable def n4 (f : (Fin 4 → Z) → Z) : Blk (Fin 4) Z Z (Fin 3 → Z) := .node (fun p i => .ofNat 4 (p.1 ^^^ (i.1 + 1))) (fun p q => .ofNat 3 ((p.1 ^^^ q.1) - 1)) (by decide) f
noncomputable def n2 : Blk (Fin 2) Z (Fin 2 → Z) (Unit → Z) := .node (fun p _ => p + 1) (fun _ _ => ()) (by decide) id
def eX {P3 : Type} (e : P3 ≃ Fin (2 ^ nb)) : ((Fin t × P3) × P4) × P4 ≃ Fin (t * 2 ^ (nb + 8)) := ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)).trans (((Equiv.refl _).prodCongr
  (((e.prodCongr ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv).trans (finCongr (pow_add 2 nb 8).symm))).trans finProdFinEquiv)
theorem eX_val {P3 : Type} (e : P3 ≃ Fin (2 ^ nb)) (j : Fin t) (a u v x y) : (eX e (((j, a), u, v), x, y)).1 = 2 ^ (nb + 8) * j + 256 * e a + 64 * u + 16 * v + 4 * x + y := by
  show y.1 + 4 * x.1 + 4 * 4 * (v.1 + 4 * u.1) + 4 * 4 * (4 * 4) * (e a).1 + 2 ^ (nb + 8) * j.1 = _; ring
theorem bd {g z p r x n m : ℕ} (hx : 0 < r) (h1 : r * 2 ^ 384 = x) (h2 : g * p = n) (h3 : g * z ≤ r) : √(m * (g * ((z + p * r) / x)) / 2) ≤ √(m * ((n + 1) / 2 ^ 385)) := by
  refine Real.sqrt_le_sqrt ?_
  rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : (g : ℝ) * z ≤ r := by exact_mod_cast h3
  rw [← mul_div_assoc, div_div, ← h1, ← h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc (r : ℝ), ← pow_succ, ← div_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity)]
  linarith
/-- Salts from t seeds of 64 + 4a words and three Hankel keys with shifts over a field of 2^64 elements; nd h i = node i of height h ≤ 4;
b3 = what lies above height 4 in a stratum (a digests shown); the tape rule of the built prover. -/
theorem nlT (s : Shp c c' cb NI ZN H nr G o t (nb + 8) r As gq mx j2 mk) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (eG eF eS) (hZ : Fintype.card Z = 2 ^ 256)
    {P3 Z3 R3 L Ξ : Type} [Fintype P3] [Fintype Z3] [Fintype R3] [Field L] [Fintype L] [Fintype Ξ] [AddGroup Ξ] (e : P3 ≃ Fin (2 ^ nb)) {a l3} (h3 : Fintype.card Z3 ≤ 2 ^ 512) (hR : Fintype.card R3 = 2 ^ (256 * a))
    (hL : Fintype.card L = 2 ^ 64) (E1 : (Fin 160 → L) →+ P4 → Salt) (E2 : (Fin 640 → L) →+ P4 → Fin 40 → L) (E3 : (Fin l3 → L) →+ P3 → Fin 64 → L)
    (s1 : Function.Surjective E1) (s2 : Function.Surjective E2) (s3 : Function.Surjective E3) : let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := s.P dK dG dF dU d0
    ∀ (px : List (Rel (Fin P.t) Salt (Key (nr * 2 ^ cb)) Z3 (R4 Z) (R4 Z) R3 (List (List Q))) → ℕ → Q) (x : Bool → List _ → P.Sec _ Salt (Key (nr * 2 ^ cb)) Ξ), (∀ b l y, N.Rel (N.bits P.w ((x b l).W y)) (px l)) →
    ∀ (hs : List _ → Fin P.n → (Fin (nr * 2 ^ cb + 3) → Q) × Salt → Z) (nd : List _ → ℕ → ℕ → (Fin 4 → Z) → Z) (b3 : List _ → Fin t → Blk P3 Z Z3 R3) (St : List _ → _) (n : ℕ) (φ), (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let u := fun l => (⟨px l, fun x => onCol (hs l x), fun g => (n4 (nd l 2 (eX e (g, 0) / 16))).comp fun p => n4 (nd l 1 (eX e (g, p, 0) / 4)),
      fun g => (n4 (nd l 4 (eX e ((g, 0), 0) / 256))).comp fun p => n4 (nd l 3 (eX e ((g, p, 0), 0) / 64)), b3 l, St l⟩ : P.Pub P4 P4 P3 _ _ _ _ _ _ _)
    let re := fun b => seq (fun l => (u l).real N (Q.of 2) (J1 cb nr) (range j2) eG eF eS mk (eX e) (Tk (nr * 2 ^ cb)) (fun y (s : Fin 40 → L) => E1 (hank y s)) (fun y (s : Fin 64 → L) => E2 (hank y s))
      (fun y (s : Fin (64 + 4 * a) → L) => E3 (hank y s)) (x b l)) n [] φ
    (∀ b, |re b - seq (fun l => (u l).ideal N (Q.of 2) (J1 cb nr) (range j2) enc dK eG eF eS (fun x => (finProdFinEquiv.symm x).1) (eX e) (Tk (nr * 2 ^ cb))) n [] φ| ≤ 4 * √(n * (((t * 2 ^ (nb + 8) : ℕ) + 1) / 2 ^ 385))) ∧
      |re false - re true| ≤ 8 * √(n * (((t * 2 ^ (nb + 8) : ℕ) + 1) / 2 ^ 385)) := by
  intro N P px x R hs nd b3 St n φ a0 a1 u re
  have : ∀ b, |re b - seq (fun l => (u l).ideal N (Q.of 2) (J1 cb nr) (range j2) enc dK eG eF eS (fun x => (finProdFinEquiv.symm x).1) (eX e) (Tk (nr * 2 ^ cb))) n [] φ| ≤ 4 * √(n * (((t * 2 ^ (nb + 8) : ℕ) + 1) / 2 ^ 385)) := fun y => by
    refine (SP.tree_nl (s.sp dK dG dF dU d0) rfl (hz s.z s.j s.lo) (s.nl inst) x01 hd (fun _ _ => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _))
      (fun _ => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)) s.b.1 (du_snd (hank_du (M := P.Col) (Ec (nr * 2 ^ cb)).toAddMonoidHom (Ec (nr * 2 ^ cb)).surjective)) (by convert hank_du E1 s1) (by convert hank_du E2 s2) (by convert hank_du E3 s3)
      u (x y) (fun l y' => rel_tab s.z s.hi s.col (R y l y')) n φ a0 a1).trans ?_
    have l := bd (m := n) (g := t * 2 ^ (nb + 8)) (z := 0) (p := 1) (r := 2 ^ 256) (x := 2 ^ 640) (by positivity) (by decide +kernel) (mul_one _) (by simp)
    rw [Nat.cast_zero, Nat.cast_one, one_mul, zero_add] at l
    have k : t * 2 ^ nb * 256 ≤ 2 ^ 16 := by have := s.k.2.2.1; rwa [pow_add, ← mul_assoc] at this
    have k' := s.b.2.1
    have p : 1 ≤ 2 ^ (256 * a) := Nat.one_le_two_pow
    refine (add_le_add (bd ?_ ?_ ?_ ?_) (add_le_add (bd ?_ ?_ ?_ ?_) (add_le_add (bd ?_ ?_ ?_ ?_) (le_trans (le_of_eq ?_) l)))).trans (le_of_eq (by ring))
    all_goals simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, hZ, hL, hR, card_Q, ← pow_mul, Fintype.card_congr e, show (s.P dK dG dF dU d0).t = t from rfl]
    · positivity
    · simp only [← pow_add]; congr 1; ring
    · ring
    · exact (Nat.mul_le_mul k' h3).trans (le_trans (by decide +kernel) (Nat.le_mul_of_pos_left _ p))
    · positivity
    · decide +kernel
    · ring
    · exact (Nat.mul_le_mul_right _ (show _ ≤ 2 ^ 16 by omega)).trans (by decide +kernel)
    · positivity
    · decide +kernel
    · ring
    · exact (Nat.mul_le_mul_right _ (show _ ≤ 2 ^ 16 by omega)).trans (by decide +kernel)
    · rw [show t * 2 ^ nb * (4 * 4) * (4 * 4) = t * 2 ^ (nb + 8) by ring]
  exact ⟨this, (abs_sub_le _ _ _).trans ((add_le_add (this false) ((abs_sub_comm _ _).le.trans (this true))).trans (le_of_eq (by ring)))⟩
/-- b3 of the built trees: (dd, cf) = (10, 1), a = 4; (10, 0), a = 3; (8, 1), a = 1 -/
noncomputable example (f : Fin 2 → (Fin 4 → Z) → Z) : (Blk (Fin 2 × Fin 4) Z (Fin 2 → Z) ((Unit → Z) × (Fin 3 → Z)) × (Fin 2 × Fin 4 ≃ Fin (2 ^ 3))) × (Blk (Fin (2 ^ 2)) Z Z (Fin 3 → Z)) × Blk (Fin (2 ^ 1)) Z (Fin 2 → Z) (Unit → Z) :=
  ((n2.comp fun p => n4 (f p), finProdFinEquiv), n4 (f 0), n2)
/-- (2 sqrt(53,248 / 2^385))^10 ≤ 2^-1836, (8 sqrt(53,249 / 2^385))^10 ≤ 2^-1816; any shape: 2^-1814; the generator's true coins in bytes -/
example : (4 * 53248) ^ 5 * 2 ^ 1836 ≤ 2 ^ (385 * 5) ∧ (64 * 53249) ^ 5 * 2 ^ 1816 ≤ 2 ^ (385 * 5) ∧ (64 * (2 ^ 16 + 1)) ^ 5 * 2 ^ 1814 ≤ 2 ^ (385 * 5) ∧ 8 * (199 + 160 + 703 + 640 + 591 + 512 + 26 * 80) = 39080 := by decide +kernel
example : nlOK (26 * 2 ^ 11) (8 * (39 * 2 ^ 0) + 4 + 16) 98 (192 + 1) 2347 26 15 := nl_shapes.2.2.1
/-- two more shapes: 1,23,10,1,139,1343,14 on 1,768 blocks, and 1,25,10,1,192,2044,16 on 2,800; NI the least value or one more -/
example : (nlOK (23 * 2 ^ 11) (8 * (37 * 2 ^ 1) + 4 + 16) 58 (138 + 1) 1343 23 14 ∧ hzOK 1 11 32 58 37 23 ∧ hzOK 1 12 32 58 37 23 ∧ 16 * 58 + 138 + 127 ≤ 2048) ∧
    nlOK (25 * 2 ^ 11) (8 * (37 * 2 ^ 1) + 4 + 16) 90 (191 + 1) 2044 25 16 ∧ hzOK 1 12 32 90 37 25 ∧ hzOK 1 13 32 90 37 25 ∧ 16 * 90 + 191 + 127 ≤ 2048 := by
  simp only [nlOK, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
#print axioms nlCmp
#print axioms nlP
#print axioms nlC
#print axioms nlT
end TowerProofs.CellTableRel
