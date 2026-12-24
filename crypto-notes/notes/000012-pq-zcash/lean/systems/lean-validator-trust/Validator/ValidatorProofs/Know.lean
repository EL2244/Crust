import Validator.ValidatorProofs.Core
import Join.RoundErrors
/-! Bad coins on raw answers. Safe is round-by-round knowledge on messages and answers as they come; KnowsS gives it. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ByteValidator.Core
open TapeTheorems
variable {Ans Msg Col : Type} [Fintype Ans] [Nonempty Ans]
section
variable (m : ℝ) (ok : ℕ → Ans → Prop) (fin : List Msg → List Ans → Prop)
/-- n rounds to go: but for chance m/8 an admitted answer keeps every next message safe. -/
def Safe : ℕ → List Msg → List Ans → Prop
  | 0, ms, as => fin ms as
  | n + 1, ms, as => 8 * (U Ans).P (fun a => ok as.length a ∧ ¬ ∀ x, Safe n (ms ++ [x]) (as ++ [a])) ≤ m
def Spoils (n : ℕ) (ms : List Msg) (as : List Ans) (a : Ans) : Prop :=
  Safe m ok fin (n + 1) ms as ∧ ok as.length a ∧ ¬ ∀ x, Safe m ok fin n (ms ++ [x]) (as ++ [a])
variable {m ok fin}
theorem spoils_small (m0 : 0 ≤ m) (n ms as) : 8 * (U Ans).P (Spoils m ok fin n ms as) ≤ m := by
  by_cases h : Safe m ok fin (n + 1) ms as
  · exact (mul_le_mul_of_nonneg_left (Law.P_mono _ fun _ => And.right) (by norm_num)).trans h
  · have := (Law.P_mono (U Ans) (A := Spoils m ok fin n ms as) fun _ x => h x.1).trans (Law.P_false _).le
    linarith
theorem Safe.run {n} (x : ℕ → Msg) (a : ℕ → Ans) (h : Safe m ok fin n [] []) (o : ∀ i < n, ok i (a i))
    (nb : ∀ i < n, ¬ Spoils m ok fin (n - 1 - i) ((List.range i).map x) ((List.range i).map a) (a i)) : fin ((List.range n).map x) ((List.range n).map a) := by
  have : ∀ i ≤ n, Safe m ok fin (n - i) ((List.range i).map x) ((List.range i).map a) := fun i => by
    induction i with
    | zero => exact fun _ => h
    | succ i ih =>
      intro l
      rw [List.range_succ, List.map_append, List.map_append, show n - (i + 1) = n - 1 - i by omega]
      exact not_not.1 (fun y => nb i l ⟨by rw [show n - 1 - i + 1 = n - i by omega]; exact ih (by omega), by simpa using o i l, y⟩) _
  simpa [Safe] using this n le_rfl
theorem Safe.mono {fin' : List Msg → List Ans → Prop} (k : ∀ ms as, fin ms as → fin' ms as) : ∀ {n ms as}, Safe m ok fin n ms as → Safe m ok fin' n ms as
  | 0, _, _, h => k _ _ h
  | _ + 1, _, _, h => le_trans (mul_le_mul_of_nonneg_left (Law.P_mono _ fun _ y => ⟨y.1, fun z => y.2 fun x => (z x).mono k⟩) (by norm_num)) h
/-- Admitted answers give a coin that is no likelier than uniform, times 2^-b. -/
def Draws {C : Type} [Fintype C] (b : ℕ) (ok : Ans → Prop) (k : Ans → C) : Prop := ∀ E, (U Ans).P (fun a => ok a ∧ E (k a)) ≤ 1 / 2 ^ b * ClaimLayer.Pr E
theorem Safe.step {C : Type} [Fintype C] {ε : ℝ} {P : C → Prop} (h : ClaimLayer.Off ε P) {k : Ans → C} {n ms as} (d : Draws 18 (ok as.length) k)
    (e : ε ≤ 2 ^ 15 * m) (t : ∀ a, ok as.length a → P (k a) → ∀ x, Safe m ok fin n (ms ++ [x]) (as ++ [a])) : Safe m ok fin (n + 1) ms as := by
  obtain ⟨B, b, p⟩ := h
  have := (Law.P_mono (U Ans) (A := fun a => ok as.length a ∧ ¬ ∀ x, Safe m ok fin n (ms ++ [x]) (as ++ [a]))
    fun a y => ⟨y.1, not_not.1 fun z => y.2 (t a y.1 (p _ z))⟩).trans (d B)
  show 8 * _ ≤ m
  linarith
end
noncomputable def mL : ℝ := 0.66 / 2 ^ 130
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω]
  (x : ClaimLayer.First B K W L G V 640 256) (y : ClaimLayer.Layout F B J 4 1624) (n : ClaimLayer.Inner F K W J I V' 8)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → ClaimLayer.Coin7 St Pt 40) (Xt N : K[X]) (Ys : Fin 640 → B[X])
/-- What the leaf gives: the objects of the layout protocol at the first row, and how answers and messages are read. -/
structure Reading (ok : ℕ → Ans → Prop) (Msg : Type) where
  cards : Fintype.card F = 2 ∧ Fintype.card B = 2 ^ 16 ∧ Fintype.card K = 2 ^ 128 ∧ Fintype.card (St × Pt) = 65536
  τ0 : τ ≠ 0
  near : ClaimLayer.Near draw (1 + 1 / 2 ^ 19)
  axes : ∀ i, #(n.D i) ≤ 1081 ∧ n.dg i ≤ ![315, 155, 5400] i
  mods : (Xt.Monic ∧ Xt.natDegree = 640) ∧ (N.Monic ∧ 640 ≤ N.natDegree) ∧ ∀ j, (Ys j).degree = (N.natDegree - 640 + j : ℕ)
  k1 : Ans → ClaimLayer.Coin1 K V 640
  k2 : Ans → V' → K
  kr : ∀ i, Ans → {r // r ∉ n.D i}
  k6 : Ans → ClaimLayer.Coin6 F B K 𝓘 640
  k7 : Ans → Ω
  laws : Draws 18 (ok 0) k1 ∧ Draws 18 (ok 1) k2 ∧ (∀ i : Fin 3, Draws 18 (ok (i.1 + 2)) (kr i)) ∧ Draws 18 (ok 5) k6 ∧ Draws 20 (ok 6) k7
  (η P₁ P₂ P₃ v v₀ : Msg → K[X])
  z : Msg → B[X]
  η_lt : ∀ s, (η s).degree < (640 : ℕ)
variable {x y n τ 𝓘 iM pt draw Xt N Ys} {ok : ℕ → Ans → Prop} (R : Reading (V := V) n τ 𝓘 draw Xt N Ys ok Msg)
variable (x y iM pt) in
/-- The end: if last answers in E are dense, and they are admitted, meet the checks and open only points of T, all of which pass the
test on the oracle Or, then T decodes to a witness. -/
def Reading.Ends (Or : B → W → B) : List Msg → List Ans → Prop
  | [m1, m2, m3, m4, m5, m6], [a0, a1, a2, a3, a4, a5] => ∃ o : ClaimLayer.Coin1 K V 640, ClaimLayer.Mod o.1 = Xt + ClaimLayer.grad x.Xb (R.k1 a0).1 ∧ o.2 = (R.k1 a0).2 ∧
    ∀ (E : Ans → Prop) (T : Finset B), T ⊆ univ.map pt → mL < (U Ans).P E → (∀ a, E a → ok 6 a ∧ ClaimLayer.Opens pt (draw (R.k7 a)) (· ∈ T)) →
      ClaimLayer.Checks y n (R.k2 a1) (R.P₁ m2) (R.P₂ m3) (R.P₃ m4) (R.kr 0 a2, R.kr 1 a3, R.kr 2 a4) (R.v m5) (R.v₀ m5) (R.k6 a5).1.1.1 (R.k6 a5).1.2.1 (R.z m6) →
      (∀ a ∈ T, ClaimLayer.ST x y n τ 𝓘 iM N Ys o (R.η m1) (R.kr 0 a2, R.kr 1 a3, R.kr 2 a4) (R.k6 a5) (R.z m6) a (Or a)) →
      9493 ≤ #T ∧ ∃ w, n.Wit (y.pp w) ∧ ClaimLayer.Decodes (4 * 1624) 15 34 T Or w
  | _, _ => True
theorem Reading.safe (Or : B → W → B) : Safe mL ok (R.Ends x y iM pt Or) 6 [] [] := by
  obtain ⟨c1, c2, c3, c4⟩ := R.cards
  obtain ⟨l1, l2, l3, l6, l7⟩ := R.laws
  have ax : ∀ i : Fin 3, (n.dg i : ℝ) / (2 ^ 128 - #(n.D i)) ≤ 2 ^ 15 * mL := fun i => by
    have a : (#(n.D i) : ℝ) ≤ 1081 := by exact_mod_cast (R.axes i).1
    refine le_trans (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (R.axes i).2) (by norm_num) (sub_le_sub_left a _)) ?_
    fin_cases i <;> norm_num [mL]
  have k := ClaimLayer.knows_spec x y n τ 𝓘 iM pt draw Xt N Ys R.mods.1.1 R.mods.1.2 R.mods.2.1.1 R.mods.2.1.2 R.mods.2.2 (by norm_num) (by norm_num)
    (ClaimLayer.modulus_row_knowledge_b16 ⟨4, 1624, 256, 40, 9493, 2393, 640, 262144, 119500, 116000, 111500, 65536, 19⟩ (LoggedLedger.rowsMain_L.1 _ (.head _)) c1 c2 c3 x y n R.τ0 𝓘 iM pt c4
      draw R.near) Or
  refine Safe.step k l1 ((LoggedLedger.bits_half 119).trans (by norm_num [mL])) fun a0 _ ⟨o, o1, o2, k⟩ m1 => ?_
  obtain ⟨w, k⟩ := k _ (R.η_lt m1)
  refine Safe.step k l2 (by norm_num [mL, ClaimLayer.Row.errs]) fun a1 _ k m2 => Safe.step (k (R.P₁ m2)) (l3 0) (ax 0) fun a2 _ k m3 =>
    Safe.step (k (R.P₂ m3)) (l3 1) (ax 1) fun a3 _ k m4 => Safe.step (k (R.P₃ m4)) (l3 2) (ax 2) fun a4 _ k m5 => ?_
  obtain ⟨_, k⟩ := k (R.v m5) (R.v₀ m5)
  refine Safe.step k l6 ((ClaimLayer.LayerProofs.bits_le (n := 116) le_rfl).trans (by norm_num [mL])) fun a5 _ k m6 => ⟨o, o1, o2, fun E T sub big e ck st => ?_⟩
  obtain ⟨wt, ct, dc, -⟩ := k (R.z m6) T (by
    have := big.trans_le ((Law.P_mono _ fun a h => ⟨(e a h).1, ck, fun s t => ⟨(e a h).2 s t, st _ ((e a h).2 s t)⟩⟩).trans (l7 fun ω =>
      ClaimLayer.Checks y n (R.k2 a1) (R.P₁ m2) (R.P₂ m3) (R.P₃ m4) (R.kr 0 a2, R.kr 1 a3, R.kr 2 a4) (R.v m5) (R.v₀ m5) (R.k6 a5).1.1.1 (R.k6 a5).1.2.1 (R.z m6) ∧
      ClaimLayer.Opens pt (draw ω) fun a => a ∈ T ∧ ClaimLayer.ST x y n τ 𝓘 iM N Ys o (R.η m1) (R.kr 0 a2, R.kr 1 a3, R.kr 2 a4) (R.k6 a5) (R.z m6) a (Or a)))
    refine (LoggedLedger.bits_half 111).trans_lt ?_
    rw [mL] at this
    norm_num at this ⊢
    linarith)
  have c : 9493 ≤ #T := ct.trans (card_le_card fun a h => (mem_filter.1 h).2.1)
  exact ⟨c, w, wt, dc T sub Or st (by simp [ClaimLayer.Delta]; omega)⟩
end ByteValidator.Core
#print axioms ByteValidator.Core.Reading.safe
