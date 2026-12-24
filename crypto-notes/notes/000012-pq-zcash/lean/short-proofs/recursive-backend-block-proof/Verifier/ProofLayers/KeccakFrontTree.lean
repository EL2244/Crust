import Verifier.ProofLayers.KeccakFrontRefinement
/-! The last layer's Keccak front as the checker makes it: the tree, its soundness, what its relation gives. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers TerminalVerifier.FieldLiftQuotients
open UniformProbability (Pr)
theorem make_r {B c l C c' jobs ex} (t : c.ly + 1 = c.par.ly.size) (r : Run B (make jobs ex) c l C c') : let p := c.par.ly[c.ly]!
    l = [] ∧ c' = c ∧ C = circ p jobs ex (shape p jobs) ∧ Good p true jobs ex (shape p jobs) :=
  have ⟨a, r⟩ := r.lp.term.need; ⟨r.pure.1, r.pure.2.1, r.pure.2.2, by simpa [t] using a⟩
theorem steps_ok {ar} (h0 : 0 ∉ ar) (m) : ∀ n i T, TerminalLayers.Steps ((steps ar m n i T).foldl (fun _ s => s.2) T) T (steps ar m n i T)
  | 0, _, _ => rfl
  | n + 1, i, T => by
    rw [steps]; split
    · exact rfl
    refine ⟨?_, steps_ok h0 m n (i + 1) _⟩
    have z : 0 < arity ar i := Nat.pos_of_ne_zero fun e => by
      rw [arity, List.getD_eq_getElem?_getD] at e
      rcases y : ar[min i (ar.length - 1)]? with _ | a <;> rw [y] at e
      exacts [(nomatch e), h0 (List.mem_of_getElem? (y.trans (congrArg some e)))]
    have : 0 < (T + arity ar i - 1) / arity ar i := Nat.div_pos (by omega) z
    generalize (T + arity ar i - 1) / arity ar i = h at *
    have a : 0 < (T + h - 1) / h := Nat.div_pos (by omega) this
    have := Nat.div_add_mod' (T + h - 1) h
    have := Nat.mod_lt (T + h - 1) ‹0 < h›
    dsimp only; rw [Nat.sub_add_cancel a]; omega
theorem num_sur : ∀ l n, n < gsz l → ∃ c, num l c = n
  | [], _, h => ⟨(), (Nat.lt_one_iff.1 h).symm⟩
  | a :: l, n, h => have ⟨c, e⟩ := num_sur l (n / (a + 1)) (Nat.div_lt_of_lt_mul (mul_comm _ (a + 1) ▸ h))
    ⟨(⟨_, Nat.mod_lt n a.succ_pos⟩, c), by simp only [num, e]; exact Nat.div_add_mod' ..⟩
instance {f : GF} [Fact (f.ok = true)] : Nonempty (Fin f.s) := ⟨⟨0, by have := GF.sz (f := f); omega⟩⟩
variable {f K : GF} [Fact (f.ok = true)] [Fact (K.ok = true)] {p : LP} {jobs : Array Job} {ex : Extra} (G : Good p true jobs ex (shape p jobs)) (hf : f.s = p.i "s")
  {M : ℕ} (a : Fin M → ℕ → ℕ → f.K) (k : Fin M → f.K) {P : Type} [Fintype P] [DecidableEq P] (sn : P → ℕ)
local notation "B" => shape p jobs
include G in
theorem sch : (B).Sch := have ⟨a, b, c, d, e⟩ := G.2.2.1; have a := a rfl
  ⟨a, by omega, fun i y => (c i (by omega)).1 y, ⟨d, by omega⟩, fun i y => (c i y).2⟩
include G in
theorem st_ok (d) : TerminalLayers.Steps (tl B p d) ((B).nsy d) (ps B p d) := by
  by_cases h : d ≤ (B).J
  · exact steps_ok (fun e => (G.2.2.2.2.2.2.2.1 d h).2 (List.mem_append_left _ e)) ..
  have o : ∀ n, (B).off d n = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := (sch G).le _ (Nat.mod_lt (n / 2) (sch G).ce.1)
      rw [Sh.off_succ, ih, Sh.g, Sh.gt, Sh.st, if_neg (c := d ≤ _) (by omega), if_neg (c := d ≤ _) (by omega), ite_self]; rfl
  have : (B).nsy d = 0 := by rw [Sh.nsy, o, Nat.zero_add, Nat.div_eq_of_lt (by have := G.2.1; simp only [shape]; omega)]
  rw [tl, ps, this, steps, if_pos (Nat.zero_le _)]; rfl
variable (K) in
noncomputable def Γ := (B).fg (s := f.s) (by have := G.2.1; rw [hf]; simp only [shape]; omega) (num (uas p)) (tail := tl B p) (ps := ps B p)
  (st_ok G) f.x a k (cl B sn K.s)
noncomputable def D : FB f.K (Fin f.s) := swap (f.fb (steps (p.v "fa") 1 64 0 f.s) (by
  have := steps_ok (fun e => (G.2.2.2.2.2.2.2.1 0 (Nat.zero_le _)).2 (List.mem_append_right _ e)) 1 64 0 (p.i "s")
  rwa [G.2.2.2.2.2.2.2.2.2.1, ← hf] at this))
variable (K) in
/-- τ .. last tail -/
noncomputable def tr := head (D G hf) GF.pt (Γ K G hf a k sn) (εu f (uas p)) uw
/-- the hypothesis of middle_ref -/
theorem circ_ref {e0 c} (L : Last e0 c f) (hp : p = c.par.ly[c.ly]!) (hK : K.s = p.i "L" * p.i "D") (hM : M ≤ 999999) (hl : Lin f (system jobs ex (B).N (B).ht) a k) (hi : sn.Injective) :
    Ref e0 c (fun _ : Unit => True) (fun _ => (circ p jobs ex B).go f K) (tr K G hf a k sn) fun _ m o => ∃ s, o = some s ∧ m.T0.size = 0 ∧ f.i m.v.c = s.2.2 ∧
      ∀ (ph : Map) y (T : f.K →+ K.K), (∀ a, K.i (ph a) = T (f.i a)) → f.i (m.sym ph y).2 = 0 ∧ ∀ x, K.i ((m.sym ph y).1.getD (sn x) 0) =
        ∑ u : Fin K.s, K.i K.bs[u.1]! * T (∑ i, ∑ g with (Γ K G hf a k sn).cell i g = some (x, u), s.1 i * s.2.1 g) := by
  subst hp
  simp only [circ, (sch G).ht, ne_eq, not_true, false_and, ite_false]
  have ⟨_, g1, _, _, g2, g3, g4, g5, _, _, g6⟩ := G
  refine go_ref _ L _ ⟨rfl, rfl, by rw [← hf] at g6; exact g6, coe_basisOfLinearIndependentOfCardEqFinrank _ (by rw [rank_KK, Fintype.card_fin]), funext bas_eq⟩ ⟨sch G, ⟨rfl, g2⟩, ⟨g3, hK ▸ Nat.mul_div_le ..⟩, by omega,
    fun h => if e : _ then g4 h e else by rw [getElem!_neg (Sh.so _) h e]; exact Nat.zero_le _, fun e y => (g5 e y).1, ?_⟩ hl hi
  have : n1 (uas c.par.ly[c.ly]!) ≤ 256 := by unfold n1; split; exacts [by omega, g1.2.2.2.1]
  omega
theorem tr_sound (Bp : FB K.K (Fin K.s)) {Cm : Type} [Fintype Cm] {εm} {Θ : Cm → f.K →ₗ[Z2] K.K} (hΘ : ∀ e ≠ 0, Pr (fun c => Θ c e = 0) ≤ εm) (Om : P → K.K)
    (n : ¬ (Γ K G hf a k sn).Rel fun x => Bp.e.repr (Om x)) :
    Holds (Out.no Om) ((tr K G hf a k sn).bind fun o => o.elim (ret (False, 0, 0)) ((Γ K G hf a k sn).fin Bp εm Θ)) := by
  rw [tr, ← front_eq]
  exact (FG.junction_sound _ _ Bp (GF.pt_inj (N := 45) (by omega)) (fun x e => by have := G.2.2.2.1 x e; omega) (by unfold εu; positivity) uw_pr hΘ Om).1 n
variable (K) in
open Classical in
/-- the bit at place x (3200 n + j: In, then Out of call n), computed from the committed bits -/
noncomputable def val (W : P → Fin K.s → Z2) (x : ℕ) : Z2 := let n := x / 3200 / (B).nu * (B).C
  if e : ∃ i, num (uas p) i = x / 3200 % (B).nu then Sh.res ((Γ K G hf a k sn).top W e.choose)
    (if x % 3200 < 1600 then 2 * n + 1 else 2 * (n + ((B).C - 1))) (x % 1600) else 0
/-- **true calls that meet the packed system** -/
theorem calls_sound {W} (R : (Γ K G hf a k sn).Rel W) : let v := val K G hf a k sn W
    (∀ n < (B).N, ∀ l, lanes (fun j => v (3200 * n + j)) l → lanes (fun j => v (3200 * n + (1600 + j))) (TowerProofs.KeccakPerm.fL l)) ∧
      ∀ e, ∑ n ∈ range (B).N, ∑ j ∈ range 3200, a e n j * algebraMap Z2 f.K (v (3200 * n + j)) = k e := by
  intro v
  have z := G.2.1.2.2.2.2.1
  obtain ⟨r1, r2⟩ := Sh.fg_sound _ _ _ _ _ _ _ _ (sch G) (by
    simpa [Function.comp_def, bas_eq] using (bas f.s f.low.toBitVec.getLsbD).linearIndependent.comp (Fin.castLE (show 80 ≤ _ by omega)) (Fin.castLE_injective _)) R
  have hv : ∀ i n, ∀ j < 1600, v (3200 * (n * (B).nu + num _ i) + j) = Sh.res ((Γ K G hf a k sn).top W i) (2 * (n * (B).C) + 1) j ∧
      v (3200 * (n * (B).nu + num _ i) + (1600 + j)) = Sh.res ((Γ K G hf a k sn).top W i) (2 * (n * (B).C + ((B).C - 1))) j := fun i n j y => by
    have d := dm (j := n) (h := (B).nu) (mem_range.2 (num_lt _ i))
    have c : ∀ e : ∃ i', num (uas p) i' = num _ i, e.choose = i := fun e => num_inj _ e.choose_spec
    generalize n * (B).nu + num _ i = m at d
    simp only [v, val, show (3200 * m + j) / 3200 = m by omega, show (3200 * m + (1600 + j)) / 3200 = m by omega, show (3200 * m + j) % 3200 < 1600 by omega,
      show ¬ (3200 * m + (1600 + j)) % 3200 < 1600 by omega, show (3200 * m + j) % 1600 = j by omega, show (3200 * m + (1600 + j)) % 1600 = j by omega, d, c,
      exists_apply_eq_apply, dite_true, ite_true, ite_false, and_self]
  have N := G.2.2.2.2.2.2.2.2.1
  refine ⟨fun n e l y => ?_, fun e => Eq.trans ?_ (r2 e)⟩
  · have u : 0 < (B).nu := Nat.pos_of_ne_zero fun x => by rw [x] at N; omega
    obtain ⟨i, w⟩ := num_sur (uas p) (n % (B).nu) (Nat.mod_lt n u)
    rw [← Nat.div_add_mod' n (B).nu, ← w] at e y ⊢
    exact fun j s z t => (congrArg bo (hv i _ _ (by omega)).2).trans (r1 i _ (lt_of_mul_lt_mul_right (a := (B).nu) (by omega) (by omega)) e l
      (fun j s z t => (congrArg bo (hv i _ _ (by omega)).1).symm.trans (y j s z t)) j s z t)
  rw [show range (B).N = {n ∈ range ((B).mm * gsz (uas p)) | n < (B).N} from Finset.ext fun n => by
    simp only [mem_filter, mem_range]; exact ⟨fun y => ⟨y.trans_le N, y⟩, And.right⟩, sum_filter, sum_mul_range, sum_comm, ← sum_num]
  refine sum_congr rfl fun i _ => Eq.trans (sum_congr rfl fun n _ => ite_congr rfl (fun _ => ?_) fun _ => rfl) (sum_filter ..).symm
  refine (sum_range_add _ 1600 1600).trans (sum_add_distrib.symm.trans (sum_congr rfl fun j y => ?_))
  exact congrArg₂ (_ * algebraMap Z2 f.K · + _ * algebraMap Z2 f.K ·) (hv i n j (mem_range.1 y)).1 (hv i n j (mem_range.1 y)).2
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.circ_ref
#print axioms TerminalVerifier.KeccakLayerWeights.tr_sound
#print axioms TerminalVerifier.KeccakLayerWeights.calls_sound
