import Verifier.ProofLayers.KeccakTransposeCorrectness
/-! The layers of KeccakLayerWeights' shape as TerminalLayers.Ly, and what they compute. -/
set_option linter.deprecated false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists.BuiltInstances SampledLists.TerminalLayers
theorem pos_ok : (∀ x < 11, ∀ r < 320, pos x r < 3520 ∧ xo (pos x r) = x ∧ ro (pos x r) = r) ∧ ∀ j < 3520, xo j < 11 ∧ ro j < 320 ∧ pos (xo j) (ro j) = j := by
  refine ⟨fun x a r b => ?_, fun j a => ?_⟩ <;> simp only [pos, xo, ro] <;> split_ifs <;> omega
theorem sum_pos {M} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M) : ∑ j ∈ range 3520, F (xo j) (ro j) j = ∑ r ∈ range 320, ∑ x ∈ range 11, F x r (pos x r) := by
  rw [← sum_product']
  refine sum_nbij' (fun j => (ro j, xo j)) (fun p => pos p.2 p.1) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_product, mem_range]
  exacts [fun j h => ⟨(pos_ok.2 j h).2.1, (pos_ok.2 j h).1⟩, fun p h => (pos_ok.1 _ h.2 _ h.1).1, fun j h => (pos_ok.2 j h).2.2,
    fun p h => Prod.ext (pos_ok.1 _ h.2 _ h.1).2.2 (pos_ok.1 _ h.2 _ h.1).2.1, fun j h => by rw [(pos_ok.2 j h).2.2]]
def idG : Gt := ⟨0, [], (List.range 11).map ([·])⟩
theorem id_out (v) {o} (h : o < 11) : idG.out v o = v o := by
  refine (zero_add _).trans ?_
  rw [Gt.form, sum_eq_single o (fun i m n => if_neg (by simp [idG, mem_range.1 m, n.symm])) (by simp [h]), if_pos (by simp [idG, h])]
def gateB (g : Gt) (x : ℕ → Z2) (j : ℕ) : Z2 := g.out (fun i => x (pos i (ro j))) (xo j)
section
variable {G : Type} [Fintype G] [DecidableEq G]
def vec (φ : (G → Z2) →ₗ[Z2] Z2) (g : G) : Z2 := φ (Pi.single g 1)
theorem vec_dot (φ : (G → Z2) →ₗ[Z2] Z2) (x) : vec φ ⬝ᵥ x = φ x := by
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [vec, dotProduct, mul_comm]
theorem sum_ext {T A B M α β} [Fintype T] [Fintype A] [Fintype B] [AddCommMonoid M] [Zero α] [Zero β] {pl : T → A × B} (h : pl.Injective) (Y : T → α) (R : T → β)
    (F : A → B → α → β → M) (z : ∀ a b, F a b 0 0 = 0) :
    ∑ a, ∑ b, F a b (pl.extend Y 0 (a, b)) (pl.extend R 0 (a, b)) = ∑ t, F (pl t).1 (pl t).2 (Y t) (R t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_of_injective pl h _ _ (fun p n => by rw [Function.extend_apply' _ _ _ n, Function.extend_apply' _ _ _ n]; exact z ..)
    fun t => by rw [h.extend_apply, h.extend_apply]).symm
end
namespace Sh
variable (B : Sh)
abbrev G := Fin (2 * (B.mm * B.C)) × Fin 3520
def g (d h : ℕ) : Gt := (B.gt d h).getD idG
def pre (d h : ℕ) : Nt := if h % 2 = 0 ∧ B.gt d h ≠ none then lN else idN
def post (d h : ℕ) : Nt := if h % 2 ≠ 0 ∧ d % 2 = 0 ∧ B.gt d h ≠ none then iN else idN
theorem g_ok (d h) : (B.g d h).Ok := by
  have : idG.Ok := by unfold Gt.Ok; decide
  unfold g gt; split_ifs
  exacts [gt_ok.1, this, (gt_ok.2 _).1, (gt_ok.2 _).2, this]
theorem off_succ (d h) : B.off d (h + 1) = B.off d h + 5 * (B.g d h).nl := by
  rw [off, Nat.fold_succ, g]; cases B.gt d h <;> rfl
theorem off_le (d) {h h'} (e : h < h') : B.off d h + 5 * (B.g d h).nl ≤ B.off d h' :=
  B.off_succ d h ▸ monotone_nat_of_le_succ (f := B.off d) (fun n => by rw [off_succ]; omega) e
variable {B}
def res {M} [Zero M] (x : B.G → M) (h j : ℕ) : M := if e : h < 2 * (B.mm * B.C) ∧ j < 3520 then x (⟨h, e.1⟩, ⟨j, e.2⟩) else 0
variable (B)
/-- term t of row r of half h, as a form in the wires below layer d -/
def fm (d h t r : ℕ) : (B.G → Z2) →ₗ[Z2] Z2 where
  toFun x := (B.g d h).form t fun i => (B.pre d h).adj (res x h) (pos i r)
  map_add' x y := by
    have : ∀ j, res (x + y) h j = res x h j + res y h j := fun j => by unfold res; split <;> simp
    simp only [Gt.form, Nt.adj, this, mul_add, sum_add_distrib, ite_add_zero]
  map_smul' c x := by
    have : ∀ j, res (c • x) h j = c * res x h j := fun j => by unfold res; split <;> simp
    simp only [Gt.form, Nt.adj, this, RingHom.id_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, mul_left_comm c]
/-- left places -/
abbrev T (d : ℕ) := Σ h : Fin (2 * (B.mm * B.C)), Fin (B.g d h).nl × Fin 320
def lane {d} (t : B.T d) : ℕ := B.off d t.1 + ((B.g d t.1).nl * (t.2.2 / 64) + t.2.1)
theorem lane_lt {d} (t : B.T d) : B.lane t < B.off d t.1 + 5 * (B.g d t.1).nl := by
  have := t.2.1.2; have : t.2.2.1 / 64 ≤ 4 := by omega
  unfold lane; nlinarith
variable {s : ℕ} (hs : 0 < B.s8 ∧ 8 * B.s8 ≤ s)
def plc (d : ℕ) (t : B.T d) : Fin (B.nsy d) × Fin s := (⟨B.lane t / B.s8 * 8 + t.2.2 % 64 / 8, by
    have : B.lane t / B.s8 < (B.off d (2 * (B.mm * B.C)) + B.s8 - 1) / B.s8 := by
      have := (B.lane_lt t).trans_le (B.off_le d t.1.2)
      rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right _ hs.1]; exact Nat.div_le_div_right (by omega)
    unfold nsy; omega⟩, ⟨8 * (B.lane t % B.s8) + t.2.2 % 8, by have := Nat.mod_lt (B.lane t) hs.1; omega⟩)
theorem plc_inj (d) : (B.plc hs d).Injective := fun t u e => by
  simp only [plc, Prod.mk.injEq, Fin.mk.injEq] at e
  have l : B.lane t = B.lane u := by
    rw [← Nat.div_add_mod (B.lane t) B.s8, show B.lane t / B.s8 = B.lane u / B.s8 by omega, show B.lane t % B.s8 = B.lane u % B.s8 by omega, Nat.div_add_mod]
  have a := B.lane_lt t
  have b := B.lane_lt u
  obtain ⟨h, x, r⟩ := t; obtain ⟨h', y, r'⟩ := u
  obtain rfl : h = h' := Fin.ext (by
    have := B.off_le d (h := h) (h' := h'); have := B.off_le d (h := h') (h' := h); simp only [lane] at l a b; omega)
  have l := Nat.add_left_cancel l
  have p := dm (j := r.1 / 64) (mem_range.2 x.2)
  have q := dm (j := r'.1 / 64) (mem_range.2 y.2)
  rw [mul_comm] at p q; rw [show _ + x.1 = _ from l] at p
  rw [Fin.ext (p.2.symm.trans q.2), show r = r' from Fin.ext (by have := p.1.symm.trans q.1; dsimp only at e; omega)]
def R0 (d : ℕ) (t : B.T d) (w : B.G) : B.G → Z2 := if w.1 = t.1 then ∑ p ∈ range (B.g d t.1).pr.length, if ((B.g d t.1).pr.getD p (0, 0)).1 = t.2.1 then
  (B.post d t.1).f δ (pos ((B.g d t.1).pr.getD p (0, 0)).2 t.2.2) w.2 • vec (B.fm d t.1 (14 + p) t.2.2) else 0 else 0
variable {ua : List ℕ} (un : Grid ua → ℕ)
/-- the call of unit i under half h exists -/
abbrev here (i : Grid ua) (h : ℕ) : Prop := h / 2 / B.C * B.nu + un i < B.N
def kc (d : ℕ) (p : ℕ → Prop) [DecidablePred p] (i : Grid ua) (w : B.G) : Z2 :=
  if B.here un i w.1 ∧ p w.1 ∧ B.gt d w.1 ≠ none ∧ (B.rcd d w.1).toNat.testBit w.2 then 1 else 0
variable {tail : ℕ → ℕ} {ps : ℕ → List (ℕ × ℕ)} (st : ∀ d, Steps (tail d) (B.nsy d) (ps d))
noncomputable def lay (d : ℕ) : SampledLists.TerminalLayers.Ly (Fin s) B.G ua where
  ns := _; tail := _; ps := _; steps := st d
  Y n b := (B.plc hs d).extend (fun t => vec (B.fm d t.1 (11 + t.2.1) t.2.2)) 0 (n, b)
  R n b := (B.plc hs d).extend (B.R0 d) 0 (n, b)
  Ln w := ∑ j ∈ range 3520, (B.post d w.1).f δ j w.2 • vec (B.fm d w.1 (xo j) (ro j))
  k := B.kc un d (· % 2 = 0)
  k' := B.kc un d fun h => h % 2 ≠ 0 ∧ d % 2 ≠ 0
theorem sum_T {M} [AddCommMonoid M] (d h) (F : ℕ → ℕ → ℕ → M) : ∑ t : Fin (B.g d h).nl × Fin 320, ∑ p ∈ range (B.g d h).pr.length,
    (if ((B.g d h).pr.getD p (0, 0)).1 = t.1 then F p t.1 t.2 else 0) = ∑ r ∈ range 320, ∑ p ∈ range (B.g d h).pr.length, F p ((B.g d h).pr.getD p (0, 0)).1 r := by
  rw [Fintype.sum_prod_type_right, Finset.sum_range (n := 320)]
  refine sum_congr rfl fun r _ => sum_comm.trans (sum_congr rfl fun p m => ?_)
  rw [List.getD_eq_getElem _ _ (mem_range.1 m), sum_eq_single ⟨_, ((B.g_ok d h).2.1 _ (List.getElem_mem _)).1⟩ (fun b _ n => if_neg fun e => n (Fin.ext e.symm)) (by simp), if_pos rfl]
theorem lay_ev (d i x w) : (B.lay hs un st d).ev i x w =
    (B.post d w.1).adj (gateB (B.g d w.1) ((B.pre d w.1).adj (res (x + (B.lay hs un st d).k' i) w.1))) w.2 + (B.lay hs un st d).k i w := by
  rw [Ly.ev, Pi.add_apply]
  generalize x + _ = y
  refine congrArg (· + _) ?_
  simp only [lay]
  refine (congrArg (· + _) (sum_ext (B.plc_inj hs d) _ _ (fun _ _ (a : B.G → Z2) (b : B.G → B.G → Z2) => a ⬝ᵥ y * b w ⬝ᵥ y) (by simp))).trans ?_
  rw [Fintype.sum_sigma,
    sum_eq_single w.1 (fun h _ n => by simp [R0, n.symm]) (by simp)]
  simp only [R0, ite_true, sum_dotProduct, apply_ite (· ⬝ᵥ y), zero_dotProduct, smul_dotProduct, vec_dot, mul_sum, mul_ite, mul_zero, smul_eq_mul,
    Nt.adj.eq_1 (B.post ..), gateB, Gt.out, mul_add, sum_add_distrib]
  refine congrArg₂ _ ?_ rfl
  rw [B.sum_T d w.1 fun p l r => B.fm d w.1 (11 + l) r y * ((B.post d w.1).f δ (pos ((B.g d w.1).pr.getD p (0, 0)).2 r) w.2 * B.fm d w.1 (14 + p) r y)]
  refine Eq.trans (sum_congr rfl fun r _ => Eq.trans (sum_congr rfl fun p m => ?_) sum_comm) (sum_pos fun x r j => ∑ p ∈ range (B.g d w.1).pr.length,
    if ((B.g d w.1).pr.getD p (0, 0)).2 = x then (B.post d w.1).f δ j w.2 * (B.fm d w.1 (11 + ((B.g d w.1).pr.getD p (0, 0)).1) r y * B.fm d w.1 (14 + p) r y) else 0).symm
  rw [sum_ite_eq, if_pos, mul_left_comm]
  rw [List.getD_eq_getElem _ _ (mem_range.1 m)]; exact mem_range.2 ((B.g_ok d w.1).2.1 _ (List.getElem_mem _)).2
end Sh
end TerminalVerifier.KeccakLayerWeights
