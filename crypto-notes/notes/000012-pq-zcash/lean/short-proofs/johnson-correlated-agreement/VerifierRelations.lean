import EqRounds
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Relation data. Values used by the protocol: n+2 = 64, a1 = a2 = 3, h = 2, bt = 6, kap = 8 - k0, mm = 31. -/
structure Rel (F Pos : Type) (k0 : ℕ) where
  (n a1 a2 h nb kap bt mm Ln : ℕ)
  node : Fin (n + 2) → F
  r0 : Pt F (a2 + a1)
  pos : Cube nb × Cube kap ≃ Pos
  nz : Cube nb → Prop
  (MA MB MC : Fin (n + 2) → Cube (a2 + a1) → Cube h → Cube (bt + k0 + kap) → F)
  (Ma Mb Mc : Fin Ln → Cube (a2 + a1) → Cube (nb + h) → Cube k0 → Pos → F)
  ML : Fin Ln → Cube (nb + h) → Cube k0 → Pos → F
  pub : Cube a1 → Cube k0 × Pos
  xx : Cube a1 → F
  bits : F → Cube bt → F
  β : Cube bt → F
  γ : ℕ → Cube bt → F
  mw : Pt F (nb + h + (a2 + a1)) → Pt F (bt + k0 + kap) → Cube k0 → Pos → F

variable {F Pos : Type} [Field F] [Fintype F] [CharP F 2] [Fintype Pos] {k0 : ℕ}

def ip (W A : Cube k0 → Pos → F) : F := ∑ r, ∑ p, W r p * A r p

theorem ip_add (W A B : Cube k0 → Pos → F) : ip W (A + B) = ip W A + ip W B := by
  simp [ip, mul_add, sum_add_distrib]
theorem ip_smul (W A : Cube k0 → Pos → F) (a : F) : ip W (a • A) = a * ip W A := by
  simp [ip, mul_sum, mul_left_comm]
def ipL (W : Cube k0 → Pos → F) : (Cube k0 → Pos → F) →ₗ[F] F := ⟨⟨ip W, ip_add W⟩, fun a A => ip_smul W A a⟩
theorem ip_sum {J : Type} [Fintype J] (W : Cube k0 → Pos → F) (A : J → Cube k0 → Pos → F) :
    ip W (∑ j, A j) = ∑ j, ip W (A j) := map_sum (ipL W) _ _

namespace Rel
variable (R : Rel F Pos k0)

structure Good : Prop where
  node : Function.Injective R.node
  r0 : Indep (eqw R.r0)
  MA : ∀ i a b y, IsBit (R.MA i a b y)
  MB : ∀ i a b y, IsBit (R.MB i a b y)
  MC : ∀ i a b y, IsBit (R.MC i a b y)
  bits : ∀ w i, IsBit (R.bits w i)
  card : Fintype.card (Cube R.bt) = 2 * R.mm + 1 + 1
  β : Indep R.β
  γ : ∀ j i, R.γ j i ^ 2 ^ j = R.β i

abbrev X := R.nb + R.h + (R.a2 + R.a1)
abbrev Y := R.bt + k0 + R.kap
abbrev BM := Fin (R.n + 2) → Cube (R.a2 + R.a1) → Cube R.h → Cube R.Y → F
abbrev GM := Fin R.Ln → Cube (R.a2 + R.a1) → Cube (R.nb + R.h) → Cube k0 → Pos → F

/-- bits of a block (zero on blocks outside nz); column y = (low word bits, row, bit index). -/
noncomputable def z (W : Cube k0 → Pos → F) (blk : Cube R.nb) (y : Cube R.Y) : F :=
  if R.nz blk then R.bits (W (lo (hi y)) (R.pos (blk, lo y))) (hi (hi y)) else 0
noncomputable def bc (M : R.BM) (W : Cube k0 → Pos → F) (i : Fin (R.n + 2)) (w1 : Cube (R.a2 + R.a1))
    (w2 : Cube R.h) (blk : Cube R.nb) : F := ∑ y, M i w1 w2 y * R.z W blk y

def Lin (W : Cube k0 → Pos → F) : Prop :=
  (∀ l x, ip W (R.ML l x) = 0) ∧ ∀ j, W (R.pub j).1 (R.pub j).2 = R.xx j
/-- Error of lane l at constraint x: its products, weighted by the fixed point r0. See err_plain and err_dot. -/
def err (W : Cube k0 → Pos → F) (l : Fin R.Ln) (x : Cube (R.nb + R.h)) : F :=
  ∑ w, eqw R.r0 w * (ip W (R.Ma l w x) * ip W (R.Mb l w x) + ip W (R.Mc l w x))
/-- Validity: block product constraints, lanes, linear and public-input constraints. -/
def Valid (W : Cube k0 → Pos → F) : Prop :=
  (∀ i w1 w2 blk, R.bc R.MA W i w1 w2 blk * R.bc R.MB W i w1 w2 blk = R.bc R.MC W i w1 w2 blk) ∧
  (∀ l x, R.err W l x = 0) ∧ R.Lin W

/-! verifier-side public quantities -/
noncomputable def rowM (M : R.BM) (zz : F) (x : Pt F R.X) (y : Cube R.Y) : F :=
  ∑ i, ∑ w1, ∑ w2, lag R.node i zz * eqw (plo x) w1 * eqw (plo (phi x)) w2 * M i w1 w2 y
noncomputable def Mvec (zz α : F) (x : Pt F R.X) (y : Cube R.Y) : F :=
  α * R.rowM R.MA zz x y + α ^ 2 * R.rowM R.MB zz x y + R.rowM R.MC zz x y
def gl (M : R.GM) (x : Pt F R.X) (l : Fin R.Ln) : Cube k0 → Pos → F := ∑ c, eqw x c • M l (lo c) (hi c)
def glL (x : Pt F R.X) (l : Fin R.Ln) : Cube k0 → Pos → F := ∑ c, eqw (phi x) c • R.ML l c
noncomputable def pubW (x : Pt F R.X) : Cube k0 → Pos → F :=
  ∑ j, eqw (plo (plo x)) j • fun r p => if R.pub j = (r, p) then 1 else 0
/-- The power of α for equation j of lane l: j = 0 and 1 define the sent a and b, and j = 2 is the linear
constraint, or for l = 0 the public words.  The order is the prototype's, whose last lane has no linear constraint. -/
def pw (l j : ℕ) : ℕ :=
  if l = 0 then (if j = 2 then max 3 (3 * R.Ln + 2) else j + 1)
  else if l = R.Ln ∧ j = 2 then 3 * l + 3 else 3 * l + j
theorem pw_a : R.pw 0 0 = 1 := rfl
theorem pw_b : R.pw 0 1 = 2 := rfl
/-- the powers at one ordinary lane and the dot-product lane -/
theorem pw_two (h : R.Ln = 2) :
    [R.pw 1 0, R.pw 1 1, R.pw 1 2, R.pw 2 0, R.pw 2 1, R.pw 0 2] = [3, 4, 5, 6, 7, 8] := by simp [pw, h]
noncomputable def Ag (μ α : F) (x : Pt F R.X) : Cube k0 → Pos → F :=
  α ^ R.pw 0 2 • R.pubW x + ∑ l : Fin R.Ln, (μ ^ (l + 1 : ℕ) • R.gl R.Mc x l + α ^ R.pw (l + 1) 0 • R.gl R.Ma x l
    + α ^ R.pw (l + 1) 1 • R.gl R.Mb x l + α ^ R.pw (l + 1) 2 • R.glL x l)
noncomputable def wt0 (x : Pt F R.X) (r : Pt F R.Y) (row : Cube k0) (p : Pos) : F :=
  if R.nz (R.pos.symm p).1 then
    eqw (plo r) (R.pos.symm p).2 * eqw (plo (phi r)) row * eqw (phi (phi x)) (R.pos.symm p).1 else 0
def Ars (wt : Cube k0 → Pos → F) (σ : F × F) : Cube k0 → Pos → F := fun r p =>
  ∑ j : Fin (R.mm + 1), (σ.1 * wt r p) ^ 2 ^ (j : ℕ) + ∑ j : Fin (R.mm + 1), (σ.2 * wt r p) ^ 2 ^ (R.mm + 1 + j)
def Trs (s : Cube R.bt → F) (σ : F × F) : F :=
  ∑ j : Fin (R.mm + 1), (σ.1 * ∑ i, R.γ j i * s i) ^ 2 ^ (j : ℕ)
    + ∑ j : Fin (R.mm + 1), (σ.2 * ∑ i, R.γ (R.mm + 1 + j) i * s i) ^ 2 ^ (R.mm + 1 + j)

/-! candidate-side tables -/
noncomputable def bt' (M : R.BM) (W : Cube k0 → Pos → F) (i : Fin (R.n + 2)) (x : Cube R.X) : F :=
  R.bc M W i (lo x) (lo (hi x)) (hi (hi x))
noncomputable def tab (M : R.BM) (G : R.GM) (zz : F) (W : Cube k0 → Pos → F) : Fin (R.Ln + 1) → Cube R.X → F :=
  Fin.cons (fun x => ∑ i, lag R.node i zz * R.bt' M W i x) fun l x => ip W (G l (lo x) (hi x))
def ltab (W : Cube k0 → Pos → F) : Fin (R.Ln + 1) → Cube R.X → F :=
  Fin.cons (fun x => W (R.pub (lo (lo x))).1 (R.pub (lo (lo x))).2 + R.xx (lo (lo x))) fun l x => ip W (R.ML l (hi x))
noncomputable def zb (W : Cube k0 → Pos → F) (x : Pt F R.X) (y : Cube R.Y) : F := mle (phi (phi x)) (R.z W · y)
def sv (W wt : Cube k0 → Pos → F) (i : Cube R.bt) : F := ∑ q : Cube k0 × Pos, wt q.1 q.2 * R.bits (W q.1 q.2) i

theorem _root_.LeafProofGame.mle_hi {n a} (r : Pt F (n + a)) (f : Cube n → F) : mle r (fun c => f (hi c)) = mle (phi r) f := by
  rw [mle_split r (fun _ y => f y), sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_assoc, ← sum_mul, sum_eqw, one_mul]
theorem _root_.LeafProofGame.mle_lo {n a} (r : Pt F (n + a)) (f : Cube a → F) : mle r (fun c => f (lo c)) = mle (plo r) f := by
  rw [mle_split r (fun x _ => f x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [← sum_mul, ← mul_sum, sum_eqw, mul_one]
theorem _root_.LeafProofGame.mle3 {n a b} (r : Pt F (n + a + b)) (f : Cube b → Cube a → Cube n → F) :
    mle r (fun c => f (lo c) (lo (hi c)) (hi (hi c)))
      = ∑ x, ∑ y, ∑ w, eqw (plo r) x * (eqw (plo (phi r)) y * eqw (phi (phi r)) w * f x y w) := by
  rw [mle_split r (fun x c => f x (lo c) (hi c))]
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_sum, mul_assoc (eqw (plo r) x)]
  congr 1
  exact mle_split (phi r) (f x)

/-- A plain lane ignores the low variables, and its error is that of one product. -/
theorem err_plain (W l) (a b c : Cube (R.nb + R.h) → Cube k0 → Pos → F) (ha : R.Ma l = fun _ => a)
    (hb : R.Mb l = fun _ => b) (hc : R.Mc l = fun _ => c) (x) :
    R.err W l x = ip W (a x) * ip W (b x) + ip W (c x) := by
  simp only [err, ha, hb, hc, ← sum_mul, sum_eqw, one_mul]
/-- A dot lane ignores the lowest a1 variables, and its error is a weighted sum of 2^a2 products. -/
theorem err_dot (W l) (a b c : Cube R.a2 → Cube (R.nb + R.h) → Cube k0 → Pos → F) (ha : R.Ma l = fun w => a (hi w))
    (hb : R.Mb l = fun w => b (hi w)) (hc : R.Mc l = fun w => c (hi w)) (x) :
    R.err W l x = ∑ i, eqw (phi R.r0) i * (ip W (a i x) * ip W (b i x) + ip W (c i x)) := by
  simp only [err, ha, hb, hc]
  exact mle_hi R.r0 fun i => ip W (a i x) * ip W (b i x) + ip W (c i x)

theorem mle_gl (M : R.GM) (W x l) : mle x (fun c : Cube R.X => ip W (M l (lo c) (hi c))) = ip W (R.gl M x l) := by
  rw [gl, ip_sum]
  simp only [ip_smul, mle]
theorem mle_glL (W x l) : mle x (fun c : Cube R.X => ip W (R.ML l (hi c))) = ip W (R.glL x l) := by
  rw [mle_hi x (fun c => ip W (R.ML l c)), glL, ip_sum]
  simp only [ip_smul, mle]
theorem mle_pub (W : Cube k0 → Pos → F) (x : Pt F R.X) :
    mle x (R.ltab W 0) = ip W (R.pubW x) + mle (plo (plo x)) R.xx := by
  have := mle_lo x (fun c => W (R.pub (lo c)).1 (R.pub (lo c)).2 + R.xx (lo c))
  refine this.trans ((mle_lo (plo x) (fun c => W (R.pub c).1 (R.pub c).2 + R.xx c)).trans ?_)
  rw [pubW, ip_sum]
  simp only [ip_smul, mle, mul_add, sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [ip, ← Fintype.sum_prod_type' (fun r p => W r p * if R.pub j = (r, p) then 1 else 0)]
  simp
theorem mle_bit (M : R.BM) (G : R.GM) (zz W) (x : Pt F R.X) :
    mle x (R.tab M G zz W 0) = ∑ y, R.zb W x y * R.rowM M zz x y := by
  refine (mle3 x (fun w1 w2 blk => ∑ i, lag R.node i zz * R.bc M W i w1 w2 blk)).trans ?_
  simp only [bc, zb, rowM, mle, mul_sum, sum_mul]
  symm
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  refine sum_congr rfl fun w1 _ => ?_
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  refine sum_congr rfl fun w2 _ => ?_
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  refine sum_congr rfl fun blk _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
theorem mle_zb (W) (x : Pt F R.X) (r : Pt F R.Y) :
    mle r (R.zb W x) = mle (phi (phi r)) (R.sv W (R.wt0 x r)) := by
  refine (mle3 r (fun l row i => mle (phi (phi x)) fun blk =>
    if R.nz blk then R.bits (W row (R.pos (blk, l))) i else 0)).trans ?_
  simp only [mle, sv, Fintype.sum_prod_type, ← R.pos.sum_comp, wt0, Equiv.symm_apply_apply, mul_sum]
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun row _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun blk _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> ring
theorem ip_Ars (hR : R.Good) (W wt : Cube k0 → Pos → F) (hW : ∀ r p, ∑ i, R.bits (W r p) i * R.β i = W r p) (σ) :
    ip W (R.Ars wt σ) = R.Trs (R.sv W wt) σ := by
  have key : ∀ (j : ℕ) (s : F), (s * ∑ i, R.γ j i * R.sv W wt i) ^ 2 ^ j
      = ∑ q : Cube k0 × Pos, W q.1 q.2 * (s * wt q.1 q.2) ^ 2 ^ j := fun j s => by
    have := ring_switch (fun (q : Cube k0 × Pos) i => R.bits (W q.1 q.2) i) (fun _ _ => hR.bits _ _) R.β
      (R.γ j) j (hR.γ j) (fun q => wt q.1 q.2) s
    simp only [hW] at this
    exact this.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  rw [ip, ← Fintype.sum_prod_type' (fun r p => W r p * R.Ars wt σ r p)]
  simp only [Trs, key]
  simp only [Ars, mul_add, mul_sum, sum_add_distrib]
  congr 1 <;> exact sum_comm

theorem sigma_roots (hR : R.Good) (s s' : Cube R.bt → F) (d : F) (hd : s' = s → d ≠ 0) (Z : Finset (F × F))
    (hZ : ∀ σ ∈ Z, R.Trs s σ = d + R.Trs s' σ) : #Z ≤ 2 ^ R.mm * Fintype.card F := by
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  by_cases hs : s' = s
  · rw [eq_empty_of_forall_notMem (s := Z) fun σ hσ => hd hs (by
      have := hZ σ hσ; rw [hs] at this; linear_combination -this)]
    simp
  refine le_trans (card_le_card ?_) (two_challenge R.mm d
    (fun j => (∑ i, R.γ j i * (s' i - s i)) ^ 2 ^ (j : ℕ))
    (fun j => (∑ i, R.γ (R.mm + 1 + j) i * (s' i - s i)) ^ 2 ^ (R.mm + 1 + j)) ?_)
  · intro σ hσ
    have e := hZ σ hσ
    simp only [mem_filter, mem_univ, true_and, mul_sub, sum_sub_distrib, sub_pow_expChar_pow, sub_mul]
    simp only [Trs, mul_pow, mul_comm (σ.1 ^ _), mul_comm (σ.2 ^ _)] at e
    linear_combination -e
  · by_contra hn
    push Not at hn
    apply hs
    exact sub_eq_zero.mp (moore_even R.mm hR.card R.β hR.β R.γ hR.γ (s' - s)
      (fun j => pow_eq_zero_iff (by positivity) |>.mp (congrFun hn.1 j))
      (fun j => pow_eq_zero_iff (by positivity) |>.mp (congrFun hn.2 j)))

noncomputable def Gam (W : Cube k0 → Pos → F) (ρ : F) : F :=
  ∑ l : Fin R.Ln, (ρ ^ 2 ^ (R.nb + R.h)) ^ (l + 1 : ℕ) *
    mle (kpt (R.nb + R.h) ρ) (R.err W l)
def rpt (ρ : F) : Pt F R.X := papp R.r0 (kpt (R.nb + R.h) ρ)
def LiveRho (W : Cube k0 → Pos → F) (ρ : F) : Prop :=
  (∀ i, ∑ x, eqw (R.rpt ρ) x * (R.bt' R.MA W i x * R.bt' R.MB W i x + R.bt' R.MC W i x) + R.Gam W ρ = 0)
    ∧ R.Lin W

theorem rho_roots (hR : R.Good) (W) (hW : ¬ R.Valid W) (Z : Finset F) (hZ : ∀ ρ ∈ Z, R.LiveRho W ρ) :
    #Z ≤ (R.Ln + 1) * 2 ^ (R.nb + R.h) := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨ρ0, h0⟩
  · simp
  let t : Fin (R.n + 2) → Fin (R.Ln + 1) → Cube (R.nb + R.h) → F := fun i => Fin.cons
    (fun c => ∑ w1, eqw R.r0 w1 * (R.bc R.MA W i w1 (lo c) (hi c) * R.bc R.MB W i w1 (lo c) (hi c)
      + R.bc R.MC W i w1 (lo c) (hi c)))
    (R.err W)
  have hb : ∀ M : R.BM, (∀ i a b y, IsBit (M i a b y)) → ∀ i a b c, IsBit (R.bc M W i a b c) :=
    fun M hM i a b c => IsBit.sum fun y => (hM _ _ _ _).mul (by
      unfold z; split_ifs; exacts [hR.bits _ _, .inl rfl])
  have : ∃ i, ¬ ∀ l x, t i l x = 0 := by
    by_contra hn
    push Not at hn
    refine hW ⟨fun i w1 w2 blk => ?_, fun l x => ?_, (hZ ρ0 h0).2⟩
    · obtain ⟨c, rfl, rfl⟩ := exists_split w2 blk
      have := hR.r0 _ (fun w => ((hb _ hR.MA i w _ _).mul (hb _ hR.MB i w _ _)).add (hb _ hR.MC i w _ _))
        (hn i 0 c) w1
      linear_combination this - R.bc R.MC W i w1 (lo c) (hi c) * (two0 (F := F))
    · exact hn 0 l.succ x
  obtain ⟨i, hi'⟩ := this
  apply kron_roots _ _ (t i) hi' Z
  intro ρ hρ
  rw [← (hZ ρ hρ).1 i, Fin.sum_univ_succ]
  congr 1
  have := mle_split (R.rpt ρ) (fun w1 c => R.bc R.MA W i w1 (lo c) (hi c) * R.bc R.MB W i w1 (lo c) (hi c)
      + R.bc R.MC W i w1 (lo c) (hi c))
  refine Eq.trans ?_ this.symm
  rw [rpt, plo_papp, phi_papp, sum_comm]
  simp only [t, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, mle, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem lin_of_ltab (W) (h : ∀ j x, R.ltab W j x = 0) : R.Lin W := by
  have ne : ∀ k, Nonempty (Cube k) := fun k => by
    induction k with
    | zero => exact ⟨()⟩
    | succ k ih => exact ⟨(true, ih.some)⟩
  constructor
  · intro l c
    obtain ⟨x, -, rfl⟩ := exists_split (ne (R.a2 + R.a1)).some c
    exact h l.succ x
  · intro j
    obtain ⟨w, rfl, -⟩ := exists_split j (ne R.a2).some
    obtain ⟨x, rfl, -⟩ := exists_split w (ne (R.nb + R.h)).some
    have : W (R.pub (lo (lo x))).1 (R.pub (lo (lo x))).2 + R.xx (lo (lo x)) = 0 := h 0 x
    linear_combination this - R.xx (lo (lo x)) * (two0 (F := F))

theorem mle_Phi (W ρ zz) : mle (R.rpt ρ) (fun x => ∑ l : Fin (R.Ln + 1), (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ) *
      (R.tab R.MA R.Ma zz W l x * R.tab R.MB R.Mb zz W l x + R.tab R.MC R.Mc zz W l x))
    = ∑ x, eqw (R.rpt ρ) x * ((∑ i, lag R.node i zz * R.bt' R.MA W i x) * (∑ i, lag R.node i zz * R.bt' R.MB W i x)
      + ∑ i, lag R.node i zz * R.bt' R.MC W i x) + R.Gam W ρ := by
  have e : R.Gam W ρ = ∑ l : Fin R.Ln, (ρ ^ 2 ^ (R.nb + R.h)) ^ (l + 1 : ℕ) * mle (R.rpt ρ)
      fun c => ip W (R.Ma l (lo c) (hi c)) * ip W (R.Mb l (lo c) (hi c)) + ip W (R.Mc l (lo c) (hi c)) :=
    sum_congr rfl fun l _ => by
      rw [mle_split (R.rpt ρ) fun w c => ip W (R.Ma l w c) * ip W (R.Mb l w c) + ip W (R.Mc l w c), rpt,
        plo_papp, phi_papp, sum_comm]
      simp only [mle, err, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [mle, mul_sum _ _ ((ρ ^ 2 ^ (R.nb + R.h)) ^ _)]
  rw [sum_comm (s := (univ : Finset (Fin R.Ln))), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ, mul_add, mul_sum]
  simp only [tab, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Rel
#print axioms Rel.rho_roots
#print axioms Rel.sigma_roots
end LeafProofGame
