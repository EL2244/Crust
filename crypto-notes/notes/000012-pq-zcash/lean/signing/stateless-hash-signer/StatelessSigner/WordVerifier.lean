import StatelessSigner.ParameterSet
import LedgerRules.SigBytesAddress
/-! The ledger's verifier on words is Vf of the generic scheme. -/
open Finset BigOperators
namespace HashSigs.WordVerifier
open TowerField Leaf CompiledCircuits ChainSigSet LedgerRules.ChainCircuits
irreducible_def upto (n : ℕ) : List K := (List.range' 0 n).map n64
def fb (D : Dg) : List Bool := [D.b, D.c, D.d].flatMap bitsOf
noncomputable def par : Par K (L K) Dg (L K) where
  L := 12
  a := 8
  k := 23
  v := 64
  w := 3
  d := 71
  sp := 59
  hs := ConcreteParams.hs
  tr := lo
  dig := lo
  digit := digit
  win y := sumOk 71 y && win 71 y 0 0 64
  search := upto (2 ^ 24)
  idx D := ofBits (bitsOf D.a)
  lf D i := ofBits (((fb D).drop (8 * i)).take 8)
  L_pos := by omega
  d_pos := by omega
  digit_le := digit3
  digit_inj y y' h := by
    refine Prod.ext (BitVec.eq_of_getLsbD_eq fun i m => ?_) (BitVec.eq_of_getLsbD_eq fun i m => ?_) <;>
    · have := h i m; unfold ChainSigSet.digit at this; revert this
      cases y.1.getLsbD i <;> cases y.2.getLsbD i <;> cases y'.1.getLsbD i <;> cases y'.2.getLsbD i <;> decide
  win_sum y h := by
    simp only [sumOk, Bool.and_eq_true, beq_iff_eq, sum_digit] at h; exact h.1
  idx_lt D := (bits_lt _).trans_le (by simp only [bitsOf, List.length_map, List.length_range]; decide +kernel)
  lf_lt D i := (bits_lt _).trans_le (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
def set (id : Dg) : ChainSigSet.Set := ⟨71, 8, 23, [4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], id⟩
theorem set_std (c ctx) : ChainSigSet.Set.of c ctx ChainSigSet.std = set (ChainSigSet.Set.of c ctx ChainSigSet.std).id := rfl
def aw (s l r : ℕ) : K := n64 (ConcreteParams.ad s l r)
/-- The words after P and id, on 64-bit words. -/
def enc : Addr K → List K → List K
  | .chain l α i p, x => n64 α :: aw 1 l p :: x ++ [.twoPow 64 i]
  | .leaf0 l α, x => n64 α :: aw 2 l 0 :: x
  | .node l 0 α, x => n64 α :: aw 2 l 1 :: x
  | .node l (j + 1) β, x => n64 β :: aw 3 l (j + 1) :: x
  | .dg l α γ, x => n64 α :: aw 4 l 0 :: x ++ [γ]
  | .fnode I i 0 J, x => n64 I :: aw 5 0 (512 * i + J) :: x
  | .fnode I i (j + 1) β, x => n64 I :: aw 6 (j + 1) (512 * i + β) :: x
  | .fkey I, x => n64 I :: aw 7 0 0 :: x
def lays (σ : Raw K (L K)) : ℕ → List (Lay K)
  | 0 => []
  | l + 1 => ⟨σ.ctr l, (List.range 64).map (σ.xs l), (List.range' 0 (ConcreteParams.hs l)).map (σ.path l)⟩ :: lays σ l
def tre (σ : Raw K (L K)) (i n : ℕ) : List (L K × List (L K)) :=
  (List.range' i n).map fun i => (σ.fs i, (List.range' 0 8).map (σ.fp i))
def sig (p r : Dg) (σ : Raw K (L K)) : Sig K := ⟨p, r, tre σ 0 23, lays σ 12⟩

variable {c : Cf} {k : Dg}
theorem n0 (b) : (kL c).n 0 b = n64 (ofBits b) := by simp [kL]
theorem ad_aw {t l r} (a : t < 16) (b : l < 1024) (d : r < 2 ^ 50) : ad (kL c) t l r = aw t l r := by
  apply BitVec.eq_of_toNat_eq
  rw [ad_nat a b d, aw, n64, BitVec.toNat_ofNat, ConcreteParams.ad]; omega
theorem adx_aw {t l i e} (a : t < 16) (b : l < 1024) (d : i < 2 ^ 40) (h : List.length e ≤ 9) :
    (kL c).x (ad (kL c) t l (512 * i)) ((kL c).n 14 e) = aw t l (512 * i + ofBits e) := by
  apply BitVec.eq_of_toNat_eq
  have := adx_nat (c := c) a b d h
  rw [aw, n64, BitVec.toNat_ofNat, ConcreteParams.ad]
  refine this.1.trans ?_; omega
theorem bits_cons (b bs) : ofBits (b :: bs) = 2 * ofBits bs + b.toNat := rfl
theorem bits_drop (n) : ∀ bs : List Bool, ofBits (bs.drop n) = ofBits bs / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro (_ | ⟨b, bs⟩)
    · simp [ofBits]
    · rw [List.drop_succ_cons, ih, bits_cons, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1; have := b.toNat_le; omega
theorem lays_length (σ l) : (lays σ l).length = l := by induction l <;> simp [lays, *]
attribute [local irreducible] kh ad sumOk
/-- h is BLAKE3 after the first block, at addresses in range. -/
def IsH (c : Cf) (k : Dg) (h : Addr K → List (L K) → Dg) : Prop :=
  ∀ T M, par.ok T → h T M = kh (kL c) k (enc T (flat M))
variable {h : Addr K → List (L K) → Dg} (hh : IsH c k h)
theorem climb_eq (adr : ℕ → List Bool → L K) (a : ℕ → ℕ → Addr K) (path x o) (N B : ℕ)
    (ha : ∀ j < N, ∀ b M, ofBits b = x / 2 ^ (j + 1) → b.length ≤ B →
      h (a (j + 1) (x / 2 ^ (j + 1))) M = kh (kL c) k (flat (adr (j + 1) b :: M))) (n : ℕ) :
    ∀ j bs, j + n ≤ N → n ≤ bs.length → bs.length ≤ B → ofBits bs = x / 2 ^ j →
      climb (kL c) k adr j (par.climb h a path x o j) bs ((List.range' j n).map path) =
        par.climb h a path x o (j + n) := by
  induction n with
  | zero => intro j bs _ _ _ _; cases bs <;> rfl
  | succ n ih =>
    rintro j (_ | ⟨b, bs⟩) h1 h2 h3 h4
    · simp at h2
    simp only [List.length_cons] at h2 h3
    have e : ofBits bs = x / 2 ^ (j + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← h4, bits_cons]; have := b.toNat_le; omega
    rw [List.range'_succ, List.map_cons, climb_step, show j + (n + 1) = j + 1 + n by omega,
      ← ih (j + 1) bs (by omega) (by omega) (by omega) e]
    congr 1
    rw [Par.climb, ha j (by omega) bs _ e (by omega), ← h4, bits_cons, nodeI, Par.pair]
    cases b <;> simp [par, Nat.add_mod]
include hh
theorem step_eq {l bs i p} (h1 : l < 12) (h2 : List.length bs = par.cum (l + 1)) (h3 : i < 64) (h4 : p < 3) (z) :
    step (kL c) k l bs (p == 1) (p == 2) (.twoPow 64 i) z = lo (h (.chain l (ofBits bs) i p) [z]) := by
  rw [hh (.chain l _ i p) _ ⟨h1, h2 ▸ bits_lt bs, h3, h4⟩, ChainSigSet.step, th, n0,
    show ad (kL c) 1 l 0 = ad (kL c) 1 l (512 * 0) from rfl, adx_aw (by omega) (by omega) (by omega) (by simp)]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> rfl
theorem run_eq {l bs i} (h1 : l < 12) (h2 : List.length bs = par.cum (l + 1)) (h3 : i < 64) (p) (h4 : p ≤ 3) (z) :
    ChainSigSet.run (step (kL c) k l bs · · (.twoPow 64 i)) p z = par.walk h l (ofBits bs) i p z := by
  induction p generalizing z with
  | zero => rfl
  | succ p ih => rw [ChainSigSet.run, ih (by omega), step_eq hh h1 h2 h3 h4]; rfl
theorem msg_eq {l bs} (h1 : l < 12) (h2 : List.length bs = par.cum (l + 1)) (o γ) :
    msg (kL c) k l bs o γ = lo (h (.dg l (ofBits bs) γ) [lo o]) := by
  rw [hh (.dg l _ γ) _ ⟨h1, h2 ▸ bits_lt bs⟩, msg, th, n0, ad_aw (by omega) (by omega) (by omega)]; rfl
theorem two_eq {l bs} (h1 : l < 12) (h2 : List.length bs = par.cum (l + 1)) (e) :
    kh (kL c) k (two (kL c) k l bs e) =
      h (.node l 0 (ofBits bs)) (lo (h (.leaf0 l (ofBits bs)) (e.take 59)) :: e.drop 59) := by
  rw [hh (.node ..) _ ⟨h1, Nat.zero_le _, by have := bits_lt bs; rwa [h2, Par.cum_succ] at this⟩,
    hh (.leaf0 l _) _ ⟨h1, h2 ▸ bits_lt bs⟩, two, leafI, leafI, th, n0,
    ad_aw (by omega) (by omega) (by omega), ad_aw (by omega) (by omega) (by omega)]; rfl
theorem node_eq {l j b} (h1 : l < 12) (h2 : j < par.hs l) (h3 : ofBits b < 2 ^ (par.cum l + (par.hs l - (j + 1)))) (M) :
    h (.node l (j + 1) (ofBits b)) M = kh (kL c) k (flat (adW c l (j + 1) b :: M)) := by
  have : par.hs l ≤ 6 := by show ConcreteParams.hs l ≤ 6; unfold ConcreteParams.hs; split_ifs <;> omega
  rw [hh (.node l (j + 1) _) _ ⟨h1, h2, h3⟩, adW, n0, ad_aw (by omega) (by omega) (by omega)]; rfl
theorem fnode_eq {ib i j b} (h1 : List.length ib = 64) (h2 : i < 23) (h3 : j < 8) (h4 : List.length b ≤ 8)
    (h5 : ofBits b < 2 ^ (8 - (j + 1))) (M) :
    h (.fnode (ofBits ib) i (j + 1) (ofBits b)) M = kh (kL c) k (flat (adF c ib i (j + 1) b :: M)) := by
  rw [hh (.fnode (ofBits ib) i (j + 1) _) _ ⟨by have := bits_lt ib; rwa [h1] at this, h2, h3, h5⟩, adF, n0]
  rw [show ad (kL c) _ _ (512 * i) ^^^ (kL c).n 14 b = _ from adx_aw (by omega) (by omega) (by omega) (by omega)]; rfl
theorem fleaf_eq {ib i b} (h1 : List.length ib = 64) (h2 : i < 23) (h3 : List.length b ≤ 8) (x) :
    h (.fnode (ofBits ib) i 0 (ofBits b)) [x] = kh (kL c) k (secI c ib i b x) := by
  rw [hh (.fnode (ofBits ib) i 0 _) _ ⟨by have := bits_lt ib; rwa [h1] at this, h2, Nat.zero_le _,
    (bits_lt b).trans_le (Nat.pow_le_pow_right (by omega) h3)⟩, secI, n0]
  rw [show ad (kL c) _ _ (512 * i) ^^^ (kL c).n 14 b = _ from adx_aw (by omega) (by omega) (by omega) (by omega)]; rfl
theorem fkey_eq {ib} (h1 : List.length ib = 64) (M) : h (.fkey (ofBits ib)) M = kh (kL c) k (keyI c ib M) := by
  rw [hh (.fkey _) _ (by have := bits_lt ib; rwa [h1] at this), keyI, n0]; rfl
omit hh in
theorem zip_range {α β} (f : ℕ → α) (g : α × ℕ → β) (n) :
    ((List.range n).map f).zipIdx.map g = (List.range n).map fun i => g (f i, i) := by
  apply List.ext_getElem <;> simp
theorem walk_eq (σ ak) (l) : l ≤ 12 → ∀ bs o, List.length bs = par.cum l →
    (ChainSigSet.walk c k 71 (lays σ l) bs o = some ak ↔ par.up h σ ak l (ofBits bs) o) := by
  induction l with
  | zero => intro _ bs o _; simp [lays, ChainSigSet.walk, Par.up]
  | succ l ih =>
    intro h1 bs o h2
    have h3 := h2; rw [Par.cum_succ] at h3
    have hy : msg (kL c) k l bs o (σ.ctr l) = par.yv h σ l (ofBits bs) o := msg_eq hh h1 h2 _ _
    have he : ends (step (kL c) k l bs) (par.yv h σ l (ofBits bs) o) ((List.range 64).map (σ.xs l)) =
        par.endsV h σ l (ofBits bs) o := by
      rw [ends, zip_range]
      exact List.map_congr_left fun i hi => run_eq hh h1 h2 (List.mem_range.1 hi) _ (digit3 _ _) _
    have hu : up (kL c) k l bs (par.endsV h σ l (ofBits bs) o) ((List.range' 0 (ConcreteParams.hs l)).map (σ.path l)) =
        par.layer h σ l (ofBits bs) o := by
      rw [up, two_eq hh h1 h2, Par.layer, ← Nat.zero_add (par.hs l)]
      refine climb_eq (adW c l) (.node l) (σ.path l) (ofBits bs) _ (par.hs l) bs.length ?_ (par.hs l) 0 bs
        (by omega) (by omega) le_rfl (by simp)
      intro j hj b M e _
      rw [← e]; refine node_eq hh h1 hj ?_ M
      rw [e]; exact Par.div_pow_lt (h3 ▸ bits_lt bs) hj
    simp only [lays, ChainSigSet.walk, lays_length, hy, he, hu, List.length_map, List.length_range', Par.up]
    rw [← bits_drop, ← ih (by omega) _ _ (by rw [List.length_drop]; omega)]
    have : sumOk 71 (par.yv h σ l (ofBits bs) o) = true ↔ par.inD (par.yv h σ l (ofBits bs) o) := by
      unfold sumOk; rw [beq_iff_eq, sum_digit]; rfl
    split_ifs with hs
    · simp only [this.1 hs, true_and]; rfl
    · simp [this.not.1 hs]
omit hh in
theorem fb_len (D) : (fb D).length = 192 := by simp [fb, bitsOf]
omit hh in
theorem ib_len (D : Dg) : (bitsOf D.a).length = 64 := by simp [bitsOf]
theorem trees_eq (σ D) (n) : ∀ i, i + n = 23 →
    trees (kL c) k 8 ((kL c).n 0 (bitsOf D.a)) i ((fb D).drop (8 * i)) (tre σ i n) =
      (List.range' i n).map fun i =>
        par.tr (par.climb h (.fnode (par.idx D) i) (σ.fp i) (par.lf D i) (par.fleafO h σ D i) par.a) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i hi
    have hl : (((fb D).drop (8 * i)).take 8).length = 8 := by simp [fb_len]; omega
    rw [tre, List.range'_succ (s := i), List.map_cons, List.map_cons, trees, List.drop_drop, ← ih (i + 1) (by omega)]
    congr 2
    have := climb_eq (c := c) (k := k) (h := h) (adF c (bitsOf D.a) i) (.fnode (par.idx D) i) (σ.fp i) (par.lf D i)
      (par.fleafO h σ D i) 8 8 ?_ 8 0 _ le_rfl hl.ge hl.le (Nat.div_one _).symm
    · refine Eq.trans ?_ this
      congr 1
      exact (fleaf_eq hh (ib_len D) (by omega) hl.le _).symm
    · intro j hj b M e hb
      rw [← e]; refine fnode_eq hh (ib_len D) (by omega) hj hb ?_ M
      rw [e]; simpa using Par.div_pow_lt (c := 0) (n := 8) (par.lf_lt D i) hj
omit hh in
theorem draw_eq (id D) : draw (set id) D = (bitsOf D.a, fb D) :=
  Prod.ext (List.take_of_length_le (ib_len D).le) rfl
omit hh in
theorem shape_sig (id p r σ) : (sig p r σ).shape (set id) = true := by
  simp [Sig.shape, sig, set, tre, lays, ConcreteParams.hs, List.range']
omit hh in
theorem verify_iff {id p} (hh : IsH c (key (kL c) (set id) p) h) (ak m r σ) :
    verify c (set id) ak m (sig p r σ) = true ↔
      par.vfD h σ ak (digest (kL c) (key (kL c) (set id) p) ak m r) := by
  simp only [verify, shape_sig, Bool.true_and, beq_iff_eq, draw_eq]
  refine (walk_eq hh σ ak 12 le_rfl _ _ ((ib_len _).trans (by decide +kernel))).trans (iff_of_eq ?_)
  unfold Par.vfD; congr 1
  refine Eq.trans ?_ (fkey_eq hh (ib_len _) _).symm
  rw [Par.froots, List.range_eq_range']
  exact congrArg (fun x => kh (kL c) _ (keyI c _ x)) (trees_eq hh σ _ 23 0 rfl)
end HashSigs.WordVerifier
