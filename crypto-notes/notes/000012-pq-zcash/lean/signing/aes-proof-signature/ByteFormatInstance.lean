import Aes256TableLayout
import ProverVerifierJoin
import Causality
/-! ONE instance for all theorems: fields, points, layout and gate numbering of the byte format. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL fcl xin linInv pack16 wL frob unpack wd

section rep
variable {T U : Type} [Fintype U] (Wc : Set U) (sy : T → U → LL) (ψ : LL ≃+* LL) (n : ℕ)
def RepS (f : T → LL) : Prop := ∃ c : Form LL U, c.1 ∈ supp Wc ∧ ∀ t, evF (sy t) ψ n c = f t
variable {Wc sy ψ n}
lemma RepS.add {f g} (hf : RepS Wc sy ψ n f) (hg : RepS Wc sy ψ n g) : RepS Wc sy ψ n fun t => f t + g t :=
  let ⟨a, sa, ha⟩ := hf; let ⟨b, sb, hb⟩ := hg; ⟨a + b, add_mem sa sb, fun t => by rw [map_add, ha, hb]⟩
lemma RepS.mul (c) {f} (hf : RepS Wc sy ψ n f) : RepS Wc sy ψ n fun t => c * f t :=
  let ⟨a, sa, ha⟩ := hf; ⟨c • a, Submodule.smul_mem _ c sa, fun t => by rw [map_smul, ha, smul_eq_mul]⟩
lemma RepS.const (c) : RepS Wc sy ψ n fun _ => c := ⟨(0, c), zero_mem _, fun t => by simp [evF]⟩
lemma RepS.sum {ι} (s : Finset ι) {f : ι → T → LL} (h : ∀ i ∈ s, RepS Wc sy ψ n (f i)) :
    RepS Wc sy ψ n fun t => ∑ i ∈ s, f i t := by
  choose! c hc using h
  exact ⟨∑ i ∈ s, c i, by rw [Prod.fst_sum]; exact sum_mem fun i hi => (hc i hi).1,
    fun t => by rw [map_sum]; exact sum_congr rfl fun i hi => (hc i hi).2 t⟩
lemma RepS.atom (u i) (hu : u ∈ Wc) (hi : i < 2 ^ n) : RepS Wc sy ψ n fun t => (ψ ^ i) (sy t u) := by
  classical
  refine ⟨(fun u' i' => if u' = u then if i' = i then 1 else 0 else 0, 0), fun u' h => ?_, fun t => ?_⟩
  · exact funext fun _ => if_neg fun e : u' = u => h (e ▸ hu)
  · simp [evF, linL, lin, hi]
lemma RepS.ite (p : Prop) [Decidable p] {f} (hf : RepS Wc sy ψ n f) : RepS Wc sy ψ n fun t => if p then f t else 0 := by
  split_ifs; exacts [hf, .const 0]

lemma reps (wo : T → ℕ → K) (cl : ℕ → U) (hc : ∀ W, cl W ∈ Wc) (hw : ∀ t W, sy t (cl W) = algebraMap K LL (wo t W))
    (v : T → ℕ → B) (hv : ∀ t u, v t u = unpack (wo t (u / 8)) ⟨u % 8, by omega⟩) (q : ℕ → B) :
    (∀ u, RepS Wc sy (frob ^ 2 ^ 3) 3 fun t => eL (xin q (v t) u)) ∧
    (∀ u, RepS Wc sy frob 6 fun t => eL (linInv (v t u) ^ 128) + wL * eL (linInv (v t u) ^ 2)) ∧
    (∀ u, RepS Wc sy frob 6 fun t => eL (xin q (v t) u ^ 128) + wL * eL (linInv (v t u))) ∧
    RepS Wc sy (frob ^ 2 ^ 3) 3 fun t => pack16 (fcl q (v t)) := by
  have w : ∀ t u i, eL (v t u) ^ 2 ^ i = ∑ k ∈ range 8,
      algebraMap K LL (wd (duN ⟨u % 8, by omega⟩)) ^ 2 ^ (8 * k + i) * sy t (cl (u / 8)) ^ 2 ^ (8 * k + i) := fun t u i => by
    simp only [eL, RingHom.comp_apply, hv, hw, unpack_tr, tr3, ← map_mul, ← map_sum, ← map_pow]
    rw [sum_pow_char_pow]
    simp only [mul_pow, pow_add, pow_mul _ (2 ^ _)]
  have hi : ∀ f, Aff f → ∀ i, RepS Wc sy frob 6 fun t => eL (f (v t) ^ 2 ^ i) := by
    intro f hf i
    induction hf with
    | const c => exact .const _
    | wire u =>
      have : ∀ b : AesBytes.B, b ^ 2 ^ i = b ^ 2 ^ (i % 8) := fun b => by
        conv_lhs => rw [← Nat.div_add_mod i 8, pow_add, pow_mul, pow8]
      simp only [this, map_pow, w]
      refine .sum _ fun k hk => .mul _ ?_
      simp only [← frob_pow]
      exact .atom _ _ (hc _) (by have := mem_range.1 hk; omega)
    | add _ _ a b => simp only [add_pow_char_pow, map_add]; exact a.add b
    | mul c _ a => simp only [mul_pow, map_mul]; exact a.mul _
  have lo : ∀ f, Aff f → RepS Wc sy (frob ^ 2 ^ 3) 3 fun t => eL (f (v t)) := by
    intro f hf
    induction hf with
    | const c => exact .const _
    | wire u =>
      have := fun t => w t u 0
      simp only [pow_zero, pow_one, add_zero] at this
      simp only [this]
      refine .sum _ fun k hk => .mul _ ?_
      have := RepS.atom (sy := sy) (ψ := frob ^ 2 ^ 3) (n := 3) _ k (hc (u / 8)) (mem_range.1 hk)
      simpa only [← pow_mul, frob_pow, show 2 ^ 3 = 8 from rfl] using this
    | add _ _ a b => simp only [map_add]; exact a.add b
    | mul c _ a => simp only [map_mul]; exact a.mul _
  have li : ∀ u i, RepS Wc sy frob 6 fun t => eL (linInv (v t u) ^ 2 ^ i) := fun u i => by
    simp only [linInv, sum_pow_char_pow, mul_pow, map_sum, map_mul, ← pow_mul, ← pow_add]
    exact .sum _ fun j _ => .mul _ (hi _ (.wire u) _)
  have hB := fun u => (li u 7).add ((li u 1).mul wL)
  have hC := fun u => (hi _ (aff_xin q u) 7).add ((li u 0).mul wL)
  simp only [pow_zero, pow_one, show 2 ^ 7 = 128 from rfl] at hB hC
  refine ⟨fun u => lo _ (aff_xin q u), hB, hC, ?_⟩
  simp only [pack16_eq]
  have r1 := RepS.sum univ fun (j : Fin 8) _ => (lo _ (aff_fcl q j)).mul (algebraMap K LL (θ ^ j.1))
  have r2 := RepS.sum univ fun (j : Fin 8) _ => (lo _ (aff_fcl q (8 + j))).mul (algebraMap K LL (θ ^ j.1))
  exact r1.add (r2.mul _)
end rep

def num {n : ℕ} (b : Cube n) : ℕ := ∑ i, (b i).toNat * 2 ^ i.1
lemma ix_onto : ∀ u < 480, 128 * num (fun i : Fin 2 => (u / 128).testBit i) +
    4 * num (fun i : Fin 5 => (u / 4).testBit i) + u % 4 = u := by decide +kernel
def cellS (W : ℕ) : Fin 14 × Cube 3 := (⟨6 + W % 62 / 8, by omega⟩, bits (W % 62 % 8))
lemma cellS_ok (W) : wireCell (cellS W) := by
  have : ∀ W < 62, wireCell (cellS W) := by decide +kernel
  have h := this (W % 62) (by omega)
  simpa only [cellS, Nat.mod_mod] using h
def nx {l : ℕ} : Fin l ⊕ Cube 3 → ℕ := Sum.elim (fun i => i) fun j => l + (j 0).toNat + 2 * (j 1).toNat + 4 * (j 2).toNat
lemma dual_ex {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι] (N : ι → V)
    (hN : LinearIndependent K N) (j : ι) : ∃ f : V →ₗ[K] K, ∀ i, f (N i) = if i = j then 1 else 0 := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Module.Basis.span hN).coord j)
  refine ⟨f, fun i => ?_⟩
  have := LinearMap.congr_fun hf (Module.Basis.span hN i)
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  simpa using this
lemma c3 : ∀ j : Cube 3, (j 0).toNat + 2 * (j 1).toNat + 4 * (j 2).toNat < 8 ∧ ∀ j' : Cube 3,
    (j 0).toNat + 2 * (j 1).toNat + 4 * (j 2).toNat = (j' 0).toNat + 2 * (j' 1).toNat + 4 * (j' 2).toNat → j = j' := by
  decide +kernel
lemma nx_lt {l : ℕ} : ∀ x : Fin l ⊕ Cube 3, nx x < l + 8 := by
  rintro (i | j)
  · show i.1 < _; omega
  · have := (c3 j).1; simp only [nx, Sum.elim_inr]; omega
lemma nx_inj {l : ℕ} : Function.Injective fun x : Fin l ⊕ Cube 3 => (⟨nx x, nx_lt x⟩ : Fin (l + 8)) := by
  rintro (i | j) (i' | j') h <;> simp only [nx, Fin.mk.injEq, Sum.elim_inl, Sum.elim_inr] at h
  · rw [Fin.ext h]
  · omega
  · omega
  · rw [(c3 j).2 j' (by omega)]
lemma fun_coeff {K : Type} [Field K] (f : K[X] →ₗ[K] K) (p : K[X]) (d) (h : p.natDegree ≤ d) :
    ∑ i ∈ range (d + 1), f (monomial i 1) * p.coeff i = f p := by
  refine Eq.trans ?_ (congrArg f (as_sum_range' p _ (Nat.lt_succ_of_le h)).symm)
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  have : monomial i (p.coeff i) = p.coeff i • monomial i (1 : K) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, f.map_smul, smul_eq_mul, mul_comm]
lemma cf_ex {K : Type} [Field K] (l : ℕ) (Nb : ℕ → K[X]) (hb : ∀ i, (Nb i).degree = i) : ∃ cf : Cube 3 → ℕ → K,
    ∀ (x : Fin l ⊕ Cube 3) j, (Nb (nx x)).natDegree ≤ 8 + l - 1 ∧
      ∑ i ∈ range (8 + l - 1 + 1), cf j i * (Nb (nx x)).coeff i = if x = .inr j then 1 else 0 := by
  have hN := (basis_ok (fun i : Fin (l + 8) => Nb i) fun i => hb i).1.comp _ nx_inj
  choose f hf using fun j : Cube 3 => dual_ex _ hN (Sum.inr j)
  refine ⟨fun j i => f j (monomial i 1), fun x j => ?_⟩
  have d : (Nb (nx x)).natDegree ≤ 8 + l - 1 := by rw [natDegree_eq_of_degree_eq_some (hb _)]; have := nx_lt x; omega
  exact ⟨d, (fun_coeff _ _ _ d).trans (hf j x)⟩

section gen
variable {S L P ι X Rw Y Dd Sp : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L]
  [Fintype Rw] [DecidableEq Rw] [Fintype Y] [Fintype Dd] [DecidableEq Dd] {n κ a m q n1 n2 : ℕ}
def syG (pubv : Y → Cube κ → L) (t : Rw ⊕ Bool × Dd → Cube κ → S) (u : Rows Rw Y Dd × Cube κ) : L :=
  Sum.elim (Sum.elim (fun r j => algebraMap S L (t (.inl r) j)) pubv) (fun bi j => algebraMap S L (t (.inr bi) j)) u.1 u.2
lemma sy_top (z : Lay S L ι X Rw Y Dd Sp κ a m q n1 n2) (T) : z.sy T = syG z.pubv (z.top T) := by
  funext ⟨w, j⟩; rcases w with (w | w) | w <;> rfl
lemma tr_sym (z : Lay S L ι X Rw Y Dd Sp κ a m q (n1 + 1) n2) (e : Fin n ≃ Rw ⊕ Bool × Dd) (x : P → S) (d)
    (cf : Cube κ → ℕ → S) (F ψ k f) :
    evF ((z.toPub e x d fun j i => algebraMap S L (cf j i)).sym F) ψ k (re (Lay.σ e) f) =
      evF (syG z.pubv fun w j => ∑ i ∈ range (d + 1), cf j i * (F (e.symm w)).coeff i) ψ k f := by
  refine congrArg (· + f.2) ?_
  show lin _ _ _ (f.1 ∘ Lay.σ e) = lin _ _ _ f.1
  rw [lin, lin, Fintype.sum_prod_type, Fintype.sum_prod_type, Lay.sum_rows, Fintype.sum_sum_type, ← e.sum_comp]
  refine congrArg₂ _ (sum_congr rfl fun w _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_) rfl
  refine congrArg (fun s => _ * (ψ ^ i) s) ?_
  obtain ⟨w, rfl⟩ := e.symm.surjective w
  rw [e.apply_symm_apply]
  have : (z.toPub e x d fun j i => algebraMap S L (cf j i)).sym F (.inl (e.symm w), j) =
      algebraMap S L (∑ i ∈ range (d + 1), cf j i * (F (e.symm w)).coeff i) := by
    simp only [Pub.sym, Pub.rd, Sum.elim_inl, coeff_map, map_sum, map_mul]; rfl
  rw [this]; rcases w with w | w <;> rfl
lemma pub_congr [Fintype ι] [DecidableEq ι] [Fintype X] {η l : ℕ} (z z' : Lay S L ι X Rw Y Dd Sp κ a m q (n1 + 1) n2)
    (h1 : z.hp = z'.hp) (h2 : z.φ = z'.φ) (h3 : z.Wb = z'.Wb) (h4 : z.γ = z'.γ) (h5 : z.pubv = z'.pubv) (h6 : z.A = z'.A)
    (h7 : z.B = z'.B) (h8 : z.C = z'.C) (h9 : z.Lin = z'.Lin) (h10 : z.kq = z'.kq) (h11 : z.kz = z'.kz) (h12 : z.ka = z'.ka)
    (h13 : z.k1 = z'.k1) (h14 : z.k2 = z'.k2) :
    (∀ (e : Fin n ≃ _) (x : P → S) d cf, z.toPub e x d cf = z'.toPub e x d cf) ∧
    ∀ (k : Coins S L P X Rw Dd κ a m (n1 + 1) n2 η l) x N j0, z.topV k j0 = z'.topV k j0 ∧ z.colM k x N j0 = z'.colM k x N j0 := by
  cases z; cases z'
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
end gen

lemma wire_S (key : ℕ → B) (f) (u) (hu : u < 496) :
    unpack (tblS (fun r j => pack fun i => wires key (64 * (r.1 - 6) + 8 * num j + i)) f (cellS (u / 8)).1 (cellS (u / 8)).2)
      ⟨u % 8, by omega⟩ = wires key u := by
  have h' := cellS_ok (u / 8)
  have n : ¬ ∃ x, loc x = cellS (u / 8) := fun ⟨x, e⟩ => loc_off.1 x (e ▸ h')
  have up : ∀ b, unpack (pack b) = b := by unfold unpack; exact (Equiv.ofBijective _ pack_bij).symm_apply_apply
  rw [tblS, Function.extend_apply' _ _ _ n, dif_neg (fun h => by have := h'.1; omega), up]
  have : ∀ i < 8, num (bits i) = i := by decide +kernel
  refine congrArg (wires key) ?_
  simp only [cellS, this _ (Nat.mod_lt _ (by norm_num))]; omega
lemma sat_S (key : ℕ → B) (f) : Sat (pk key) fun u =>
    unpack (tblS (fun r j => pack fun i => wires key (64 * (r.1 - 6) + 8 * num j + i)) f (cellS (u / 8)).1 (cellS (u / 8)).2)
      ⟨u % 8, by omega⟩ := key_sat key _ (wire_S key f)
lemma gate_e (x v : B) (h : v + β 0x63 = sb x) :
    eL x * (eL (linInv v ^ 128) + wL * eL (linInv v ^ 2)) = eL (x ^ 128) + wL * eL (linInv v) := by
  unfold eL wL; exact (gate_L x v).2 h

/-- Add a constant to a form. -/
noncomputable def shiftF {U : Type} (f : Form LL U) (c : LL) : Form LL U := (f.1, f.2 + c)
lemma evF_shift {U : Type} [Fintype U] (v : U → LL) (ψ n f c) : evF v ψ n (shiftF f c) = evF v ψ n f + c := (add_assoc _ _ _).symm
def gateNo (t : Cube 2) (b : Cube 5) (h : Fin 4) : ℕ := 128 * num t + 4 * num b + h
/-- The constants of the scheme: forms that read wire cells only, and the functionals that read symbols off a row. -/
structure Coefs where
  A : Cube 2 → Cube 5 → Fin 4 → Form LL (Rows (Fin 14) Empty (Fin 2) × Cube 3)
  B : Cube 2 → Cube 5 → Fin 4 → Form LL (Rows (Fin 14) Empty (Fin 2) × Cube 3)
  C : Cube 2 → Cube 5 → Fin 4 → Form LL (Rows (Fin 14) Empty (Fin 2) × Cube 3)
  Lin : Form LL (Rows (Fin 14) Empty (Fin 2) × Cube 3)
  sA : ∀ t b h, (A t b h).1 ∈ supp (WcS Empty)
  sB : ∀ t b h, (B t b h).1 ∈ supp (WcS Empty)
  sC : ∀ t b h, (C t b h).1 ∈ supp (WcS Empty)
  sL : Lin.1 ∈ supp (WcS Empty)
  cf : Cube 3 → ℕ → K
namespace Coefs
variable (c : Coefs)
/-- The prover's layout for the statement q and the wire words wv: q changes only the constants of the forms. -/
noncomputable def lay (q : ℕ → AesBytes.B) (wv : Fin 14 → Cube 3 → K) :
    Lay K LL (Fin 4) Unit (Fin 14) Empty (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 :=
  layS wv 0
    (fun t b h => shiftF (c.A t b h) (if gateNo t b h < 480 then eL (xin q 0 (gateNo t b h) + xin 0 0 (gateNo t b h)) else 0))
    c.B
    (fun t b h => shiftF (c.C t b h) (if gateNo t b h < 480 then eL ((xin q 0 (gateNo t b h) + xin 0 0 (gateNo t b h)) ^ 128) else 0))
    (fun _ => shiftF c.Lin (pack16 (fcl q 0))) c.sA c.sB c.sC fun _ => c.sL
/-- The verifier's data for the statement q, with rows numbered by e. -/
noncomputable def pub (N l : ℕ) (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) (q : ℕ → AesBytes.B) :
    Pub K LL (Fin N) (Fin 4) Unit Empty 18 3 2 5 3 :=
  (c.lay q 0).toPub (n1 := 2) e (fun p : Fin N => om be 12 p) (8 + l - 1) fun j i => algebraMap K LL (c.cf j i)
def ly (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) : Layout (Fin 4) 18 3 2 5 :=
  ⟨c.cf, fun W => (e.symm (.inl (cellS W).1), (cellS W).2), gateNo, fun u hu =>
    ⟨fun i => (u / 128).testBit i, fun i => (u / 4).testBit i, ⟨u % 4, by omega⟩, ix_onto u hu⟩⟩
/-- The verifier's data, and what it derives from the messages, do not depend on the wires. -/
theorem no_wires (N l : ℕ) (e q wv) :
    (c.lay q wv).toPub (n1 := 2) e (fun p : Fin N => om be 12 p) (8 + l - 1) (fun j i => algebraMap K LL (c.cf j i)) = c.pub N l e q ∧
    ∀ (k : Coins K LL (Fin N) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 l) x Nb j0,
      (c.lay q wv).topV (n1 := 2) k j0 = (c.lay q 0).topV (n1 := 2) k j0 ∧
      (c.lay q wv).colM (n1 := 2) k x Nb j0 = (c.lay q 0).colM (n1 := 2) k x Nb j0 := by
  have := pub_congr (n := 18) (n1 := 2) (P := Fin N) (η := 5) (l := l) (c.lay q wv) (c.lay q 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨this.1 _ _ _ _, this.2⟩
end Coefs
/-- The wire words of a key. -/
noncomputable def packed (key : ℕ → B) (r : Fin 14) (j : Cube 3) : K := pack fun i => wires key (64 * (r.1 - 6) + 8 * num j + i)

attribute [local irreducible] evF tblS pack om
/-- There are constants, fixed before the statement, such that (a) cf reads coordinates in the basis Nb, as join assumes,
(b) for every statement the verifier's forms meet Compiles, and (c) for every key the relation holds on every tape. -/
theorem one_instance (l : ℕ) (Nb : ℕ → K[X]) (hb : ∀ i, (Nb i).degree = i) : ∃ c : Coefs,
    (∀ (x : Fin l ⊕ Cube 3) j, (Nb (nx x)).natDegree ≤ 8 + l - 1 ∧
      ∑ i ∈ range (8 + l - 1 + 1), c.cf j i * (Nb (nx x)).coeff i = if x = .inr j then 1 else 0) ∧
    (∀ N e q, Compiles (c.pub N l e q) (c.ly e) q) ∧
    ∀ key T, let z := c.lay (pk key) (packed key)
      (∀ t b h, z.ew (z.sy T) (z.A t b h) * z.ev (z.sy T) (z.B t b h) = z.ev (z.sy T) (z.C t b h)) ∧
      ∀ x, z.ew (z.sy T) (z.Lin x) = 0 := by
  obtain ⟨cf, hcf⟩ := cf_ex l Nb hb
  obtain ⟨rA, rB, rC, Li, sL, hL⟩ := reps (Wc := WcS Empty) (sy := syG (Rw := Fin 14) (Dd := Fin 2) (S := K) 0)
    (fun t W => t (.inl (cellS W).1) (cellS W).2)
    (fun W => (.inl (.inl (cellS W).1), (cellS W).2)) cellS_ok (fun _ _ => rfl) _ (fun _ _ => rfl) 0
  choose A sA hA using fun t b h => (rA (gateNo t b h)).ite (gateNo t b h < 480)
  choose B' sB hB using fun t b h => (rB (gateNo t b h)).ite (gateNo t b h < 480)
  choose C sC hC using fun t b h => (rC (gateNo t b h)).ite (gateNo t b h < 480)
  let c : Coefs := ⟨A, B', C, Li, sA, sB, sC, sL, cf⟩
  let v : (Fin 14 ⊕ Bool × Fin 2 → Cube 3 → K) → ℕ → B := fun t u =>
    unpack (t (.inl (cellS (u / 8)).1) (cellS (u / 8)).2) ⟨u % 8, by omega⟩
  have a : ∀ q wv t b h w, evF (syG 0 w) (frob ^ 2 ^ 3) 3 ((c.lay q wv).A t b h) =
      if gateNo t b h < 480 then eL (xin q (v w) (gateNo t b h)) else 0 := fun q wv t b h w => by
    refine (evF_shift _ _ _ _ _).trans ?_
    rw [hA]; split_ifs
    · rw [← map_add]; exact congrArg eL (sep_xin _ q _).symm
    · exact add_zero _
  have g : ∀ q wv t b h w, evF (syG 0 w) frob 6 ((c.lay q wv).C t b h) = if gateNo t b h < 480 then
      eL (xin q (v w) (gateNo t b h) ^ 128) + wL * eL (linInv (v w (gateNo t b h))) else 0 := fun q wv t b h w => by
    refine (evF_shift _ _ _ _ _).trans ?_
    rw [hC]; split_ifs
    · rw [add_right_comm, ← map_add, show 128 = 2 ^ 7 from rfl, ← add_pow_char_pow]
      exact congrArg (fun y => eL (y ^ 2 ^ 7) + _) (sep_xin _ q _).symm
    · exact add_zero _
  have li : ∀ q wv w, evF (syG 0 w) (frob ^ 2 ^ 3) 3 ((c.lay q wv).Lin ()) = pack16 (fcl q (v w)) := fun q wv w =>
    (evF_shift _ _ _ _ _).trans (by rw [hL, ← pack16_fcl])
  have pw : (frob ^ 2 ^ 2) ^ 2 = frob ^ 2 ^ 3 := by rw [← pow_mul]; rfl
  refine ⟨c, hcf, fun N e q => ?_, fun key T => ?_⟩
  · have tr := tr_sym (n1 := 2) (c.lay q 0) e (fun p : Fin N => om be 12 p) (8 + l - 1) cf
    exact ⟨fun t b h F => (tr F ((frob ^ 2 ^ 2) ^ 2) 3 _).trans (pw ▸ a q 0 t b h _),
      fun t b h F => (tr F frob 6 _).trans (hB t b h _), fun t b h F => (tr F frob 6 _).trans (g q 0 t b h _),
      fun F => (tr F ((frob ^ 2 ^ 2) ^ 2) 3 _).trans (pw ▸ li q 0 _)⟩
  intro z
  have sat := sat_S key T.1
  rw [sy_top]
  refine ⟨fun t b h => ?_, fun _ => (li _ _ _).trans ((pack16_zero _).2 sat.2)⟩
  refine (congrArg₂ (· * ·) (a _ _ t b h _) (hB t b h _)).trans (Eq.trans ?_ (g _ _ t b h _).symm)
  split_ifs with hu
  · exact gate_e _ _ (sat.1 _ hu)
  · simp

/-- The basis of the byte format has deg N_i = i. -/
noncomputable def Wp : ℕ → K[X]
  | 0 => X
  | b + 1 => Wp b ^ 2 + Wp b
noncomputable def Nc : ℕ → ℕ → ℕ → K[X]
  | 0, _, _ => 1
  | k + 1, b, i => (if i % 2 = 1 then Wp b else 1) * Nc k (b + 1) (i / 2)
lemma Wp_deg : ∀ b, (Wp b).degree = (2 ^ b : ℕ)
  | 0 => by simp [Wp]
  | b + 1 => by
    have h : (Wp b ^ 2).degree = (2 ^ (b + 1) : ℕ) := by rw [degree_pow, Wp_deg b, pow_succ']; norm_cast
    rw [Wp, degree_add_eq_left_of_degree_lt, h]
    rw [h, Wp_deg b]; exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
lemma Nc_deg : ∀ k b i, i < 2 ^ k → (Nc k b i).degree = (2 ^ b * i : ℕ)
  | 0, _, i, h => by obtain rfl : i = 0 := by omega
                     simp [Nc]
  | k + 1, b, i, h => by
    rw [Nc, degree_mul, Nc_deg k _ _ (by omega)]
    have e := Nat.div_add_mod i 2
    split_ifs with c
    · rw [Wp_deg]; norm_cast; rw [c] at e; rw [pow_succ]; conv_rhs => rw [← e]
      ring
    · rw [degree_one, zero_add, pow_succ, mul_assoc, show 2 * (i / 2) = i by omega]
theorem cantor_deg (i : ℕ) : (Nc i 0 i).degree = i := by simpa using Nc_deg i 0 i Nat.lt_two_pow_self
end AesProofSig
#print axioms AesProofSig.one_instance
#print axioms AesProofSig.Coefs.no_wires
#print axioms AesProofSig.cantor_deg
