import LayeredCircuitFormat

/-! The six circuit layers with which the sumcheck proves calls of Keccak-f, and the core lemma back_segment_rounds.  Rw = the 320 rows of chi; L = theta, rho, pi
(any invertible F2-linear map); rc = round constants (any). -/
open Finset Module
namespace SampledLists.BuiltInstances
open MaskedFront

/-- a gadget on one row: 11 slots, np left operands -/
structure Gd where
  np : ℕ
  fl : Fin np → Fin 11
  rt : Fin np → Fin 11 → List (Fin 11)
  ln : Fin 11 → List (Fin 11)
def Gd.ev (g : Gd) (a : Fin 11 → Z2) (o : Fin 11) : Z2 :=
  ∑ p, a (g.fl p) * ((g.rt p o).map a).sum + ((g.ln o).map a).sum
/-- chi; left operands a1, a3, a0 -/
def gF : Gd := ⟨3, ![1, 3, 0], ![![[2], [], [], [], [0], [], [], [], [], [], []],
  ![[], [2], [4], [], [], [], [], [], [], [], []], ![[], [], [], [4], [], [], [], [], [], [], []]],
  ![[0, 2], [1, 3], [2, 4], [3, 0], [4, 1], [], [], [], [], [], []]⟩
/-- (Q, r, s); left operands b0, b1, b2 -/
def g1 : Gd := ⟨3, ![0, 1, 2], ![![[1], [2, 4], [1], [4], [1, 4], [], [2], [], [], [], [1]],
  ![[2], [], [], [2], [], [3], [], [], [2], [], []], ![[3], [3], [3], [], [3], [], [], [], [], [], [3]]],
  ![[0, 1, 2, 3, 4], [0, 1, 3], [1, 2, 3, 4], [0, 2, 3], [1, 3, 4], [1, 3], [], [3], [2], [0], [1, 3, 4]]⟩
/-- s r_i + Q_i; left operand s -/
def g2 : Gd := ⟨1, ![10], ![![[5], [6], [7], [8], [9], [], [], [], [], [], []]],
  ![[0], [1], [2], [3], [4], [], [], [], [], [], []]⟩
def pad5 (a : Fin 5 → Z2) (k : Fin 11) : Z2 := if h : k.1 < 5 then a ⟨k, h⟩ else 0
def c5 (i : Fin 5) : Fin 11 := i.castLE (by omega)
lemma gad : (∀ a i, gF.ev (pad5 a) (c5 i) = chi a i) ∧ ∀ a i, g2.ev (g1.ev (pad5 a)) (c5 i) = chiInv a i := by
  decide +kernel

variable {Rw Zz : Type} [Fintype Rw] [DecidableEq Rw] [Fintype Zz] [DecidableEq Zz]
abbrev Sta (Rw : Type) := Rw × Fin 5 → Z2
/-- segments 0,1,2 run forward from In, w1, w2; 3,4 back from w1, w2; Zz = z bits -/
abbrev GK (Rw Zz : Type) := (Fin 5 × Rw × Fin 11) ⊕ Zz
def st (s : Fin 5) : (GK Rw Zz → Z2) →ₗ[Z2] Sta Rw := LinearMap.funLeft _ _ fun q => .inl (s, q.1, c5 q.2)
def padL (r : Rw) (k : Fin 11) : Dual Z2 (Sta Rw) := if h : k.1 < 5 then .proj (r, ⟨k, h⟩) else 0
lemma padL_eq (r : Rw) (a : Sta Rw) : (fun k => padL r k a) = pad5 fun i => a (r, i) := by
  funext k; unfold padL pad5; split_ifs <;> rfl
lemma padL_c5 (r : Rw) (i) (a : Sta Rw) : padL r (c5 i) a = a (r, i) := by
  simp [padL, c5]

variable (L : Sta Rw ≃ₗ[Z2] Sta Rw) (rc : ℕ → Sta Rw)
def chiS (a : Sta Rw) : Sta Rw := fun q => chi (fun i => a (q.1, i)) q.2
def chiI (a : Sta Rw) : Sta Rw := fun q => chiInv (fun i => a (q.1, i)) q.2
def rnd (k : ℕ) (a : Sta Rw) : Sta Rw := chiS (L a) + rc k
/-- rounds k, .., k+n-1 -/
def rnds (k : ℕ) : ℕ → Sta Rw → Sta Rw
  | 0, a => a
  | n + 1, a => rnd L rc (k + n) (rnds k n a)
lemma rnd_iff (k) (a b : Sta Rw) : a = L.symm (chiI (b + rc k)) ↔ b = rnd L rc k a := by
  have h1 : ∀ a : Sta Rw, chiI (chiS a) = a := fun a => funext fun q => congrFun (chi_inv_bij.1 fun i => a (q.1, i)) q.2
  have h2 : ∀ a : Sta Rw, chiS (chiI a) = a := fun a => funext fun q => congrFun (chi_inv_bij.2 fun i => a (q.1, i)) q.2
  have h3 : ∀ a : Sta Rw, a + rc k + rc k = a := fun a => funext fun q => CharTwo.add_cancel_right _ _
  constructor <;> rintro rfl <;> simp [rnd, h1, h2, h3]

def gd (i : ℕ) (s : Fin 5) : Gd := if s.1 < 3 then gF else if i % 2 = 0 then g1 else g2
/-- operand k of row r -/
def opd (i : ℕ) (s : Fin 5) (r : Rw) (k : Fin 11) : Dual Z2 (GK Rw Zz → Z2) :=
  if s.1 < 3 then padL r k ∘ₗ L.toLinearMap ∘ₗ st s else if i = 0 then padL r k ∘ₗ st s
  else if i % 2 = 0 then padL r k ∘ₗ L.symm.toLinearMap ∘ₗ st s else .proj (.inl (s, r, k))
def cst (i : ℕ) (s : Fin 5) : Sta Rw :=
  if s.1 < 3 then rc (9 * s + i) else if i = 1 ∨ i = 3 then L (rc (9 * (s - 3) + 7 - i / 2)) else 0
abbrev PK (Rw : Type) (i : ℕ) := Σ s : Fin 5, Rw × Fin (gd i s).np
/-- n_d = 4,800 (d = i+1 odd), 3,520 (even) -/
lemma PK_card (h : Fintype.card Rw = 320) (i : ℕ) : Fintype.card (PK Rw i) = if i % 2 = 0 then 4800 else 3520 := by
  split_ifs with c <;> simp [Fin.sum_univ_five, gd, c, h, gF, g1, g2]
lemma PK_place (h : Fintype.card Rw = 320) (i : ℕ) : Nonempty (PK Rw i ⊕ Fin 320 ↪ Cube 10 × Fin 5) :=
  Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, PK_card h]; split_ifs <;> simp)
def kec (i h n : ℕ) (pl : PK Rw i ↪ Cube h × Fin n) : Gt (GK Rw Zz) where
  P := PK Rw i
  fin := inferInstance
  lf p := opd L i p.1 p.2.1 ((gd i p.1).fl p.2.2)
  rt p := Sum.elim (fun g => if p.1 = g.1 ∧ p.2.1 = g.2.1 then
    (((gd i p.1).rt p.2.2 g.2.2).map (opd L i p.1 p.2.1)).sum else 0) 0
  ln := Sum.elim (fun g => (((gd i g.1).ln g.2.2).map (opd L i g.1 g.2.1)).sum) 0
  cs := Sum.elim (fun g => padL g.2.1 g.2.2 (cst L rc i g.1)) 0
  h := h
  n := n
  pl := pl
  inj := pl.injective
lemma lsum {V : Type} [AddCommGroup V] [Module Z2 V] (f : Fin 11 → Dual Z2 V) (b : V) :
    ∀ l : List (Fin 11), (l.map f).sum b = (l.map fun k => f k b).sum
  | [] => rfl
  | _ :: l => by simp [lsum f b l]
lemma kec_ev {i h n pl} (b : GK Rw Zz → Z2) (s r o) : (kec L rc i h n pl).ev 1 b (.inl (s, r, o)) =
    (gd i s).ev (fun k => opd L i s r k b) o + padL r o (cst L rc i s) := by
  show (∑ p : PK Rw i, _) + _ + _ = _
  simp only [kec, Sum.elim_inl, Pi.one_apply, one_mul, Gd.ev, lsum]
  congr 2
  rw [Fintype.sum_sigma, sum_eq_single s (fun s' _ e => by simp [e]) (by simp), Fintype.sum_prod_type,
    sum_eq_single r (fun r' _ e => by simp [e]) (by simp)]
  simp [lsum]

variable {h n : ℕ → ℕ} {pl : ∀ i, PK Rw i ↪ Cube (h i) × Fin (n i)} {w : ℕ → GK Rw Zz → Z2}
  (hw : ∀ i, w (i + 1) = (kec L rc i _ _ (pl i)).ev 1 (w i))
include hw
lemma fwd {s : Fin 5} (hs : s.1 < 3) : ∀ i, st s (w i) = rnds L rc (9 * s) i (st s (w 0))
  | 0 => rfl
  | i + 1 => by
    rw [rnds, ← fwd hs i, hw]
    funext q
    refine (kec_ev L rc _ _ _ _).trans ?_
    simp only [gd, opd, cst, hs, ite_true, LinearMap.comp_apply, padL_eq, gad.1, padL_c5]
    rfl
lemma bwd {s : Fin 5} (hs : ¬ s.1 < 3) {i : ℕ} (hi : i % 2 = 0) : st s (w (i + 2)) =
    chiI (if i = 0 then st s (w i) else L.symm (st s (w i))) + cst L rc (i + 1) s := by
  rw [hw]
  funext q
  refine (kec_ev L rc _ _ _ _).trans ?_
  have e1 : ¬ (i + 1) % 2 = 0 := by omega
  have e2 : cst L rc i s = 0 := by rw [cst, ite_eq_right hs, ite_eq_right (by omega)]
  simp only [padL_c5, Pi.add_apply]
  congr 1
  simp only [gd, opd, hs, e1, ite_false, Nat.succ_ne_zero, LinearMap.proj_apply, hw i, kec_ev, e2, map_zero,
    add_zero, hi, ite_true]
  split_ifs <;> simp only [LinearMap.comp_apply, padL_eq] <;> exact gad.2 _ _

/-- **Core lemma.**  The back segments start from w1 + rc 8, w2 + rc 17 (constants of V in row(c)). -/
theorem back_segment_rounds (h3 : st 3 (w 0) = st 1 (w 0) + rc 8) (h4 : st 4 (w 0) = st 2 (w 0) + rc 17) :
    ((st 0 (w 6) = L.symm (st 3 (w 6)) ∧ st 1 (w 6) = L.symm (st 4 (w 6))) ↔
      st 1 (w 0) = rnds L rc 0 9 (st 0 (w 0)) ∧ st 2 (w 0) = rnds L rc 0 18 (st 0 (w 0))) ∧
    (st 2 (w 0) = rnds L rc 0 18 (st 0 (w 0)) → st 2 (w 6) = rnds L rc 0 24 (st 0 (w 0))) := by
  refine ⟨?_, fun e => by rw [fwd L rc hw (by decide), e]; rfl⟩
  have k : ∀ (s : Fin 5) (a b : Sta Rw), ¬ s.1 < 3 → st s (w 0) = b + rc (9 * (s - 3) + 8) →
      (a = L.symm (st s (w 6)) ↔ b = rnds L rc (9 * (s - 3) + 6) 3 a) := fun s a b hs e => by
    rw [bwd L rc hw hs (i := 4) rfl, bwd L rc hw hs (i := 2) rfl, bwd L rc hw hs (i := 0) rfl, e]
    simp only [cst, hs, ite_false, ite_true, map_add, Nat.reduceAdd, Nat.reduceEqDiff, or_false, or_true,
      OfNat.ofNat_ne_zero, L.symm_apply_apply, add_zero, zero_add, true_or]
    rw [rnd_iff, eq_comm, rnd_iff, eq_comm, rnd_iff]
    rfl
  rw [k 3 _ _ (by decide) h3, k 4 _ _ (by decide) h4, fwd L rc hw (s := 0) (by decide) 6,
    fwd L rc hw (s := 1) (by decide) 6]
  refine and_congr_right fun e => ?_
  rw [e]; rfl
omit hw

/-- junction bit q of junction j -/
def jun (j : Bool) (q : Rw × Fin 5) : Dual Z2 (GK Rw Zz → Z2) :=
  .proj q ∘ₗ (st (if j then 1 else 0) - L.symm.toLinearMap ∘ₗ st (if j then 4 else 3))

/-- Rel's junction clause at a live call, for a circuit with these layers and any numbering ix of the
3,200 junction bits -/
theorem circ_kec {K Wr Tm I : Type} [Field K] [Algebra Z2 K] {l : ℕ} (C : Circ K (GK Rw Zz) Wr Tm I l 5)
    (hΓ : ∀ i, C.Γ i = kec L rc i _ _ (pl i)) (ix : Cube C.f → I → Option (Bool × Rw × Fin 5))
    (hix : ∀ a, ∃ j i, ix j i = some a) (hj : ∀ j i, C.je j i = (ix j i).elim 0 fun a => jun L a.1 a.2)
    (b : Cube l → GK Rw Zz → Z2) (c) (hc : C.live c = 1)
    (h3 : st 3 (b c) = st 1 (b c) + rc 8) (h4 : st 4 (b c) = st 2 (b c) + rc 17) :
    (∀ j i, C.je j i (C.bw b 6 c) = 0) ↔ st 1 (b c) = rnds L rc 0 9 (st 0 (b c)) ∧
      st 2 (b c) = rnds L rc 0 18 (st 0 (b c)) ∧ st 2 (C.bw b 6 c) = rnds L rc 0 24 (st 0 (b c)) := by
  obtain ⟨a1, a2⟩ := back_segment_rounds L rc (w := fun i => C.bw b i c) (fun i => by rw [← hΓ, ← hc]; rfl) h3 h4
  refine Iff.trans ?_ (a1.trans ⟨fun e => ⟨e.1, e.2, a2 e.2⟩, fun e => ⟨e.1, e.2.1⟩⟩)
  have : (∀ j i, C.je j i (C.bw b 6 c) = 0) ↔ ∀ j q, jun L j q (C.bw b 6 c) = 0 := ⟨fun e j q => by
    obtain ⟨j', i, z⟩ := hix (j, q)
    simpa [hj, z] using e j' i, fun e j i => by rw [hj]; cases ix j i <;> simp [e]⟩
  rw [this, Bool.forall_bool]
  simp [jun, sub_eq_zero, funext_iff]
end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.circ_kec
#print axioms SampledLists.BuiltInstances.PK_place
