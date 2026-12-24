import AdaptiveUniformity
import CantorPoints
import PolynomialBasis
/-! The table layout of the AES-256 instance meets the hypotheses of sim. Front rows 0..5 are the pad rows,
6..13 the wire rows (rows 8..15 of the byte format), except that the last pad takes cells 6 and 7 of row 13. -/
open Finset Polynomial
namespace AesProofSig

def bits (n : ℕ) : Cube 3 := fun i => n.testBit i
/-- Cell of word d of pad n; pads in the order a_0..3, p_0..5, ze_0..12. -/
def loc (x : Fin 23 × Fin 2) : Fin 14 × Cube 3 :=
  if x.1.1 < 7 then (⟨x.2, by omega⟩, bits (x.1 + 1)) else if x.1.1 < 14 then (⟨2 + x.2, by omega⟩, bits (x.1 - 6))
  else if x.1.1 < 22 then (⟨4 + x.2, by omega⟩, bits (x.1 - 14)) else (13, bits (6 + x.2))
lemma loc_inj : Function.Injective loc := by decide +kernel
def wireCell (c : Fin 14 × Cube 3) : Prop := 6 ≤ c.1.1 ∧ c ≠ (13, bits 6) ∧ c ≠ (13, bits 7)
instance : DecidablePred wireCell := fun c => by unfold wireCell; infer_instance
example : (univ.filter wireCell).card = 62 := by decide +kernel
lemma loc_off : (∀ x, ¬ wireCell (loc x)) ∧ ∀ x (i : Fin 4), loc x ≠ (i.castLE (by omega), bits 0) := by decide +kernel
def ia (t : Cube 2) : Fin 23 := ⟨(t 0).toNat + 2 * (t 1).toNat, by have := (t 0).toNat_le; have := (t 1).toNat_le; omega⟩
def padval (ζ : (Fin 3 → LL) × (Fin 5 → LL × LL)) (a : Cube 2 → LL) (o : (Fin 3 → LL) × (Fin 3 → LL)) : Fin 23 → LL :=
  ![a ![false, false], a ![true, false], a ![false, true], a ![true, true], o.1 0, o.1 1, o.1 2, o.2 0, o.2 1, o.2 2,
    ζ.1 0, ζ.1 1, ζ.1 2, (ζ.2 0).1, (ζ.2 0).2, (ζ.2 1).1, (ζ.2 1).2, (ζ.2 2).1, (ζ.2 2).2, (ζ.2 3).1, (ζ.2 3).2,
    (ζ.2 4).1, (ζ.2 4).2]
noncomputable def WL : Module.Basis (Fin 2) K LL := (AdjoinRoot.powerBasis fL_irr.ne_zero).basis.reindex (finCongr fL_deg)
noncomputable def tblS (wv : Fin 14 → Cube 3 → K) (f : Front LL (Fin 4 → K) 2 5 3 3 3) (r : Fin 14) (j : Cube 3) : K :=
  Function.extend loc (fun x => WL.repr (padval f.1.1.2 f.1.2 f.2 x.1) x.2)
    (fun c => if h : c.1.1 < 4 ∧ c.2 = bits 0 then f.1.1.1 ⟨c.1, h.1⟩ else wv c.1 c.2) (r, j)
noncomputable def kS (n : Fin 23) (r : Fin 14) (j : Cube 3) : LL := ∑ d, if loc (n, d) = (r, j) then WL d else 0
lemma readS (wv f n) : ip (kS n) (fun r j => algebraMap K LL (tblS wv f r j)) = padval f.1.1.2 f.1.2 f.2 n := by
  rw [ip, ← Fintype.sum_prod_type']
  simp only [kS, sum_mul]
  rw [sum_comm]
  simp only [Prod.mk.eta, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, tblS, loc_inj.extend_apply]
  conv_rhs => rw [← WL.sum_repr (padval _ _ _ n)]
  simp only [Algebra.smul_def, mul_comm]

variable {Y : Type} [Fintype Y]
def WcS (Y : Type) : Set (Rows (Fin 14) Y (Fin 2) × Cube 3) :=
  {u | Sum.elim (Sum.elim (fun r => wireCell (r, u.2)) fun _ => True) (fun _ => False) u.1}
/-- The AES-256 instance as a layout, for any wire words wv and any forms that read wire and public cells only. -/
noncomputable def layS (wv : Fin 14 → Cube 3 → K) (pubv : Y → Cube 3 → LL)
    (A B C : Cube 2 → Cube 5 → Fin 4 → Form LL (Rows (Fin 14) Y (Fin 2) × Cube 3))
    (Lin : Unit → Form LL (Rows (Fin 14) Y (Fin 2) × Cube 3))
    (sA : ∀ t b h, (A t b h).1 ∈ supp (WcS Y)) (sB : ∀ t b h, (B t b h).1 ∈ supp (WcS Y))
    (sC : ∀ t b h, (C t b h).1 ∈ supp (WcS Y)) (sL : ∀ x, (Lin x).1 ∈ supp (WcS Y)) :
    Lay K LL (Fin 4) Unit (Fin 14) Y (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 where
  hp j := algebraMap K LL (om be 12 j)
  φ := frob
  Wb := WL
  γ i := algebraMap K LL (be i)
  pubv := pubv
  A := A
  B := B
  C := C
  Lin := Lin
  kq i := kS ⟨10 + i, by omega⟩
  kz i := (kS ⟨13 + 2 * i, by omega⟩, kS ⟨14 + 2 * i, by omega⟩)
  ka t := kS (ia t)
  k1 s := kS ⟨4 + s, by omega⟩
  k2 s := kS ⟨7 + s, by omega⟩
  tbl := tblS wv
  Wc := WcS Y
  hγ i := (_root_.map_ne_zero _).2 (be_ne i (by omega))
  Wc_front _ _ := id
  Wc_fixed r j h f f' := by
    have h' : wireCell (r, j) := h
    have n : ¬ ∃ x, loc x = (r, j) := fun ⟨x, e⟩ => loc_off.1 x (e ▸ h')
    have : ¬ r.1 < 4 := by have := h'.1; simp only at this; omega
    simp only [tblS, Function.extend_apply' _ _ _ n, this, false_and, dite_false]
  sA := sA
  sB := sB
  sC := sC
  sL := sL
  rq f i := by rw [readS]; fin_cases i <;> rfl
  rz1 f i := by rw [readS]; fin_cases i <;> rfl
  rz2 f i := by rw [readS]; fin_cases i <;> rfl
  ra f t := by
    rw [readS, show t = ![t 0, t 1] by funext i; fin_cases i <;> rfl]
    cases t 0 <;> cases t 1 <;> rfl
  r1 f i := by rw [readS]; fin_cases i <;> rfl
  r2 f i := by rw [readS]; fin_cases i <;> rfl

/-- UNIFORMITY for the AES-256 instance: concrete fields, points, layout; any basis with deg N_i = i; coins with all
rho nonzero. Sent bytes are uniform; rows 0..3 of an unopened column keep 256 bits. -/
theorem sim_S (N l : ℕ) (hN : N ≤ 4096) (wv pubv A B C Lin sA sB sC sL) (Nb : ℕ → K[X]) (hb : ∀ i, (Nb i).degree = i)
    (coins : Sent K LL (Fin 14) (Fin 2) 3 2 5 3 3 3 5 l (fun _ => true) → Coins K LL (Fin N) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 l)
    (h0 : ∀ v i, (coins v).ρ i ≠ 0) (run) :
    let z := layS (Y := Y) wv pubv A B C Lin sA sB sC sL
    let N' := fun j : Cube 3 => Nb (l + (j 0).toNat + 2 * (j 1).toNat + 4 * (j 2).toNat)
    (∀ T, z.sent (coins (run T)) (fun p => om be 12 p) (fun i => Nb i) N' (fun _ => true) T = run T) →
    Unif run ∧ ∀ v p, (∀ i, (coins v).J i ≠ p) → ∀ c : Fin 4 → K,
      pr (fun T => run T = v ∧ (fun r => (z.row (fun i => Nb i) N' T (r.castLE (by omega))).eval (om be 12 p)) = c) ≤
        1 / Fintype.card (Sent K LL (Fin 14) (Fin 2) 3 2 5 3 3 3 5 l fun _ => true) / 2 ^ 256 := by
  intro z N' fix
  have b := basis_ok (fun i : Fin l => Nb i) fun i => hb i
  have := z.sim (fun p : Fin N => om be 12 p) (points_inj N hN) _ b.1 b.2 N' (fun _ => true) (bits 0) (hb l)
    (fun i => i.castLE (by omega)) (fun f i => ?_) (fun s s' ζ a o i j hj => ?_) coins
    (fun v => eqv_top _ (h0 v)) run fix
  · rwa [card_K, Fintype.card_fin, Nat.cast_pow, ← pow_mul, Nat.cast_ofNat] at this
  · have n : ¬ ∃ x, loc x = (i.castLE (by omega), bits 0) := fun ⟨x, e⟩ => loc_off.2 x i e
    show tblS _ _ _ _ = _
    rw [tblS, Function.extend_apply' _ _ _ n, dif_pos ⟨i.2, rfl⟩]; rfl
  · show tblS _ _ _ _ = tblS _ _ _ _
    by_cases n : ∃ x, loc x = (i.castLE (by omega), j)
    · obtain ⟨x, e⟩ := n
      rw [tblS, tblS, ← e, loc_inj.extend_apply, loc_inj.extend_apply]
    · rw [tblS, tblS, Function.extend_apply' _ _ _ n, Function.extend_apply' _ _ _ n, dif_neg fun h => hj h.2,
        dif_neg fun h => hj h.2]
end AesProofSig
#print axioms AesProofSig.sim_S
