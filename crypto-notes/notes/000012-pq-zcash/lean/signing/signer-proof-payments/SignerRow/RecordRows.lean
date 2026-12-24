import SignerRow.Unforgeability
import RowVerifier.DumpDecode
import SignerRow.NativeRidingVerifier
/-! The rows of the record files as row formats: a record is an accepted line on the attacker's calls; on the good event it decodes, from all calls, to (ask, al) under u, and ask is no shut key that never signed the label. -/
set_option maxRecDepth 4000
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle TowerProofs.SlotPrograms LedgerRules.ChainCircuits List Classical
attribute [local irreducible] TowerProofs.SqueezeOracle.fK fD instFintypeQ
attribute [-instance] TowerProofs.BlakeCipher.finK
variable (c : Par) (net : UInt64) (chw : W4) (m : ℕ)
/-- the file with G records and the joint's key J -/
abbrev Par.at (f : ℕ × List K) : Par := { c with G := f.1, JK := f.2 }
/-- row x.2 of file x.1; past the file's rows: the native verifier -/
noncomputable def fmB (x : (ℕ × List K) × ℕ) : Fm c.RowOut (ℕ → K) := ⟨(c.at x.1).ln x.2, fun u => let R := eQ.row (c.at x.1) x.2 u; if x.2 < x.1.1 then R.V else R.VN, (dg · 0), (c.at x.1).wit, Opens net chw m⟩
def askB (y : ℕ → K) : Dg × Dg := (encW (lane y 0 m), encW (lane y 0 (m + 8)))
variable (φ : ℕ → (ℕ × List K) × ℕ) (G : ℕ)
/-- a record on (l, u): an accepted line of one of the G formats on the calls D0; y = what the calls D decode under its cap -/
def RecU (D0 D : Finset Ent) (l u : W4) (y : ℕ → K) : Prop := ∃ g < G, ∃ e z, let R := fmB c net chw m (φ g); let x := Ln.stm (R.rs e z); R.Acc D0 e z ∧ l = decW (dg x 0) ∧ u = decW (dg x 4) ∧ y = R.dec D e z
variable {c net chw m φ G}
theorem RecU.good {ι Rq lab a U L D0 D l u y} (g : Good (ι := ι) (Rq := Rq) (fmB c net chw m ∘ φ) G lab (fun _ => askB m) a U L D0 D) : RecU c net chw m φ G D0 D l u y →
    u = hashT net chw 202 [lane y 32 m, hashT net chw 201 [lane y 0 m, lane y 0 (m + 8)]] ∧ Unf lab a U L (encW l) (askB m y) := by
  rintro ⟨j, s, e, z, b, rfl, rfl, rfl⟩; exact g.2 j s e z b
theorem ex_fin {K Q M C S} [Field K] (P : PC K Q M C S) {T T' : Tab S} (h : ∀ (x : Fin P.n) c, P.key c → (T x = some c ↔ T' x = some c)) (o) : P.ex [T] o = P.ex [T'] o := by
  unfold PC.ex; congr 1; funext f; unfold PC.Fit; congr 3; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact exists_congr fun c => and_congr_left fun a => h x c a.1.1
attribute [local irreducible] Nat.descFactorial Nat.factorial Fr.wit PC.ex Prog.ok Prog.checkB in
theorem fmB_ok (o : c.ok = true) (h : c.P.checkB m (tagCv net chw 201) (tagCv net chw 202) = true) {x} (y : (c.at x.1).lay = true) : (fmB c net chw m x).OK (1 / 2 ^ (128 + c.s.x)) where
  safe u T := by
    have o' : (c.at x.1).ok = true := by unfold Par.ok at o ⊢; exact o
    refine iteInduction (motive := fun p => IOP.Safe _ (fun T a => Opens net chw m u ((c.at x.1).wit u T a)) p [T]) (fun _ => row_safe o' y h ..) fun _ => ?_
    exact (Row.soundN (eQ.row_ok card_Q o' y x.2 u) T).mono le_rfl fun _ _ _ H => rel (d := dg u 4) h (fun i l => by interval_cases i <;> rfl) H
  key u T T' a k := by
    have b := (Par.el o).1.2
    have s : ∀ i < 2 ^ 32, ∀ l ≤ 8, Shp (rt i l) := fun i n l => by
      induction l with
      | zero => exact fun _ => .col n
      | succ l ih => exact fun v => .node (kd_tg ⟨by omega, by omega, (Nat.div_le_self ..).trans_lt n⟩) (ih (by omega))
    refine congrArg (Fr.wit _) (ex_fin (eQ.row (c.at x.1) 0 u).C (fun i w a => k i w (s _ (i.2.trans_le ((Nat.mul_le_mul (show c.s.t ≤ 32 by omega) (Nat.pow_le_pow_right two_pos (show c.s.d ≤ 8 by omega))).trans (by norm_num))) _ (show c.s.d ≤ 8 by omega)) fun j l => (a j l).trans ?_) _)
    interval_cases j <;> rfl
/-- down without the decoding: an assignment that fills the checked dump on the calls D has an accepted line for each row -/
theorem downL (o : c.ok = true) (y : c.lay = true) (v : c.okV = true) {b cap pc ch vx p L} (k : BlakeRowVerifier.check c b cap pc ch vx p L = true) {f} {D : Finset Ent} (gr : ∀ e ∈ D, SQ.cell f e.1 = e.2) :
    ∀ w : ℕ → K, w 168 = 1#64 → (∀ i < cap, BK (Hy D) (RowChecker.blk w i)) → (∀ r ∈ tableC b, r.Holds w) → ∀ g < c.G, ∃ e z, let R := fmB c net chw m ((c.G, c.JK), g); R.Acc D e z ∧ Ln.stm (R.rs e z) = ((pc.map w).drop (8 * g)).take 8 := by
  intro w one bk rows g l
  let cf : Cf := fun t lf k p q => if Sl t lf then f (t, k, p, q) else realC t lf k p q
  have hL : ∀ t lf k p q lo hi, Hy D t lf k p q lo hi → cf t lf k p q = (lo, hi) := fun t lf k p q lo hi e => by
    unfold Hy at e; split at e; swap; exact (if_neg ‹_›).trans e
    obtain ⟨y, a, e⟩ := e; exact (if_pos ‹_›).trans ((congrArg (·.1) (gr _ a)).trans e)
  simp only [BlakeRowVerifier.check, Bool.and_eq_true, beq_iff_eq] at k
  have s := k.1 ▸ check_sat hL (fun _ _ => []) one bk k.2 rows
  have i := check_in hL (fun _ _ => []) one bk k.2 rows
  generalize hρ : L.env w cf (fun _ _ => []) = ρ at s i
  have ef : ∀ z : TowerProofs.SqueezeOracle.In, z.1.toNat / 2 ^ 44 = 0xe0b10 → ω ρ z = f z := fun z e => by subst hρ; exact if_pos ⟨rfl, e⟩
  have mono : ∀ t : Tm, t.In ρ (Lgd (Hy D)) → t.In ρ (BL ρ (· ∈ D)) := fun t => by
    induction t with
    | nil => exact id
    | cons _ _ a b => exact And.imp a b
    | out _ _ a => exact a
    | app _ _ a =>
      refine And.imp a fun h z m e1 e2 => ?_
      obtain ⟨lo, hi, u⟩ := h z m; obtain ⟨y, u, -⟩ := (if_pos ⟨e1, e2⟩).mp u
      have q : ∀ d, ∀ j < 3, ω ρ (SQ.sq (z.1, z.2.2) d j) = f (SQ.sq (z.1, z.2.2) d j) := fun d j l => ef _ (by simp only [SQ, tg, BitVec.toNat_ofNat]; omega)
      have : ce ρ (z.1, z.2.2) = y := by rw [← show _ = y from gr _ u]; simp only [ce, Sq.cell, ef (z.1, z.2.2) e2, q _ 0, q _ 1, q _ 2, Nat.reduceLT]
      exact this ▸ u
  obtain ⟨U, u, y0, ys, yj, t, a, st, pa, c0, F1, F2, op⟩ := line eQ o y l fun t m => ⟨s.1 t m, mono t (i t m)⟩
  obtain ⟨n1, n2, n3⟩ := test eQ o y v l s.1 c0 F1 F2
  have ex : ((pc.map w).drop (8 * g)).take 8 = vl ρ (R 8 (vars vx g 0)) := by
    rw [← s.2.2]; refine ext_getElem? fun j => ?_
    by_cases e : j < 8; swap; rw [getElem?_eq_none (by rw [length_take]; omega), getElem?_eq_none (by rw [vl, length_map, R_len]; omega)]
    rw [getElem?_take_of_lt e, getElem?_drop, stm, getElem?_map, flat e _ _ fun _ _ => R_len .., getElem?_range l, vl, getElem?_map]; rfl
  have r := Row.run_V n1 n2 op n3
  rw [← fl, ← pa] at r
  rw [← st] at r; exact ⟨(u, _), (U, _), ⟨t, a, (congrArg (Run _ · _ _) (if_pos l)).mpr r⟩, st.trans ex.symm⟩
#print axioms fmB_ok
#print axioms downL
end CompiledCircuits.BlakeRowVerifier
