import CircuitFiles.Point
import CircuitFiles.Unique
import NodeHiding.BinarySetup
/-! Theorem 9 for a circuit that passes the check, and the tie to the tables of the soundness theorems. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files
open TowerField Reproofs Law HidingResults

open RecursiveVerifier.ProductDecider
theorem look_tab {α} (a n) (f : ℕ → ℕ → α) : look (tab a n f) f = f := funext fun q => funext fun r => by
  unfold look; split; swap; · rfl
  next x e =>
  by_cases h : q < a
  · by_cases l : r < n <;> simp_all [tab]
  · simp_all [tab]
theorem okFile_ok {k b P} (h : okFile k b P = true) : P.ok (kr k) (Gm b) = true := by
  simp only [okFile, look_tab, Bool.and_eq_true] at h; exact h.2

/-- the fields of the files carry a setup -/
theorem setup_files : ∃ S : Setup KK FF, S.x = AdjoinRoot.root fK := by
  obtain ⟨-, -, -, ⟨β, h⟩, s⟩ := setup_binary
  obtain ⟨S, x, -⟩ := s β h (Polynomial.X ^ ·) (fun p => Polynomial.degree_X_pow p) (pow_zero _)
  exact ⟨S, x⟩

abbrev Record (Z : Type) := (List FF × List KK) × PRec (Option (Vw KK FF)) (Coin FF) (Fin n0) KK Z 55 8
variable {Z Ob : Type} (S : Setup KK FF) (k b : ByteArray) (P : Plan) (M : ℕ → FF)
  (H : Hsh (Fin 8 → KK) (Option (Vw KK FF)) (Coin FF) (Fin n0) KK Z 55 8)
/-- An attempt at a step of the circuit b.  The statement is the words at P.st, the prover starts from a table, and the record
is the point, the words of the accumulator and the record of the proof. -/
def attempt (res : List KK → Record Z → Option Ob) :
    Two (List KK) Tbl P.Draws (Dr (Mask KK FF) (Fin n0) KK 55 8) (Fin P.n → FF) (Record Z) Ob where
  Valid st w := P.Valid S (kr k) (Gm b) M w ∧ P.st.map w = st
  pt _ w D e := P.point (P.prog S (kr k) M w D) e
  att _ w D d := let t := P.prog S (kr k) M w D
    ((List.ofFn fun e : Fin P.n => P.point t e, P.acc.map t), prec (iop S (circ (kr k) (Gm b))) H (pub t) (table t) d)
  res := res

variable {k b P} (hx : S.x = AdjoinRoot.root fK) [Finite Z] (hZ : Nat.card Z = 2 ^ 256)
include hx
omit [Finite Z] in
theorem evb_words (v : ℕ → K) (u) (l : List ℕ) (q : ∀ y ∈ l, y < 16384) :
    evb (bitAt S (iK ∘ v) u) l = if _root_.Bits.ev (RowChecker.blk v u) l then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have := q y (.head _)
    rw [evb, List.map_cons, List.sum_cons, ← evb, ih fun y m => q y (.tail _ m), bitAt, Function.comp, bits_iK hx _ (by omega),
      _root_.Bits.ev, _root_.Bits.col, RowChecker.blk]
    cases BitVec.getLsbD .. <;> cases _root_.Bits.ev .. <;> rfl
omit hx [Finite Z] in
theorem ev_words (v : ℕ → K) (l) : ev (iK ∘ v) l = iF (lcv v l) := by
  induction l with
  | nil => exact iF_zero.symm
  | cons x l ih => rw [ev_cons, ih, lcv, iF_add, iF_mul]; exact congrArg (_ * · + _) (iF_kT _).symm
section one
variable (c : okFile k b P = true)
include c
omit hx in
/-- (Z): the matrices of the circuit are those stored in the file, and vanish on the zone -/
theorem file_zone : (circ (kr k) (Gm b)).Z ∧ ∀ s < 32, nrow b (CompiledCircuits.offs b) s ≤ 16384 ∧ ∀ r < 16384, ∀ u, ∀ j < 256,
    (circ (kr k) (Gm b)).M s r u j = RecursiveVerifier.mgL 0 (stored b (CompiledCircuits.offs b) s r) (256 * u + j) := by
  simp only [okFile, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at c
  refine ⟨circ_Z, fun s l => ⟨(c.1.2 s l).1, fun r m u j q => ?_⟩⟩
  rw [(c.1.2 s l).2 r m, circ, ← Gm.eq_1]
  simp only [if_pos q]
  induction Gm b s r with
  | nil => rfl
  | cons e t ih => simp only [List.map_cons, RecursiveVerifier.mgL, ih, add_zero]
/-- Lemma 8 -/
theorem file_sat {w} (v : P.Valid S (kr k) (Gm b) M w) :
    (∀ D, let t := P.prog S (kr k) M w D; Sat S (circ (kr k) (Gm b)) (pub t) (table t)) ∧
    KLle ((unif P.Draws).map fun D (e : Fin P.n) => P.point (P.prog S (kr k) M w D) e) (unif _) δ :=
  ⟨fun _ => Plan.prog_sat (okFile_ok c) v hx, (Plan.prog_point (okFile_ok c)).kl⟩

omit hx in
/-- A table that satisfies the circuit, extends w, and holds the draws, the fold's messages and the value is the program's. -/
theorem file_unique {w t : Tbl} {D} (s : Sat S (circ (kr k) (Gm b)) (pub t) (table t)) (z : t 167 = 0) (fr : ∀ c, P.tm c = 0 → t c = w c)
    (dr : ∀ c i, P.by' c = some (.word i) → t c = P.prog S (kr k) M w D c)
    (ms : ∀ c o x, P.by' c = some (.elt o x) → t c = put3 o (P.src S (kr k) M w D x t) c) : t = P.prog S (kr k) M w D :=
  Plan.prog_unique (okFile_ok c) s z fr dr ms

variable (res)
include hZ
theorem file_ok : ∃ L, (attempt S k b P M H (Ob := Ob) res).Ok (fun _ => unif _) L δ (n0 * δ) := by
  obtain ⟨D, hD⟩ := prec_law (iop S (circ (kr k) (Gm b))) H ⟨iop_hid S _ circ_Z, fun _ _ => rfl, Nat.succ_pos _⟩
  rw [delta_is (words_card S) hZ, Nat.card_fin] at hD
  let T := attempt S k b P M H (Ob := Ob) res
  let X := fun st p => if h : ∃ x : Tbl × P.Draws, T.Valid st x.1 ∧ T.pt st x.1 x.2 = p then P.prog S (kr k) M h.choose.1 h.choose.2 else 0
  refine ⟨fun st p => (D (pub (X st p))).map fun r => ((List.ofFn p, P.acc.map (X st p)), r),
    fun _ _ v => (file_sat S M hx c v.1).2, fun st w d v => DV.kl ?_⟩
  have e : ∃ x : Tbl × P.Draws, T.Valid st x.1 ∧ T.pt st x.1 x.2 = T.pt st w d := ⟨(w, d), v, rfl⟩
  obtain ⟨a, q⟩ := Plan.prog_pub (okFile_ok c) e.choose_spec.1.1.one v.1.one (e.choose_spec.1.2.trans v.2.symm)
    fun i l => congrFun e.choose_spec.2 ⟨i, l⟩
  have := (hD _ _ ((file_sat S M hx c v.1).1 d)).map fun r => ((List.ofFn (T.pt st w d), P.acc.map (P.prog S (kr k) M w d)), r)
  rw [Reproofs.map_map] at this
  simp only [X, T, dif_pos e] at a q ⊢
  rw [a, q]; exact this

omit hZ

/-- The tables that satisfy the circuit are those of the soundness theorems of the shared library. -/
theorem file_rows {s : RecursiveVerifier.Shp} (zb : s.zb = 64) (nb : s.nb = 12) (v : ℕ → K) :
    Sat S (circ (kr k) (Gm b)) (pub (iK ∘ v)) (table (iK ∘ v)) ↔ (∀ c, 208 ≤ c % 256 ∨ 3904 ≤ c / 256 → v c = 0) ∧
      RecursiveVerifier.RowsW s (kr k) (Gm b) ((List.range 8).map fun j => v (168 + j)) v := by
  obtain ⟨-, a, e, -⟩ := Plan.ok_all (okFile_ok c)
  simp only [Plan.rowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at a
  simp only [Plan.blocksOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at e
  have lc := ev_words v
  have bt := evb_words S hx v
  rw [sat_iff (fun k x r y => (a k x r y).1) e.1.2, RecursiveVerifier.RowsW, zb, nb]
  refine and_congr (forall₂_congr fun _ _ => iK_eq_zero _) ⟨fun ⟨g, u⟩ => ⟨fun j l => by simp [l], fun j l r m => ?_, fun r m => ?_⟩,
    fun ⟨_, u, g⟩ => ⟨fun kind x r m => ?_, fun j l r m => ?_⟩⟩
  · have := u j (by omega) r m
    rw [BitRow, bt _ _ (e.1.2 0 (by omega) r m), bt _ _ (e.1.2 1 (by omega) r m), bt _ _ (e.1.2 2 (by omega) r m)] at this
    revert this; cases _root_.Bits.ev .. <;> cases _root_.Bits.ev .. <;> cases _root_.Bits.ev .. <;> decide
  · refine ⟨iF_inj ?_, (iF_eq_zero _).mp ?_, iF_inj ?_⟩
    · simpa [row, Con.Holds, Con.lhs, lc, iF_mul] using g 0 (by omega) r m
    · simpa [row, Con.Holds, Con.lhs, lc, eq_comm] using g 1 (by omega) r m
    · simpa [row, Con.Holds, Con.lhs, ← lc, RecursiveVerifier.iF_dotv, Function.comp_def] using g 2 (by omega) r m
  · obtain ⟨g0, g1, g2⟩ := g r m
    have : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [row, Con.Holds, Con.lhs, lc, iF_mul] using congrArg iF g0
    · simp [row, Con.Holds, Con.lhs, lc, g1, iF_zero]
    · simpa [row, Con.Holds, Con.lhs, ← lc, RecursiveVerifier.iF_dotv, Function.comp_def] using congrArg iF g2
  · rw [BitRow, bt _ _ (e.1.2 0 (by omega) r m), bt _ _ (e.1.2 1 (by omega) r m), bt _ _ (e.1.2 2 (by omega) r m), ← u j (by omega) r m]
    cases _root_.Bits.ev .. <;> cases _root_.Bits.ev .. <;> rfl

/-- a table that satisfies the circuit, with true claims, is valid -/
theorem file_valid {w : Tbl} (s : Sat S (circ (kr k) (Gm b)) (pub w) (table w)) (one : w 168 = 1)
    (cl : ∀ i < P.weight.ps.length, ev w (P.claim.ps.getD i ([], [])).1 = ∑ q ∈ range (2 ^ P.n), P.weights S (kr k) w i q * M q) :
    P.Valid S (kr k) (Gm b) M w := by
  obtain ⟨-, a, e, -⟩ := Plan.ok_all (okFile_ok c)
  simp only [Plan.rowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at a
  simp only [Plan.blocksOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨x, y, z⟩ := (sat_iff (fun k x r y => (a k x r y).1) e.1.2).mp s
  exact ⟨one, x, fun kind l r m p q _ => parts_iff.mpr (y kind l r m) p q, fun u l r m _ => z u l r m, cl⟩
end one

/-! The games, for circuits b i with plans P i. -/
section games
variable {Id : Type} {b : Id → ByteArray} {P : Id → Plan} (H : Id → Hsh (Fin 8 → KK) (Option (Vw KK FF)) (Coin FF) (Fin n0) KK Z 55 8)
  (M : Id → ℕ → FF) (res : Id → List KK → Record Z → Option Ob) (c : ∀ i, okFile k (b i) (P i) = true)
local notation "T" i => attempt S k (b i) (P i) (M i) (H i) (res i)
include c hZ
theorem files_law : ∃ D : Id × List KK → Law (Record Z), ∀ (s : Id × List KK) w, (T s.1).Valid s.2 w → DV ((T s.1).one s.2 w) (D s) ((n0 + 1) * δ) := by
  choose L o using fun i => file_ok S (M i) (H i) hx hZ (c i) (res i)
  exact ⟨fun s => (unif _).bind (L s.1 s.2), fun s w v => ((o s.1).one v).mono (le_of_eq (by ring))⟩

/-- Theorem 9, for any valid tables -/
theorem file_wi : (∃ D : Id × List KK → Law _, ∀ (s : Id × List KK) w, (T s.1).Valid s.2 w → KLle ((T s.1).one s.2 w) (D s) ((n0 + 1) * δ)) ∧
    (∀ (A : Adversary (Request fun (s : Id × List KK) w => (T s.1).Valid s.2 w) _) (n Q : ℕ),
      let g := fun x => stepG A (fun q => (T q.1.1.1).one q.1.1.2 (q.1.2 x)) (fun q => res q.1.1.1 q.1.1.2) 8 n Q
      adv (g false) (g true) ≤ ε Q) ∧
    ∀ A : Adversary (Request fun (s : Id × List KK) w => (T s.1).Valid s.2 w) _, let g := game A fun s w => (T s.1).step 8 s.2 w
      adv (g 1 false) (g 1 true) < 2 ^ (-116.7 : ℝ) ∧ adv (g (2 ^ 40) false) (g (2 ^ 40) true) < 2 ^ (-96.7 : ℝ) := by
  obtain ⟨D, o⟩ := files_law S hx hZ H M res c
  refine ⟨⟨D, fun s w v => (o s w v).kl⟩, fun A n Q => ?_, fun A => ?_⟩
  · have := fun x => stepG_dv A (att' := fun q => D q.1.1) (by unfold δ; positivity) (fun q => o _ _ (q.2 x)) (fun q => res q.1.1.1 q.1.1.2) 8 n Q
    exact (adv_two (this false) (this true)).trans (le_of_eq (by unfold ε; ring_nf))
  · intro g
    have e : ∀ n : ℕ, adv (g n false) (g n true) ≤ ε (8 * n) := fun n =>
      (game_two A (by unfold δ; positivity) (fun s w v => (retry_dv (o s w v) (res s.1 s.2) 8).mono
        (mul_le_mul_of_nonneg_right (retry_len _ _ _) (o s w v).nonneg)) n).trans (le_of_eq (by unfold ε; push_cast; ring_nf))
    exact ⟨(e 1).trans_lt (by simpa using wi_figures.2.1), (e _).trans_lt (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact wi_figures.2.2.1)⟩
end games
end NodeHiding.Files
#print axioms NodeHiding.Files.file_wi
#print axioms NodeHiding.Files.file_zone
#print axioms NodeHiding.Files.file_unique
#print axioms NodeHiding.Files.file_rows
