import LayoutCheckers.GateBitRowChecker
import LayoutCheckers.CellWitnessSoundness
import LayoutCheckers.GateTableBlake3Soundness
/-! Cells to witness for the dump with gates, bits and unnamed outputs, soundness side. -/
set_option linter.deprecated false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits Leaf Bits
theorem instB_congr {b B} {G G' : Nat → Nat → Nat → Lc} {I} (h : ∀ k < 3, ∀ s < 44, G k s I = G' k s I) : instB b B G I = instB b B G' I := by
  have e : ∀ a n, a + n ≤ 44 → ∀ s ∈ List.range' a n, G 0 s I = G' 0 s I ∧ G 1 s I = G' 1 s I ∧ G 2 s I = G' 2 s I := fun a n u s m => by
    have := (List.mem_range'_1.1 m).2; exact ⟨h _ (by omega) _ (by omega), h _ (by omega) _ (by omega), h _ (by omega) _ (by omega)⟩
  unfold instB; congr 1
  · refine List.map_congr_left fun j m => ?_
    have := List.mem_range.1 m; congr 1
    · exact List.map_congr_left fun s m => by simp only [e _ _ (by omega) s m]
    · exact List.flatMap_congr fun s m => (e _ _ (by omega) s m).2.2
  · exact List.map_congr_left fun s m => by simp only [e _ _ (by omega) s m]
variable (D : Nat → List (Nat × K)) (H : Nat → HB) (v : Nat → K)
def Mux (sel : Bool) (z W o : Nat → K) : Prop := z 167 &&& msk = W 57 &&& msk ∧ (∀ u < 12, (z 167).getLsbD (57 + u / 2) = true → z (180 + u % 4) = z (inW u)) ∧
  ((z 167).getLsbD 63 = true → ∀ t < 4, z (180 + t) = o (4 + t) ^^^ if sel then W (64 + t) else 0#64)
theorem blkB_ok {sel I mx} {has : Row → Bool} {W : Nat → Lc} {o : Nat → K} (hh : ∀ r, has r = true → r.Holds v)
    (ho : ∀ t < 8, v (OB I t) = o t) (gs : GateSpec sel (fun u => (lcv v (W u)).c0) o) (h : blkB D H sel has W I mx = true)
    (hx : mx () = true → Mux sel (fun j => dv D v (256 * I + j)) (fun u => (lcv v (W u)).c0) o) :
    BK RealLg (blk (wit D H v) I) := by
  have E : ∀ {a b}, has ⟨[], a ++ b⟩ = true → (lcv v a).c0 = (lcv v b).c0 := fun e => congrArg _ ((holds_eq v _ _).1 (hh _ e))
  generalize hz : blk (wit D H v) I = z
  have z0 : ∀ j < 256, z j = if !(H I).ad && decide (190 ≤ j ∧ j < 193) then alu (dv D v (256 * I + 188)) (dv D v (256 * I + 189)) j else dv D v (256 * I + j) := fun j e => by
    rw [← hz, blk, wit, free, show (256 * I + j) / 256 = I by omega, show (256 * I + j) % 256 = j by omega]
  have z1 : ∀ j < 190, (lcv v (kl (D (256 * I + j)))).c0 = z j := fun j e => by rw [z0 j (by omega), if_neg (by simp; omega)]; rfl
  have V : ∀ t < 8, (lcv v (var (OB I t))).c0 = o t := fun t e => by rw [lcv_var, ho t e]; rfl
  obtain ⟨g1, g2, g3, g4⟩ := gs
  generalize hW : (fun u => (lcv v (W u)).c0) = Wk at *
  have rd : ∀ {a n}, ((List.range' a n).all fun j => has ⟨[], kl (D (256 * I + j)) ++ W (vwd (j - 122))⟩) = true →
      ∀ j, a ≤ j → j < a + n → dv D v (256 * I + j) = Wk (vwd (j - 122)) := fun e j p q =>
    (E (List.all_eq_true.1 e j (List.mem_range'_1.2 ⟨p, q⟩))).trans (congrFun hW _)
  have rd' : ∀ {a n}, ((List.range' a n).all fun j => has ⟨[], kl (D (256 * I + j)) ++ W (vwd (j - 122))⟩) = true → a + n ≤ 184 →
      ∀ j, a ≤ j → j < a + n → z j = zOf Wk o j := fun e s j p q => by rw [← z1 j (by omega), zOf, if_neg (by omega)]; exact rd e j p q
  rw [blkB, Bool.and_eq_true] at h
  obtain ⟨ha, h⟩ := h
  have al : Block.AluRel z := by
    cases c : (H I).ad
    · unfold Block.AluRel Block.cin
      rw [z0 188, z0 189, z0 190, z0 191, z0 192, c] <;> try omega
      exact alu_ok _ _
    · have e : ∀ j, 188 ≤ j → j < 193 → z j = zOf Wk o j := fun j p q => by
        rw [z0 j (by omega), c, zOf, if_neg (by simp), if_neg (by omega)]; exact rd (n := 5) (by rw [c] at ha; exact ha) j p q
      unfold Block.AluRel Block.cin; rw [e 188, e 189, e 190, e 191, e 192]; exact g2; all_goals omega
  split at h
  · have : z 167 = 0#64 := (z1 167 (by omega)).symm.trans (E h)
    exact ⟨fun p => by simp [this] at p, fun u _ p => by simp [this] at p, al⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, h⟩ := h
  have a := rd' r1 (by omega) 166 (by omega) (by omega)
  have m := rd' r2 (by omega)
  have oo : ∀ j, 184 ≤ j → j < 188 → z j = zOf Wk o j := fun j p q => by
    have := E (List.all_eq_true.1 r3 (j - 184) (List.mem_range.2 (by omega)))
    rw [z1 _ (by omega), V _ (by omega), show 184 + (j - 184) = j by omega] at this
    rw [this, zOf, if_pos ⟨p, q⟩]
  have hi : ∀ j, j < 180 → zOf Wk o j = zHi sel Wk o j := fun j e => by rw [zHi, if_neg (by omega)]
  have fin : z 167 &&& msk = zOf Wk o 167 &&& msk → Block.SelRel z → ((z 167).getLsbD 63 = true → ∀ t < 4, z (180 + t) = o (4 + t) ^^^ if sel then Wk (64 + t) else 0#64) → BK RealLg z :=
    fun l s c => rel_bk (hash_congr a l m oo g1) s al (hi_congr (z' := zHi sel Wk o) a l (fun j p q => (m j p q).trans (hi j q)) (fun p j q r => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le q
      rw [c p t (by omega), zHi, if_pos (And.intro q r), show 180 + t - 176 = 4 + t by omega, show 180 + t - 116 = 64 + t by omega]) g4)
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨rfl, s1⟩, s2⟩, s3⟩ := h
    have l := rd' s1 (by omega) 167 (by omega) (by omega)
    have c := rd' s2 (by omega)
    refine fin (by rw [l]) (fun u p q => ?_) fun _ t p => ?_
    · rw [c _ (by omega) (by omega), m _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact g3 rfl u p (l ▸ q)
    · have := E (List.all_eq_true.1 s3 t (List.mem_range.2 p))
      have w : ∀ t < 4, vwd (180 + t - 122) = 64 + t := by decide
      rw [V _ (by omega)] at this
      rw [this, c _ (by omega) (by omega), zOf, if_neg (by omega), w t p]; exact (BitVec.zero_xor).symm
  obtain ⟨a1, a2, a3⟩ := hx h
  have z1 : ∀ j < 190, dv D v (256 * I + j) = z j := z1
  simp only [z1 167 (by omega)] at a1 a2 a3
  exact fin a1 (fun u p q => by
    have w : ∀ u < 12, Block.inW u < 190 := by decide
    rw [← z1 _ (by omega), ← z1 _ (w u p)]; exact a2 u p q) fun q t p => by rw [← z1 _ (by omega)]; exact a3 q t p

/-- values of monomials -/
def mv (k : Nat) : K := kmul (v (k / 2147483648)) (v (k % 2147483648))
variable {v} {o : Nat} {ib : Nat → Bool}
theorem mv_key {i j} (h : j < 2147483648) : kT (mv v (2147483648 * i + j)) = fmul (kT (v i)) (kT (v j)) := by
  rw [kT_mul, mv, show (2147483648 * i + j) / 2147483648 = i by omega, show (2147483648 * i + j) % 2147483648 = j by omega]
theorem mem_merge {p : Nat → Prop} : ∀ (l : Lc) e, p e.1 → (∀ f ∈ l, p f.1) → ∀ f ∈ merge e l, p f.1
  | [], e, a, _ => by unfold merge; split <;> simp [a]
  | g :: l, e, a, b => by
    have c := fun f m => b f (List.mem_cons_of_mem _ m)
    have d := mem_merge l g (b g (by simp)) c
    unfold merge; split
    · exact mem_merge l _ a c
    · split; exacts [d, List.forall_mem_cons.2 ⟨a, d⟩]
theorem mem_norm {p : Nat → Prop} {l : Lc} (h : ∀ f ∈ l, p f.1) : ∀ f ∈ RowChecker.norm l, p f.1 := by
  unfold RowChecker.norm; split
  · simp
  · next e l q =>
    have : ∀ f ∈ e :: l, p f.1 := fun f m => h f (List.mem_mergeSort.1 (q ▸ m))
    exact mem_merge _ _ (this e (by simp)) fun f m => this f (List.mem_cons_of_mem _ m)
theorem cp_co (w t l) : lcv w (CompiledCircuits.cp (co t) l) = kT (co t (lcv w l)) := by
  rw [cp_eq]; unfold co; split; exact (comps w l).1; split; exacts [(comps w l).2.1, (comps w l).2.2]
theorem canon_of {w p} (h : lcv w p = T.zero) : lcv w (canon p).c = T.zero := by rw [canon, lcv_scale, h, fmul_zero]
theorem of_canon {w p} (n : lead p ≠ 0#64) (h : lcv w (canon p).c = T.zero) : lcv w p = T.zero := by
  rw [canon, lcv_scale, fmul_eq_zero] at h; exact h.resolve_left fun e => n (congrArg T.c0 e)
variable (h1 : v o = 1#64) (hb : ∀ i, ib i = true → v i = 0#64 ∨ v i = 1#64)
include h1
theorem lin_ok : ∀ l : Lc, (∀ e ∈ l, e.1 < 2147483648) → lcv (mv v) (l.map fun x => (2147483648 * o + x.1, x.2)) = lcv v l
  | [], _ => rfl
  | e :: l, h => by
    rw [List.map_cons, lcv_cons, lcv_cons, lin_ok l fun f m => h f (by simp [m]), mv_key (h e (by simp)), h1]; exact congrArg (fun x => fadd (fmul _ x) _) (one_fmul _)
theorem sbs_ok (ho : o < 2147483648) {x} (hx : ∀ e ∈ x, v e.1 = e.2) (p) : lcv (mv v) (sbs o x p) = lcv (mv v) p := by
  have k1 : kT (v o) = one := by rw [h1]; rfl
  have s : ∀ i, kT (v i) = fmul (sbv o x i).2 (kT (v (sbv o x i).1)) ∧ (i < 2147483648 → (sbv o x i).1 < 2147483648) := fun i => by
    unfold sbv; split
    · next c e =>
      obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e
      exact ⟨by rw [k1, fmul_one]; exact congrArg kT (hx (i, c) (by simp [e])), fun _ => ho⟩
    · exact ⟨(one_fmul _).symm, id⟩
  rw [sbs, lcv_norm]
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [List.map_cons, lcv_cons, lcv_cons, ih, mv.eq_1 v e.1, ← kT_mul, (s (e.1 / _)).1, (s (e.1 % _)).1]
    have := (s (e.1 % 2147483648)).2 (by omega)
    dsimp only
    split
    · next a => rw [mv_key this, a]; tf; ring
    split
    · next a => rw [mv_key a.2, a.1]; tf; ring
    · rw [mv_key this]; tf; ring
include hb
theorem mono_ok {i j} (a : i < 2147483648) (b : j < 2147483648) : kT (mv v (mono o ib i j)) = fmul (kT (v i)) (kT (v j)) := by
  have k1 : kT (v o) = one := by rw [h1]; rfl
  unfold mono; split
  · next e => rw [mv_key b, e]
  split
  · next e =>
    rw [mv_key a, k1, one_fmul]
    rcases e with rfl | ⟨rfl, e⟩
    · rw [k1, fmul_one]
    · rw [kT_mul, (kmul_idem _).2 (hb i e)]
  split
  · exact mv_key b
  · rw [mv_key a]; tf; ring
theorem pol_ok {r : RowChecker.Row} {n} (hn : n ≤ 2147483648) (h : small n r = true) : lcv (mv v) (pol o ib r) = fadd (dotv v r.ps) (lcv v r.c) := by
  simp only [small, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [pol, lcv_norm, lcv_append, lin_ok h1 _ fun e m => (h.2 e m).trans_le hn]
  congr 1
  have h := h.1
  generalize r.ps = ps at h
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, lcv_append, ih fun q m => h q (by simp [m]), dotv, ← lcv_norm v p.1, ← lcv_norm v p.2]
    have a := mem_norm (p := (· < 2147483648)) fun e m => ((h p (by simp)).1 e m).trans_le hn
    have b := mem_norm (p := (· < 2147483648)) fun e m => ((h p (by simp)).2 e m).trans_le hn
    congr 1
    dsimp only
    generalize RowChecker.norm p.1 = A at a; generalize RowChecker.norm p.2 = B at b
    induction A with
    | nil => exact (zero_fmul _).symm
    | cons x A ih =>
      have : lcv (mv v) (B.map fun y => (mono o ib x.1 y.1, fmul x.2 y.2)) = fmul (fmul x.2 (kT (v x.1))) (lcv v B) := by
        clear ih
        induction B with
        | nil => exact (fmul_zero _).symm
        | cons y B ih => rw [List.map_cons, lcv_cons, lcv_cons, ih fun e m => b e (by simp [m]), mono_ok h1 hb (a x (by simp)) (b y (by simp))]; tf; ring
      rw [List.flatMap_cons, lcv_append, ih fun e m => a e (by simp [m]), this, lcv_cons]; tf; ring
theorem hasB_ok {k : Lc → Bool} (hk : ∀ p, k p = true → lcv (mv v) p = T.zero) (r) (h : hasB o ib k r = true) : r.Holds v := by
  simp only [hasB, Bool.and_eq_true] at h
  refine (fadd_eq _ _).1 ?_
  rw [← pol_ok h1 hb le_rfl h.1]
  generalize pol o ib r = p at h
  have a0 : ∀ t, k (CompiledCircuits.cp (co t) p) = true → co t (lcv (mv v) p) = 0#64 := fun t e => congrArg T.c0 ((cp_co _ t p).symm.trans (hk _ e))
  have s : k (RowChecker.norm (CompiledCircuits.cp T.c1 p ++ CompiledCircuits.cp T.c2 p)) = true → (lcv (mv v) p).c1 = (lcv (mv v) p).c2 := fun e => by
    have := hk _ e
    rw [lcv_norm, lcv_append] at this
    exact kT_inj ((cp_co _ 1 p).symm.trans (((fadd_eq _ _).1 this.symm).trans (cp_co _ 2 p)))
  have : (lcv (mv v) p).c1 = 0#64 ∧ (lcv (mv v) p).c2 = 0#64 := by
    have h := h.2.2
    split at h
    · next e => exact ⟨a0 1 e, (Bool.or_eq_true_iff.1 h).elim (a0 2) fun f => (s f).symm.trans (a0 1 e)⟩
    · rw [Bool.and_eq_true] at h; exact ⟨(s h.2).trans (a0 2 h.1), a0 2 h.1⟩
  exact T.ext (a0 0 h.2.1).symm this.1.symm this.2.symm
theorem hi_ok (ho : o < 2147483648) : ∀ p : Lc, p.all (fun e => e.1 = 2147483648 * o + o || e.1 / 2147483648 = o && ib (e.1 % 2147483648) && e.2.c0 >>> 57 = 0#64) = true →
    (lcv (mv v) p).c0 >>> 57 = (lcv (fun _ => 1#64) (p.filter (·.1 = 2147483648 * o + o))).c0 >>> 57
  | [], _ => rfl
  | e :: p, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.filter_cons, lcv_cons, fadd, BitVec.ushiftRight_xor_distrib, hi_ok ho p h.2]
    split
    · next c => rw [lcv_cons, fadd, BitVec.ushiftRight_xor_distrib, of_decide_eq_true c, mv_key ho, h1]; exact congrArg (fun x => (fmul _ x).c0 >>> 57 ^^^ _) (fmul_one _)
    · next c =>
      have := (Bool.or_eq_true_iff.1 h.1).resolve_left c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      rw [mv, this.1.1, h1]
      rcases hb _ this.1.2 with z | z <;> rw [z] <;> simp [fmul, kT, this.2]
omit h1 hb
theorem asg_ex : ∀ l : List (Nat × K × K), (∀ e ∈ l, v e.1 = e.2.1 ∨ v e.1 = e.2.2) → ∃ x ∈ asg l, ∀ e ∈ x, v e.1 = e.2
  | [], _ => ⟨[], by simp [asg]⟩
  | e :: l, h => by
    obtain ⟨x, m, a⟩ := asg_ex l fun f m => h f (by simp [m])
    rcases h e (by simp) with c | c <;> exact ⟨(e.1, v e.1) :: x, List.mem_flatMap.2 ⟨x, m, by simp [c]⟩, List.forall_mem_cons.2 ⟨rfl, a⟩⟩
theorem mux_ok {Cn sel I vs Q} {has : RowChecker.Row → Bool} {W : Nat → Lc} {ou : Nat → K} (h1 : v (1024 * Cn) = 1#64) (hb : ∀ i, ib i = true → v i = 0#64 ∨ v i = 1#64)
    (ho : 1024 * Cn < 2147483648) (hh : ∀ r, has r = true → r.Holds v) (hQ : ∀ q ∈ Q, lcv (mv v) q = T.zero) (hO : ∀ t < 8, v (OB I t) = ou t)
    (h : muxB Cn ib D sel has W I vs Q = true) : Mux sel (fun j => dv D v (256 * I + j)) (fun u => (lcv v (W u)).c0) ou := by
  simp only [muxB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
  have k1 : kT (v (1024 * Cn)) = one := by rw [h1]; rfl
  obtain ⟨x, m, hx⟩ := asg_ex (v := v) vs fun e m => by
    have := (holds_mul v _ _ _).1 (hh _ (List.all_eq_true.1 a1 e m))
    simp only [lcv_cons, k1, fmul_one, one_fmul, show lcv v [] = T.zero from rfl, fadd_zero, fmul_eq_zero] at this
    exact this.imp (fun e => kT_inj ((fadd_eq _ _).1 e.symm)) fun e => kT_inj ((fadd_eq _ _).1 e.symm)
  have Z : ∀ r, (Q.map fun q => canon (sbs (1024 * Cn) x q)).contains r = true → lcv (mv v) r.c = T.zero := fun r e => by
    obtain ⟨q, m, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 e)
    exact canon_of ((sbs_ok h1 ho hx q).trans (hQ q m))
  have h := (Bool.or_eq_true_iff.1 (List.all_eq_true.1 a4 x m)).resolve_left fun e => by
    have := Z _ e
    rw [lcv_cons, mv_key ho, k1] at this
    exact absurd (congrArg T.c0 ((fadd_zero _).symm.trans this)) (by simp only [fmul_one]; decide)
  have E : ∀ {a b}, (has ⟨[], a ++ b⟩ || (small 2147483648 ⟨[], a ++ b⟩ && (sbs (1024 * Cn) x (pol (1024 * Cn) ib ⟨[], a ++ b⟩) = [] ||
      lead (sbs (1024 * Cn) x (pol (1024 * Cn) ib ⟨[], a ++ b⟩)) ≠ 0#64 && (Q.map fun q => canon (sbs (1024 * Cn) x q)).contains
        (canon (sbs (1024 * Cn) x (pol (1024 * Cn) ib ⟨[], a ++ b⟩)))))) = true → (lcv v a).c0 = (lcv v b).c0 := fun {a b} e => by
    refine congrArg _ ((holds_eq v _ _).1 ((Bool.or_eq_true_iff.1 e).elim (hh _) fun e => (fadd_eq _ _).1 ?_))
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    refine Eq.trans ?_ ((sbs_ok h1 ho hx _).trans (pol_ok h1 hb le_rfl e.1))
    rcases e.2 with z | z
    · exact (congrArg (lcv (mv v)) z).symm
    · exact (of_canon z.1 (Z _ z.2)).symm
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := h
  have l := hi_ok h1 hb ho _ b1
  rw [sbs_ok h1 ho hx, pol_ok h1 hb le_rfl a3] at l
  generalize T.c0 (lcv (fun _ => 1#64) _) = l0 at *
  have bt : ∀ i, (dv D v (256 * I + 167)).getLsbD (57 + i) = l0.getLsbD (57 + i) := fun i => by
    rw [← BitVec.getLsbD_ushiftRight, ← BitVec.getLsbD_ushiftRight, ← l]; exact congrArg (fun x => (T.c0 x >>> 57).getLsbD i) (zero_fadd _).symm
  refine ⟨?_, fun u p q => E ((Bool.or_eq_true_iff.1 (List.all_eq_true.1 b4 u (List.mem_range.2 p))).resolve_left (by rw [← bt, q]; simp)), fun q t p => ?_⟩
  · dsimp only
    rw [E b2, lcv_cons, k1, fmul_one]
    refine BitVec.eq_of_getLsbD_eq fun i c => ?_
    simp only [fadd, kT, dv, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not]
    cases msk.getLsbD i <;> simp
  · have := E (List.all_eq_true.1 ((Bool.or_eq_true_iff.1 b3).resolve_left (by rw [← bt 6, q]; simp)) t (List.mem_range.2 p))
    rw [lcv_var, hO _ (by omega)] at this
    refine this.trans ?_
    cases sel
    · exact BitVec.xor_zero.symm
    · rw [if_pos rfl]; dsimp only
      rw [(holds_eq v _ _).1 (hh _ (List.all_eq_true.1 a2 t (List.mem_range.2 p)))]; exact BitVec.xor_zero.symm
theorem dotv_congr {w : Nat → K} : ∀ ps : List (Lc × Lc), (∀ p ∈ ps, (∀ e ∈ p.1, v e.1 = w e.1) ∧ ∀ e ∈ p.2, v e.1 = w e.1) → dotv v ps = dotv w ps
  | [], _ => rfl
  | p :: l, h => by rw [dotv, dotv, dotv_congr l fun q m => h q (by simp [m]), lcv_congr _ (h p (by simp)).1, lcv_congr _ (h p (by simp)).2]

variable {D H} {c b : ByteArray} {Cn id n : Nat} {x : Nat → K}
/-- **Cells to witness and gate soundness for the dump with gates and bits** -/
theorem leB_sound {f vs Q} (h : leB b Cn D H c id f vs Q = true) (g : gateOk b (parseB b).d (parseB b).sel = true)
    (R : RelB b (parseB b) Cn v x) : let w := wit D H (extB b (parseB b) Cn v)
    w 168 = 1#64 ∧ (∀ I, wd c 1 + I < wd c 2 → BK RealLg (blk w I)) ∧ (glueC c).Sat w ∧ d4 w 169 = d4 x 0 ∧ w 173 = .ofNat 64 id := by
  simp only [leB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, nb, w1, w2⟩, w3⟩, w4⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  generalize parseB b = B at *
  have lo : ∀ j < 2 ^ 30, extB b B Cn v j = v j := fun j e => if_pos e
  have hO : ∀ I, ∀ t < 8, extB b B Cn v (OB I t) = out b B.d B.sel (fun u => (lcv v (WB B Cn I u)).c0) t := fun I t p => by
    rw [extB, OB, if_neg (by omega), show (2 ^ 30 + 8 * I + t - 2 ^ 30) / 8 = I by omega, show (2 ^ 30 + 8 * I + t - 2 ^ 30) % 8 = t by omega]
  have gl := R.glue
  generalize extB b B Cn v = w at *
  have o1 := (lo _ (by omega)).trans R.one
  have hb : ∀ i, isBit B.BT.toArray f i = true → w i = 0#64 ∨ w i = 1#64 := fun i e => by
    simp only [isBit, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at e
    obtain ⟨a, q, m, rfl⟩ := e
    rw [lo _ a, R.bits q (List.mem_toArray.1 (Array.mem_of_getElem? m)), bitK]; split <;> simp
  generalize isBit B.BT.toArray f = ib at *
  have tb : ∀ s ∈ tabB b B Cn ib, lcv (mv w) s.c = T.zero := fun s m => by
    simp only [tabB, List.mem_toArray, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq] at m
    obtain (rfl | ⟨I, a, r, p, q⟩) | ⟨q, a, y, p, t, ⟨s1, s2, s3, s4⟩, rfl⟩ := m
    · rfl
    · rw [instB_congr (G' := G B.d) fun k p s q => lookF _ a p q] at p
      split at q
      · next e =>
        have z : ∀ t, lcv (mv w) (CompiledCircuits.cp (co t) (pol (1024 * Cn) ib r)) = T.zero := fun t => by
          rw [cp_co, pol_ok o1 hb le_rfl e, gl I a r p, fadd_self]; unfold co; split; rfl; split <;> rfl
        obtain ⟨u, m, rfl⟩ := List.mem_map.1 q
        have m := (List.mem_filter.1 m).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl; exacts [canon_of (z 0), canon_of (z 1), canon_of (z 2)]
      · simp at q
    · refine canon_of ?_
      rw [lcv_norm, lcv_cons, lcv_scale, cp_co, pol_ok o1 hb (by omega) s4, mv_key (by omega), o1, lo _ s3, R.lw q a y p t s1 s2, kT_mul]
      simp only [small, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s4
      rw [dotv_congr _ fun p m => ⟨fun e k => lo _ ((s4.1 p m).1 e k), fun e k => lo _ ((s4.1 p m).2 e k)⟩, lcv_congr _ fun e k => lo _ (s4.2 e k), one_fmul, kT_mul]
      exact ((fadd_eq _ _).2 (by simp)).symm
  have hh := hasB_ok o1 hb (k := inK _ (index (tabB b B Cn ib))) fun p e => by
    simp only [inK, Bool.and_eq_true, decide_eq_true_eq] at e
    exact of_canon e.1 (tb _ (Array.mem_of_getElem? e.2))
  have E : ∀ {j l}, j < 190 → hasB _ _ _ ⟨[], kl (D j) ++ l⟩ = true → wit D H w j = (lcv w l).c0 := fun p e =>
    (if_neg (by simp [free]; omega)).trans (congrArg T.c0 ((holds_eq _ _ _).1 (hh _ e)))
  have P : ∀ i < 4, wit D H w (169 + i) = x i := fun i e => by
    have := List.all_eq_true.1 h3 i (List.mem_range.2 e)
    rw [Bool.and_eq_true] at this
    rw [E (by omega) this.1, lcv_congr _ fun e m => lo _ (of_decide_eq_true (List.all_eq_true.1 this.2 e m)), R.pub i e]; rfl
  refine ⟨by rw [E (by omega) h1, lcv_var]; exact o1, fun I e => ?_, (rowsG_iff _ _).1 fun r m => ?_,
    by rw [d4, d4, P 0, P 1, P 2, P 3] <;> omega, by rw [E (by omega) h2, lcv_cons, o1]; exact congrArg T.c0 ((fadd_zero _).trans (fmul_one _))⟩
  · refine blkB_ok D H _ hh (hO I) ?_ (List.all_eq_true.1 h5 I (List.mem_range.2 (by omega))) (mux_ok D o1 hb (by omega) hh (fun q m => ?_) (hO I))
    · convert gate_sound b _ _ _ g (R.gates I (by omega)) using 2 with u
      rw [WB, Wl_dI _ _ (by omega)]
      simp only [Array.getD_eq_getD_getElem?, bkt_get _ _ _ (show I < B.d.NB by omega), Option.getD_some, List.filter_filter]
      rw [List.filter_congr (q := fun x => x[0]! = I ∧ x[1]! = u) fun x _ => by generalize x[0]! = a; generalize x[1]! = b; by_cases a = I <;> simp [*]]
      refine congrArg _ (lcv_congr _ fun e m => lo _ ?_)
      simp only [Wl, List.mem_append, List.mem_map, List.mem_filter] at m
      rcases m with (⟨y, ⟨p, -⟩, rfl⟩ | ⟨y, -, rfl⟩) | ⟨y, ⟨p, -⟩, rfl⟩
      · have := of_decide_eq_true (List.all_eq_true.1 w3 y p); dsimp only; omega
      · dsimp only; omega
      · exact of_decide_eq_true (List.all_eq_true.1 w4 y p)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
      rw [Array.getD_eq_getD_getElem?]
      cases z : (tabB b B Cn ib)[k]?
      exacts [rfl, tb _ (Array.mem_of_getElem? z)]
  · have := List.all_eq_true.1 h4 r m
    simp only [Bool.and_eq_true] at this
    exact (dot_ok D H _ _ this.1.1).trans ((hh _ this.2).trans (sub_ok D H _ _ this.1.2).symm)
theorem flB_onTab {f vs Q} {X : Xp} (l : loads c X n = true) (h : leB b Cn D H c id f vs Q = true) (g : gateOk b (parseB b).d (parseB b).sel = true)
    (R : RelB b (parseB b) Cn v x) : OnTab (table X n) X.NB id (d4 x 0) (wit D H (extB b (parseB b) Cn v)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := leB_sound h g R
  have : wd c 2 = wd c 1 + X.NB := by simp only [loads, Bool.and_eq_true, decide_eq_true_eq] at l; exact l.1.1.2
  exact ⟨a1, fun I e => a2 I (by omega), (loads_iff l _).1 a3, a4, a5⟩
end LayoutChecks
#print axioms LayoutChecks.leB_sound
#print axioms LayoutChecks.flB_onTab
