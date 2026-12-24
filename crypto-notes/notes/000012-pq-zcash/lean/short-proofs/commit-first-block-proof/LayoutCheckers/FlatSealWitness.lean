import LayoutCheckers.FlatSealChecker
import LayoutCheckers.JoinedLayoutOnTab
/-! The flat seal: the flat proof's rows on the dump give a witness of the FILE (no expanded circuit), with id, rank and M_7. -/
set_option linter.deprecated false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits Leaf Bits
structure Seal (c : ByteArray) (id rk : Nat) (y : Dg) (w : Nat → K) : Prop where
  one : w 168 = 1#64
  bk : ∀ I < wd c 2, BK RealLg (blk w I)
  rows : (glueC c).Sat w
  pub : d4 w 169 = y
  id : w 173 = .ofNat 64 id
  rank : w 174 = .ofNat 64 rk
  m7 : w 175 = 0#64
  lf : ∀ I < wd c 2, (w (256 * I + 167)).getLsbD 56 = true ∨ w (256 * I + 167) = 0#64
  col : ∀ r ∈ rowsG (glueC c), ∀ y ∈ cols r, y / 256 < wd c 2 ∧ 166 ≤ y % 256 ∧ (184 ≤ y % 256 → y % 256 < 188 → (w (256 * (y / 256) + 167)).getLsbD 56 = true)
theorem kl_cons (v : Nat → K) (e l) : (lcv v (kl (e :: l))).c0 = kmul e.2 (v e.1) ^^^ (lcv v (kl l)).c0 := by
  have : lcv v (kl (e :: l)) = kT (kmul e.2 (v e.1) ^^^ (lcv v (kl l)).c0) := by rw [← kT_add, ← kT_mul, ← kl_kT v l]; rfl
  rw [this]; rfl
theorem on56_ok {o ib} {w : Nat → K} (o1 : w o = 1#64) (hb : ∀ i, ib i = true → w i = 0#64 ∨ w i = 1#64) :
    ∀ l r, on56 o ib l = some r → (lcv w (kl l)).c0.getLsbD 56 = r
  | [], r, e => by simp only [on56, Option.some.injEq] at e; subst e; simp [kl, T.zero]
  | a :: l, r, e => by
    simp only [on56, Option.bind_eq_some_iff] at e
    obtain ⟨q, e1, e2⟩ := e
    rw [kl_cons, BitVec.getLsbD_xor, on56_ok o1 hb l q e1]
    split at e2
    · next p => rw [p, o1, kmul_one]; exact Option.some.inj e2
    · split at e2
      · next p =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at p
        rcases hb _ p.1 with z | z <;> rw [z]
        · rw [kmul_zero]; simpa using Option.some.inj e2
        · rw [kmul_one, p.2]; simpa using Option.some.inj e2
      · exact nomatch e2
variable {D : Nat → List (Nat × K)} {H : Nat → HB} {v x : Nat → K} {c b c' b' cj : ByteArray} {Cn id k n : Nat} {cid : List K} {s : List Nat}
theorem flS_seal {f vs Q pi rk} (zb : wd c 1 = 0) (ex : extS b Cn D c rk f = true) (h : leC b Cn D H c id k pi f vs Q = true) (g : gateOk b (parseB b).d (parseB b).sel = true)
    (R : RelB b (parseB b) Cn v x) (pb : ∀ i < 4, lcv v (G (parseB b).d 3 (k + i) 0) = kT (x (k + i))) :
    Seal c id rk (d4 x k) (wit D H (extB b (parseB b) Cn v)) := by
  simp only [leC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, w1, w2⟩, w3⟩, w4⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [extS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at ex
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := ex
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
  have P : ∀ i < 4, wit D H w (169 + i) = x (k + i) := fun i e => by
    have := List.all_eq_true.1 h3 i (List.mem_range.2 e)
    rw [Bool.and_eq_true] at this
    rw [E (by omega) this.1, lcv_congr _ fun e m => lo _ (of_decide_eq_true (List.all_eq_true.1 this.2 e m)), pb i e]; rfl
  have W : ∀ {j}, j % 256 < 190 → wit D H w j = dv D w j := fun p => if_neg (by simp [free]; omega)
  have N : ∀ I, on56 (1024 * Cn) ib (D (256 * I + 167)) = some true → (wit D H w (256 * I + 167)).getLsbD 56 = true := fun I e => by
    rw [W (by omega)]; exact on56_ok o1 hb _ _ e
  refine ⟨by rw [E (by omega) h1, lcv_var]; exact o1, fun I e => ?_, (rowsG_iff _ _).1 fun r m => ?_,
    by rw [d4, d4, P 0, P 1, P 2, P 3] <;> first | rfl | omega, by rw [E (by omega) h2, lcv_cons, o1]; exact congrArg T.c0 ((fadd_zero _).trans (fmul_one _)),
    by rw [W (by omega), dv, x1, kl_cons, o1]; simp [kl, T.zero], by rw [W (by omega), dv, x2]; rfl,
    fun I e => (x3 I e).imp (N I) fun z => by rw [W (by omega), dv, z]; rfl,
    fun r m y p => ⟨(x4 r m y p).1.1.1, (x4 r m y p).1.1.2, fun u t => N _ (by rcases (x4 r m y p).2 with (z | z) | z; exact z; omega; omega)⟩⟩
  · have t := List.all_eq_true.1 h5 I (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    obtain ⟨lt, t⟩ := t
    rw [← wit_shift D H w I (pi I)]
    generalize vs I = vI at *; generalize Q _ I = qI at *; generalize I = I0 at *; generalize pi I0 = I at *
    refine blkB_ok _ _ _ hh (hO I) ?_ t (mux_ok _ o1 hb (by omega) hh (fun q m => ?_) (hO I))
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
/-- the extracted words: a function of dump, shape, hints and cells -/
def witS (b : ByteArray) (s : List Nat) (h : Hint) (v : Nat → K) : Nat → K := wit h.D h.H (extB b (parseB b) (cnOf s) v)
theorem admitS_ok {h rk} (a : admitS cid s b c id rk h = true) : cidS (hdS s c) s[29]! c b = cid ∧ framed c = true ∧
    (RelB b (parseB b) (cnOf s) v x → Seal c id rk (d4 x 0) (witS b s h v)) := by
  simp only [admitS, Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨a1, -⟩, a2⟩, a3⟩, a4⟩, a5⟩, -⟩ := a
  have z : wd c 1 = 0 := by simp only [framed, Bool.and_eq_true, decide_eq_true_eq] at a2; exact a2.1.1.1.1.2
  exact ⟨a1, a2, fun R => flS_seal z a3 a4 a5 R fun i e => by rw [Nat.zero_add]; exact R.pub i e⟩
/-- **cid binds**: equal cid gives equal header, file and dump words, or a collision between two calls made in computing the two cids -/
theorem cidS_binds {h h' l l'} (e : cidS h l c b = cidS h' l' c' b') (hl : l < 16 ∧ l' < 16) (hh : h.length ≤ 48 ∧ h'.length ≤ 48)
    (hs : c.size < 2 ^ 32 ∧ b.size < 2 ^ 32 ∧ c'.size < 2 ^ 32 ∧ b'.size < 2 ^ 32) (h9 : h.getD 9 0 = c.size / 8 ∧ h'.getD 9 0 = c'.size / 8) :
    (∀ i, BitVec.ofNat 64 (h.getD i 0) = .ofNat 64 (h'.getD i 0) ∧ BitVec.ofNat 64 (wd c i) = .ofNat 64 (wd c' i) ∧
      BitVec.ofNat 64 (wd b i) = .ofNat 64 (wd b' i)) ∨ Col [0, 0, 0, 0] (msgS h l c b) (msgS h' l' c' b') := by
  have hd : ∀ h l (c b : ByteArray), l < 16 → c.size < 2 ^ 32 → b.size < 2 ^ 32 →
      ∃ B t, msgS h l c b = B :: t ∧ kj B = 167 * 2 ^ 32 ∧ ∀ A ∈ t, kj A ≠ 167 * 2 ^ 32 := fun h l c b p q r => by
    have t : ∀ w j, kj (List.map w (List.range 16) ++ [.ofNat 64 (j + 167 * 2 ^ 32 + l * 2 ^ 52 + 0x9f * 2 ^ 56)]) = (j + 167 * 2 ^ 32) % 2 ^ 40 := fun w j => by
      rw [kj, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero, BitVec.toNat_ofNat]
      omega
    refine ⟨_, _ :: _ :: (blks (wd c) (c.size / 8) 168 l ++ (blks (wd b) (b.size / 8) 170 l ++ blks ([b.size / 8].getD · 0) 1 160 l)), rfl, t _ 0, fun A m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact (t _ 1).trans_ne (by decide)
    rcases List.mem_cons.1 m with rfl | m
    · exact (t _ 2).trans_ne (by decide)
    · simp only [List.mem_append] at m
      rcases m with m | m | m <;> obtain ⟨j, hj, y⟩ := kj_mem (by omega) (by omega) p m <;> omega
  obtain ⟨B, t, a1, a2, a3⟩ := hd h l c b hl.1 hs.1 hs.2.1
  obtain ⟨B', t', b1, b2, b3⟩ := hd h' l' c' b' hl.2 hs.2.2.1 hs.2.2.2
  refine (or_assoc.2 (md _ _ _ e)).imp_left fun y => ?_
  have y : msgS h l c b = msgS h' l' c' b' := by
    rw [a1, b1] at y ⊢
    rcases y with y | y <;> rcases List.suffix_cons_iff.1 y with y | y
    exacts [y, absurd a2 (b3 _ (y.subset (by simp))), y.symm, absurd b2 (a3 _ (y.subset (by simp)))]
  obtain ⟨y1, y⟩ := List.append_inj y (by simp [blks])
  have z1 := blks_inj y1 (fun i k => List.getD_eq_default _ _ (by omega)) fun i k => List.getD_eq_default _ _ (by omega)
  have z9 := congrArg BitVec.toNat (z1 9)
  simp only [h9, BitVec.toNat_ofNat] at z9
  obtain ⟨y2, y3⟩ := List.append_inj y (by simp only [blks, List.length_map, List.length_range]; omega)
  have y3 := (List.append_inj' y3 (by simp [blks])).1
  have w : ∀ (c : ByteArray) i, c.size / 8 ≤ i → wd c i = 0 := fun c i k => ite_eq_right (by omega)
  exact fun i => ⟨z1 i, blks_inj y2 (w _) (w _) i, blks_inj y3 (w _) (w _) i⟩
end LayoutChecks
#print axioms LayoutChecks.admitS_ok
#print axioms LayoutChecks.cidS_binds
