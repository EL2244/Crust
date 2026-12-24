import LayoutCheckers.JoinedLayoutChecker
import LayoutCheckers.AdmissionBinding
import LayoutCheckers.FileWitness
/-! The rows on one dump give OnTab for each circuit, by role. The product circuit is hashed, never read. -/
set_option linter.deprecated false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits Leaf Bits
theorem wit_shift (D : Nat → List (Nat × K)) (H : Nat → HB) (v : Nat → K) (I J : Nat) :
    blk (wit (fun y => D (y + 256 * I - 256 * J)) (fun y => H (y + I - J)) v) J = blk (wit D H v) I := by
  funext j
  have m : (256 * J + j) % 256 = (256 * I + j) % 256 := by omega
  have fr : free (fun y => H (y + I - J)) (256 * J + j) = free H (256 * I + j) := by
    simp only [free, m, show (256 * J + j) / 256 + I - J = (256 * I + j) / 256 by omega]
  rw [blk, blk, wit, wit, fr]
  simp only [dv, m,
    show 256 * J + j + 256 * I - 256 * J = 256 * I + j by omega, show 256 * ((256 * J + j) / 256) + 188 + 256 * I - 256 * J = 256 * ((256 * I + j) / 256) + 188 by omega,
    show 256 * ((256 * J + j) / 256) + 189 + 256 * I - 256 * J = 256 * ((256 * I + j) / 256) + 189 by omega]
variable {D : Nat → List (Nat × K)} {H : Nat → HB} {v x : Nat → K} {c b c' b' cj : ByteArray} {Cn id k n : Nat} {cid : List K} {s : List Nat}
theorem leC_sound {f vs Q pi} (h : leC b Cn D H c id k pi f vs Q = true) (g : gateOk b (parseB b).d (parseB b).sel = true)
    (R : RelB b (parseB b) Cn v x) (pb : ∀ i < 4, lcv v (G (parseB b).d 3 (k + i) 0) = kT (x (k + i))) :
    FileWit c id (fun i => x (k + i)) (wit D H (extB b (parseB b) Cn v)) := by
  simp only [leC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, w1, w2⟩, w3⟩, w4⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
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
  refine ⟨by rw [E (by omega) h1, lcv_var]; exact o1, fun I e => ?_, (rowsG_iff _ _).1 fun r m => ?_, P,
    by rw [E (by omega) h2, lcv_cons, o1]; exact congrArg T.c0 ((fadd_zero _).trans (fmul_one _))⟩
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
theorem flC_onTab {f vs Q pi} {X : Xp} (l : loads c X n = true) (h : leC b Cn D H c id k pi f vs Q = true) (g : gateOk b (parseB b).d (parseB b).sel = true)
    (R : RelB b (parseB b) Cn v x) (pb : ∀ i < 4, lcv v (G (parseB b).d 3 (k + i) 0) = kT (x (k + i))) :
    OnTab (table X n) X.NB id (d4 x k) (wit D H (extB b (parseB b) Cn v)) := by
  obtain ⟨a1, a2, a3, P, a5⟩ := leC_sound h g R pb
  have : wd c 2 = wd c 1 + X.NB := by simp only [loads, Bool.and_eq_true, decide_eq_true_eq] at l; exact l.1.1.2
  exact ⟨a1, fun I e => a2 I (by omega), (loads_iff l _).1 a3,
    by rw [d4, d4, P 0, P 1, P 2, P 3] <;> first | rfl | omega, a5⟩
/-- the relation `RelB` of a layout with gates and bits, with as many public words as the shape's field nx -/
def RelC (b : ByteArray) (s : List Nat) (v x : Nat → K) : Prop := RelB b (parseB b) (cnOf s) v x ∧ ∀ i < s[25]!, lcv v (G (parseB b).d 3 i 0) = kT (x i)
theorem admitC_ok {h X} (a : admitC cid s cj b c id k h = true) : cidC (hdC s cj) s[29]! cj b = cid ∧
    (loads c X n = true → RelC b s v x → ∃ w, OnTab (table X n) X.NB id (d4 x k) w) := by
  simp only [admitC, Bool.and_eq_true, decide_eq_true_eq] at a
  exact ⟨a.1.1.1.1, fun l R => ⟨_, flC_onTab l a.1.1.2 a.1.2 R.1 fun i e => R.2 _ (by have := a.1.1.1.2.1; omega)⟩⟩
/-- three trees (k = 0) and each file of a product (k = 0, 4): the hints turn the slots into a witness for the file -/
theorem admitC_file {h} (a : admitC cid s cj b c id k h = true) (R : RelC b s v x) :
    FileWit c id (fun i => x (k + i)) (wit h.D h.H (extB b (parseB b) (cnOf s) v)) := by
  simp only [admitC, Bool.and_eq_true, decide_eq_true_eq] at a
  exact leC_sound a.1.1.2 a.1.2 R.1 fun i e => R.2 _ (by have := a.1.1.1.2.1; omega)
/-- **product leaf**: words 0-3 are an item of c (id 8), words 4-7 an item of c' (id 10) -/
theorem joined_ok {h h' X X'} (a : admitC cid s cj b c 8 0 h = true) (a' : admitC cid s cj b c' 10 4 h' = true) (l : loads c X n = true) (l' : loads c' X' n = true)
    (R : RelC b s v x) : (∃ w, OnTab (table X n) X.NB 8 (d4 x 0) w) ∧ ∃ w, OnTab (table X' n) X'.NB 10 (d4 x 4) w :=
  ⟨(admitC_ok a).2 l R, (admitC_ok a').2 l' R⟩
/-- **cid binds**: equal cid gives equal header, file and dump words, or a collision between two calls made in computing the two cids -/
theorem cidC_binds {h h' l l'} (e : cidC h l c b = cidC h' l' c' b') (hl : l < 16 ∧ l' < 16) (hh : h.length ≤ 48 ∧ h'.length ≤ 48)
    (hs : c.size < 2 ^ 32 ∧ b.size < 2 ^ 32 ∧ c'.size < 2 ^ 32 ∧ b'.size < 2 ^ 32) (h9 : h.getD 9 0 = c.size / 8 ∧ h'.getD 9 0 = c'.size / 8) :
    (∀ i, BitVec.ofNat 64 (h.getD i 0) = .ofNat 64 (h'.getD i 0) ∧ BitVec.ofNat 64 (wd c i) = .ofNat 64 (wd c' i) ∧
      BitVec.ofNat 64 (wd b i) = .ofNat 64 (wd b' i)) ∨ Col [0, 0, 0, 0] (msgC h l c b) (msgC h' l' c' b') := by
  have hd : ∀ h l (c b : ByteArray), l < 16 → c.size < 2 ^ 32 → b.size < 2 ^ 32 →
      ∃ B t, msgC h l c b = B :: t ∧ kj B = 7 * 2 ^ 32 ∧ ∀ A ∈ t, kj A ≠ 7 * 2 ^ 32 := fun h l c b p q r => by
    have t : ∀ w j, kj (List.map w (List.range 16) ++ [.ofNat 64 (j + 7 * 2 ^ 32 + l * 2 ^ 52 + 0x9f * 2 ^ 56)]) = (j + 7 * 2 ^ 32) % 2 ^ 40 := fun w j => by
      rw [kj, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero, BitVec.toNat_ofNat]
      omega
    refine ⟨_, _ :: _ :: (blks (wd c) (c.size / 8) 8 l ++ (blks (wd b) (b.size / 8) 10 l ++ blks ([b.size / 8].getD · 0) 1 0 l)), rfl, t _ 0, fun A m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact (t _ 1).trans_ne (by decide)
    rcases List.mem_cons.1 m with rfl | m
    · exact (t _ 2).trans_ne (by decide)
    · simp only [List.mem_append] at m
      rcases m with m | m | m <;> obtain ⟨j, hj, y⟩ := kj_mem (by omega) (by omega) p m <;> omega
  obtain ⟨B, t, a1, a2, a3⟩ := hd h l c b hl.1 hs.1 hs.2.1
  obtain ⟨B', t', b1, b2, b3⟩ := hd h' l' c' b' hl.2 hs.2.2.1 hs.2.2.2
  refine (or_assoc.2 (md _ _ _ e)).imp_left fun y => ?_
  have y : msgC h l c b = msgC h' l' c' b' := by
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
#print axioms LayoutChecks.admitC_ok
#print axioms LayoutChecks.joined_ok
#print axioms LayoutChecks.cidC_binds
#print axioms LayoutChecks.admitC_file
