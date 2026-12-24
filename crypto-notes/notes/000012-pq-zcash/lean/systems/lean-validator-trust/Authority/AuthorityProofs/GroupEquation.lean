import Validator.ValidatorProofs.RefStrings
/-! eqB, with the calls of the group's rt named. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 4000
namespace ByteValidator
def EqB1 : Prop := ∀ (P : PFile) (fw fa : ℕ) (T : Tables) (a : ℕ → St) (Kn : St → Prop) (W : ℕ → ℕ → F) (w : ℕ → F) (x : Stmt) (o : Octet),
  P.fixedOk fw fa T = true → P.Agree fw T → (∀ m < P.ncall, Kn (mid (a m) 3)) → (∀ j < P.nr, P.row fw (xOf a) (W j) j = 0) →
  (∀ j k, W j (4 * k) = w k) → (∀ j k, 40 ≤ j → W j (4 * k + 1) = 0) → (∀ j k, j < fa ∨ P.az.size ≤ j → W j (4 * k + 3) = 0) →
  x.Fits → Low w x (o.places.getD · 0) → o.places.length = 40 → (∀ i < 7, ((o.pts.getD i []).drop 64).take 60 = sl x.stub (60 * i) 60) →
  T.NPW = 113 ∧ ∃ b : Body, b.rt = ReferenceRows.str a (ReferenceRows.h0 T + 4) 30 ∧ o.Sp (Spelled 3 Kn) (x.g % 8) b ∧ Alg T w b.c1 b.rt b.m ∧ b.c1.length = 1903 ∧ Tie (Spelled 3 Kn) x (portsAt b.c1) ∧
    ∀ p ∈ o.places, ∃ q < 40, o.places.getD q 0 = p ∧
      ColOk T (fun j => w (T.PC + 64 * T.NB * q + j)) (fun k => W q (4 * k + 1)) (b.m 1) (b.m 6) (b.col p)
attribute [local irreducible] ReferenceRows.str
open ReferenceRows in
theorem eqB1 : EqB1 := fun P fw fa T a Kn W w x o fx ag kn rw0 w0 w1 w3 fit low len dg => by
  simp only [PFile.fixedOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at fx
  obtain ⟨⟨⟨⟨⟨⟨n1, n3⟩, nN⟩, lk⟩, -⟩, -⟩, fx⟩ := fx
  have ag : ∀ j, j < fa ∨ P.az.size ≤ j → P.agree fw T (xOf a) (W j) = true := fun j l => by
    have := ag (xOf a) (W j)
    rwa [show cut3 (W j) = W j from funext fun k => by
      unfold cut3; split; exacts [by rw [show k = 4 * (k / 4) + 3 by omega, w3 j _ l], rfl]] at this
  simp only [PFile.agree, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ag
  have m0 : ∀ j, 40 ≤ j → (msg T).ev (xOf a) (W j) = 0 := fun j l => by
    simp only [msg, ev_add, ev_sum, ev_mul, ev_pub, w1 j _ l, mul_zero, sum_const_zero, add_zero]
  have rz : ∀ e j, (some e, j) ∈ rows T → e.ev (xOf a) (W j) + (msg T).ev (xOf a) (W j) = 0 := fun e j m => by
    obtain ⟨⟨⟨l1, l2⟩, l3⟩, -⟩ := fx _ m
    have := rw0 j (Nat.lt_add_right _ l2)
    rwa [PFile.row, if_pos l2, if_neg (by simp [l3]), (ag j (.inl l1)).2, beq_iff_eq.1 ((ag j (.inl l1)).1 _ m)] at this
  have cm : ∀ q < 40, (some (col T q), q) ∈ rows T := fun q l => List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_range.2 l, rfl⟩)
  have R : ∀ e ∈ rest T, Z a w e := by
    rintro _ m e rfl
    obtain ⟨i, l, y⟩ := List.getElem_of_mem m
    have := rz e (40 + i) (List.mem_append_right _ (List.mk_add_mem_zipIdx_iff_getElem?.2 (by rw [← y, List.getElem?_eq_getElem])))
    exact ⟨_, w0 _, by rwa [m0 _ (by omega), add_zero] at this⟩
  have L := linked_ok a P lk fun j l => by
    have := rw0 (P.az.size + j) (Nat.add_lt_add_left l _)
    have u : 39 < P.az.size := (fx _ (cm 39 (by decide))).1.1.2
    rwa [PFile.row, if_neg (by omega), (ag _ (.inr (by omega))).2, m0 _ (by omega), add_zero, Nat.add_sub_cancel_left] at this
  simp only [links, Lks_app] at L
  simp only [rest, List.forall_mem_append] at R
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := L
  obtain ⟨R1, R2, R3, R4, R5, R6⟩ := R
  simp only [Lks_rng, Lks_app] at L1 L5 L6
  simp only [mem_rng, List.forall_mem_append, ReferenceRows.round, List.forall_mem_cons] at R1 R2 R3 R4 R5
  have c6 : ∀ i ≤ 6, cl T i + 10 ≤ P.ncall := fun i l => by have := cl_mono (T := T) l; omega
  have c0 : h0 T + 48 + 10 ≤ P.ncall := c6 0 (by omega)
  have nc1 := node kn L3 (by omega)
  have nrt := node kn L2 (by omega)
  have lens := fit.2.1
  simp only [List.map_cons, List.cons.injEq] at lens
  have top : ∀ i < 7, ∀ {u os s}, Node a Kn u (cl T i) → Path _ 64 os (H u) s → o.Under (Spelled 3 Kn) i (x.g % 8) os s := fun i l u os s g p => by
    obtain ⟨⟨r1, r2, r3⟩, -⟩ := R4 i l
    refine (climb kn g (x.g % 8) 3 (by have := c6 i (by omega); omega) fun h m => ⟨?_, ?_⟩).elim fun t ⟨y, z⟩ => ?_
    rotate_right
    · have ld : (sl x.stub (60 * i) 60).length = 60 := by simp [sl]; omega
      rw [Octet.Under, dg i l]
      refine pre (digest_of (H_len _) ld fun k m => ?_) ld.ge (z p)
      obtain ⟨_, e, v⟩ := (r3 k m).1 _ rfl
      rwa [ev_add, ev_out y _ m, ev_w2, e, CharTwo.add_eq_zero, low.d i l k m] at v
    · by_cases b : h < 2
      · exact (L5 i l).1 h b
      · obtain rfl : h = 2 := by omega
        obtain ⟨_, -, v⟩ := r2 _ rfl
        rw [ev_add, ev_view, ev_cst, CharTwo.add_eq_zero] at v
        exact List.forall_mem_cons.2 ⟨top_of l v, (L5 i l).2⟩
    · rw [← Nat.toNat_testBit, show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true m, Bool.true_and]
      exact prow_ok (r1 h m) (low.g h m)
  have urt : ∀ {os s}, Path _ 64 os (H (str a (h0 T + 4) 30)) s → o.Under (Spelled 3 Kn) 0 (x.g % 8) (1760 :: os) s := fun p =>
    top 0 (by decide) nc1 (nc1.step nrt (k := 220) rfl (by rw [str_len]; decide) (link_ok L4 (by decide)) p)
  have ix : ∀ p ∈ o.places, o.places.idxOf p < 40 ∧ o.places.getD (o.places.idxOf p) 0 = p := fun p m => by
    have := List.idxOf_lt_length_of_mem m
    exact ⟨len ▸ this, by rw [List.getD_eq_getElem _ _ this, List.getElem_idxOf]⟩
  have tt := fun t l => @tie _ _ _ _ T kn t l nN (Lks_rng.1 L7 t l) (R5 t l)
  have ln : ∀ d j, (x.nf d j).length = 32 := fun d j => by unfold Stmt.nf; split_ifs <;> omega
  refine ⟨n1, ⟨str a (h0 T + 35) 13, str a (h0 T + 4) 30, ms' a T, fun p => str a (cs T (o.places.idxOf p)) (nc T)⟩, rfl, ⟨top 0 (by decide) nc1 nc1.here, urt nrt.here, fun i l => ?_, fun p m => ?_⟩,
    alg R6 n3, str_len a _ 13, ⟨fun j l => tt j (by omega) (by omega) (ln 0 j) fun k m => ?_, fun p j l => ?_,
      tt 4 (by decide) nofun (by omega) fun k m => (low.a k m).1, tt 5 (by decide) nofun (by omega) fun k m => (low.a k m).2⟩,
    fun p m => ⟨_, (ix p m).1, (ix p m).2, col_ok (w0 _) (rz _ _ (cm _ (ix p m).1)) (R1 _ (by have := (ix p m).1; omega)).1⟩⟩
  · obtain ⟨l1, l2, l3⟩ := L6 i l
    have b := c6 (i + 1) l
    have e : cl T (i + 1) = ms T (i + 1) + nm T i + 1 := rfl
    have g := node kn l1 (by omega)
    have g' := node kn l2 (by omega)
    exact top (i + 1) (by omega) g' (g'.step g (k := 8) rfl (by rw [str_len]; decide) (link_ok l3 (by decide)) g.here)
  · obtain ⟨l, e⟩ := ix p m
    dsimp only
    generalize o.places.idxOf p = q at l e ⊢
    obtain ⟨⟨s1, s2⟩, s3, s4⟩ := low.pl q l
    simp only [e] at s1 s2 s3 s4
    have b := cs_lt (T := T) l
    have g := node kn (L1 q l).1 (by omega)
    obtain ⟨t, y, z⟩ := climb kn g p 10 (by omega) fun h m => ⟨(L1 q l).2 h m, Nat.toNat_testBit p h ▸ prow_ok ((R2 q l).1 h m) (s3 h m)⟩
    refine urt (nrt.step y (k := 2 * (7 + 4 * (p / 1024))) (by omega) (by rw [str_len]; omega) (fun i m => (words_lane (fun k n => ?_) i m).trans (y.2 i m))
      (by simpa only [List.append_nil] using z g.here))
    obtain ⟨_, e, v⟩ := (R3 q l k n).1 _ rfl
    rw [ev_add, ev_out y _ n, CharTwo.add_eq_zero, lin_XB, ev_sum, sum_eq_single_of_mem (p / 1024 - q) (mem_range.2 (by omega)) fun j u ne => by
      rw [ev_mul, ev_w2, e, s4 j (mem_range.1 u), if_neg (by omega), zero_mul]] at v
    rw [v, ev_mul, ev_w2, e, s4 _ (by omega), if_pos (by omega), one_mul, ev_wd _ _ 30 (by omega), lin_XB, Nat.add_sub_cancel' s1]
  · rw [nameW, if_pos (by omega), low.nf j (by omega) k m, show j / 2 = 0 by omega, Nat.mod_eq_of_lt l]
  · have := tt (2 + j) (by omega) (fun _ => low.p p) (ln 1 j) fun k m => by
      rw [nameW, if_pos (by omega), low.nf _ (by omega) k m, show (2 + j) / 2 = 1 by omega, show (2 + j) % 2 = j by omega]
    rwa [show 64 + 64 * (2 + j) = 192 + 64 * j by omega] at this
end ByteValidator
