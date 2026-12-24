import FlatLedger.HonestLine
import FlatLedger.RealWidthJoin
import FlatLedger.RealWidthSpend
/-! Kit, Line and At hold at real widths on a run that pays: the deposit and the spend of toyS, each with a compiled
wallet proof of the real sizes, made by the honest prover with real grinding. The hash is the toy H1, and the
constraints of a type can be met for one statement only. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace FlatLedger.Gate
open Par
variable {W : Type} [AddCommGroup W] [Module F W] {P : Par W} [AddCommGroup P.K] [Module F P.K] {Φ : Fmt P} {K : ℕ}
  {x : P.Stmt} {q : P.Ports}
/-- Bits for an input of epoch 0, real or dummy, that keep its path and its reads. -/
theorem in_exact (pub : Pub K x) {w : P.Wit} (h : Par.Rel x q w) (ks : w.Rng x.f) (i : ℕ) (hi : i < x.f.sd.n)
    (β : (w.ins i).β = 0) (len : (w.ins i).path.length = P.dE + P.dN)
    (rd : (w.ins i).real = false → ∀ f < P.ix x.f.l, ((w.ins i).read f).Gap (P.name (Φ.hh (Φ.base (w.ins i).s f + Φ.td))) ∧
      ((w.ins i).read f).path.length = P.dF ∧ x.R[f]? = some (P.climb true 0 (P.h (P.rcall ((w.ins i).read f))) ((w.ins i).read f).path)) :
    ∃ b : InB P, (InRows Φ K x q w.k i (w.op i) b ∧ b.op (P.kd w.vk w.uw) = w.op i ∧
      b.real = (if (w.ins i).real then 1 else 0) ∧ b.v = bits (w.ins i).v) ∧ b.wit.real = (w.ins i).real ∧
      ((w.ins i).real = false → b.wit.s = (w.ins i).s) ∧ b.wit.β = 0 ∧ b.wit.path = (w.ins i).path ∧
      ∀ f < P.ix x.f.l, b.wit.read f = (w.ins i).read f := by
  have vv : val 64 (bits (w.ins i).v) = (w.ins i).v := val_bits_lt ((h.vlt i hi).1.trans (by norm_num))
  have v0 : val 64 (bits 0) = 0 := val_bits_lt (by norm_num)
  obtain ⟨C, c1, c3⟩ := Climb.exact (P := P) false (P.leaf (w.op i).cm 0) (w.ins i).path
  have c2 := c1.sound.symm.trans (congrArg _ c3)
  rw [len] at c1 c2 c3
  have reads : ∀ y : ℕ → W, (∀ f < P.ix x.f.l, ((w.ins i).read f).Gap (P.name (y f)) ∧ ((w.ins i).read f).path.length = P.dF ∧
      x.R[f]? = some (P.climb true 0 (P.h (P.rcall ((w.ins i).read f))) ((w.ins i).read f).path)) →
      ∀ f, ∃ r : RdB W, r.Rows P (bits (P.name (y f))) (mux (thr 0 f) (P.fileRoot []) (x.R.getD f (P.fileRoot []))) ∧
        (f < P.ix x.f.l → r.rd P = (w.ins i).read f) := fun y hy f => by
    rw [thr, if_pos (Nat.zero_le _), mux_one]
    by_cases c : f < P.ix x.f.l
    · obtain ⟨g, l, e⟩ := hy f c
      obtain ⟨r, a, b⟩ := RdB.exact (P := P) _ ((ks i hi).2.2.2 f c).1 (bits (P.name (y f))) (by rw [name_val Φ]; exact g) l
      exact ⟨r, by rw [List.getD_eq_getElem?_getD, e]; exact a, fun _ => b⟩
    · obtain ⟨r, a⟩ := RdB.idle (P := P) Φ.top (bits (P.name (y f))) (by rw [name_val Φ]; exact P.fmt_pos _)
        (by rw [name_val Φ]; exact P.fmt_lt _)
      exact ⟨r, by rw [List.getD_eq_default _ _ (pub.len ▸ not_lt.mp c)]; exact a, fun d => absurd d c⟩
  have age : ∀ f < K, Age (bits f) (bits 0) (thr 0 f) := fun f hf => by
    have K56 := pub.K56
    have vf : val 64 (bits f) = f := val_bits_lt (by omega)
    rw [age_iff (by omega) (by omega), v0, vf]
  have y0 := h.y0 i hi; have y1 := h.y1 i hi
  rw [Φ.zero] at y1
  have op : ∀ r s lv rd, InB.op (P := P) ⟨r, (w.ins i).bl, (w.ins i).nk, (w.ins i).rcm, s, bits (w.ins i).v, bits 0,
      bits (w.ins i).a, bits (w.ins i).j, C, lv, rd⟩ (P.kd w.vk w.uw) = w.op i := fun _ _ _ _ => by
    rw [InB.op, vv, val_bits_lt (ks i hi).1, val_bits_lt (ks i hi).2.1]; rfl
  cases r : (w.ins i).real
  · choose rb h1 h2 using reads _ (rd r)
    simp only [Par.Wit.ycall, r, Bool.false_eq_true, if_false, Φ.dm] at y0 y1
    refine ⟨⟨0, (w.ins i).bl, (w.ins i).nk, (w.ins i).rcm, (w.ins i).s, bits (w.ins i).v, bits 0, bits (w.ins i).a,
      bits (w.ins i).j, C, thr 0, rb⟩, ⟨⟨fill_bits (h.vlt i hi).1, fill_bits (by norm_num), by rw [v0]; exact c1, zero_smul _ _,
      zero_smul _ _, zero_smul _ _, fun z _ => ?_, ?_, ?_, age, fun f _ => ?_⟩, op _ _ _ _, rfl, rfl⟩,
      (by decide : decide ((0 : F) = 1) = false), fun _ => rfl, v0, c3, h2⟩
    · simp [h.dummy i hi r, bits]
    · simpa using y0
    · rw [y1]; split_ifs <;> simp
    · rw [zero_smul, add_zero]; exact h1 f
  · choose rb h1 h2 using reads (w.op i).y fun f hf => h.read i hi r f (β ▸ Nat.zero_le _) hf
    simp only [Par.Wit.ycall, r, if_true, Φ.nf] at y0 y1
    refine ⟨⟨1, (w.ins i).bl, (w.ins i).nk, (w.ins i).rcm, (w.op i).kx, bits (w.ins i).v, bits 0, bits (w.ins i).a,
      bits (w.ins i).j, C, thr 0, rb⟩, ⟨⟨fill_bits (h.vlt i hi).1, fill_bits (by norm_num), by rw [v0]; exact c1,
      (kill_iff _ _ _).mpr fun _ => c2.trans (β ▸ (h.path i hi r).2.2), (kill_iff _ _ _).mpr fun _ => rfl,
      (kill_iff _ _ _).mpr fun _ => (h.wr i hi r).trans (Φ.xor _ _), fun z _ => ?_, ?_, ?_, age, fun f _ => ?_⟩, op _ _ _ _, rfl, rfl⟩,
      (by decide : decide ((1 : F) = 1) = true), nofun, v0, c3, h2⟩
    · rw [add_self', zero_mul]
    · simpa using y0
    · rw [y1]; split_ifs <;> simp
    · rw [one_smul, ← Φ.nf]; exact h1 f
omit [AddCommGroup W] [Module F W] [AddCommGroup P.K] [Module F P.K] in
theorem calls_congr {w w' : P.Wit} {f : P.Form} (n0 : 0 < f.sd.n)
    (e : w.vk = w'.vk ∧ w.uw = w'.uw ∧ w.θ = w'.θ ∧ w.w = w'.w ∧ w.cap = w'.cap ∧ w.lmax = w'.lmax ∧ w.ow = w'.ow)
    (h : ∀ i < f.sd.n, w.v' i = w'.v' i ∧ w.op i = w'.op i ∧ (w.ins i).real = (w'.ins i).real ∧
      ((w'.ins i).real = false → (w.ins i).s = (w'.ins i).s) ∧ (w.ins i).β = (w'.ins i).β ∧ (w.ins i).path = (w'.ins i).path ∧
      ∀ g < P.ix f.l, (w.ins i).read g = (w'.ins i).read g) : w.calls f = w'.calls f := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  have c : ∀ i < f.sd.n, w.c i = w'.c i := fun i hi => by rw [Wit.c, Wit.c, (h i hi).2.1, (h i hi).2.2.1]
  have d : ∀ i ≤ f.sd.n, (w.plan f.sd).D i = (w'.plan f.sd).D i := fun i => by
    induction i with
    | zero => intro _; simp only [Plan.D, Wit.plan, e4, e5, e6, e7]
    | succ i ih => intro hi; rw [Plan.D, Plan.D, ih (by omega)]; exact congrArg (fun z => P.h (.D _ z _)) (c i hi)
  have y : ∀ i < f.sd.n, ∀ g, w.ycall i g = w'.ycall i g := fun i hi g => by
    rw [Wit.ycall, Wit.ycall, (h i hi).2.1, (h i hi).2.2.1]
    cases r : (w'.ins i).real
    · rw [(h i hi).2.2.2.1 r]
    · rfl
  rw [Wit.calls, Wit.calls, e1, e2]
  congr 1
  · congr 1
    have := d _ le_rfl
    simp only [Plan.calls, Wit.plan, e3, e4, e5, e6, e7] at this d ⊢
    rw [this]
    exact congrArg _ (List.map_congr_left fun i hi => by
      have hi := List.mem_range.mp hi; rw [d i hi.le, c i hi])
  · refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    obtain ⟨a1, a2, -, -, a5, a6, a7⟩ := h i hi
    rw [Wit.inCalls, Wit.inCalls, a1, a2, a5, a6, y i hi, y i hi, e7]
    exact congrArg _ (List.flatMap_congr fun g hg => by rw [a7 g (List.mem_range.mp hg)])
end FlatLedger.Gate

namespace FlatLedger.SpendWidths
open Par Gate Gate.OneCallLayout Honest
def one : Bv 512 := fun _ => 1
/-- The witnesses of toyS, with a path of full depth for each dummy. -/
noncomputable def w' (b : Bool) : P.Wit := { w b with
  ins := fun i => { (w b).ins i with path := if ((w b).ins i).real then ((w b).ins i).path else List.replicate 39 (true, one) } }
noncomputable def xs : ℕ → Bv 512
  | 0 => P.leaf ((w true).op 0).cm 0
  | d+1 => P.h (.nd false (d + 1) one (xs d))
def Idle (c : Cl) : Prop := ∃ d < 39, c = .nd false (d + 1) one (xs d)
theorem idle (k) : ∀ d, d + k ≤ 39 → ∀ c ∈ P.pcalls false d (xs d) (List.replicate k (true, one)), Idle c := by
  induction k with
  | zero => exact fun _ _ _ h => nomatch h
  | succ k ih =>
    intro d hd c h
    rcases List.mem_cons.mp h with rfl | h
    exacts [⟨d, by omega, rfl⟩, ih (d + 1) (by omega) c h]
theorem cw' (b) : ∀ c ∈ (w' b).calls (f b), Can c ∨ Idle c := by
  intro c hc
  have k := cw b c
  simp only [Wit.calls, Wit.inCalls, List.mem_append, List.mem_flatMap] at hc k
  rcases hc with hc | ⟨i, hi, (hc | hc) | hc⟩
  · exact .inl (k (.inl hc))
  · exact .inl (k (.inr ⟨i, hi, .inl (.inl hc)⟩))
  · rcases ins b i with ⟨x, -⟩ | ⟨rfl, rfl⟩
    · simp only [w', Wit.op, x] at hc
      exact .inr (idle 39 0 le_rfl c hc)
    · exact .inl (k (.inr ⟨1, hi, .inl (.inr hc)⟩))
  · exact .inl (k (.inr ⟨i, hi, .inr hc⟩))
theorem bit0 (s) : ex (H1 s) 0 = 0 := by rw [H1_def, ex_res (by omega), cat, if_pos (by omega)]; rfl
theorem apart {c c'} (a : Can c ∨ Idle c) (b : Can c' ∨ Idle c') (e : P.cut (P.h c) = P.cut (P.h c')) : c = c' := by
  have e : ∀ i < 456, ex (P.h c) i = ex (P.h c') i := fun i hi => congrFun e ⟨i, hi⟩
  have mix : ∀ {c c'}, Can c → Idle c' → (∀ i < 456, ex (P.h c) i = ex (P.h c') i) → False := by
    rintro c _ ⟨-, -, b, -, a⟩ ⟨d, -, rfl⟩ e
    have t : tag c % 2 ^ 5 = 23 := tags fun i hi => e _ (by omega)
    rw [t] at a
    have k := e (57 + 0 + 1) (by omega)
    rw [a] at k
    have nd : ∀ t x y, ex (P.h (.nd false t x y)) (57 + 0 + 1) = ex x 0 := fun t x y => deep (ex x) (ex y) t 23 (i := 0) (by omega)
    have k := (nd _ _ _).symm.trans (k.trans (nd _ _ _))
    have z : ∀ d p, p = 0 ∨ p = 2 → ex (P.tn false (lf false) d p) 0 = 0 := by
      rintro (_ | d) p hp
      · rcases hp with rfl | rfl
        · rw [Par.tn, lf0, ocm]
          change ex (OneCallLayout.lf (res CmWidth.w (ex (H1 _))) 0) 0 = 0
          have := CmWidth.lo
          rw [OneCallLayout.lf, ex_res (by omega), cat, if_pos (by omega), ex_res (by omega), bit0]
        · rw [Par.tn, lfN 2 le_rfl]; rfl
      · exact bit0 _
    exact absurd ((z _ _ (by cases b <;> simp)).symm.trans k) (by decide)
  rcases a with a | a <;> rcases b with b | b
  · exact a.eq b fun i hi => e _ (by omega)
  · exact (mix a b e).elim
  · exact (mix b a fun i hi => (e i hi).symm).elim
  · obtain ⟨d, hd, rfl⟩ := a
    obtain ⟨d', hd', rfl⟩ := b
    change ∀ i < 456, ex (H1 (str 1088 (blk _ _ (d + 1) 23))) i = ex (H1 (str 1088 (blk _ _ (d' + 1) 23))) i at e
    rw [str_blk, str_blk] at e
    have := (sig fun i hi => e _ (by omega)).1
    obtain rfl : d = d' := by omega
    rfl
noncomputable def stm (b : Bool) : P.Stmt := stmt V.ch (f b)
theorem rel0 (b) : Rel (stm b) (q b) (w b) ∧ (w b).Rng (f b) := by
  obtain ⟨-, -, h, -⟩ := toyS
  obtain ⟨a, h⟩ := List.forall₂_cons.mp h
  cases b
  exacts [(List.forall₂_cons.mp h).1, a]
theorem rel' (b) : Rel (stm b) (q b) (w' b) ∧ (w' b).Rng (f b) := by
  obtain ⟨r, g⟩ := rel0 b
  refine ⟨{ r with path := fun i hi x => ?_ }, fun i hi => ⟨(g i hi).1, (g i hi).2.1, ?_, (g i hi).2.2.2⟩⟩
  · have := r.path i hi x
    have e : ((w' b).ins i).path = ((w b).ins i).path := if_pos x
    rw [e]; exact this
  · simp only [w']; split_ifs
    exacts [(g i hi).2.2.1, by simp]
theorem blk0 (y : Lane) (g) : blk y 0 g 11 + td = blk y 0 g 10 := by
  funext i; simp only [blk, td, Pi.add_apply, cat]
  split_ifs <;> simp [← add_assoc, add_self']
theorem pub (b) : Pub 512 (stm b) :=
  ⟨by simp [stm, stmt, fn], by simp [stm, stmt, fn], by simp [stm, stmt], by cases b <;> simp [stm, stmt, fl, ixl], by norm_num,
    by cases b <;> simp [stm, stmt, fl, ixl], by cases b <;> simp [stm, stmt, fl, l], (by norm_num : 1 < 2 ^ 51), (fmt b).vbal⟩
/-- Bits that meet the constraints on words, and whose calls are those of w'. -/
theorem bits_ex (b) : ∃ z, Rows (OneCallLayout.fmt Z) 512 (stm b) (q b) z ∧ z.wit.calls (f b) = (w' b).calls (f b) := by
  obtain ⟨r, g⟩ := rel' b
  have all := fun i (hi : i < (f b).sd.n) => in_exact (Φ := OneCallLayout.fmt Z) (pub b) r g i hi
    (by rcases ins b i with ⟨x, -⟩ | ⟨rfl, rfl⟩; exacts [by simp only [w', x]; rfl, rfl])
    (by
      rcases ins b i with ⟨x, -⟩ | ⟨rfl, rfl⟩
      exacts [by simp only [w', x]; rfl, (clb false 39).1])
    (fun d e he => by
      cases b
      · obtain rfl : e = 0 := by simpa [stm, stmt, fl, ixl] using he
        have k := (rel0 false).1.read 1 (by rw [show (stm false).f = f false from rfl, fn]; omega) rfl 0 le_rfl he
        have u : ((w' false).ins i).read 0 = rd := rdE false i 0
        rw [rdE] at k
        rw [u]
        refine ⟨?_, k.2⟩
        obtain ⟨j, hj, x⟩ := has_gap (P := P) F0 _ (name_pos _) (name_lt _) (fun hm => by
          rw [F0_def] at hm
          obtain ⟨x, hx, i', -, -, e⟩ := mem_F.mp hm
          obtain rfl := List.mem_singleton.mp hx
          rw [filed, if_pos (by exact (by decide : P.era 0 = P.ix 0))] at e
          have n := named ((nf0 true i').symm.trans e)
          change ∀ j < 57, ex (H1 (str 1088 (blk _ _ _ 11))) _ = ex (H1 (str 1088 (blk _ 0 0 11 + td))) _ at n
          rw [blk0, str_blk, str_blk] at n
          exact absurd (sig fun j hj => n j (by omega)).2 (by decide) :
          P.name ((OneCallLayout.fmt Z).hh ((OneCallLayout.fmt Z).base ((w' false).ins i).s 0 + (OneCallLayout.fmt Z).td)) ∉ F0)
        rw [F0len] at hj
        interval_cases j
        exacts [.inl x, .inr (.inl x), .inr (.inr x)]
      · simp [stm, stmt, fl, ixl] at he)
  have n0 : 0 < (f b).sd.n := by rw [fn]; omega
  have : ∀ i, ∃ z : InB P, i < (f b).sd.n → _ := fun i => by
    by_cases hi : i < (f b).sd.n
    exacts [(all i hi).imp fun _ h _ => h, (all 0 n0).imp fun _ _ c => absurd c hi]
  choose zs hz using this
  have v64 : ∀ {m}, m < 2 ^ 56 → val 64 (Gate.bits m) = m := fun h => val_bits_lt (by omega)
  have := r.wlt; have := r.cap
  refine ⟨_, rows_of_ins (pub b) r zs fun i hi => (hz i hi).1, calls_congr n0
    ⟨rfl, rfl, rfl, v64 (by omega), v64 (by omega), v64 r.lmx, rfl⟩ fun i hi => ?_⟩
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := hz i hi
  refine ⟨v64 ((r.vlt i hi).2.trans (by norm_num)), a.2.1, a1, a2, a3.trans ?_, a4, a5⟩
  rcases ins b i with ⟨x, -⟩ | ⟨rfl, rfl⟩
  exacts [by simp only [w', x]; rfl, rfl]

noncomputable def R0 : PaymentProof.Rows PaymentProof.GK := (PaymentProof.rows_exist 117 (by norm_num) (by norm_num)).choose
noncomputable def X0 : PaymentProof.GK := (PaymentProof.rows_exist 117 (by norm_num) (by norm_num)).choose_spec.2.2.2.2.choose
/-- One equation on all the rows of the type for K = 512; it can be met exactly for the two statements. -/
noncomputable def R2 : PaymentProof.Rows (P.Stmt × Bool) :=
  { R0 with Γ := fun X => R0.Γ (if X.1 = stm X.2 then 1 else X0), y := fun X => R0.y (if X.1 = stm X.2 then 1 else X0) }
theorem R2_iff (X) : (∃ u, R2.par.Rel X u) ↔ X.1 = stm X.2 := by
  have s := (PaymentProof.rows_exist 117 (by norm_num) (by norm_num)).choose_spec.2.2.2
  change (∃ u, R0.par.Rel (if X.1 = stm X.2 then 1 else X0) u) ↔ _
  split_ifs with c
  exacts [iff_of_true s.1 c, iff_of_false (fun ⟨u, hu⟩ => s.2.choose_spec u hu) c]
instance {R : Type} [Semiring R] [Countable R] : Countable (Polynomial R) :=
  Function.Injective.countable (f := fun p : Polynomial R => p.support.toList.map fun i => (i, p.coeff i)) fun p p' e => by
    have k : ∀ {p p' : Polynomial R}, (p.support.toList.map fun i => (i, p.coeff i)) = (p'.support.toList.map fun i => (i, p'.coeff i)) →
        ∀ i, p.coeff i ≠ 0 → p.coeff i = p'.coeff i := fun e i h => by
      obtain ⟨j, -, x⟩ := List.mem_map.mp (e ▸ List.mem_map_of_mem (Finset.mem_toList.mpr (Polynomial.mem_support_iff.mpr h)))
      obtain ⟨rfl, y⟩ := Prod.mk.inj x
      exact y.symm
    refine Polynomial.ext fun i => by_contra fun c => ?_
    by_cases z : p.coeff i = 0
    exacts [c (k e.symm i fun z' => c (z.trans z'.symm)).symm, c (k e i z)]
instance : Countable R2.par.Msg :=
  Function.Injective.countable (f := fun m : R2.par.Msg => (m.g, m.p, m.v, m.v0, m.z)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by
    cases e; rfl
/-- Two types, by the anchor. A digest's input starts with its nonce. -/
noncomputable def kit2 : Kit Z PaymentProof.GB PaymentProof.GK PaymentProof.GF where
  Ty := Bool
  Stmt := P.Stmt
  Port := Bool
  Chal := R2.par.Chal
  Nonce := ℕ
  Msg := R2.par.Msg
  Sym := R2.par.Col
  finChal := Fintype.ofFinite _
  inhSym := ⟨0⟩
  stm := id
  port := q
  iop _ := R2.par
  sized _ := R2.sized
  K _ := 512
  small _ := by norm_num
  type f := if f.sd.n ≤ 16 ∧ f.l < 2 ^ 64 then some (f.l == 0) else none
  classes f ty h := by split_ifs at h with c; exact ⟨rfl, c⟩
  pm _ := id
  ps _ := id
  pc _ := id
  law _ _ := @Law.uniform _ (Fintype.ofFinite _) _
  uniform _ i E := by congr!
  read b _ := (bits_ex b).choose
  tables b X u h t := by
    have e := (R2_iff X).mp ⟨u, h⟩
    obtain ⟨x, c⟩ := X
    obtain rfl : x = stm c := e
    obtain rfl : c = b := by
      split_ifs at t
      revert t; cases c <;> cases b <;> simp [stm, stmt, fl, l]
    exact (bits_ex c).choose_spec.1
  col := code
  col_inj := code_inj
  nd _ := code
  nd_inj _ := code_inj
  dig x := str 64 (Gate.bits (x.elim (·.2.2) (·.2.2))) ++ 0 :: code x
  dig_inj _ _ e := code_inj (List.cons.inj (str_app e).2).2
  dig_even x := by rw [List.length_append, str_len, List.length_cons]; have := code_odd x; omega
noncomputable def wal (b : Bool) : Wallet kit2.build :=
  have h := ((R2_iff (stm b, b)).mpr rfl).choose_spec
  ⟨b, stm b, b, R2.hid, _, h, _, (R2.hid.hon_nonempty h).some.2, fun _ => (0 : Bv 256), id,
    fun l => R2.par.next (stm b, b) _ (l.map id), fun _ => rfl, R2.par.colAt _, fun _ => rfl⟩
theorem nonce {ν ν' r r'} (h : ν < 2 ^ 31) (h' : ν' < 2 ^ 31)
    (e : res 416 (ex (H1 (str 64 (Gate.bits ν) ++ r))) = res 416 (ex (H1 (str 64 (Gate.bits ν') ++ r')))) : ν = ν' := by
  have k : ∀ ν r, ∀ i < 64, ex (H1 (str 64 (Gate.bits ν) ++ r)) (58 + i) = Gate.bits ν i := fun ν r i hi => by
    rw [H1_def, ex_res (by omega), cat, if_neg (by omega), cat, if_neg (by omega), cat, if_neg (by omega),
      show 58 + i - 1 - 56 - 1 = i by omega, lane, List.getD_append _ _ _ _ (by rw [str_len]; exact hi)]
    exact (lane_str _ _ _).trans (if_pos hi)
  have := (ag_bits 64 ν ν').mp fun i hi => (k ν r i hi).symm.trans ((congrFun e ⟨58 + i, by omega⟩).trans (k ν' r' i hi))
  omega
section digests
variable {Z : Side} (R : Kit Z PaymentProof.GB PaymentProof.GK PaymentProof.GF)
theorem dig_cut (ty i τ) : R.build.comp.sys.D ty i τ = res 416 (ex (Z.H (R.build.comp.lastIn τ))) := rfl
theorem last_first {W : Type} (C : Comp W) (y r ν) : C.lastIn (.first y r ν) = C.dig (.inl (y, r, ν)) := rfl
theorem dig_first (y r ν tops) (e : r = R.build.comp.form tops R.build.comp.hi 0) :
    R.build.comp.lastIn (.first y r ν) = R.dig (.inl (y, fun j => tops j, ν)) := by
  rw [last_first, e, show R.build.comp.hi = 7 from rfl]
  exact R.dig_real y ν tops
theorem dig_next (τ m ν) : R.build.comp.lastIn (.next τ m ν) = R.dig (.inr (Z.H (R.build.comp.lastIn τ), m, ν)) := R.digX_inr _
theorem dig_nonce (p : Prover R.build.comp) (ν a i) :
    ∃ x, x.elim (·.2.2) (·.2.2) = p.non (ν i) ∧ R.build.comp.lastIn (p.tau ν a i) = R.dig x := by
  cases i with
  | zero => exact ⟨.inl (_, _, _), rfl, dig_first R _ _ _ _ p.rt_eq⟩
  | succ i => exact ⟨.inr (_, _, _), rfl, dig_next R _ _ _⟩
end digests
theorem wal_apart (b) : (wal b).prover.Apart (2 ^ 31) := fun i ν ν' a _ h h' e => by
  have k : ∀ ν, ∃ r, kit2.build.comp.lastIn ((wal b).prover.tau ν a i) = str 64 (Gate.bits (ν i)) ++ r := fun ν => by
    obtain ⟨x, a1, a2⟩ := dig_nonce kit2 (wal b).prover ν a i
    exact ⟨_, a2.trans (congrArg (fun n => str 64 (Gate.bits n) ++ _) a1)⟩
  obtain ⟨_, x⟩ := k ν
  obtain ⟨_, y⟩ := k ν'
  have e := (dig_cut kit2 _ _ _).symm.trans (e.trans (dig_cut kit2 _ _ _))
  rw [x, y] at e
  exact nonce h h' e
theorem wal_type (b) : kit2.type (f b) = some b := by
  change ite _ _ _ = some b
  cases b <;> simp [fn, fl, l]
noncomputable def run : Run kit2.build where
  K := 2
  N := 2 ^ 31
  δ := 100
  w j := wal (j == 0)
  a0 := (⟨0, by positivity⟩, Classical.arbitrary R2.par.Chal)
  V := V
  J := ⟨0, ⟨0, 0, [], 0, 0, 0, 0, fun _ => none, fun _ => .fill 0 []⟩, 0, 0, [], [], 0, 0, 0, 0, 0, 0, 0⟩
  it j := (⟨l (j == 0), f (j == 0)⟩, q (j == 0))
  items := rfl
  clean := clean
  rng := toyS.2.1
  stm _ _ := ⟨rfl, rfl, wal_type _⟩
  apart _ _ := wal_apart _
/-- At the real sizes the hypotheses of ledger_bound_real hold, for all T from 2^35 to 2^113, on a run of two honest wallets
that is accepted with probability at least 0.99, asks no query twice, and whose chain is that of toyS: a deposit, and the
spend of its change one epoch later. -/
theorem kit_paying : ∃ (R : Kit Z PaymentProof.GB PaymentProof.GK PaymentProof.GF) (U : Run R.build), U.K = 2 ∧
    (∀ T : ℝ, 2 ^ 35 ≤ T → T ≤ 2 ^ 113 → U.line.At (2 ^ 35) T) ∧ 0.99 ≤ U.line.play.game.line.law.P U.line.Acc ∧
    ∀ H, (asked U.tree H).Nodup ∧ U.line.view H = V := by
  have nc : ∀ ws, (∀ z ∈ V.ch.zip ws, ∀ c ∈ z.2.calls z.1.f, Can c ∨ Idle c) → NC P (V.all ws) := fun ws h a ha b hb e => by
    have k : ∀ c ∈ V.all ws, Can c ∨ Idle c := fun c hc => (List.mem_append.mp hc).elim
      (fun x => .inl (call c (List.mem_append_left _ x))) fun x => by
        obtain ⟨z, hz, x⟩ := List.mem_flatMap.mp x; exact h z hz c x
    exact apart (k a ha) (k b hb) e
  refine ⟨kit2, run, rfl, fun T a b => run.holds (by norm_num [run]) (by exact_mod_cast a) (by linarith) b
    (by change Fintype.card Bool ≤ _; simp) rfl toyS.2.2.2.2.1 (nc _ (by simp)) fun wt => nc _ fun z hz => ?_,
    le_trans ?_ run.accepted, fun H => ⟨(run.spec H).2.1, rfl⟩⟩
  · change z ∈ [(⟨0, f true⟩, (bits_ex true).choose.wit), (⟨33280, f false⟩, (bits_ex false).choose.wit)] at hz
    rcases List.mem_pair.mp hz with rfl | rfl <;> rw [(bits_ex _).choose_spec.2] <;> exact cw' _
  · have k : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → (1 - x) ^ n * (1 + n * x) ≤ 1 := fun n x h h' =>
      (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)).trans (by
        rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith))
    have := k (2 ^ 31) (1 / 2 ^ 20) (by norm_num) (by norm_num)
    change _ ≤ 1 - 6 * ((2 : ℕ) : ℝ) * (1 - 1 / 2 ^ 20) ^ (2 ^ 31 : ℕ)
    generalize ((1 : ℝ) - 1 / 2 ^ 20) ^ (2 ^ 31 : ℕ) = y at *
    norm_num at this ⊢; linarith
end FlatLedger.SpendWidths
