import BranchLedger.Range
import BranchLedger.Front
/-! The honest release has witnesses and passes the native rules. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}

namespace Req
variable (r : P.Req) (s : ℕ → P.K)
def y (i f : ℕ) : W := (r.ins i).elim (P.h (.dm (s i) f)) (·.y f)
/-- The honest form, ports and inner ports; Yf gives the words of seats that are off. -/
def form (l fee : ℕ) : P.Form := ⟨r.sd, l, fee, r.out fee 0, fun i => P.name (r.y s i (P.ix r.br l)),
  fun i => if P.pb r.br l then P.name (r.y s i (P.ix r.br l + 1)) else 0, r.parts⟩
def pad (i : ℕ) : P.K := if i < r.n then s i else P.k0
def ports (l g : ℕ) : Ports W := ⟨fun j => r.y (r.pad s) (2 * g + j) (P.ix r.br l),
  fun j => if P.pb r.br l then r.y (r.pad s) (2 * g + j) (P.ix r.br l + 1) else P.zero, (r.plan g).B, (r.plan (prev r.n g)).B⟩
def pc (k : ℕ → P.K) (Yf : ℕ → P.Yt) (g : ℕ) : P.Pc := P.Lk (k g) ((r.seat g).elim (Yf g) r.file.Y)
end Req
def Slot.names (a : Slot) : List ℕ := if a.p then [a.nf0, a.nf1] else [a.nf0]

/-- The premise of Frz on request, anchor and fee. -/
structure Ready (len : ℕ) (ch : List P.Mined) (ms : List P.Mint) (r : P.Req) (l fee : ℕ) : Prop where
  ok : r.Ok
  seated : r.Seated
  since : l ≤ len
  till : len < l + P.Λ r.br ∧ P.cites r.br l len
  last : l ≤ r.lmax
  ty : ∃ K, P.cap r.br l = some K ∧ P.ix r.br l ≤ K
  fee0 : 0 < fee
  fee1 : fee ≤ r.cap
  leaf : ∀ i < r.n, ∀ z, r.ins i = some z → ∃ β, Leaf ch ms l z.cm β
  distinct : ∀ i < r.n, ∀ i' < r.n, ∀ z z', r.ins i = some z → r.ins i' = some z' → z.cm = z'.cm → i = i'
/-- The names of the dummies are unfiled and differ from those of other slots. -/
structure Fresh (ch : List P.Mined) (r : P.Req) (l : ℕ) (s : ℕ → P.K) : Prop where
  new : ∀ i < r.n, r.ins i = none → ∀ d, d = 0 ∨ (P.pb r.br l = true ∧ d = 1) → P.name (r.y s i (P.ix r.br l + d)) ∉ F ch (P.ix r.br l + d)
  apart : ∀ i < r.n, ∀ i' < r.n, i ≠ i' → r.ins i = none → ∀ d, d = 0 ∨ (P.pb r.br l = true ∧ d = 1) →
    P.name (r.y s i (P.ix r.br l + d)) ≠ P.name (r.y s i' (P.ix r.br l + d))
/-- The further forms B1, B2 and all mints ms of the next block, and the tests that Frz grants. -/
structure Beside (len : ℕ) (ch B1 B2 : List P.Mined) (ms : List P.Mint) (f : P.Form) : Prop where
  valid : Valid (len + 1) (ch ++ (B1 ++ B2)) ms
  height : ∀ x ∈ B1 ++ B2, x.t = len
  apart : ∀ a ∈ slots (B1 ++ B2), ∀ b ∈ (⟨len, f⟩ : P.Mined).slots, ∀ x ∈ a.names, x ∉ b.names
  room : load (ch ++ (B1 ++ ⟨len, f⟩ :: B2)) len + (ms.filter (·.t + P.mat = len)).length ≤ P.room len
  eras : P.era len + 1 < 2 ^ P.dE
  ok : P.ok len f.sd f.parts f.l f.fee = true

theorem born_length {len ch ms} (V : Valid (P := P) len ch ms) {t} (ht : t < len) : (born ch ms t).length ≤ P.room t := by
  refine le_trans (le_of_eq ?_) (V.room t ht)
  rw [born, List.length_append, List.length_map, add_comm, load, List.length_flatMap]
  exact congrArg (·.sum + _) (List.map_congr_left fun x hx => (V.each x (List.mem_filter.mp hx).1).shape)
theorem filed_names {x : P.Mined} (h : x.Ok) (i : ℕ) : P.filed (x.slot i) ∈ (x.slot i).names := by
  rcases era_window (P := P) h.since h.till with e | e
  · cases hp : P.pb x.f.sd.br x.f.l <;> simp [filed, Mined.slot, e, Slot.names, hp]
  · simp [filed, Mined.slot, e.1, e.2, Slot.names]
theorem passes_of {a b : Slot} (h : P.filed a ∉ b.names) : P.Passes a b := by
  refine ⟨fun c => h ?_, fun c => h ?_⟩
  · rw [c.2]; unfold Slot.names; split_ifs <;> simp
  · simp [Slot.names, c.1, c.2.2]

theorem tie_holds {r : P.Req} (ok : r.Ok) (s l fee) {g} (hg : g < groups r.n) : Tie (r.form s l fee) g (r.ports s l g) := by
  have y : ∀ i f, r.y (r.pad s) i f = if i < r.n then r.y s i f else P.h (.dm P.k0 f) := fun i f => by
    unfold Req.y Req.pad
    cases h : r.ins i with
    | none => split_ifs <;> rfl
    | some o => simp only [if_pos (ok.ins i o h).1]
  refine ⟨fun j _ => ?_, fun hp j _ => ?_, by simp [Req.form, Req.sd, Req.as, Req.ports, hg],
    by simp [Req.form, Req.sd, Req.as, Req.ports, prev_lt hg], fun hp j _ => if_neg (Bool.eq_false_iff.mp hp)⟩
  · simp only [Form.N0, Req.form, Req.sd, Req.ports, y, apply_ite P.name]; rfl
  · simp only [Req.form, Req.sd] at hp
    simp only [Form.N1, Req.form, Req.sd, Req.ports, y, apply_ite P.name, hp, if_true]
/-- The wallet's own witness: the request's notes, plan, outputs and policy, the dummies s, and paths of the chain's note tree and epoch trees. -/
structure Wit.From (w : P.Wit) (ch : List P.Mined) (ms : List P.Mint) (r : P.Req) (s : ℕ → P.K) (l fee g : ℕ) : Prop where
  real : ∀ j, (w.ins j).real = true → r.ins (2 * g + j) = some (w.op j) ∧ (∃ q, (w.ins j).path = path P 0 (nleaf ch ms l) 0 (P.dT r.br + P.dP) q) ∧
    ∀ f < P.ix r.br l, ∃ q, P.rcall ((w.ins j).read f) = P.fcall (F (pre ch l) f) q ∧
      ((w.ins j).read f).path = path P 1 (fun i => P.h (P.fcall (F (pre ch l) f) i)) 0 P.dF q
  dummy : ∀ j, (w.ins j).real = false → r.ins (2 * g + j) = none ∧ (w.ins j).s = r.pad s (2 * g + j)
  plan : (w.kd, w.θ, w.sm, w.acc, w.rem, w.w, w.lmax) = (r.kd, r.θ g, r.sm g, r.acc g, r.rem g, r.wg g, r.lmax) ∧ w.cap = (if g = 0 then r.cap else 0) ∧
    let g' := prev r.n g; (w.θ', w.sm', w.acc', w.rem', w.Ds) = (r.θ g', r.sm g', r.acc g', r.rem g', (r.plan g').D2)
  outs : ∀ j, w.ow j = r.ow (2 * g + j) ∧ w.v' j = if 2 * g + j = 0 then r.w - fee else r.v (2 * g + j)
  seat : let p := (r.seat g).getD 0; (w.seat.rt, w.seat.hv, w.seat.uw, w.seat.path) = (r.file.rt, r.file.hv, r.file.uw p, path P 2 r.file.lf 0 4 p)
/-- The wallet's witness serves as soon as no slot shows a name of an input. -/
theorem witness_built {len : ℕ} {ch : List P.Mined} {ms} (V : Valid len ch ms) {r l fee} (R : Ready len ch ms r l fee)
    (eras : P.era len + 1 < 2 ^ P.dE) (un : ∀ i < r.n, ∀ z, r.ins i = some z → ∀ x ∈ ch, ∀ j, ¬ Shows x.f j z)
    (tp : P.top < 2 ^ 256) (ht : ∀ g, ∀ y ∈ F ch g, y ≤ P.top) (s k Yf) {g} (hg : g < groups r.n) :
    ∃ w, Rel (stmt ch ms (r.form s l fee)) g (r.ports s l g) (r.pc k Yf g) w ∧ w.Rng (r.form s l fee) ∧
      (∀ j, (w.ins j).real = false → (w.ins j).β = P.ix r.br l) ∧ w.From ch ms r s l fee g := by
  have ok := R.ok
  have se := R.seated
  have il := ix_le (P := P) (b := r.br) R.since
  have one : ∀ i, ∃ u : P.InW, u.s = r.pad s i ∧ u.v = r.vin i ∧ u.real = (r.ins i).isSome ∧ (u.j < 2 ^ 8 ∧ u.β < P.X) ∧
      (u.real = false → u.β = P.ix r.br l) ∧
      u.path.length ≤ P.dT r.br + P.dP ∧ (∀ f < P.ix r.br l, (u.read f).Small ∧ (u.read f).path.length ≤ P.dF) ∧
      ∀ z, r.ins i = some z → (⟨r.kd, u.bl, u.nk, u.rcm, u.a, u.v, u.j⟩ : P.Opening) = z ∧
        (u.β < P.X ∧ u.path.length = P.dT r.br + P.dP ∧ P.climb 0 0 (P.leaf z.cm u.β) u.path = root ch ms r.br l) ∧
        (∀ f < P.ix r.br l, (u.read f).Gap (z.nf f) ∧ (u.read f).path.length = P.dF ∧
          P.climb 1 0 (P.h (P.rcall (u.read f))) (u.read f).path ∈ P.fileRoot (F (pre ch l) f)) ∧
        (∃ q, u.path = path P 0 (nleaf ch ms l) 0 (P.dT r.br + P.dP) q) ∧ ∀ f < P.ix r.br l, ∃ q, P.rcall (u.read f) = P.fcall (F (pre ch l) f) q ∧
          (u.read f).path = path P 1 (fun i => P.h (P.fcall (F (pre ch l) f) i)) 0 P.dF q := by
    intro i
    cases hz : r.ins i with
    | none => exact ⟨⟨false, P.k0, P.k0, P.k0, P.k0, 0, 0, P.ix r.br l, r.pad s i, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩, by
        simpa [Req.vin, hz, Read.Small] using (by omega : P.ix r.br l < 2 ^ P.dE).trans_le P.X_ge⟩
    | some z =>
      obtain ⟨hi, kd, rg⟩ := ok.ins i z hz
      obtain ⟨β, hβ⟩ := R.leaf i hi z hz
      have bl : β < 2 ^ P.dE := by
        obtain ⟨t, lt, e, -⟩ := hβ
        have := P.era_mono (lt.le.trans R.since); omega
      obtain ⟨zs, z1, z2, z3⟩ := leaf_exists _ _ l _ β (R.since.trans (P.fitT _ _ _ R.till.2).le) hβ fun t lt => born_length V (lt.trans_le R.since)
      have rd : ∀ f, ∃ q : Read W, f < P.ix r.br l → q.Gap (z.nf f) ∧ q.path.length = P.dF ∧
          P.climb 1 0 (P.h (P.rcall q)) q.path ∈ P.fileRoot (F (pre ch l) f) ∧
          ((∀ y ∈ F (pre ch l) f, y ≤ P.top) → q.Fits P) ∧ ∃ i, P.rcall q = P.fcall (F (pre ch l) f) i ∧
            q.path = path P 1 (fun j => P.h (P.fcall (F (pre ch l) f) j)) 0 P.dF i := by
        intro f
        by_cases hf : f < P.ix r.br l
        · obtain ⟨q, hq⟩ := read_exists (P := P) (F (pre ch l) f) (z.nf f) (name_pos _) (name_lt _) (fun hm => by
            obtain ⟨x, hx, j, hj, -, e⟩ := mem_F.mp hm
            refine un i hi z hz x (mem_pre.mp hx).1 j ⟨hj, f, by omega, ?_⟩
            unfold filed at e; split_ifs at e
            exacts [Or.inl e, Or.inr e])
          exact ⟨q, fun _ => hq⟩
        · exact ⟨⟨0, 0, 0, 0, []⟩, fun h => absurd h hf⟩
      choose rd hrd using rd
      refine ⟨⟨true, z.bl, z.nk, z.rcm, z.a, z.v, z.j, β, r.pad s i, zs, rd⟩, rfl, by simp [Req.vin, hz], rfl,
        ⟨rg.2, bl.trans_le P.X_ge⟩, nofun, z1.le,
        fun f hf => ⟨?_, (hrd f hf).2.1.le⟩, ?_⟩
      · obtain ⟨a, b, c, d⟩ := (hrd f hf).2.2.2.1 fun y hy => ht f y (by
          obtain ⟨x, hx, h⟩ := mem_F.mp hy
          exact mem_F.mpr ⟨x, (mem_pre.mp hx).1, h⟩)
        exact ⟨a.trans_lt tp, b.trans_lt tp, c.trans_lt tp, d.trans_lt tp⟩
      · rintro _ ⟨rfl⟩
        exact ⟨by rw [← kd], ⟨bl.trans_le P.X_ge, z1, z2⟩, fun f hf => ⟨(hrd f hf).1, (hrd f hf).2.1, (hrd f hf).2.2.1⟩, z3,
          fun f hf => (hrd f hf).2.2.2.2⟩
  choose u hs hv hr hj hb hp hd hu using one
  let p := (r.seat g).getD 0
  let g' := prev r.n g
  let w : P.Wit := ⟨r.kd, r.θ g, r.θ g', r.sm g, r.acc g, r.rem g, r.sm g', r.acc g', r.rem g', (r.plan g').D2, r.wg g,
    if g = 0 then r.cap else 0, r.lmax, fun j => r.ow (2 * g + j), fun j => if 2 * g + j = 0 then r.w - fee else r.v (2 * g + j),
    fun j => u (2 * g + j), r.file.rt, r.file.hv, 2 ^ r.file.t - 1, (r.seat g).isSome, (r.seat g).elim (Yf g) r.file.Y,
    r.file.uw p, path P 2 r.file.lf 0 4 p, k g⟩
  have real : ∀ j, (w.ins j).real = true → ∃ z, r.ins (2 * g + j) = some z ∧ w.op j = z := fun j h => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((hr _).symm.trans h)
    exact ⟨z, hz, (hu _ z hz).1⟩
  have dum : ∀ j, ¬ (w.ins j).real = true → r.ins (2 * g + j) = none := fun j h =>
    Option.not_isSome_iff_eq_none.mp fun c => h ((hr _).trans c)
  have yc : ∀ j f, r.y (r.pad s) (2 * g + j) f = P.h (w.ycall j f) := fun j f => by
    unfold Req.y Wit.ycall; split_ifs with c
    · obtain ⟨z, hz, e⟩ := real j c; rw [hz, e]; rfl
    · rw [dum j c, ← hs]; rfl
  have cc : ∀ j, w.c j = r.c (2 * g + j) := fun j => by
    unfold Req.c Wit.c; split_ifs with c
    · obtain ⟨z, hz, e⟩ := real j c; rw [hz, e]; rfl
    · rw [dum j c]; rfl
  have vi : ∀ i, r.vin i < 2 ^ 51 := fun i => by
    unfold Req.vin
    cases h : r.ins i
    exacts [by simp, (ok.ins i _ h).2.2.1]
  have f1 := R.fee1
  have f2 := ok.cap
  have f3 := ok.wlt
  have two := ok.two
  have st := And.intro (se.step g hg) (ok.nums g hg)
  have st' := And.intro trivial (ok.nums _ (prev_lt hg))
  have bl := ok.bal _ (prev_lt hg)
  have v0 := ok.vout (2 * g)
  have t1 : 2 ^ r.file.t ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos se.file.2.1
  have t2 : 2 ^ r.file.t % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by have := se.file.1; omega))
  have t3 : 0 < 2 ^ r.file.t := by positivity
  refine ⟨w, ⟨fun j _ c => ?_, fun j _ => yc j _, fun c j _ => (if_pos c).trans (yc j _), fun j _ c => ?_, fun j _ c f _ hf => ?_,
    fun j hj => ?_, ?_, ?_, ?_, ?_, fun j _ => ⟨(hv _).trans_lt (vi _), ?_⟩, R.last, ok.lmx, ?_, ?_, rfl, se.kd,
    by simp only [w]; omega, rfl, fun le => ?_, fun e => ?_, fun on => ⟨path_length _ _ _ _ _, ?_⟩, ?_⟩,
    ⟨fun j _ => ⟨hj _, hp _, hd _⟩, st.2.1, st.2.2, by simp only [w, g']; omega, st'.2.1, st'.2.2, (path_length _ _ _ _ _).le⟩,
    fun j => hb _, fun j c => (real j c).elim fun z x => ⟨x.2 ▸ x.1, (hu _ z x.1).2.2.2⟩, fun j c => ⟨dum j (by simp [c]), hs _⟩, ⟨rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩, rfl⟩
  · obtain ⟨z, hz, e⟩ := real j c
    rw [e]; exact (hu _ z hz).2.1
  · exact (hv _).trans (by rw [Req.vin, dum j (by simp [c])]; rfl)
  · obtain ⟨z, hz, e⟩ := real j c
    have := (hu _ z hz).2.2.1 f hf
    rw [e]; refine ⟨this.1, this.2.1, _, ?_, this.2.2⟩
    have hf' : f < P.ix r.br l := hf
    simp only [stmt, Req.form, Req.sd, List.getElem?_map, List.getElem?_range hf', Option.map_some]
  · have d : (2 * g + j) / 2 = g ∧ (2 * g + j) % 2 = j := by omega
    simp only [stmt, Req.form, Form.cm, Form.cms, Req.sd, w, d]
    rcases h : 2 * g + j with _ | i
    · rw [show g = 0 by omega, show j = 0 by omega]; rfl
    · rw [List.getD_cons_succ, if_neg (by omega)]
      by_cases c : i < r.n - 1
      · rw [List.getD_eq_getElem _ _ (by simpa using c)]
        simp only [List.getElem_map, List.getElem_range', one_mul, add_comm 1 i, Req.out, ← h, d]
        rw [if_neg (by omega)]
      · unfold groups at hg
        rw [List.getD_eq_default _ _ (by simpa using c), show i + 1 = r.n by omega, ok.off.1, ok.off.2, show j = 1 by omega]
  iterate 4 simp only [w, stmt, Req.form, Req.wg, add_zero]; split_ifs <;> omega
  · have := ok.vout (2 * g + j)
    simp only [w]; split_ifs <;> omega
  · simpa only [w, hv, stmt, Req.form, Req.sd, add_zero, Nat.add_one_ne_zero, if_false] using ok.bal g hg
  · refine congrArg Plan.B ?_
    rw [Wit.plan, cc, cc, show (if g = 0 then w.ow 0 else P.zero) = if g = 0 then r.ow 0 else P.zero from
      ite_congr rfl (fun c => congrArg r.ow (by omega)) fun _ => rfl]
    rfl
  · cases h : r.seat g with
    | none => simp [w, h]
    | some q => exact absurd (se.seat g q h).1 (not_lt.mpr le)
  · simpa only [w, g', prev, e, if_true] using se.close
  · obtain ⟨q, h⟩ := Option.isSome_iff_exists.mp on
    have n := (se.seat g q h).2.1
    have := climb_path (P := P) 2 r.file.lf 4 0 q
    rw [Nat.div_eq_of_lt (b := 2 ^ 4) (n.trans_le se.file.2.2), tn, File.lf, (se.seat g q h).2.2, File.lc, if_pos n] at this
    simp only [w, p, h, Option.getD_some, Option.elim]; exact this
  · have e : (if w.seat.on then some (pos w.seat.path) else none) = r.seat g := by
      cases h : r.seat g with
      | none => simp [w, h]
      | some q => simp only [w, p, h, Option.isSome_some, if_true, Option.getD_some,
          pos_path (P := P) 2 _ 4 0 q ((se.seat g q h).2.1.trans_le se.file.2.2)]
    rw [e]
    by_cases c : g = 0 <;> simpa only [w, g', prev, c, if_true, if_false] using st.1
theorem witness_exists {len : ℕ} {ch : List P.Mined} {ms} (V : Valid len ch ms) {r l fee} (R : Ready len ch ms r l fee)
    (eras : P.era len + 1 < 2 ^ P.dE) (un : ∀ i < r.n, ∀ z, r.ins i = some z → ∀ x ∈ ch, ∀ j, ¬ Shows x.f j z)
    (tp : P.top < 2 ^ 256) (ht : ∀ g, ∀ y ∈ F ch g, y ≤ P.top) (s k Yf) {g} (hg : g < groups r.n) :
    ∃ w, Rel (stmt ch ms (r.form s l fee)) g (r.ports s l g) (r.pc k Yf g) w ∧ w.Rng (r.form s l fee) ∧
      ∀ j, (w.ins j).real = false → (w.ins j).β = P.ix r.br l :=
  (witness_built V R eras un tp ht s k Yf hg).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem nf_inj {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) {o o' : P.Opening}
    (hw : o.wide ⊆ C) (hs : o.short ⊆ C1) (hw' : o'.wide ⊆ C) (hs' : o'.short ⊆ C1) {f f'} (hf : f < 2 ^ P.dE)
    (hf' : f' < 2 ^ P.dE) (e : o.nf f = o'.nf f') : o.cm = o'.cm ∧ f = f' :=
  (Call.nf.inj (nc.full
    (hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hf))))
    (hw' (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o'.kx o'.cm f) (List.mem_range.mpr hf'))))
    (Call.nm.inj (s1 _ (hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hf)))
      _ (hs' (List.mem_map_of_mem (f := fun f => Call.nm (o'.y f)) (List.mem_range.mpr hf'))) e)))).2

/-- The next block passes the native rules. -/
theorem block_passes {len : ℕ} {ch B1 B2 : List P.Mined} {C C1 : List P.Cl} (nc : NC P C)
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) {ms ms'} (V : Valid len ch ms) {r l fee s}
    (R : Ready len ch ms r l fee) (Fr : Fresh ch r l s) (Bs : Beside len ch B1 B2 ms' (r.form s l fee))
    (nm : ∀ i < r.n, ∀ z, r.ins i = some z → z.wide ⊆ C ∧ z.short ⊆ C1)
    (un : ∀ i < r.n, ∀ z, r.ins i = some z → ∀ x ∈ ch, ∀ j, ¬ Shows x.f j z) :
    Valid (len + 1) (ch ++ (B1 ++ ⟨len, r.form s l fee⟩ :: B2)) ms' := by
  set x : P.Mined := ⟨len, r.form s l fee⟩ with hx
  have f1 := R.fee1
  have f2 := R.ok.cap
  have f3 := R.ok.wlt
  have two := R.ok.two
  have il := ix_le (P := P) (b := r.br) R.since
  have er := Bs.eras
  have xo : x.Ok := ⟨R.since, R.till, R.fee0, by show fee < _; omega, R.ok.vbal, two, R.ok.few,
    by simp [x, Req.form, Req.sd]; omega, by simp [x, Req.form, Req.sd, Req.as],
    fun hp i _ => by simp only [x, Req.form, Req.sd] at hp ⊢; simp [hp], Bs.eras, R.ty, Bs.ok, rfl⟩
  have mem : ∀ y ∈ ch ++ (B1 ++ x :: B2), y = x ∨ y ∈ ch ++ (B1 ++ B2) := fun y hy => by
    simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
  have new : ∀ i < r.n, ∀ d, d = 0 ∨ (P.pb r.br l = true ∧ d = 1) → P.name (r.y s i (P.ix r.br l + d)) ∉ F ch (P.ix r.br l + d) := by
    intro i hi d hd
    cases hz : r.ins i with
    | none => exact Fr.new i hi hz d hd
    | some z =>
      intro hm
      obtain ⟨y, hy, j, hj, -, e⟩ := mem_F.mp hm
      refine un i hi z hz y hy j ⟨hj, P.ix r.br l + d, by omega, ?_⟩
      simp only [Req.y, hz, Option.elim] at e
      unfold filed at e; split_ifs at e
      exacts [Or.inl e, Or.inr e]
  have apart : ∀ i < r.n, ∀ i' < r.n, i ≠ i' → ∀ d, d = 0 ∨ (P.pb r.br l = true ∧ d = 1) →
      P.name (r.y s i (P.ix r.br l + d)) ≠ P.name (r.y s i' (P.ix r.br l + d)) := by
    intro i hi i' hi' ne d hd
    cases hz : r.ins i with
    | none => exact Fr.apart i hi i' hi' ne hz d hd
    | some z =>
      cases hz' : r.ins i' with
      | none => exact (Fr.apart i' hi' i hi ne.symm hz' d hd).symm
      | some z' =>
        intro e
        simp only [Req.y, hz, hz', Option.elim] at e
        exact ne (R.distinct i hi i' hi' z z' hz hz' (nf_inj nc s1 (nm i hi z hz).1 (nm i hi z hz).2 (nm i' hi' z' hz').1
          (nm i' hi' z' hz').2 (by omega) (by omega) e).1)
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_, Bs.valid.mints, Bs.valid.places, fun t ht => ?_⟩
  · have ht : ∀ y ∈ B1 ++ x :: B2, y.t = len := fun y hy => by
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with h | rfl | h
      exacts [Bs.height y (by simp [h]), rfl, Bs.height y (by simp [h])]
    refine List.pairwise_append.mpr ⟨V.sorted, List.pairwise_of_forall_mem_list fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · rw [ht a ha, ht b hb]
    · have := V.below a ha; rw [ht b hb]; omega
  · rcases mem y hy with rfl | h
    exacts [Nat.lt_succ_self _, Bs.valid.below y h]
  · rcases mem y hy with rfl | h
    exacts [xo, Bs.valid.each y h]
  · have old := Bs.valid.names
    have ap := Bs.apart
    simp only [slots, List.flatMap_append, List.flatMap_cons, List.pairwise_append, List.mem_append] at old ap ⊢
    refine ⟨old.1, ⟨old.2.1.1, ⟨?_, old.2.1.2.1, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun {i i'} hi hi' ne => ?_)
      have hi : i < r.n := List.mem_range.mp hi
      have hi' : i' < r.n := List.mem_range.mp hi'
      refine ⟨fun c => apart i hi i' hi' ne 0 (Or.inl rfl) ?_, fun c => apart i hi i' hi' ne 1 (Or.inr ⟨c.1, rfl⟩) ?_⟩
      · have c1 : P.era len = P.ix r.br l := c.1
        simpa [filed, Mined.slot, x, Req.form, Req.sd, c1] using c.2
      · have c0 : P.pb r.br l = true := c.1
        have c1 : P.era len = P.ix r.br l + 1 := c.2.1
        simpa [filed, Mined.slot, x, Req.form, Req.sd, c1, c0] using c.2.2
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact passes_of fun c => ap b (Or.inr hb) _ ha _ c (filed_names xo i)
    · rcases hb with hb | hb
      · obtain ⟨y, hy, j, -, rfl⟩ := mem_slots.mp ha
        exact passes_of (ap _ (Or.inl ha) b hb _ (filed_names (Bs.valid.each y (by simp [hy])) j))
      · exact old.2.1.2.2 a ha b hb
    · rcases hb with hb | hb | hb
      · exact old.2.2 a ha b (Or.inl hb)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        have hi : i < r.n := List.mem_range.mp hi
        obtain ⟨y, hy, j, hj, rfl⟩ := mem_slots.mp ha
        refine ⟨fun c => new i hi 0 (Or.inl rfl) (mem_F.mpr ⟨y, hy, j, hj, c.1, c.2⟩),
          fun c => new i hi 1 (Or.inr ⟨c.1, rfl⟩) (mem_F.mpr ⟨y, hy, j, hj, c.2.1, c.2.2.trans ?_⟩)⟩
        have c0 : P.pb r.br l = true := c.1
        simp [Mined.slot, x, Req.form, Req.sd, c0]
      · exact old.2.2 a ha b (Or.inr hb)
  · by_cases c : t = len
    · exact c ▸ Bs.room
    · have := Bs.valid.room t ht
      have c' : ¬ x.t = t := fun e => c e.symm
      simpa [load, c'] using this
end BranchLedgers.Par
