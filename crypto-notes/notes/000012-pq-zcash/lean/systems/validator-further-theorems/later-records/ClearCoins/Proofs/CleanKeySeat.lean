import ClearCoins.Proofs.GrabParts
import Authority.AuthorityProofs.PlanSeats
/-! A form that opens on an account's word has a seat at a clean key. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger.Ctx
variable {c : Cfg} {Kn K1 : Str → Prop} {ch : Chain} {es : List ExecLedger.En} {cl Lk} (X : Ctx c ch es cl Kn K1) {e : ExecLedger.En} (he : e ∈ es) {pc : ℕ → Str} {s : ℕ → Seat}
  (R : ∀ g < ((e.y.f.n + 1) / 2), RelSeat c Kn Lk (e.st g) (e.q g) (pc g) (e.w g) (s g))
include X he
theorem kd0 {hd D kd : Str} (z : 0 < (e.y.f.n + 1) / 2) (l1 : hd.length = 44) (l2 : D.length = 64) (l3 : kd.length = 64) (kD : Kn (two 14 3 D kd))
    (kB : Kn (two 13 e.y.f.n hd (H (two 14 3 D kd)))) (kn : K1 (two 12 0 (H (two 13 e.y.f.n hd (H (two 14 3 D kd)))) []))
    (ea : e.y.f.as[0]? = name (H (two 13 e.y.f.n hd (H (two 14 3 D kd))))) : (e.w 0).kd = kd := by
  have r := X.rel e he 0 z; have d := X.der e he 0 z; have t := (X.tie e he 0 z).a
  have l := r.len.1; have k' := r.B.1; have dn := d.nums; have on := (X.ok he).nums
  simp only [List.map_cons, List.map_nil, List.cons.injEq, List.forall_mem_cons] at l k'
  have a := X.s1.name kn t.1 (by rw [r.B.2.1, H_len, H_len]) ((Option.some.inj (ea.symm.trans d.a.1)).trans t.2)
  exact ((two_inj (by omega) (by omega) (X.nc.full kD k'.2.2.2.1 (two_snd (by omega) (by omega) (X.nc.full kB k'.2.2.2.2.1 (a.trans r.B.2.1))
    (by omega) (by simp; omega) (by simp)))).2 (by simp [l2]) (by omega)).2.symm
include R
theorem seat0 {a : Acct} (f : a.Fits) (k : ∀ p < 16, ∀ d < 4, ∀ z ∈ a.akc :: a.po :: subc 2 (d + 1) (a.node d (2 * p)) (a.node d (2 * p + 1)) :: (a.pl p).calls p, Kn z)
    (z : 0 < (e.y.f.n + 1) / 2) (kd : (e.w 0).kd = H a.po) (D : List ℕ) (l : D.length < a.t) :
    ∃ g < ((e.y.f.n + 1) / 2), (s g).on = true ∧ (s g).ps ∉ D ∧ a.pl (s g).ps ≠ .pad ∧ ∀ Y r, a.pl (s g).ps = .key Y r → (s g).Y = Y := by
  have k0 := k 0 (by omega) 0 (by omega)
  have t16 : 2 ^ a.t ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos f.1
  have po : ∀ g < ((e.y.f.n + 1) / 2), (s g).tm = 2 ^ a.t - 1 ∧ (s g).rt = a.node 4 0 := fun g hg => by
    obtain ⟨x, y, z, w⟩ := (R g hg).po
    have := (R g hg).u.2
    obtain ⟨p, q⟩ := two_inj (by omega) (by omega) (X.nc.full z (k0 a.po (.tail _ (.head _)))
      (w.symm.trans ((X.one_kd he R g hg).trans kd)))
    exact ⟨by omega, (q (x.trans (H_len _).symm) (y.trans f.2.1.symm)).1⟩
  obtain ⟨S, m, b⟩ := X.count he R _ (prev_lt z)
  rw [← (X.linkPrev he R z).2.1, (R 0 z).close (X.der e he 0 z).nums.2.2.2.1, (po 0 z).1] at b
  have : a.t ≤ S.card := (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).mp (by
    have := (Nat.div_eq_zero_iff_lt (by positivity)).mp b.symm; omega)
  obtain ⟨p, m1, m2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := D.toFinset) (t := S) (D.toFinset_card_le.trans_lt (by omega))
  obtain ⟨-, g, hg, on, rfl⟩ := m p m1
  replace hg := hg.trans_lt (prev_lt z)
  obtain ⟨-, p16, -, -, ⟨y1, y2, y3, y4⟩, cb, -⟩ := (R g hg).on on
  have y := descendAt X.nc f p16 (fun j u d v => k j u d v _ (.tail _ (.tail _ (.head _)))) 4 le_rfl (by
    rwa [Nat.div_eq_of_lt (by omega), ← (po g hg).2])
  have kp := fun z m => k _ p16 0 (by omega) z (.tail _ (.tail _ (.tail _ m)))
  refine ⟨g, hg, on, fun x => m2 (List.mem_toFinset.2 x), fun x => ?_, fun Y r x => ?_⟩ <;> rw [Acct.node, x] at y <;> rw [x] at kp
  · exact absurd (two_inj (by omega) (by omega) (X.nc.full y4 (kp _ (.head _)) y)).1.1 (by omega)
  · have w := (f.2.2.2 _ p16).2 Y r x
    exact List.append_cancel_left ((frame_inj (by omega) (by omega) (X.nc.full y3 (kp _ (.tail _ (.head _)))
      ((two_inj (by omega) (by omega) (X.nc.full y4 (kp _ (.head _)) y)).2 (by simp) (by omega)).1)).2 (by simp; omega))
end ByteValidator.ExecLedger.Ctx
namespace ByteValidator
open ExecLedger
theorem ringI : RingI := fun c ch ys N Kn K1 Lk App ok v fit r pub a b ac ha z hz hd D2 Clean l1 l2 kD kB kn ea ⟨D, l, h⟩ => by
  have sg := v.signs
  let P := fun (y : Mined) g (z : Stmt × Ports × Wit) => Derived c z.1 ch y g ∧ Tie K1 z.1 z.2.1 ∧ z.1 ∈ y.st ∧
    ∃ u : Str × Seat, RelSeat c Kn Lk z.1 z.2.1 u.1 z.2.2 u.2 ∧ (z.1.g < z.1.R → App z.1.m z.1.g u.1)
  have G0 : ∀ y ∈ ys, 0 < (y.f.n + 1) / 2 := fun y hy => by have := (v.each _ (v.forms ▸ List.mem_map_of_mem hy)).1.nums; omega
  have : ∀ y ∈ ys, ∃ e : ExecLedger.En, e.y = y ∧ ∀ g < (y.f.n + 1) / 2, P y g (e.st g, e.q g, e.w g) := by
    intro y hy
    have : ∀ g, g < (y.f.n + 1) / 2 → ∃ z, P y g z := fun g l => by
      obtain ⟨x, m, d⟩ := v.st y hy g l
      obtain ⟨q, pc, w, s, t, u⟩ := r y hy x (List.mem_of_getElem? m)
      exact ⟨(x, q, w), d, t, List.mem_of_getElem? m, (pc, s), u⟩
    have ne : Nonempty (Stmt × Ports × Wit) := (this 0 (G0 y hy)).nonempty
    choose! z hz using this
    exact ⟨⟨y, fun g => (z g).1, fun g => (z g).2.1, fun g => (z g).2.2⟩, rfl, hz⟩
  choose en h1 h2 using this
  have m : (ys.attach.map fun y => en y.1 y.2).map (·.y) = ys := by simp [Function.comp_def, h1]
  have k : ∀ x ∈ ys.attach.map fun y => en y.1 y.2, ∀ g < (x.y.f.n + 1) / 2, P x.y g (x.st g, x.q g, x.w g) :=
    List.forall_mem_map.2 fun y _ => by rw [h1]; exact h2 _ _
  generalize ys.attach.map _ = es at m k
  subst m
  have X : Ctx c ch es N.notes Kn K1 := ⟨ok, v, fun x u g l => (k x u g l).1, fun x u g l => (k x u g l).2.2.2.elim fun _ h => h.1.rel,
    fun x u g l => (k x u g l).2.1, no_of a, no_of b, fun s h => pub s (.chain (.inl h))⟩
  have T : ∀ z ∈ ch.txs, ∃ e ∈ es, e.y.f = z.1 ∧ ∃ u : ℕ → Str × Seat, ∀ g < ((e.y.f.n + 1) / 2), ((e.st g).m = z.2.m ∧ (e.st g).id = z.2.id ∧ (e.st g).l = z.1.l) ∧
      RelSeat c Kn Lk (e.st g) (e.q g) (u g).1 (e.w g) (u g).2 ∧ ((e.st g).g < (e.st g).R → App (e.st g).m (e.st g).g (u g).1) := fun z hz => by
    obtain ⟨-, y, hy, f, s⟩ := sg.2 z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    have := fun g l => (k e he g l).2.2.2
    have ne : Nonempty (Str × Seat) := (this 0 (G0 _ hy)).nonempty
    choose! u hu using this
    exact ⟨e, he, f, u, fun g l => ⟨s _ (k e he g l).2.2.1, hu g l⟩⟩
  obtain ⟨e, he, f, u, hu⟩ := T z hz
  rw [← f] at ea kB kn
  have z0 := G0 _ (List.mem_map_of_mem he)
  obtain ⟨g, hg, on, n1, n2, n3⟩ := X.seat0 he (fun g l => (hu g l).2.1) (fit.2.2.2 ac ha) (fun p x d y s m => (pub s (.acct ha x y m)).1) z0
    (X.kd0 he z0 l1 l2 (H_len _) kD kB kn ea) D l
  obtain ⟨lt, p16, -, -, y, -, lk⟩ := (hu g hg).2.1.on on
  obtain ⟨Y, r, x, cl⟩ := ((h _ p16).resolve_left n1).resolve_left n2
  exact ⟨_, _, _, _, (n3 Y r x).symm ▸ cl, (hu g hg).1.1 ▸ (hu g hg).2.2 lt, lk.1, y.1, lk.2⟩
end ByteValidator
#print axioms ByteValidator.ringI
