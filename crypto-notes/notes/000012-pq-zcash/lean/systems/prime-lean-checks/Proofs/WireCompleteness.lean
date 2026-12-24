import Proofs.LiveInterface
import Proofs.Validator
import Proofs.Wire
/-! The wire's part of completeness. -/
set_option linter.deprecated false
namespace PrimeDesign
variable {α β : Type} {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop} {acc : W → W → Str → Bool}
theorem one_hit {z : W} {g : Nat} : ∀ {L : List (List W)}, L.flatten.Nodup → (L.map fun a => if z ∈ a then g else 0).sum ≤ g ∧
    (z ∉ L.flatten → (L.map fun a => if z ∈ a then g else 0).sum = 0)
  | [], _ => ⟨Nat.zero_le _, fun _ => rfl⟩
  | a :: L, h => by
    obtain ⟨_, h2, h3⟩ := List.nodup_append.mp (List.flatten_cons ▸ h)
    obtain ⟨h4, h5⟩ := one_hit (z := z) (g := g) h2
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.mem_append, not_or]
    split
    · have := h5 fun m => h3 z ‹_› z m rfl
      exact ⟨by omega, fun m => absurd ‹_› m.1⟩
    · exact ⟨by omega, fun m => by have := h5 m.2; omega⟩
theorem sum_add (f g : α → Nat) : ∀ l : List α, (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_add f g l]; omega
theorem cover_once {g : α → Nat} {L : List (List W)} (h : L.flatten.Nodup) : ∀ Z : List (W × α),
    (L.map fun a => ((Z.filter (·.1 ∈ a)).map (g ·.2)).sum).sum ≤ (Z.map (g ·.2)).sum
  | [] => by clear h; induction L with | nil => simp | cons _ _ ih => simpa using ih
  | z :: Z => by
    have h1 := cover_once (g := g) h Z
    have h2 := (one_hit (z := z.1) (g := g z.2) h).1
    have : (fun a : List W => (((z :: Z).filter (·.1 ∈ a)).map (g ·.2)).sum) = fun a => (if z.1 ∈ a then g z.2 else 0) + ((Z.filter (·.1 ∈ a)).map (g ·.2)).sum := by
      funext a; by_cases m : z.1 ∈ a <;> simp [m]
    rw [this, sum_add, List.map_cons, List.sum_cons]; omega
theorem sub_sum {l m : List Nat} (h : l.Sublist m) : l.sum ≤ m.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega
theorem full_sum (g : Body → Nat) : ∀ txs : List Tx, ((txs.filterMap fun t => t.stamp.map (t.body, ·)).map (g ·.1)).sum ≤ (txs.map (g ·.body)).sum
  | [] => Nat.le_refl _
  | t :: l => by have := full_sum g l; cases h : t.stamp <;> simp only [List.filterMap_cons, h, Option.map_none, Option.map_some, List.map_cons, List.sum_cons] <;> omega
theorem block_size {v v' : View Hi} {s : Str} (h1 : Ok E C (block c Hi acc v s) v') :
    c.ep v.ch.len ≤ c.emax ∧ ∃ b, v'.arch = v.arch ++ [b] ∧ (Blk.words b).length ≤ c.cap ∧ (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj := by
  simp only [block, ok_bind, ok_get, ok_need, ok_pure, ok_mapM] at h1
  obtain ⟨txs, hp, ids, hids, _, ⟨hs, _, hn, hperm, _, _, _, he, hk, _⟩, r, hr, st, _, rfl⟩ := h1
  refine ⟨he, _, rfl, ?_, by rwa [List.length_map, ← hr.len]⟩
  have h1 := Wire.parse_len hp
  rw [sum_add] at h1
  have h2 := full_sum (·.words.length) txs
  have h3 := sub_sum ((List.filter_sublist (l := ids.zip txs) (p := fun x => x.2.body.eff.on ∧ x.2.stamp.isNone)).map (·.2.body.words.length))
  have h4 : ((ids.zip txs).map (·.2.body.words.length)) = txs.map (·.body.words.length) := by
    rw [← List.map_snd_zip (l₁ := ids) (l₂ := txs) (Nat.le_of_eq hids.len), List.map_map, List.map_snd_zip (Nat.le_of_eq hids.len)]; rfl
  have h5 := hperm.nodup_iff.mpr (List.Nodup.sublist (List.filter_sublist.map _) (by rwa [List.map_fst_zip (Nat.le_of_eq hids.len.symm)]))
  generalize (ids.zip txs).filter _ = bare at *
  generalize txs.filterMap _ = full at *
  have h6 := cover_once (g := fun t : Tx => t.body.words.length) (L := full.map (·.2.guests)) (by rwa [← List.flatMap_def]) bare
  have h7 := All2.map_eq.mp (hr.imp (S := fun x y => x.1.words.length + ((bare.filter (·.1 ∈ x.2.guests)).map (·.2.body.words.length)).sum = y.2.2.length)
    fun x y h => by rw [(stamp_ok h).1, (sorted_perm _).length_eq]; simp [List.length_flatMap, Function.comp_def])
  have h8 := congrArg List.sum h7
  rw [sum_add] at h8
  simp only [List.map_map, Function.comp_def] at h6
  simp only [Blk.words, List.length_flatMap, List.map_map, Function.comp_def]
  rw [h4] at h3; omega
theorem blocks_size : ∀ {bs : List Str} {v v' : View Hi}, Accepted c Hi E C v v.arch → (∀ t, t < v.arch.length → c.ep t ≤ c.emax) ∧
    (∀ b ∈ v.arch, (Blk.words b).length ≤ c.cap ∧ (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) → Ok E C (bs.foldlM (block c Hi acc) v) v' →
    (∀ t, t < v'.arch.length → c.ep t ≤ c.emax) ∧ ∀ b ∈ v'.arch, (Blk.words b).length ≤ c.cap ∧ (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj
  | [], _, _, _, I, h1 => ok_foldlM_nil.mp h1 ▸ I
  | _ :: _, v, _, A, I, h1 => by
    obtain ⟨u, h2, h3⟩ := ok_foldlM_cons.mp h1
    obtain ⟨_, A', e⟩ := block_ok A h2
    obtain ⟨h4, b, h5, h6⟩ := block_size h2
    refine blocks_size (e ▸ A') (h5 ▸ ⟨fun t ht => ?_, fun x hx => (List.mem_append.mp hx).elim (I.2 x) fun m => List.mem_singleton.mp m ▸ h6⟩) h3
    have := A.len.1
    rw [List.length_append, List.length_singleton] at ht
    exact (Nat.lt_or_ge t v.arch.length).elim (I.1 t) fun m => (by omega : v.ch.len = t) ▸ h4
theorem q_tree {t : Tag} {leaf : List α → Pg W} {s : Nat} (h1 : ∀ l, Quiet E (leaf l)) : ∀ d l, Quiet E (tree t leaf s d l)
  | 0, l => h1 l
  | d + 1, _ => (q_tree h1 d _).bind fun _ => (q_tree h1 d _).bind fun _ => .h
theorem q_name (k l) : Quiet E (name c k l) := Quiet.need.bind fun _ => Quiet.need.bind fun _ =>
  (Quiet.need.bind fun _ => q_tree (fun _ => .h) _ _).bind fun _ => .h
theorem q_txid (x : Eff) : Quiet E x.txid := by unfold Eff.txid Eff.bundle; quiet
theorem q_m (x : Eff) : Quiet E x.m := by have := q_txid (E := E) x; unfold Eff.m; quiet
theorem q_ok (t : Tx) : Quiet E t.ok := by have := q_txid (E := E) t.body.eff; have := q_m (E := E) t.body.eff; unfold Tx.ok; quiet
theorem q_word {e} (b : Body) : Quiet E (b.word c e) := by
  refine Quiet.bind ?_ fun _ => (q_name _ _).bind fun _ => .h
  have := q_m (E := E) b.eff; have := q_txid (E := E) b.eff; unfold Body.roots; quiet
theorem q_block (h1 : ∀ s t b, Quiet E (Hi.tick s t b)) (v s) : Quiet E (block c Hi acc v s) :=
  Quiet.get.bind fun _ => (Quiet.mapM q_ok).bind fun _ => Quiet.need.bind fun _ => (Quiet.mapM fun _ => Quiet.get.bind fun _ => (q_name _ _).bind fun _ =>
    (Quiet.mapM q_word).bind fun _ => (q_name _ _).bind fun _ => Quiet.need.bind fun _ => .pure).bind fun _ => (h1 _ _ _).bind fun _ => .pure
theorem q_avk (a : Acct) : Quiet E a.avk := Quiet.need.bind fun _ => (Quiet.mapM fun _ => by unfold leaf; quiet).bind fun _ =>
  (q_tree (fun _ => .pure) _ _).bind fun _ => Quiet.h.bind fun _ => .h
theorem q_addr (a : Acct) (i) : Quiet E (a.addr i) := by have := q_avk (E := E) a; unfold Acct.addr; quiet
theorem q_rk (y : Act) : Quiet E y.rk := by unfold Act.rk rkIn rkOut; quiet
theorem q_appr (a x c0 l) : Quiet E (approval a x c0 l) := by have := q_avk (E := E) a; have := q_m (E := E) x; unfold approval links; quiet
macro "quiet'" : tactic => `(tactic| repeat' (first | exact q_avk _ | exact q_addr _ _ | exact q_rk _ | exact q_appr _ _ _ _ | exact q_m _ | exact q_ok _ | exact Quiet.pure | exact Quiet.h | exact Quiet.need | exact Quiet.get | exact Quiet.sig | apply Quiet.bind | apply Quiet.mapM | apply Quiet.ite | intro _))
attribute [local irreducible] Acct.avk Acct.addr Act.rk approval Eff.m Tx.ok Quiet in
theorem q_press (s wh G x seen far) : Quiet E (press s wh G x seen far) := by unfold press Group.link Note.fcw Far.link rkIn; dsimp only; quiet'
attribute [local irreducible] Acct.avk Acct.addr Act.rk approval Eff.m Tx.ok Quiet in
theorem q_ready (v s o) : Quiet E (ready c Hi v s o) := by
  unfold ready Held.look master Note.change; dsimp only
  refine (Quiet.mapM fun _ => (q_press _ _ _ _ _ _).bind fun _ => ?_).bind fun _ => ?_ <;> quiet'
theorem need_congr {p q : Prop} [Decidable p] [Decidable q] (h1 : p ↔ q) : need p = need q := by simp [need, h1]
theorem ok_stamped {b : Body} {sg : List Str} {a n : W} {pf : Str} (ho : b.eff.on = true) : (Tx.mk b sg (some ⟨a, n, [], pf⟩)).ok = (Tx.mk b sg none).ok := by
  unfold Tx.ok; dsimp only; congr 1; exact need_congr (by simp [ho])
theorem c_txid (x : Eff) : Cost E x.txid 7 := by
  have : Cost E x.bundle 3 := by
    unfold Eff.bundle; split
    · exact Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .h
    · exact Cost.h.le
  exact Cost.need.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => this.bind fun _ _ => .h
theorem c_m (x : Eff) : Cost E x.m (8 + x.ins.length * 2) :=
  ((c_txid x).bind fun _ _ => (Cost.mapM fun _ _ => Cost.h.bind fun _ _ => .h).bind fun _ _ => .h).le
theorem c_sig {a : Nat} {y g : Str} {m : W} : Cost E (.sig a y m g (pure ())) 1 := by
  simp only [Cost, Pg.log]; split
  · exact Nat.le_refl _
  · exact Nat.zero_le _
theorem c_ok (t : Tx) : Cost E t.ok (15 + t.body.eff.ins.length * 4) :=
  (Cost.need.bind fun _ _ => (c_m _).bind fun _ _ => (Cost.mapM fun _ _ => Cost.h.bind fun _ _ => c_sig).bind fun _ _ => c_txid _).le
    (by rw [List.length_zip]; omega)
theorem ok_true {p : Pg α} {a : α} : Ok E (fun _ => True) p a ↔ p.run E = some a := ⟨fun h => h.1, fun h => ⟨h, fun _ _ => trivial⟩⟩
theorem c_self {p : Pg α} : Cost E p (p.log E).length := Nat.le_refl _
theorem lt_nodup {l : List W} (h1 : l.Pairwise (· < ·)) : l.Nodup := h1.imp fun {a b} h (e : a = b) => BitVec.lt_irrefl _ (e ▸ h)
theorem cap_ok (hc : c.Ok) : 2000000 ≤ c.cap ∧ c.cap ≤ 2 ^ 25 := by unfold Cfg.Ok at hc; omega
theorem three (hc : c.Ok) : 3 * 2 ^ c.lgE ≤ 2 ^ c.dj := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hc.2.2.2.2.2.2.2.1; rw [Nat.pow_add] at this; omega
theorem len_lt (hc : c.Ok) {t : Nat} (h3 : c.ep t ≤ c.emax) : t < 2 ^ 32 := by
  have := Nat.two_pow_pos (32 - c.lgE)
  have h10 : t / 2 ^ c.lgE < 2 ^ (32 - c.lgE) := by unfold Cfg.ep Cfg.emax at h3; omega
  rwa [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hc.1] at h10
theorem live_wire (c : Cfg) (Hi : Hist) (hc : c.Ok) (E : Env) : LiveWire c Hi ser E where
  arch C acc bs v h1 := ⟨arch_ok h1, by
    simp only [validate, ok_bind] at h1
    obtain ⟨s, hs, h1⟩ := h1
    have := blocks_size (arch_ok (acc := acc) (bs := []) (ok_bind.mpr ⟨s, hs, ok_pure.mpr rfl⟩)) ⟨nofun, nofun⟩ h1
    exact ⟨this.1, fun b hb => Nat.le_trans (this.2 b hb).1 (cap_ok hc).2, fun b hb => (this.2 b hb).2⟩⟩
  quiet h1 := ⟨fun _ _ => h1.1.bind fun _ => Quiet.foldlM (q_block h1.2), q_ready⟩
  ok C b sg id hs h1 hp h0 := by
    have := hs.2
    refine ⟨?_, (c_ok _).le (by dsimp only; omega), (c_m _).le⟩
    simp only [Tx.ok, ok_bind, ok_need] at h1 ⊢
    obtain ⟨u, ⟨_, a2, a3, a4, _, a6⟩, h1⟩ := h1
    exact ⟨u, ⟨hp, a2, a3, a4, by rw [if_pos hs.1]; exact h0, a6⟩, h1⟩
  blk v b sg a pf acc n Y hs hpf h1 := by
    intro p
    have h2 := ok_true.mpr h1
    simp only [one, ok_bind, ok_pure, Prod.mk.injEq] at h2
    obtain ⟨id, k1, e0, k0, n', k2, w, k3, Y', k4, st, k5, e1, e2⟩ := h2
    subst n' Y'
    obtain ⟨f0, f1, f2, f3, _⟩ := tx_facts k1
    obtain ⟨g1, _, g2, g3, _⟩ := txid_wf f0
    have f4 : sg.length = b.eff.ins.length := by
      have k := k1; simp only [Tx.ok, ok_bind, ok_need] at k; obtain ⟨_, k, _⟩ := k; exact k.2.2.2.2.2.1
    have hl := Wire.enc_len (b := b) (sg := sg) (a := a) (n := n) (pf := pf) f1
    have := hs.2
    have hp : parse (ser ⟨b, sg, some ⟨a, n, [], pf⟩⟩) = some [⟨b, sg, some ⟨a, n, [], pf⟩⟩] :=
      Wire.parse_enc (by simp) fun t ht => List.mem_singleton.mp ht ▸ ⟨fun h => absurd (hs.1.symm.trans h) nofun, f4, f1, g1, f2, g2, g3, txid_exp f0, by omega⟩
    have e : p = (do
        let _ ← (Tx.mk b sg none).ok
        need ((ser ⟨b, sg, some ⟨a, n, [], pf⟩⟩).length ≤ c.cap ∧ v.ch.len < 2 ^ 32 ∧ b.words.Nodup ∧
          (∀ u ∈ v.ch.bodies, c.ep v.ch.len ≤ c.ep u.1 + 1 → ∀ w ∈ u.2.words, w ∉ b.words) ∧
          ((v.ch.all.flatMap (·.2.eff.ins) ++ b.eff.ins).map (·.id)).Nodup ∧ c.ep v.ch.len ≤ c.emax ∧ 3 * 2 ^ c.lgE ≤ 2 ^ c.dj ∧
          (b.eff.exp = 0 ∨ v.ch.len ≤ b.eff.exp))
        let e ← get ((Hi.seen v.st).find? (·.2 = a))
        let n' ← name c .tg (sorted b.words)
        let Y' ← name c .wd [← b.word c e.1]
        need (c.names v.ch.len e.1 ∧ (sorted b.words).length < c.room ∧ b.eff.rks.Nodup ∧ n' = n ∧ acc a Y' pf)
        pure ⟨← Hi.tick v.st v.ch.len [(n', sorted b.words)], ⟨v.ch.len + 1, v.ch.all ++ [(v.ch.len, b)]⟩, v.owed ++ [(a, Y')],
          v.arch ++ [[(n', sorted b.words)]]⟩) := by
      show block c Hi acc v _ = _
      unfold block stamp; rw [hp]
      show (pure _ >>= _ : Pg _) = _
      simp [ok_stamped hs.1, sorted]
      congr 1; funext _; congr 1
      exact need_congr (by simp [hs.1, List.map_flatMap])
    rw [e]
    constructor
    · unfold one
      rw [log_ok k1.1 (f := fun _ => get _ >>= _), log_ok k0.1, log_ok k2.1, log_ok k3.1, log_ok k4.1, log_ok k5.1]
      simp only [List.length_append]
      refine Cost.le (c_self.bind fun _ _ => Cost.need.bind fun _ _ => Cost.get.bind fun e' he => c_self.bind fun n' hn =>
        Cost.bind (n := ((b.word c e0.1).log E).length) ?_ fun w' hw =>
        Cost.bind (n := ((name c .wd [w]).log E).length) ?_ fun _ _ => Cost.need.bind fun _ _ =>
        Cost.bind (n := ((Hi.tick v.st v.ch.len [(n, sorted b.words)]).log E).length) ?_ fun _ _ => .pure)
      · cases he.symm.trans k0.1; exact c_self
      · cases he.symm.trans k0.1; cases hw.symm.trans k3.1; exact c_self
      · cases hn.symm.trans k2.1; exact c_self
    · intro e h3 h4 h5 h6 h7 h8 h9 hx
      cases h7.symm.trans (ok_get.mp k0)
      have ht := len_lt hc h3
      have := cap_ok hc
      refine ⟨_, ok_true.mp (by
        simp only [ok_bind, ok_need, ok_get, ok_pure]
        exact ⟨id, k1, (), ⟨Nat.le_trans (Wire.ser_len _) (by omega), ht, (sorted_perm _).nodup_iff.mp (lt_nodup (name_op k2).2.2.1), h5, h6, h3, three hc, hx⟩, _, h7, _, k2, _, k3, _, k4, (),
          ⟨h8, by rw [(sorted_perm _).length_eq]; exact h4, lt_nodup f3, rfl, h9⟩, st, k5, rfl⟩), rfl⟩
end PrimeDesign
#print axioms PrimeDesign.live_wire
