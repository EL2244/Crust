import WrittenTop.EarlyTestDefs
/-! The early tests on the written-out top give Alive, and uniform coins fail them with chance below 2^-87. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] [Nonempty Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
theorem tx_of {B : ℕ} {o : MkT.O2 Q} {r} (eX : ∀ ρ c, o.2.1.2 (Nat.ofBits ρ + 128 * (B + Nat.ofBits c)) = MaskedHiding.ringX r ρ c)
    (t : Submodule.span (ZMod 2) (Set.range fun q : (Fin 7 → Bool) × (Fin 6 → Bool) => MaskedHiding.ringX r q.1 q.2) = ⊤) : MkG.TXs (Ico (128 * B) (128 * (B + 64))) o := fun a => by
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp (show a ∈ _ by rw [t]; trivial)
  let ix := fun q : (Fin 7 → Bool) × (Fin 6 → Bool) => Nat.ofBits q.1 + 128 * (B + Nat.ofBits q.2)
  have lt := fun q : (Fin 7 → Bool) × (Fin 6 → Bool) => And.intro (Nat.ofBits_lt_two_pow q.1) (Nat.ofBits_lt_two_pow q.2)
  have inj : Function.Injective ix := fun q q' y => by
    have := lt q; have := lt q'; simp only [ix] at y
    exact Prod.ext (by rw [← bits_inv q.1, show Nat.ofBits q.1 = Nat.ofBits q'.1 by omega, bits_inv]) (by rw [← bits_inv q.2, show Nat.ofBits q.2 = Nat.ofBits q'.2 by omega, bits_inv])
  refine ⟨(univ.filter (e · = 1)).image ix, fun i m => ?_, ?_⟩
  · rw [mem_image] at m; obtain ⟨q, -, y⟩ := m; have := lt q; simp only [ix] at y; rw [mem_Ico]; omega
  · rw [sum_image fun _ _ _ _ y => inj y, sum_filter, ← he]
    exact sum_congr rfl fun q _ => by rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (e q) with y | y <;> simp [y, ix, eX]
theorem rd_eq {C : Type} {g} {π : (ℕ → Q) → C} {y a} (e : c.rd g π y = some a) : a = π (c.wd (c.cw y)) := by unfold Coin.rd at e; split_ifs at e; exact (Option.some.inj e).symm
theorem kc_unif {nv s no : ℕ} (nv1 : 10 ≤ nv ∧ nv ≤ 21) (s1 : 1 < s) (n9 : 9 ≤ no) (m : 4096 ≤ c.n) (ν : Fin (s + 2 * no + 88) → Reproofs.Law Cell) (hν : ∀ i, (ν i).map c.cw = @Reproofs.Law.unif _ _ ⟨0⟩) (φ : _ → Prop) :
    ((Reproofs.Law.pi ν).Pr fun y => φ (kc nv s no fun i => c.wd (ex0 (fun i => c.cw (y i)) i))) = (@Reproofs.Law.unif _ _ ⟨0⟩).Pr φ := by
  have : Nonempty Q := ⟨0⟩
  have e := Reproofs.Law.pi_map ν fun _ => c.cw
  simp only [hν, Reproofs.Law.pi_unif] at e
  have ad : ∀ (a b : Fin (s + 2 * no + 88) → Fin c.n → Q) i j, c.wd (ex0 (a + b) i) j = c.wd (ex0 a i) j + c.wd (ex0 b i) j := fun a b i j => by unfold Coin.wd ex0; split_ifs <;> simp
  rw [← MaskedHiding.unif_map_surj (AddMonoidHom.mk' (fun a : Fin (s + 2 * no + 88) → Fin c.n → Q => kc nv s no fun i => c.wd (ex0 a i)) fun a b => by simp only [kc, ad, Prod.mk_add_mk, Matrix.cons_add_cons, Matrix.empty_add_empty]; rfl) ?_ φ, e]
  · simp only [Reproofs.Law.Pr, Reproofs.Law.E_map]; rfl
  rintro ⟨η', ⟨ϱ, zz⟩, ⟨rg, zr⟩, sg⟩
  let wp : ℕ → Q := fun i => if a : i / (8 + nv) < 14 then let e := η' ⟨_, a⟩; let j := i % (8 + nv); if j = 7 + nv then e.2.2 else if j < 17 then ex0 e.1 (j - 7) else ex0 e.2.1 (j - 17) else 0
  let W : ℕ → ℕ → Q := fun i j => if i = 1 then wp j else if i ≤ s + 40 then ex0 ϱ ((i - s - 2) / 2) else if i ≤ s + 42 + 2 * no then [rg.2.2 0, rg.2.2 1, rg.2.1 5, rg.2.1 4, rg.2.1 3, rg.1 6, rg.2.1 2, rg.2.1 1, rg.2.1 0].getD ((i - s - 44) / 2) 0 else
    if i ≤ s + 65 + 2 * no then [rg.1 5, rg.1 4, rg.1 3, 0, 0, rg.1 2, rg.1 1, rg.1 0].getD ((i - s - 2 * no - 45) / 2) 0 else if i ≤ s + 67 + 2 * no then rg.2.2 2 else if i ≤ s + 69 + 2 * no then ex0 sg j else
    if i ≤ s + 83 + 2 * no then ex0 zr ((i - s - 2 * no - 71) / 2) else zz
  refine ⟨fun i j => W i j, ?_⟩
  have w0 : ∀ i < s + 2 * no + 88, ∀ j < 4096, c.wd (ex0 (fun (i : Fin (s + 2 * no + 88)) (j : Fin c.n) => W i j) i) j = W i j := fun i a j b => by rw [Coin.wd, dif_pos (by omega), ex0, dif_pos a]
  rw [AddMonoidHom.mk'_apply]
  replace w0 : ∀ i < s + 2 * no + 88, ∀ j < 4096, (fun i => c.wd (ex0 (fun (i : Fin (s + 2 * no + 88)) (j : Fin c.n) => W i j) i)) i j = W i j := w0
  generalize (fun i => c.wd (ex0 (fun (i : Fin (s + 2 * no + 88)) (j : Fin c.n) => W i j) i)) = V at w0 ⊢
  have w : ∀ (j : Fin 14), ∀ i < 8 + nv, V 1 (i + (8 + nv) * j) = if i = 7 + nv then (η' j).2.2 else if i < 17 then ex0 (η' j).1 (i - 7) else ex0 (η' j).2.1 (i - 17) := fun j i l => by
    rw [w0 _ (by omega) _ (by have := Nat.mul_le_mul (show 8 + nv ≤ 29 by omega) j.2.le; omega)]
    simp only [W, if_true, wp, Nat.add_mul_div_left _ _ (show 0 < 8 + nv by omega), Nat.div_eq_of_lt l, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, j.2, dif_pos]
  have hb : ∀ j < 9, V (s + 2 * 20 + 2 + 2 * j + 2) 0 = [rg.2.2 0, rg.2.2 1, rg.2.1 5, rg.2.1 4, rg.2.1 3, rg.1 6, rg.2.1 2, rg.2.1 1, rg.2.1 0].getD j 0 := fun j l => by
    rw [w0 _ (by omega) _ (by omega)]; simp only [W]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
  have hq : ∀ j < 11, V (s + 2 * 20 + 2 * no + 3 + 2 * j + 2) 0 = [rg.1 5, rg.1 4, rg.1 3, 0, 0, rg.1 2, rg.1 1, rg.1 0].getD j 0 := fun j l => by
    rw [w0 _ (by omega) _ (by omega)]; simp only [W]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
  have hn : V (s + 2 * 20 + 2 * no + 27) 0 = rg.2.2 2 := by
    rw [w0 _ (by omega) _ (by omega)]; simp only [W]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  refine Prod.ext (funext fun j => Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ((w j _ (by omega)).trans (if_pos rfl)))) (Prod.ext (Prod.ext (funext fun j => ?_) ?_)
    (Prod.ext (Prod.ext (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))) (funext fun j => ?_)) (funext fun j => ?_)))
  · have := i.2; refine (w j _ (by omega)).trans ?_; rw [if_neg (by omega), if_pos (by omega)]; simp [ex0]
  · have := i.2; refine (w j _ (by omega)).trans ?_; rw [if_neg (by omega), if_neg (by omega)]; simp [ex0]
  · have := j.2; refine (w0 _ (by omega) _ (by omega)).trans ?_; simp only [W]; rw [if_neg (by omega), if_pos (by omega), show (s + 2 * j + 2 - s - 2) / 2 = j by omega, ex0, dif_pos j.2]
  · refine (w0 _ (by omega) _ (by omega)).trans ?_; simp only [W]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · fin_cases j; exacts [hq 7 (by omega), hq 6 (by omega), hq 5 (by omega), hq 2 (by omega), hq 1 (by omega), hq 0 (by omega), hb 5 (by omega)]
  · fin_cases j; exacts [hb 8 (by omega), hb 7 (by omega), hb 6 (by omega), hb 4 (by omega), hb 3 (by omega), hb 2 (by omega)]
  · fin_cases j; exacts [hb 0 (by omega), hb 1 (by omega), hn]
  · have := j.2; refine (w0 _ (by omega) _ (by omega)).trans ?_; simp only [W]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (s + 2 * 20 + 2 * no + 29 + 2 * j + 2 - s - 2 * no - 71) / 2 = j by omega, ex0, dif_pos j.2]
  · have := j.2; refine (w0 _ (by omega) _ (by omega)).trans ?_; simp only [W]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), ex0, dif_pos j.2]
theorem rds_eq {g cc s N r} (h : Rds (c.rd g (· 0)) cc s N r) : (∀ j < N, r.getD j 0 = c.wd (c.cw (cc (s + 2 * j + 2))) 0) ∧ r = List.ofFn fun j : Fin N => c.wd (c.cw (cc (s + 2 * j + 2))) 0 :=
  ⟨fun j l => rd_eq (h.2 j l), List.ext_getElem (by simp [h.1]) fun j a b => by
    have := rd_eq (h.2 j (h.1 ▸ a)); rw [List.getD_eq_getElem _ _ a] at this; simpa using this⟩
theorem pre9 (b : List Q) (l : 9 ≤ b.length) : b = [b.getD 0 0, b.getD 1 0, b.getD 2 0, b.getD 3 0, b.getD 4 0, b.getD 5 0, b.getD 6 0, b.getD 7 0, b.getD 8 0] ++ b.drop 9 :=
  match b, l with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
/-- The front has n0 messages.  (a) If the ground bits of the answers so far have not stopped the run and the early tests in closed form pass, then Alive holds.
(b) If the words of the answers are uniform and independent, some test fails with chance below 2^-87, for any points w0. -/
theorem earlyS (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) (sz' : p.nv ≤ 21 ∧ p.t ≤ 63 ∧ f.sp = 20) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let fr := Z.front N dX pre Y x enc; let no := 10 + lg f.nu; let nv := 8 + 2 + (p.nv - 10)
    ∃ s0, let n0 := s0 + 2 * 20 + 2 * no + 46
      (∀ md g π cc o, play (fx cc) (fr md g π) [] = some o → o.1.length = n0) ∧
      (∀ (U : MkG.Up N) cs, U.n0 = n0 → cs ≠ [] → (cs.length < (trace (fx (MkG.cfn cs)) (fr none 0 0) []).length ∨ play (fx (MkG.cfn cs)) (fr none 0 0) [] ≠ none) →
        (n0 < cs.length → N.L0.fch (MkG.cfn cs (n0 + 1)) ≠ none) →
        EarlyT p.k nv p0 n0 U.n1 no cs.length (N.L0.ps (U.pts (cs.drop (cs.length - U.n1)))) (kc p.nv s0 no fun i => c.wd (c.cw (MkG.cfn cs i))) →
        Z.Alive N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 U cs) ∧
      ∀ (ν : Fin (s0 + 2 * no + 88) → Reproofs.Law Cell) w0, (∀ i, (ν i).map c.cw = @Reproofs.Law.unif _ _ ⟨0⟩) →
        ((Reproofs.Law.pi ν).Pr fun y => ¬ ∀ n1 n, EarlyT p.k nv p0 n0 n1 no n (N.L0.ps w0) (kc p.nv s0 no fun i => c.wd (ex0 (fun i => c.cw (y i)) i))) < 1 / 2 ^ 87 := by
  intro Z N c0 pre Y fr no nv
  have z := sz dK un h m k (Y := Y) rfl
  have fit := h.lv.2.2.2.1.fit m; have n10 := h.lv.2.2.1
  have k1 : 1024 ≤ p.k := (z.cols 1023).1 (.inl (by omega))
  have o1 : ∀ g, Onto (c.rd g (· 0)) := fun g a => by simpa [show 0 < c.n by omega] using rd_onto (c := c) g (· 0) fun _ => a
  have hh : Z.OK N pre (fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)) _ ∧ Z.PreOK pre (fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)) Y x enc := ⟨mkS_ok dK h y m _ L T, fun _ ρ z R => Slot.preS_fr hd (by show f.sp = _; omega) y.2.1 y.2.2.2
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 (j + 4) (Nat.add_lt_add_right l 4) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl))
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 j (l.trans_le (Nat.le_add_left 4 (f.gg + lb))) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl)) R,
    IP.safe_chal0 le_rfl fun _ => RL.bind (j := 4 + 0 + 1) (mptree_rl _ _ _) fun _ _ => RL.any _ fun _ _ => RL.resid (k := 4 + 0) (RL.bind (mptree_rl _ _ _) fun _ => by exact rfl), Slot.preS_tg, Slot.preS_sy⟩
  obtain ⟨s0, s1, fm⟩ := MkG.front_form (dX := dX) z hh hd (fun _ _ => preS_al _) preS_at
  have ev : Evr (fr none 0 0) := MkG.front_ev z hh (fun _ _ => preS_al _) (fun _ => o1 _) (by simp only [Coin.core, Coin.src]; exact rd_ne rfl) (o1 _) (by simp only [Coin.core, lvM, Coin.lv]; exact rd_ne rfl)
    (by simp only [Coin.core, Coin.src]; exact rd_ne rfl) (by simp only [mkS, mkT]; exact rd_ne rfl) (by simp only [mkS]; exact rd_ne rfl) ⟨0, o1 (2 + f.X) 0⟩ (preS_ev (fun _ => o1 _) (rd_ne rfl))
  have e1 : (soS (shO f) ((kl f).slot P.z12)).n = 20 := sz'.2.2
  have e2 : (soS (shO f) ((kl f).slot P.z12)).no = no := rfl
  simp only [e1, e2] at fm
  refine ⟨s0, fun md g π cc o e => (fm md g π cc _ _ _ e).1, fun U cs n0 ne ns dz ⟨a4, a1, aX, a2, az, a5⟩ => ?_, fun ν w0 hν => ?_⟩
  · obtain ⟨cc, ⟨t, η, o⟩, ag, a⟩ : ∃ cc o, (∀ i ≤ cs.length, cc i = MkG.cfn cs i) ∧ play (fx cc) (fr none 0 0) [] = some o :=
      ns.elim (fun l => ev.ext _ _ _ (.inl l)) fun l => (Option.ne_none_iff_exists'.mp l).elim fun o e => ⟨_, o, fun _ _ => rfl, e⟩
    obtain ⟨ln, ep, r1, r2, b, q', nu, sg, r3, r4, en, es, eA, eX⟩ := fm _ _ _ _ _ _ _ a
    have l0 : 0 < cs.length := List.length_pos_iff.mpr ne
    rw [ag 1 l0] at ep
    have g4 := fun w => t4_of (N := N) (η := η) (w := w) (fun i => (w.toFinset.equivFin.symm i).1) (fun y l => ⟨w.toFinset.equivFin ⟨y, List.mem_toFinset.mpr l⟩, by simp⟩) (valQ p.k nv w) (fun _ _ => rfl) conQ
      (kc p.nv s0 no fun i => c.wd (c.cw (MkG.cfn cs i))).1 rfl k1 fun j => by
        simp only [N, Coin.core, lvM, Coin.lv] at ep
        simp only [N, Coin.core, lvM, Coin.lv, rd_eq ep, etaC, j.2, dif_pos, List.ofFn_add (n := 8) (m := 8), List.append_assoc]
        refine ⟨(List.drop_left' (by simp)).trans (congrArg₂ _ (congrArg _ (funext fun i => ?_)) rfl), rfl⟩
        have := i.2
        rw [show pix p.nv (Fin.natAdd 8 i) = 7 + i by simp only [pix, Fin.val_natAdd]; split_ifs <;> omega]; rfl
    have rx : U.n0 ≤ cs.length + 19 → ∀ ρ d, o.2.1.2 (Nat.ofBits ρ + 128 * (256 * bmT f + 192 + Nat.ofBits d)) = MaskedHiding.ringX (kc p.nv s0 no fun i => c.wd (c.cw (MkG.cfn cs i))).2.2.1.1 ρ d := fun l ρ d => by
      have hb := fun j (a : j < 9) => ((rds_eq r3).1 j (by omega)).trans (congrArg (fun y => c.wd (c.cw y) 0) (ag _ (by omega)))
      have hq := fun j (a : j < 11) => ((rds_eq r4).1 j a).trans (congrArg (fun y => c.wd (c.cw y) 0) (ag _ (by omega)))
      rw [ag _ (by omega)] at en
      rw [eX _ (by have := Nat.ofBits_lt_two_pow ρ; have := Nat.ofBits_lt_two_pow d; omega), pre9 b (by have := r3.1; omega), show (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))).sp.xg q' =
        [q'.getD 7 0, q'.getD 6 0, q'.getD 5 0, q'.getD 2 0, q'.getD 1 0, q'.getD 0 0] from rfl, rd_eq (π := (· 0)) en, hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7, hb 8, hq 0, hq 1, hq 2, hq 5, hq 6, hq 7]
      exact ring_X _ (kc p.nv s0 no fun i => c.wd (c.cw (MkG.cfn cs i))).2.2.1.1 _ ρ d
      all_goals omega
    refine ⟨cc, t, η, o, ag, a, ln.trans n0.symm, g4 _ a4, fun l => ?_, fun l => tx_of (rx l) (aX (n0 ▸ l)), fun l => ?_, fun l => ?_, fun l => g4 _ (a5 l)⟩
    · rw [e2] at l
      rw [(rds_eq r1).2, ← Nat.mod_eq_of_lt (sz'.2.2 ▸ k.2.2.2.2 : p0 < 2 ^ 20), ← Nat.ofBits_testBit, eqT_bits, funext fun j : Fin 20 => congrArg (fun y => c.wd (c.cw y) 0) (ag (s0 + 2 * j + 2) (by omega))]
      exact a1 (n0 ▸ l)
    · rw [ag _ (by omega)] at es
      refine t23_of ((rds_eq r2).2.trans (congrArg List.ofFn (funext fun j => congrArg (fun y => c.wd (c.cw y) 0) (ag _ (by omega))))) (fun i => (eA i).trans ?_) (rx (by omega)) (a2 (n0 ▸ l)).1 (a2 (n0 ▸ l)).2
      rw [rd_eq (π := fun w (i : Fin 32) => w i) es]; rfl
    · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.mp (dz (n0 ▸ l))
      rw [MkG.zAt, n0, e, Option.getD_some, rd_eq (π := (· 0)) e]; exact az (n0 ▸ l)
  · rw [kc_unif ⟨n10, sz'.1⟩ s1 (by omega) m ν hν fun a => ¬ ∀ n1 n, EarlyT p.k nv p0 (s0 + 2 * 20 + 2 * no + 46) n1 no n (N.L0.ps w0) a]
    have lW : (N.L0.ps w0).toFinset.card ≤ 63 := (List.toFinset_card_le _).trans ((psQ_len fit.2.2.2.2.2.1 _).trans sz'.2.1)
    have pf := MaskedHiding.pass_fail (K := Q) (card32 z.tf.1 z.tf.2.1 z.tf.2.2.1 z.tf.2.2.2.1) (by rw [Nat.card_eq_fintype_card, card_Q]) lW (show p.nv - 10 ≤ 11 by omega) (p0.testBit ·) (valQ p.k nv (N.L0.ps w0))
      (interp_rs (k := p.k) (nv := nv) cantorQ (Nat.pow_le_pow_right two_pos fit.2.2.1) (lW.trans (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 6 ≤ _ by omega)))) (by omega) (fun i => ((N.L0.ps w0).toFinset.equivFin.symm i).1)
        (Subtype.val_injective.comp (Equiv.injective _)) (fun i a => ⟨_, rs_fix cantorQ _ _ _ _ a⟩) fun _ _ => rfl) conQ
    refine lt_of_le_of_lt (le_trans ?_ pf) (by norm_num)
    refine Reproofs.Law.Pr_mono _ fun a _ n t => n fun _ _ => ⟨⟨fun _ b => (t.2.2.2.1 0 b).imp fun _ e => ⟨fun i => i.elim0, e.2⟩, t.2.2.2.2⟩, fun _ => t.1.1, fun _ => ?_, fun _ => ⟨t.2.1, t.2.2.1⟩, fun _ => t.1.2, fun _ => t.2.2.2⟩
    have := congrArg (Submodule.map (LinearMap.fst (ZMod 2) Q Q)) t.2.1
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.mpr LinearMap.fst_surjective] at this
    exact this
end TowerProofs.ReferenceVerifier
