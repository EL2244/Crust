import TowerProofs.ResortTop
/-! The re-sorting top with true labels and evaluators, at the fixed format: safeMS. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV IndexMaps
section
variable {K Msg Cell S : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) (s : Src K Cell) (X : ℕ) {n : ℕ} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
def msortX (ln a lb la : ℕ) (L T : ℕ → K × K) (c0 : Cell → Option (Fin 3 → K)) (k0 p0 : ℕ → ℕ) (k1 : ℕ) (kt kp : ℕ → ℕ) : IP Msg Cell ((ℕ → CmX K × AV K n) × List (AV K n)) :=
  chalL 0 c0 fun g => bindR (mptreeX dK s X sw sp k0 p0 (ln + lb) [] (AV.c (∏ i ∈ range (2 ^ (ln + lb)), fac g ((L (2 ^ (ln + lb) + 2 ^ la + i)).1, L i)))) fun c => send 2 fun y => (mqX dK s X sw (k1 + 1) la (M sw k1 (dK y) 0)).bind fun q => send 2 fun w =>
  resid (q.2 + mle q.1 (fun i => (T i).1 + (g 1) * (T i).2) • M sw (k1 + 1 + 2 * la) (dK w) 0) <| bindR (mptreeX dK s X sw sp kt kp 4 c.1 (M sw (k1 + 1 + 2 * la) (dK w) 0)) fun t =>
  let E := fun e => (⟨c.1.take ln, tenE 0 (swT (a + 2) (c.1.drop ln ++ [e]) (g 1)), fun _ => 0⟩ : CmX K)
  .ret (fun k => if k = 0 then ({ E 0 with κ := fun r => (g 0 + g 2) * (1 + c.1.getD (ln + lb - 1) 0) * ee 0 (List.replicate a 0 ++ (c.1.take (ln + lb - 1) ++ [1, 0, 0, 0, 0]).drop ln) r }, c.2 + AV.c (g 0 + c.1.getD (ln + lb - 1) 0 * (g 0 + g 2))) else if k = 1 then (E 1, M sw k1 (dK y) 0) else
    (⟨t.1.take ln, fun _ => 0, ee 0 (List.replicate a 0 ++ t.1.drop ln)⟩, t.2 + AV.c (mle (t.1.drop (ln + lb)) fun w => kc la q.1 (brev 4 w))), [])
variable [Fintype Cell] {dK s X sw sp}
theorem msortX_sim {P : Slot K} {a lb la L T c0 k0 p0 k1 kt kp} (e : P.n = a + (lb + 4)) (b0 : 0 < lb) : Sim (RR fun x y => ∀ k, (x k).1.Rep P.ln P.n (y k).1 ∧ (x k).2 = (y k).2)
    (msortX (n := n) dK s X sw sp P.ln a lb la L T c0 k0 p0 k1 kt kp) (P.msort a lb la L T dK s c0 sw sp k0 p0 k1 kt kp) := by
  unfold msortX Slot.msort Slot.mlift2 mqX mq
  refine sim_chal fun g => (mptreeX_sim _ _ _).bindR ?_
  rintro c _ ⟨rfl, lc⟩
  refine sim_send fun y => sim_rounds fun q _ => sim_send fun w => sim_resid rfl ((mptreeX_sim _ _ _).bindR ?_)
  rintro t _ ⟨rfl, l⟩
  have E : ∀ b, CmX.Rep P.ln P.n ⟨c.1.take P.ln, tenE 0 (swT (a + 2) (c.1.drop P.ln ++ [b]) (g 1)), fun _ => 0⟩ (P.cmE a c.1 (g 1) b) := fun b =>
    ⟨rfl, by simp [lc], fun r h => by simpa [Slot.cmE] using tenE_eq 0 _ r (by simp [swT, eqP, h, e, lc]; omega), ext0⟩
  refine sim_ret ⟨fun k => ?_, rfl⟩
  dsimp only; split_ifs; exacts [⟨⟨rfl, (E 0).2.1, (E 0).2.2.1, fun r h => by
    dsimp only [Slot.cmU]; rw [ee_ext (by simp [lc, e]; omega) r h, mle_eq, mle_eq, ip, ip, mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..⟩, rfl⟩, ⟨E 1, rfl⟩, ⟨⟨rfl, by simp [l, lc]; omega, ext0, ee_ext (by simp [l, lc, e]; omega)⟩, rfl⟩]
end
attribute [local irreducible] instFintypeQ
namespace KL
open SlotProgramsModel Rows
/-- the lane word of item i of a client -/
def lan (P : SlotProgramsModel.Prog) (w : ℕ → Q) (i : ℕ) : Q := if i % 2 = 0 then P.fv w P.sx (16 * (i + 1)) else 1
/-- each listed pair sits in a slot whose lane word is the listed one (first word of the pairs after the anchors) -/
def Srt (P : SlotProgramsModel.Prog) (g lb la : ℕ) (T : ℕ → Q × Q) (w : ℕ → ℕ → Q) (l : ℕ → Q × Q) : Prop := ∀ i < 2 ^ (g + lb), ∃ al < 2 ^ g, ∃ k < 2 ^ lb, lan P (w al) k = (l (2 ^ (g + lb) + 2 ^ la + i)).1 ∧ Item P la T (w al) k (l i)
theorem sort_eq {L : KL} {P : SlotProgramsModel.Prog} {A TB W} (pub) (h : L.OK P.z12 A TB) (hW : ∀ J u, Bit (W J u)) {a lb la} {l T : ℕ → Q × Q} (n : L.n = a + (lb + 4)) (b : 0 < lb)
    (y : (L.slot P.z12).Srt (fun j => (L.slot P.z12).val ((L.slot P.z12).env (L.x pub) L.nJ W j)) a lb la l fun i => T (brev la i)) : Srt P L.g lb la T (fun al => wd (L.cl W al) (pub al)) l := by
  intro i u
  obtain ⟨J, m, z⟩ := Multiset.mem_map.mp (y.1 ▸ Multiset.mem_map_of_mem _ (mem_range.mpr u))
  replace m : J < 2 ^ (L.g + lb) := mem_range.mp m
  have a1 := Nat.mod_lt J (Nat.two_pow_pos L.g); have a2 : J / 2 ^ L.g < 2 ^ lb := Nat.div_lt_of_lt_mul (pow_add 2 _ _ ▸ m)
  have := lift_eq (l := fun i => (L.slot P.z12).pr2 _ a lb (brev (L.g + lb) i)) pub h hW n (fun J m => ⟨congrArg ((L.slot P.z12).pr2 _ a lb) (brev_brev (n := L.g + lb) m), y.2 J m⟩) (brev_lt L.g (J % 2 ^ L.g)) (brev_lt lb (J / 2 ^ L.g))
  rw [← ProgramTables.brev_add, brev_brev m, show (L.slot P.z12).pr2 _ a lb J = l i from congrArg Prod.snd z] at this
  refine ⟨_, brev_lt _ _, _, brev_lt _ _, Eq.trans ?_ (Prod.mk.inj z).1, this⟩
  obtain ⟨k, rfl⟩ : ∃ k, lb = k + 1 := ⟨lb - 1, by omega⟩
  have v : J / 2 ^ L.g / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (pow_succ 2 k ▸ a2)
  have c : J < 2 ^ (L.g + k) ↔ J / 2 ^ L.g / 2 ^ k = 0 := by rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
  rw [lan, Slot.lan, show (L.slot P.z12).ln = L.g from rfl, show L.g + (k + 1) - 1 = L.g + k from rfl, brev_top _ _ a2, Nat.mul_add_mod, Nat.mod_eq_of_lt v]
  refine if_ctx_congr c.symm (fun q => ?_) fun _ => rfl
  have q2 : J / 2 ^ L.g < 2 ^ k := Nat.div_lt_of_lt_mul (pow_add 2 _ _ ▸ q)
  have q3 : J / 2 ^ L.g + 2 ^ k < 2 ^ (k + 1) := by omega
  have w : brev L.n (2 ^ a * (J / 2 ^ L.g + 2 ^ k)) = 16 * (2 * brev k (J / 2 ^ L.g % 2 ^ k) + 0 + 1) := by
    rw [n, ProgramTables.brev_add, Nat.mul_mod_right, brev_zero, Nat.mul_div_cancel_left _ (by positivity), ProgramTables.brev_add, Nat.mod_eq_of_lt q3, Nat.div_eq_of_lt q3, brev_top _ _ q3, Nat.add_mod_right, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt q2, brev_zero]; omega
  rw [c.1 q, Slot.xw, show (L.slot P.z12).ln = L.g from rfl, pow_add 2 L.g, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity), ← w]
  refine (val_eq pub h hW (brev_lt _ _) 3 (brev_lt _ _)).symm.trans ?_
  rw [brev_brev a1, brev_brev (by rw [n, pow_add 2 a, pow_add 2 (k + 1)]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))]; rfl
end KL
namespace ReferenceVerifier
open WeightExact Fmt
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK un : Msg → ℕ → Q) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q) (D : Pads) (lb la : ℕ)
/-- single pads of the tree -/
def k2S : ℕ := (f.gg + lb) * (f.gg + lb - 1)
noncomputable def mkS : MkG Q Cell (soS (shO f) ((kl f).slot P.z12)) := let Z := mkT c f P D 4
  { Z with nc := 3, nr := max f.sp (19 + f.gg + lb), c1 := c.rd (lg (f.gg + max f.sp (19 + f.gg + lb)) + f.X) fun w => ((w (f.sp + f.gg), fun i => w i), fun i => w (f.sp + i)) }
noncomputable def preS (x : Msg) := msortX (n := f.sp) dK (c.src f.X) f.X (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) f.gg (f.sp - 4 - lb) lb la (prS dK x) (fun i => prS dK x (2 ^ (f.gg + lb) + brev la i))
  (c.rd (f.gg + lb + f.X) fun w i => w i) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
noncomputable def VMS (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) := (mkS c f P D lb).VX dK (c.src f.X) f.X IndexMaps.ns (plH f P.z12).rot (KL.omS (kl f) P) (w1s (bmT f)) (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ
  (fun x => slotH f P.z12 TB (words dK f x)) (preS c dK f D lb la) (lvM c un f q p) (c.lvU v (u.lk + lg u.nco) fun m => decQ f 1 v.R (dK m)) (lvs c dK f 2 r s)
variable {c f P TB D lb la} {q u r p v s} (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n)
include h y m
theorem mkS_ok (L0) (L T : Msg → ℕ → Q × Q) : (mkS c f P D lb).OK (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg)))
    (fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) (c.rd (f.gg + lb + f.X) fun w i => w i) (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)))
    (fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)) (1 / 2 ^ (128 + f.X)) := by
  set N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
  have n := h.num; have hs := c.src_ok n.2.1 (show 64 ≤ c.n by omega); have ne4 : 4 ≤ f.NE := h.ok.2.ne.1
  have d0 := c.draw (g := f.gg + lb + f.X) (π := fun w (i : Fin 3) => w i) (fun i : Fin 3 => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity) (Coin.dd (f.gg + lb) _ (a := (2 ^ (f.gg + lb) : ℕ)) (by simp))
  have d1 := c.draw (g := lg (f.gg + (max f.sp (19 + f.gg + lb) : ℕ)) + f.X) (π := fun w => ((w (f.sp + f.gg), fun i : Fin f.sp => w i), fun i : Fin f.gg => w (f.sp + i))) (Sum.elim (Sum.elim (fun _ : Unit => f.sp + f.gg) fun i : Fin f.sp => i.1) fun i : Fin f.gg => f.sp + i)
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))) (fun _ => rfl)
    (by rintro ((a | a) | a) ((b | b) | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro ((a | a) | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
    (by omega) (by positivity) (Coin.dd _ _ (a := (max f.sp (19 + f.gg + lb) : ℕ) + f.gg) (by exact_mod_cast (Nat.add_comm _ _).trans_le (le_lg (f.gg + (max f.sp (19 + f.gg + lb) : ℕ)))))
  have d3 := c.one (g := 2 + f.X) (by omega) (by omega) (by positivity) (Coin.dd 2 _ (a := (3 : ℕ)) (by norm_num))
  have k := fun ρ (z : ∀ q < 2 ^ f.sp, (soS (shO f) ((kl f).slot P.z12)).Rg ((kl f).MT P q) ((soS (shO f) ((kl f).slot P.z12)).val ρ) = 0) i j (l : Leaf f P.z12 D i j) => leaf_errT (ρ := ρ) (o := shO f) h.ok.2 l fun q a b => Eq.trans (sum_congr rfl fun p _ => by
      rw [z12_cls, if_neg (by omega)] at b
      simp only [KL.MT]; rw [show brev (kl f).n (brev f.sp q) = q from brev_brev a, if_neg (show ¬ (_ ∧ _ / 2 ^ 12 = _) by omega), sub_zero, ite_mul, one_mul, zero_mul]; exact if_congr Iff.rfl rfl rfl) (z _ (brev_lt f.sp q))
  refine ⟨le_max_left _ _, ⟨d1, d3⟩, fun ρ z l => ?_, fun W w => ?_, fun x ρ z w => Slot.msort_safe _ dK hs (by show f.sp = _; omega) y.2.1 y.2.2.2 d0 (fun j (l : j < f.gg + lb) => k _ z _ _ (h.lf.2 _ (by omega))) (fun j l => k _ z _ _ (h.lf.2 _ (by omega))) w⟩
  · by_cases y : l < 4
    · exact k _ z _ _ (h.lf.1 l y)
    · have := k _ z _ _ (h.lf.1 3 (by norm_num))
      rwa [show klp f 3 = klp f l by simp [klp, show 3 - l = 0 by omega]; omega] at this
  · have su : ∀ {u}, (∃ I < 2 ^ (9 + f.NT), fiP f.NE (9 + f.NT) I = u) → ∃ I < 2 ^ (9 + f.NT), fiP f.NE (9 + f.NT) (tau (3 + f.NT) I) = u := fun ⟨I, l, e⟩ => by
      have a : I / 2 ^ (3 + f.NT) < 2 ^ 6 := Nat.div_lt_of_lt_mul (by rwa [← pow_add, show 3 + f.NT + 6 = 9 + f.NT by omega])
      have b := Nat.mod_lt I (Nat.two_pow_pos (3 + f.NT))
      exact ⟨I / 2 ^ (3 + f.NT) + 2 ^ 6 * (I % 2 ^ (3 + f.NT)), by rw [show 9 + f.NT = 6 + (3 + f.NT) by omega, pow_add 2 6]; omega, by rw [tau, (dm a _).1, (dm a _).2, Nat.mod_add_div, e]⟩
    refine Sys.plain_safe' id hs (fun l i a d b y m z => su (Coin.fiP_surj ne4 i a d b y m (by_contra fun q => z ?_))) ?_ w
    · have dead : ¬ eN f.NE y / 2 ^ f.gg < f.C := fun t => q (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).mp t) ((Nat.mul_le_mul_right _ (neuT h).1).trans (by rw [← pow_add, Nat.sub_add_cancel (neuT h).2])))
      have ct : P.ct.size ≤ 128 * f.C := h.ok.2.ct
      have w : ∀ l, N.Y.wv N.nJ W l i d y = 0 ∧ N.Y.ct l i d y = 0 := fun l => ⟨funext fun _ => by simp only [N, Coin.core, soY, Sys.wv, KL.sys, n4, kl, if_neg dead]; rfl, funext fun u => by
        simp only [N, Coin.core, soY, KL.sys, n4, kl]; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; split_ifs <;> simp [Rows.plane, toK]⟩
      clear z
      induction l with
      | zero => rfl
      | succ l ih => funext u; simp only [Sys.low, Sys.form, w, ih, TowerProofs.ip, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
    · have := c.draw (g := 5 + f.X) (π := fun w (i : Fin (9 + f.NT + 13)) => w i) (fun i : Fin (9 + f.NT + 13) => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity)
        (Coin.dd 5 _ (a := (9 + f.NT + 13 : ℕ)) (by exact_mod_cast (by omega : 9 + f.NT + 13 ≤ 2 ^ 5)))
      exact this
/-- every client meets the rows of P; each listed pair sits in some slot whose lane word is the listed one; anchor words are read from the table -/
theorem safeMS : IOP.Safe (1 / 2 ^ (128 + f.X)) (fun T o => let N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) []
    let W := (kl f).cl (soW (shO f) (f.LN + 10) (N.bits (lo (ext T o.2.2 ((lvs c dK f 1 (u :: r) (v :: s)).map (·.toLv)) N.L0 0 2 o.2.1))))
    (T[1]?.bind fun t => t 0) = some o.1 ∧ let w := fun al => SlotProgramsModel.wd (W al) (pubV f (words dK f o.1) al)
      (∀ al < 2 ^ f.gg, (∀ c d, P.ct[SlotProgramsModel.ctq P.inb c]? = some d → Rows.NPlaneb ((W al).cal c) d) ∧ P.Sat (w al)) ∧ KL.Srt P f.gg lb la (fun a => prS dK o.1 (2 ^ (f.gg + lb) + a)) w (prS dK o.1)) (VMS c dK un f P TB D lb la q u r p v s) [] := by
  have n := h.num; have l := h.lv; have g := h.x; have z := g.fit.n; have nt := g.nt; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  dsimp only [kl] at z
  have sh : ∀ a al U, blk f.gg a al U + shO f = blk f.gg a al (U + shU f) := fun a al U => by unfold blk shO; ring
  have o := lvs_ok dK m 1 (u :: r) (v :: s) (lvM c un f q p).toLv (by show Up f p.k (8 + 2 + (p.nv - 10)) _ _; rw [e']; exact l.2.2.2.2.2.2)
  have d : 2 ^ 12 ∣ P.cls.getD 12 0 ∧ _ := ⟨Nat.dvd_of_mod_eq_zero n.2.2.2.2.2.1, n.2.2.2.2.2.2.1⟩
  have k := mkS_ok dK h y m (lvM c un f q p) (prS dK) fun x i => prS dK x (2 ^ (f.gg + lb) + brev la i); have o' := lvT_ok un h m
  have R8 : (lvM c un f q p).R = 8 ∧ 7 + (lvM c un f q p).nv = 6 + (f.LN + 10) := ⟨rfl, by show 7 + (8 + 2 + (p.nv - 10)) = _; omega⟩
  have l0 := y.2.2.2
  have pn : f.sp = f.sp - 4 - lb + (lb + 4) := by omega
  have ex : (plH f P.z12).Exact (soY (shO f) ((kl f).sys P)) (9 + f.NT) (fiP f.NE (9 + f.NT)) (f.LN + 10) :=
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ j a b => wPh_ext sh j a b ⟨h.ok.2.ne.1, nt, (neuT h).2, (neuT h).1, by omega⟩⟩
  have sim := MkG.vx_sim (X := f.X) (Z := mkS c f P D lb) (N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) []) (dX := fun x => (kl f).x (pubV f (words dK f x)))
    (pre := preS c dK f D lb la) (w1 := w1s (bmT f)) (g := fun x => slotH f P.z12 TB (words dK f x)) ex.rot (fun x => msortX_sim (P := soS (shO f) ((kl f).slot P.z12)) pn l0)
    (fun x => have k := slotE_exact (words dK f x) h.ok.2 ⟨z.1, by show 9 + f.gg ≤ f.LN + 10; omega, z.2.2.2.2⟩ g.up g.run fun q m => ⟨(g.fit.k.2.2.2 q m).1, (g.fit.k.2.2.2 q m).2.1⟩
      ⟨k.1.om, k.1.F, fun _ _ j a b => wKh_ext sh j a b (by show _ ≤ f.LN + 10; omega), k.1.pb⟩) (fun _ => KL.omT_ext h.ok.2 d z.1 g.up)
    (fun r j (a : r.length = 10 + lg f.nu) => w1_ext j (by omega) (by show _ ≤ f.LN + 10; omega)) (fun _ _ => rfl) rfl R8
    (List.forall_mem_cons.mpr ⟨⟨fun x k => ge_ext _ _ _ _ (k.trans_le (Nat.pow_le_pow_right two_pos (l.2.2.2.1.fit m).2.2.1)), fun η k (l : k < 14) => by simp [lvM, Coin.lv, etaC, l]; omega⟩, o.2⟩) o.1
  refine IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, fun al t => KL.joinT _ h.ok.2 d (fun _ _ => rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _) t ?_ ?_,
      KL.sort_eq _ h.ok.2 (fun _ _ => rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _) pn l0 ?_⟩)
    (sim _ _ _ (MkG.sound _ k (c.src_ok n.2.1 (by omega)) ⟨tfQ_indep, Coin.cdQ_ok⟩ o'.1 R8 o'.2 (rs_fix cantorQ _ _ _)
      (fun t ρ l => ⟨by simp [Coin.core, lvM, Coin.lv], by simp only [Coin.core, lvM, Coin.lv, if_pos l]; exact decQ_fix f h.ok.1 7 _ _⟩) o.1))
  · have := y.2.1; simp only [Coin.core, Sys.Rows, low_so] at this; exact this
  · have := y.2.2.1 _ (brev_lt _ al); rw [val_so] at this; exact this
  · have := y.2.2.2; simp only [val_so] at this; exact this
#print axioms safeMS
end ReferenceVerifier
end TowerProofs
