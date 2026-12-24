import Verifier.ProofLayers.KeccakSymbolWeights
import Verifier.ProofLayers.UniformCoinDecoding
import CosetLeafDigests
/-! TerminalVerifier.KeccakLayerWeights.go follows FG.frontJ up to the field map. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers TerminalVerifier.FieldLiftQuotients
open UniformProbability (Pr Pr_mono Pr_false)
theorem bind_asc {α β γ} (g : α → Pt β) (k : β → Pt γ) : ∀ t : Pt α, (t.bind g).bind k = t.bind fun a => (g a).bind k
  | .ret _ => rfl
  | .round _ _ _ _ r => congrArg _ (funext₂ fun m c => bind_asc g k (r m c))
section
variable {K Kp P U V G E I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Field Kp] [Fintype Kp] [Algebra Z2 Kp] [Fintype P]
  [DecidableEq P] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype G] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  {ua : List ℕ} (B : FB K U) (pt : ℕ → K) (Γ : FG K P U V G E I ua) {Cu : Type} [Fintype Cu] (εu : ℚ) (u : Cu → Grid ua → K)
noncomputable def head : Pt (Option (TerminalLayers.Sg K G ua)) :=
  round (εu + 1 / Fintype.card K) Unit (Cu × (E ⊕ I → K)) inferInstance fun _ τ =>
  (TerminalLayers.digits pt 2 Unit ua (fun _ _ => 1) (0 : ℕ → ℕ → K) (∑ e, τ.2 (.inl e) * Γ.c e, 0) ()).bind fun o =>
  runs B pt Γ.Ls Γ.J (o.1, ∑ i, o.1 i • ∑ e, τ.2 (.inl e) • Γ.A e i + (∑ i, o.1 i * u τ.1 i) • ∑ j, τ.2 (.inr j) • Γ.Jn j, o.2.1.1)
theorem front_eq (Bp : FB Kp V) {Cm : Type} [Fintype Cm] (εm) (Θ : Cm → K →ₗ[Z2] Kp) :
    Γ.frontJ B pt Bp εm εu Θ u = (head B pt Γ εu u).bind fun o => o.elim (ret (False, 0, 0)) (Γ.fin Bp εm Θ) :=
  congrArg _ (funext₂ fun _ _ => (bind_asc ..).symm)
end
variable {f K : GF} [Fact (f.ok = true)] [Fact (K.ok = true)] {B : Sh} {ua : List ℕ}
/-- number of unit coins; the units' junction weights and their error -/
def n1 (ua : List ℕ) : ℕ := if ua = [] then 0 else gsz ua
noncomputable def uw (c : Fin (n1 ua) → f.K) (i : Grid ua) : f.K := if h : num ua i < n1 ua then c ⟨_, h⟩ else 1
noncomputable def εu (f : GF) (ua : List ℕ) : ℚ := if ua = [] then 0 else 1 / Fintype.card f.K
theorem num_inj : ∀ l, (num l).Injective
  | [], _, _, _ => rfl
  | a :: l, c, d, e => by
    have p := dm (j := num l c.2) (mem_range.2 c.1.2)
    have q := dm (j := num l d.2) (mem_range.2 d.1.2)
    rw [show _ + c.1.1 = _ from e] at p
    exact Prod.ext (Fin.ext (p.2.symm.trans q.2)) (num_inj l (p.1.symm.trans q.1))
theorem uw_pr (d : Grid ua → f.K) (h : d ≠ 0) : Pr (fun c => ∑ i, uw c i * d i = 0) ≤ εu f ua := by
  cases ua with
  | nil => exact (Pr_false fun c e => h (funext fun _ => show d () = 0 by simpa [sum_nil, uw, n1] using e)).le
  | cons a l =>
    let g := fun i : Grid (a :: l) => (⟨_, num_lt _ i⟩ : Fin (n1 (a :: l)))
    have gi : g.Injective := fun _ _ e => num_inj _ (congrArg Fin.val e)
    refine (Pr_mono fun c e => ?_).trans (Pr_aff (d := g.extend d 0) (c := 0) (.inl fun z => h (funext fun i => by simpa [gi.extend_apply] using congrFun z (g i))))
    exact (Fintype.sum_of_injective g gi _ _ (fun p n => by rw [Function.extend_apply' _ _ _ n]; simp) fun t => by
      rw [gi.extend_apply, uw, dif_pos (g t).2]).symm.trans e
theorem coins_pr {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {π : J × Fin f.s → J'} (h : π.Injective) (p : (J → f.K) → Prop) :
    Pr (fun b : J' → Bool => p fun j => ∑ t : Fin f.s, if b (π (j, t)) then f.x ^ t.1 else 0) ≤ Pr p := by
  let φ : (J' → Z2) →+ J → f.K := .mk' (fun b j => ∑ t : Fin f.s, b (π (j, t)) • f.x ^ t.1) fun a b => by ext; simp [add_smul, sum_add_distrib]
  have e : Function.Bijective fun (b : J' → Z2) j => bo (b j) := Function.Bijective.comp_left (g := bo) (by decide)
  rw [← Pr_bij e]
  refine le_trans (Pr_mono fun b y => ?_) (Pr_surj φ (fun y => ⟨π.extend (fun a => (bas f.s _).repr (y a.1) a.2) 0, funext fun j => ?_⟩) p).le
  · refine (congrArg p (funext fun j => sum_congr rfl fun t _ => ?_)).mp y
    have : ∀ a : Z2, a = 0 ∧ bo a = false ∨ a = 1 ∧ bo a = true := by decide
    obtain x | x := this (b (π (j, t))) <;> simp only [x.2] <;> simp [x.1]
  · simpa [φ, h.extend_apply, bas_eq] using (bas f.s _).sum_repr (y j)
variable (f B ua) in
/-- the coins of τ: units, equations, junctions -/
noncomputable def tau (M : ℕ) (y : Co) : (Fin (n1 ua) → f.K) × (Fin M ⊕ Fin (B.mm * B.C) × Fin 20 → f.K) :=
  let x := X.many (n1 ua) f.rnd y.xof; let z := X.skip (4 * (B.mm * B.C)) x.2
  (fun u => f.i x.1[u.1]!, Sum.elim (fun e => f.i (X.many M f.rnd z.2).1[e.1]!) fun j => f.i (f.coin (u128 (z.2.group (z.1 + 4 * j.1) 1) (16 * j.2))))
theorem nat_bit (a : F) (j) : a.toNat.testBit j = a.bit j := by
  rw [F_nat, Nat.testBit_two_pow_mul_add _ (UInt64.toNat_lt _), F.bit_eq]; rfl
theorem i_bits (a) : (∑ t : Fin f.s, if F.bit a t then f.x ^ t.1 else 0) = f.i a := (Finset.sum_range fun t => if F.bit a t then f.x ^ t else 0).symm
theorem uni_pair {α β J J'} {p : X α} {q : X β} {n m} {d : α → J → Bool} {e : β → J' → Bool} (u : Uni p n d) (v : Uni q m e) :
    Uni (p >>= fun a => Prod.mk a <$> q) (n + m) fun x => Sum.elim (d x.1) (e x.2) := u.bind v fun _ _ => rfl
theorem tau_pr {M} (h : n1 ua * 32 + (1024 * (4 * (B.mm * B.C)) + 1024 + M * 32) ≤ 67000000) (p) : Pr (fun y => p (tau f B ua M y)) ≤ Pr p := by
  have z := GF.sz (f := f)
  have r : Uni f.rnd 32 fun a (j : Fin f.s) => a.bit j := uni_f.comp le_rfl (i := fun j => ⟨128 - f.s + j, by omega⟩) (fun a b e => Fin.ext (by simpa using e))
    fun x => ⟨rfl, fun k => ((F.bit_shr _ (by omega) _).trans (congrArg (fun n => F.bit _ (n + k.1)) z.2.2)).trans (nat_bit _ _).symm⟩
  have := (uni_pair (r.many (n1 ua)) (uni_pair (uni_skip (4 * (B.mm * B.C))) (r.many M))).pr h
  rw [← Pr_equiv (Equiv.sumArrowEquivProdArrow _ _ _) p]
  refine le_trans (Pr_mono fun y e => ?_) ((this _).trans (coins_pr (π := fun a => a.1.elim (fun u => .inl (u, a.2)) (Sum.elim (fun e => .inr (.inr (e, a.2)))
    fun j => .inr (.inl (⟨4 * j.1, by omega⟩, ⟨j.2, by omega⟩, ⟨128 - f.s + a.2, by omega⟩)))) ?_ _))
  · convert e
    refine Prod.ext (funext fun u => i_bits (X.many (n1 ua) f.rnd y.xof).1[u.1]!) (funext ?_)
    rintro (e | j)
    · exact i_bits (X.many M f.rnd (X.skip (4 * (B.mm * B.C)) (X.many (n1 ua) f.rnd y.xof).2).2).1[e.1]!
    · refine Eq.trans ?_ ((GF.i_coin _).trans (Finset.sum_range _)).symm
      simp only [← nat_bit]; rfl
  · rintro ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩ <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega
variable (hs : 0 < B.s8 ∧ 8 * B.s8 ≤ f.s) {tail : ℕ → ℕ} {ps' : ℕ → List (ℕ × ℕ)} (st : ∀ d, Steps (tail d) (B.nsy d) (ps' d)) {M : ℕ} {P W : Type}
  {a : Fin M → ℕ → ℕ → f.K} {k : Fin M → f.K}
theorem tops_ok (hn : B.nu = gsz ua) (S : B.Sch) (cl : Grid ua → ℕ → ℕ → Option (P × W)) {w A js} (z : ℕ → ℕ → F) {t : Grid ua → f.K} {τ : Fin M → f.K}
    (ht : ∀ i, f.i (rd w (num ua i)) = t i) (hA : ∀ n, ∀ j < 3200, f.i (rd A (3200 * n + j)) = ∑ e, τ e * a e n j) (g : B.G) :
    f.i (rd (tops f B w A js (fun k => tab 20 (z k)) g.1) g.2) = (∑ i, t i • ∑ e, τ e • (B.fg hs (num ua) st f.x a k cl).A e i +
      f.i js • ∑ j : Fin (B.mm * B.C) × Fin 20, f.i (z j.1 j.2) • (B.fg hs (num ua) st f.x a k cl).Jn j) g := by
  obtain ⟨⟨h, hh⟩, j, hj⟩ := g
  have C0 := S.ce.1
  simp only [Sh.fg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_apply, Sh.onH, Pi.zero_apply, tops, S.ht, ite_true]
  by_cases y : j < 1600
  swap; · split <;> simp [junc, top, rd_tab, cut, y]
  simp only [y, and_true]
  generalize hk : (h + 2) / 2 - h % 2 = q
  split
  · next c =>
    have m : ∀ n, q ≠ n * B.C := fun n e => c (by rw [e, Nat.mul_mod_left])
    rw [sum_eq_zero fun i _ => mul_eq_zero_of_right _ (sum_eq_zero fun e _ => mul_eq_zero_of_right _ (sum_eq_zero fun n _ => by
      have := m n; have := m (n + 1); rw [add_one_mul] at this; rw [if_neg (by omega), if_neg (by omega), add_zero])), zero_add,
      sum_eq_single (⟨q, by have := m B.mm; omega⟩, ⟨j / 80, by omega⟩) (fun b _ n => mul_eq_zero_of_right _ (ite_eq_left_iff.2 fun x => by
        have : b.1.1 ≠ 0 := fun e => x (by simp [e])
        by_cases v : j / 80 = b.2
        · have : b.1.1 ≠ q := fun e => n (Prod.ext (Fin.ext e) (Fin.ext v.symm))
          rw [if_neg (by omega), if_neg (by omega), add_zero]
        · simp [Sh.jw, v])) (by simp), if_neg c,
      junc, rd_tab, cut_lt y, map_get _ _ (by simp [tab]; omega), GF.i_tpow _ (by omega), GF.i_mul, tab, ofFn_get _ (by omega), Sh.jw, if_pos rfl]
    · have := m 0; dsimp only; split_ifs <;> first | omega | ring
  next c =>
  rw [sum_eq_zero (s := (univ : Finset (_ × _))) fun b _ => mul_eq_zero_of_right _ (ite_eq_left_iff.2 fun x => by
    have : b.1.1 ≠ 0 := fun e => x (by simp [e])
    have : b.1.1 ≠ q := fun e => c (e ▸ x)
    rw [if_neg (by omega), if_neg (by omega), add_zero]), mul_zero, add_zero, top, rd_tab, cut_lt y, i_us hn, sum_filter]
  obtain ⟨n, e⟩ : ∃ n, h = 2 * (n * B.C) + 1 ∨ h = 2 * (n * B.C + (B.C - 1)) := by
    obtain ⟨n, e⟩ := Nat.dvd_of_mod_eq_zero (not_not.1 c)
    rw [mul_comm] at e
    by_cases x : h % 2 = 0
    · cases n with
      | zero => omega
      | succ n => rw [add_one_mul] at e; exact ⟨n, by omega⟩
    · exact ⟨n, by omega⟩
  have d : ∀ n, h = 2 * (n * B.C) + 1 ∨ h = 2 * (n * B.C + (B.C - 1)) → h / 2 / B.C = n := fun n e =>
    Nat.div_eq_of_lt_le (by omega) (by rw [add_one_mul]; omega)
  have l : n < B.mm := lt_of_mul_lt_mul_right (a := B.C) (by omega) (by omega)
  refine sum_congr rfl fun i _ => ?_
  rw [d n e, sum_congr rfl fun e' _ => by rw [sum_filter, sum_eq_single n (fun n' _ x => by
    have := fun v => x ((d n' v).symm.trans (d n e)); rw [if_neg fun v => this (.inl v), if_neg fun v => this (.inr v)]; simp) (by simp [l])]]
  split
  swap; · simp
  rw [show ∀ u x, f.i (if F.isZero x then 0 else f.mul u x) = f.i u * f.i x from fun u x => by split <;> simp_all [F.isZero_iff], ht, hA _ _ (by omega)]
  refine congrArg _ (sum_congr rfl fun e' _ => congrArg _ ?_)
  split_ifs <;> first | omega | (simp only [add_zero, zero_add]; congr 1; omega)
variable (f) in
/-- the system's weights are linear in its M coins -/
def Lin (s : Pk → Array F × F) (a : Fin M → ℕ → ℕ → f.K) (k : Fin M → f.K) : Prop := ∀ x, let τ := fun e : Fin M => f.i (X.many M f.rnd x).1[e.1]!
  (∀ n, ∀ j < 3200, f.i (rd (s ⟨f, x⟩).1 (3200 * n + j)) = ∑ e, τ e * a e n j) ∧ f.i (s ⟨f, x⟩).2 = ∑ e, τ e * k e
/-- what make tests -/
structure Shape (B : Sh) (ua : List ℕ) (p : LP) (kap M : ℕ) : Prop where
  sch : B.Sch
  nu : B.nu = gsz ua ∧ (ua ≠ [] → 2 ≤ B.nu)
  up : B.nu / B.up * B.up = B.nu ∧ B.up * B.pl ≤ kap
  pl : 0 < B.pl
  so : ∀ h : ℕ, B.so[h]! ≤ B.mm * B.C * 200
  tl : ∀ e ≤ B.J, tl B p e ≤ 9999
  len : n1 ua * 32 + (1024 * (4 * (B.mm * B.C)) + 1024 + M * 32) ≤ 67000000
theorem go_ref [DecidableEq P] {e0 c} (L : Last e0 c f) (st : ∀ d, Steps (tl B c.par.ly[c.ly]! d) (B.nsy d) (ps B c.par.ly[c.ly]! d)) {D} (hD : Dual (f := f) c.par.ly[c.ly]! D)
    (S : Shape B ua c.par.ly[c.ly]! K.s M) {jobs ex} (hl : Lin f (system jobs ex B.N B.ht) a k) {sn : P → ℕ} (hi : sn.Injective) :
    let Γ := B.fg hs (num ua) st f.x a k (cl B sn K.s)
    Ref e0 c (fun _ : Unit => True) (fun _ => go B ua jobs ex f K) (head D GF.pt Γ (εu f ua) uw) fun _ m o => ∃ s, o = some s ∧ m.T0.size = 0 ∧ f.i m.v.c = s.2.2 ∧
      ∀ (ph : Map) y (T : f.K →+ K.K), (∀ a, K.i (ph a) = T (f.i a)) → f.i (m.sym ph y).2 = 0 ∧ ∀ p, K.i ((m.sym ph y).1.getD (sn p) 0) =
        ∑ u : Fin K.s, K.i K.bs[u.1]! * T (∑ i, ∑ g with Γ.cell i g = some (p, u), s.1 i * s.2.1 g) := by
  intro Γ
  have hn := S.nu.1
  have e1 : (if ua = [] then 0 else B.nu) = n1 ua := by rw [hn]; rfl
  refine .chalF (q := fun _ => lp) (fun _ => ()) (fun _ y => some (tau f B ua M y)) (fun _ _ => True) (fun _ _ => c.par.ly[c.ly]!) L.lam (le_trans ?_ (card_le _))
    (fun _ p => by simpa using tau_pr S.len p) (fun _ _ _ _ _ _ r => by cases r; exact ⟨rfl, _, .inr ⟨rfl, rfl⟩, trivial, rfl⟩) nofun ?_
  · unfold εu; split
    · next e => simp [hn, e, gsz]
    · next e => rw [min_eq_right (S.nu.2 e), ← add_div]; norm_num
  rintro - y _ ⟨⟩
  rw [e1]
  refine .bind (digits_ref L ua _ _ fun _ _ => (hl _).2) fun o => .tail (layers_ref hn L hs st hD _ _ S.tl fun j x => ⟨x.2.1.2, fun h => ?_, funext fun g => ?_, x.2.2⟩)
    fun o' => .ret fun j ⟨_, s, m, x⟩ => ⟨s, m, rfl, ?_, fun ph _ T hT => ⟨GF.i_zero, fun p => ?_⟩⟩
  · rw [getD_pmap _ (by omega)]; split
    swap; · exact fun _ _ => rfl
    intro j e
    simp only [tops, S.sch.ht, ite_true]; split <;> simp only [junc, top, rd_tab] <;> exact if_neg (by omega)
  · dsimp only
    rw [getD_pmap _ (by omega), if_pos g.1.2]
    refine (tops_ok hs st hn S.sch (cl B sn K.s) (fun k u => f.coin (u128 (Xof.group _ (_ + 4 * k) 1) (16 * u))) x.2.1.2 (hl _).1 g).trans (congrFun (congrArg _ (congrArg (· • _) ?_)) g)
    rw [i_sum, hn, ← sum_num]
    refine sum_congr rfl fun u _ => ?_
    rw [GF.i_mul, x.2.1.2, uw, Array.getD_eq_getD_getElem?]
    split
    · rw [Array.getElem?_eq_getElem (by rwa [many_size]), ← getElem!_pos]; rfl
    · rw [Array.getElem?_eq_none (by rw [many_size]; omega)]; exact congrArg _ GF.i_one
  · rw [last, plus, GF.i_add, S.sch.ht, Nat.zero_mul, x.2.2.2]; exact (congrArg _ GF.i_zero).trans (add_zero _)
  · rw [← x.2.2.1]
    refine syms_ok sn S.pl T hT _ _ hi hn S.up S.so x.1 (fun h i => f.i (rd (j.2.2.1.getD h #[]) i)) (fun k y i z => ?_) p
    rw [getD_pmap _ (by omega), if_pos y, S.sch.ht, if_neg (Nat.not_lt_zero _), rd_tab, cut_lt z, GF.i_add, mul_comm k]
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.go_ref
