import WrittenTop.BuiltTopDefs
import WrittenTop.TopEarlyTests
import WrittenTop.GroundRuns
import MaskedHiding.CappedNonces
/-! Proposition 9(c) for the written-out block proof: the early prover rarely stops. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV Reproofs Reproofs.Law MaskedHiding
theorem MkG.Alive.tail {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] [Nonempty Cell] {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S}
    {dX pre Y x enc Fq Mc JR p0 U L} (a : Z.Alive N dX pre Y x enc Fq Mc JR p0 U L) : ∀ {l}, l <:+ L → Z.Alive N dX pre Y x enc Fq Mc JR p0 U l := by
  rintro l ⟨t, rfl⟩
  induction t with
  | nil => exact a
  | cons y t ih =>
    refine ih ?_
    rw [List.cons_append] at a
    generalize t ++ l = l at a
    obtain ⟨c, t, η, o, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
    simp only [List.length_cons] at *
    refine ⟨c, t, η, o, fun i m => (a1 i (by omega)).trans ((MkG.cfn_cons y l).1 i m), a2, a3, a4, fun m => a5 (by omega), fun m => a6 (by omega), fun m => a7 (by omega), fun m => ?_, fun m => ?_⟩
    · have := a8 (by omega); rwa [MkG.zAt, (MkG.cfn_cons y l).1 _ m] at this
    · have := a9 (by omega); rwa [show l.length + 1 - U.n1 = l.length - U.n1 + 1 by omega, List.drop_succ_cons] at this
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
theorem kc_congr {nv s no : ℕ} {W W' : ℕ → ℕ → Q} (n9 : 9 ≤ no) (h : ∀ i, 0 < i → i ≤ s + 2 * no + 87 → W i = W' i) : kc nv s no W = kc nv s no W' := by
  have a : ∀ j : Fin 20, W (s + 2 * j + 2) = W' (s + 2 * j + 2) := fun j => h _ (by omega) (by have := j.2; omega)
  have b : ∀ j : Fin 7, W (s + 2 * 20 + 2 * no + 29 + 2 * j + 2) = W' (s + 2 * 20 + 2 * no + 29 + 2 * j + 2) := fun j => h _ (by omega) (by have := j.2; omega)
  simp (disch := omega) only [kc, a, b, h]
theorem ex0_lt {n i : ℕ} {α : Type} [Zero α] (z : Fin n → α) (h : i < n) : ex0 z i = z ⟨i, h⟩ := dif_pos h
theorem ground_pr {G : ℕ} (g : G ≤ 128) : (2 ^ G : ℝ)⁻¹ ≤ (unif Q).Pr (ground G) := by
  have := unif_bits (fun i : Fin G => ((), i.castLE g)) (fun a b e => Fin.castLE_injective g (congrArg Prod.snd e)) (· = fun _ => false)
  rw [← Pr_equiv (Equiv.funUnique Unit Q), Pr_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_of_eq (Eq.trans ?_ (this.symm.trans ?_))
  · simp [pr, filter_eq']
  · unfold pr; congr 3; ext w
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e i l => congrFun e ⟨i, l⟩, fun e => funext fun i => e i i.2⟩
theorem rd_reads {C : Type} {g G : ℕ} (l : g ≤ G) (π : (ℕ → Q) → C) : Reads (fun y => ground G y.1) (ansCoin.rd g π) :=
  fun _ e => ⟨_, if_pos fun i m => e i (m.trans_le l)⟩
theorem rd_reads' {C : Type} {g G : ℕ} {π : (ℕ → Q) → C} {ρ} (e : ansCoin.rd g π = ρ) (l : g ≤ G) : Reads (fun y => ground G y.1) ρ := e ▸ rd_reads l π
variable {Msg : Type} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- the rounds of the front read at most G ground bits -/
def Grinds (f : Fmt) (p : LvC) (lb G : ℕ) : Prop :=
  5 + f.X ≤ G ∧ p.gf + p.X ≤ G ∧ f.gg + lb + f.X ≤ G ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) + f.X ≤ G ∧ G ≤ 24
/-- With uniform answers, n rounds, G ground bits in each and 2^(G+8) nonces, the early prover stops with chance at most
n exp(-256) + 2^-87.  The front has n0 messages.  The points are read from an answer of their own, after the one that gives z. -/
theorem built_stop (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) {p0} (k : lzOK f p.k p0)
    (sz' : p.nv ≤ 21 ∧ p.t ≤ 63 ∧ f.sp = 20) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) {G} (gr : Grinds f p lb G) :
    let a := built ansCoin dK un enc f P D lb la q p p0 dX L T x
    ∃ n0, 1 < n0 ∧ a.Front n0 ∧ ∀ (U : MkG.Up a.N) (pts : (Fin 4096 → Q) → a.N.L0.Q), U.n0 = n0 → n0 + 1 < U.n1 → (∀ y cs, U.pts (y :: cs) = pts y.2) →
      ∀ D0 z1 n y0 pack {St : Type} (s0 : St), U.n1 ≤ n →
      stopP (unif _) ((a.early U D0 z1 n G (fun y => ground G y.1) y0 pack).iop s0) n [] ≤ n * Real.exp (-256) + 1 / 2 ^ 87 := by
  intro a
  obtain ⟨s0, e1, e2, e3⟩ := earlyS (c := ansCoin) dK un h y le_rfl k sz' hd dX L T x
  set no := 10 + lg f.nu
  have o := fun g (m : g ≤ 3) => rd_reads (g := g + f.X) (G := G) (by have := gr.1; omega) (· 0)
  have tot : Tot (fun y : Ans => ground G y.1) (a.Z.front a.N a.dX a.pre a.Y a.x a.enc none 0 0) := by
    have ok := top_format (c := ansCoin) dK un h y le_rfl k (h.lv.2.2.2.1.fit (c := ansCoin) le_rfl).2.2.1 hd dX L T x
    obtain ⟨_, hh⟩ := ok.2.1
    have := gr.1
    exact MkG.front_tot ok.1 hh ok.2.2.2.1 o (by simp only [Coin.core, Coin.src]; exact rd_reads' rfl (by omega)) (by exact rd_reads gr.2.1 (· 0))
      (by simp only [Coin.core, lvM, Coin.lv]; exact rd_reads' rfl gr.2.1) (by simp only [Coin.core, Coin.src]; exact rd_reads' rfl (by omega))
      (by simp only [mkS, mkT]; exact rd_reads' rfl gr.1) (by simp only [mkS]; exact rd_reads' rfl gr.2.2.2.1) (by exact rd_reads (g := 2 + f.X) (by omega) (· 0))
      (preS_tot o (rd_reads gr.2.2.1 _))
  refine ⟨s0 + 2 * 20 + 2 * no + 46, by omega, ⟨e1, fun _ => 0, (tot.run _ (fun _ => 0) [] fun _ _ _ _ _ => BitVec.getLsbD_zero).resolve_left (lt_irrefl _)⟩, fun U pts n0 n1 hp D0 z1 n y0 pack St st ln => ?_⟩
  let w0 := (Classical.arbitrary Ans).2
  let W := fun (ws : List (Fin 4096 → Q)) i => (w0 :: ws.reverse).getD i w0
  let φ := fun d (κ : Coins Q (p.nv - 10)) => ∀ n1 n, EarlyT p.k (8 + 2 + (p.nv - 10)) p0 (s0 + 2 * 20 + 2 * no + 46) n1 no n (a.N.L0.ps (pts d)) κ
  refine (capped_stop _ (fun i τ => i + 1 ≠ U.n0 → ground G τ) (fun _ _ => Iff.rfl) (fun _ => ⟨y0.1.1, fun _ => y0.2⟩) (ρ := Real.exp (-256)) (fun i => ?_)
    (fun ws => φ (W ws U.n1) (kc p.nv s0 no fun i => ansCoin.wd (W ws i))) n fun l ll gl ev l' sf _ => MkG.Alive.tail ?_ sf).trans (add_le_add le_rfl ?_)
  · refine cap_exp (b := G) ((ground_pr (by have := gr.2.2.2.2; omega)).trans (Pr_le _ fun _ e _ => e)) (Pr_le_one _ _) (le_of_eq ?_)
    have := Fin.card_filter_val_lt (n := 2 ^ 32) (m := 2 ^ (G + 8))
    rw [min_eq_right (Nat.pow_le_pow_right two_pos (by have := gr.2.2.2.2; omega))] at this
    exact this.symm.trans (congrArg card (filter_congr_decidable _ _ _).symm)
  · have cw : ∀ i, W (l.map Prod.snd) i = (MkG.cfn l i).2 := fun i => by
      simp only [W, w0, MkG.cfn, ← List.map_reverse, ← List.map_cons, List.getD_map]
    have gd : ∀ l : List Ans, Ground (fun i τ => i + 1 ≠ U.n0 → ground G τ) l → ∀ i, 0 < i → i ≤ l.length → i ≠ U.n0 → ground G (MkG.cfn l i).1 := fun l => by
      induction l with
      | nil => exact fun _ i a b => by simp at b; omega
      | cons c l ih =>
        intro g i a b e
        by_cases m : i ≤ l.length
        · rw [(MkG.cfn_cons c l).1 i m]; exact ih g.1 i a m e
        · obtain rfl : i = l.length + 1 := by simp at b; omega
          rw [(MkG.cfn_cons c l).2]; exact g.2 e
    have pt : U.pts (l.drop (l.length - U.n1)) = pts (W (l.map Prod.snd) U.n1) := by
      rw [List.drop_eq_getElem_cons (by omega), hp, cw, MkG.cfn, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_cons, dif_neg (by omega), List.getElem_reverse]
      congr 3; omega
    refine e2 U l n0 (by rintro rfl; simp at ll; omega) (.inr ?_) (fun _ => ?_) (by simp only [cw] at ev pt; rw [pt]; exact ev _ _)
    · let c' := fun i => if i < U.n0 then MkG.cfn l i else y0.1
      obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.mp ((tot.run _ c' [] fun i m _ => by
        simp only [c']; split_ifs with b; exacts [gd l gl i m (by omega) b.ne, y0.2]).resolve_left (lt_irrefl _))
      have := e1 _ _ _ _ _ e
      exact Option.ne_none_iff_exists'.mpr ⟨o, MkG.front_congr e fun i m => if_pos (by omega)⟩
    · obtain ⟨v, e⟩ := rd_reads gr.2.1 (· 0) _ (gd l gl (s0 + 2 * 20 + 2 * no + 46 + 1) (by omega) (by omega) (by omega))
      exact Option.ne_none_iff_exists'.mpr ⟨v, e⟩
  · rw [Pr, E_updS (⟨U.n1 - 1, by omega⟩ : Fin n)]
    refine E_le _ fun d => ?_
    have b := e3 (fun _ => (unif (Fin 4096 → Q)).map fun w => (0, w)) (pts d) fun _ => by rw [Reproofs.map_map]; exact map_id' _
    rw [pi_map (fun _ => unif (Fin 4096 → Q)) fun _ w => ((0, w) : Ans), pi_unif, Pr, E_map] at b
    let Φ := fun u : Fin (s0 + 2 * no + 87) → Fin 4096 → Q => if ¬ φ d (kc p.nv s0 no fun i => ansCoin.wd (ex0 u (i - 1))) then (1 : ℝ) else 0
    have i1 := E_inj (Fin.castLE_injective (show s0 + 2 * no + 87 ≤ n by omega)) Φ
    have i2 := E_inj (Fin.succ_injective (s0 + 2 * no + 87)) Φ
    refine le_trans (le_of_eq ((E_congr _ fun z => ?_).trans (i1.trans (i2.symm.trans (E_congr _ fun z => ?_))))) b.le
    · have w : ∀ (z : Fin n → Fin 4096 → Q) i (m : 0 < i) (l : i ≤ n), W (List.ofFn z).reverse i = z ⟨i - 1, by omega⟩ := fun z i m l => by
        simp only [W, List.reverse_reverse]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_cons, dif_neg (by omega), List.getElem_ofFn]
      simp only [Φ]
      rw [w _ _ (by omega) ln, @Function.update_self _ _ (_), kc_congr (W' := fun i => ansCoin.wd (ex0 (fun i => z (Fin.castLE (show s0 + 2 * no + 87 ≤ n by omega) i)) (i - 1))) (by omega) fun i m l => by
        rw [w _ i m (by omega), @Function.update_of_ne _ _ (_) _ _ (by simp; omega)]
        exact congrArg _ (Eq.symm (dif_pos (by omega)))]
      exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
    · simp only [Φ]
      rw [kc_congr (W' := fun i => ansCoin.wd (ex0 z i)) (by omega) fun i m l => by
        exact congrArg _ ((dif_pos (by omega)).trans ((congrArg z (Fin.ext (by simp; omega) : _ = (⟨i, by omega⟩ : Fin (s0 + 2 * no + 87 + 1)))).trans (ex0_lt z _).symm))]
      exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
end ReferenceVerifier
end TowerProofs
