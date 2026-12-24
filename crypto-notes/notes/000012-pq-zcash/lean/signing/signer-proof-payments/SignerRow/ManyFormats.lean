import SignerRow.TheftStep
/-! One ask under MANY formats on one slice (cids, shapes, programs): unforgeability with 'asked' read over all of them. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
set_option linter.unusedSectionVars false
namespace TowerProofs.SqueezeOracle.Sgn
open TowerProofs.CosetLeafHiding
attribute [local irreducible] fK fD
variable {Key Tk Sd B : Type} {Rq Rl : B → Type} {IM J : ∀ b, Rq b → Type} (S : ∀ b, Sgn Key (Rq b) (Rl b) (IM b) (J b) Sd)
/-- the request names a signer -/
def sum : Sgn Key (Σ b, Rq b) (Σ b, Rl b) (fun r => IM r.1 r.2) (fun r => J r.1 r.2) Sd := ⟨fun r => (S r.1).lab r.2, fun r => (S r.1).ix r.2, fun r => (S r.1).mp r.2, fun a r => (S r.1).cb a r.2, fun a r g h => ((S r.1).pub a r.2 g h).bind fun v => .ret ⟨_, v⟩⟩
theorem sum_vw (f a r g h) : (sum S).vw f a r g h = let v := (S r.1).vw f a r.2 g h; (⟨_, v.1⟩, v.2) := by rw [vw, sum]; dsimp only; rw [run_bnd, Ideal.log_bnd]; rfl
variable [∀ b r, DecidableEq (IM b r)] [∀ b r, DecidableEq (J b r)] [∀ b r, Fintype (IM b r)] [∀ b r, Fintype (J b r)] [Fintype Sd]
theorem sum_run (a r s) : (sum S).run a r s = ((S r.1).run a r.2 s).bind fun v => .ret ⟨_, v⟩ := by
  have e : ∀ {α β γ} (p : OP In Ent α) (f : α → OP _ _ β) (g : β → OP _ _ γ), (p.bind f).bind g = p.bind fun a => (f a).bind g := fun p _ _ => by induction p <;> simp only [OP.bind, *]
  simp only [run, e]; rfl
theorem sum_ok {F : Key → Tk} {p l} (p0 : 0 ≤ p) (o : ∀ b, ∃ nm opn pt, (S b).OK F nm opn pt p l) : ∃ nm opn pt, (sum S).OK F nm opn pt p l := by
  choose nm opn pt o using o; have p1 : 0 ≤ 2 ^ 256 * p := mul_nonneg (pow_nonneg zero_le_two _) p0
  refine ⟨fun r => nm _ r.2, fun r v j => ∃ u, v = ⟨_, u⟩ ∧ opn _ r.2 u j, fun r v => if e : ∃ u, v = ⟨r.1, u⟩ then pt _ r.2 e.choose else default, fun r => (o _).len _, fun r => (o _).km _, fun r => (o _).kc _,
    fun a r g h => ((o _).pub ..).bind fun _ => .ret, fun r => (o _).ms _, fun a r => (o _).new a _, fun f a r g h j => ?_, fun f a r h v j z n => ?_, fun f a a' r h e G => ?_⟩ <;> simp only [sum_vw]
  · rintro ⟨_, ⟨⟩, x⟩; rw [dif_pos ⟨_, rfl⟩]; generalize_proofs e; exact sigma_mk_injective e.choose_spec ▸ (o _).pt _ _ _ _ _ _ x
  · by_cases c : ∃ u, v.1 = ⟨r.1, u⟩
    · obtain ⟨⟨_, L⟩, u, ⟨⟩⟩ := v, c
      refine ((o _).hid f a r.2 h (u, L) j z fun x => n ⟨u, rfl, x⟩).imp (fun y => ?_) fun y => ?_ <;>
        exact (pr_mono fun g x => And.intro (by cases x.1; rfl) x.2).trans (y.trans (mul_le_mul_of_nonneg_left (pr_mono fun g x => by rw [x]) ‹_›))
    · constructor <;> (refine (pr_false ?_).trans_le (mul_nonneg ‹_› (pr_nonneg _)); exact fun g x => c ⟨_, (congrArg (·.1) x.1).symm⟩)
  · exact (o _).wi f a a' r.2 h e fun v => G (⟨_, v.1⟩, v.2)
end TowerProofs.SqueezeOracle.Sgn
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
attribute [local irreducible] fK fD pr Sgn.play okD SqueezeOracle.all priv Fm.Acc Fm.dec
/-- devices sign under the formats κ, the files check format c; l private and d calls a run -/
theorem step_M {ι B α : Type} [Fintype ι] {c net chid m φ G a n l d} {κ : B → CompiledCircuits.BlakeRowVerifier.Par × ℕ} (t : okD c net chid m = true) (y : ∀ g < G, (c.at (φ g).1).lay = true)
    (k : ∀ b, okD (κ b).1 net chid (κ b).2 = true ∧ priv (κ b).1 ≤ l ∧ SqueezeOracle.all (κ b).1 ≤ d) {A : _ → GmN ι _ _ _ α} (h : ∀ e, (A e).Bd a n) : let S := Sgn.sum fun b => (signerB (κ b).1 net chid (κ b).2).sgn; let F := tkB net chid; let Q := a + n * d
    pr (fun z : (ι → _ × (Fin n → _)) × ro.Ω => ∃ y, (S.play F A z.1).run (ro.ans z.2) = some y ∧ ¬ GoodX (fun j => (z.1 j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (ro.log z.2 (S.play F A z.1) ∅)) ≤
    Q * (G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * Q + n * l) * (1 / 2 ^ 384) + G * Q / 2 ^ 256) := by
  intro S F Q; have u := t; unfold okD at u; simp only [Bool.and_eq_true] at u
  obtain ⟨_, _, _, o⟩ := Sgn.sum_ok (F := tkB net chid) (l := l) _ (by positivity) fun b => ⟨_, _, _, (Dev.sgn_ok (signerB_ok (k b).1)).le (by have := (k b).2.1; unfold priv at this; exact this)⟩
  refine le_trans (pr_mono fun z => .imp fun _ => .imp_right (mt fun g => ⟨⟨z.2, fun e m => ro.log_gr _ _ _ (fun _ m => (notMem_empty _ m).elim) e (g.1 m)⟩,
    g.imp_right fun g j a e y b => (g j a e y b).imp_right fun w i s v => w i s fun r x => v _ (List.mem_map_of_mem x)⟩)) ((euf (R := fmB c net chid m ∘ φ) (fun _ => askB m) o (by positivity) (by positivity) (fun g l => fmB_ok u.1.1 u.2.1 (y g l))
    (cap_of (φ := fun _ => True) (d := d) h fun a r s => by rw [Sgn.sum_run fun b => (signerB (κ b).1 net chid (κ b).2).sgn]; exact ((run_only (k r.1).1 a r.2 s).bind (m := 0) fun _ => .ret).mono (fun _ => id) ((zero_add _).trans_le (k _).2.2))).trans_eq ?_)
  rw [Fintype.card_prod, cD, Nat.cast_mul (2 ^ 256), mul_div_mul_left _ _ (by positivity), Nat.cast_mul G, Nat.cast_pow, Nat.cast_ofNat]
#print axioms step_M
end LedgerRules.RecursiveRows.RecursiveSoundness
