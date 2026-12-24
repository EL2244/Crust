import Join.CheckHashLinear
import Join.NodeOuterRounds
import Join.DigestFormat
import Statements
/-! Two hypotheses met: Lay.D_eq from the digest format, and Pack.OK.cov from the covering bound for t strata. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine.Car
section
variable {B K Cp : Type} [Field B] [Field K] {S : CompiledLine.Sys} {Z : Sponge B K Cp} (Y : Bytes S Z) (F : Fmt S) (id : S.Ty)
/-- The string of the round of τ, and its place. -/
def Fmt.inp : S.T → S.Str × F.Place
  | .first y r => (F.e0 id (F.hd id y r).1 (F.hd id y r).2.1, (F.rt r).2.2)
  | .next τ m => (F.e1 id τ (F.Mh id (round τ) (F.msg m).1), (F.msg m).2)
/-- The string s is what t spells on data d and two hashes. -/
def Bytes.Is {X : Type} (s : S.Str) (t : Tw Z X) (d : X → B) (x : Hv Z × Hv Z) : Prop :=
  Y.str s = spell (Sum.elim d fun z => cond z.1 x.2 x.1 z.2) t
variable {Y F id}
theorem top_rise {X Nu : Type} {nd : ℕ → (S.Hash × S.Hash) × Nu → S.Str} {nu : ℕ → Nu} {t : ℕ → Tw Z X} {d}
    (h : ∀ k x, Y.Is (nd k (x, nu k)) (t k) d (Y.hsh x.1, Y.hsh x.2)) (ys : List (Hv Z)) : ∀ k s j,
    Y.hsh (S.h (top S.h nd k s j ((ys.zipIdx k).map fun y => (Y.hsh.symm y.1, nu y.2)))) =
      rise (fun k => Z.call (t k) d) k (Y.hsh (S.h s)) j ys := by
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro k s j
    rw [List.zipIdx_cons, List.map_cons, top, ih, rise, Y.h_eq (nd _ _), h, Sponge.call]
    unfold kids; split_ifs <;> simp only [Equiv.apply_symm_apply]
/-- For a body in the format F whose strings are spelled by tb and tn, the digest test is the climb of Lay.D_eq. -/
theorem Fmt.climbs {X : Type} {n σ' : ℕ} {c} {b : S.Body} {d : X → B} {tb : ℕ → Tw Z X} {tn : ℕ → ℕ → Tw Z X} {e : ℕ → Hv Z}
    {nu : ℕ → ℕ → F.Nu} {ys : ℕ → List (Hv Z)} {pos : ℕ → ℕ} {ci : Fin σ' → Fin Z.σ} (inj : Function.Injective (F.dig id c))
    (fit : ∀ i ≤ n, F.fit id c (b.τ i)) (nd : ∀ i k x, Y.Is (F.nd id i k (x, nu i k)) (tn i k) d (Y.hsh x.1, Y.hsh x.2))
    (s0 : Y.Is (F.inp id (b.τ 0)).1 (tb 0) d (0, e 0))
    (s1 : ∀ i < n, Y.Is (F.inp id (b.τ (i + 1))).1 (tb (i + 1)) d (Y.hsh (S.h (F.inp id (b.τ i)).1), e (i + 1)))
    (pl : ∀ i ≤ n, (F.inp id (b.τ i)).2 = (pos i, (ys i).zipIdx.map fun y => (Y.hsh.symm y.1, nu i y.2)))
    {i} (hi : i ≤ n) {g : S.Dig} {cs} (at' : (F.dig id c g).2 = ((ys i).length, pos i))
    (cut : ∀ x, (F.dig id c g).1 = F.cut (F.cls id) x ↔ Y.hsh x ∘ ci = cs) :
    g = S.D id i (b.τ i) ↔ rise (fun k => Z.call (tn i k) d) 0 (Z.fold tb d e (i + 1)) (pos i) (ys i) ∘ ci = cs := by
  have a : ∀ i ≤ n, Y.hsh (S.h (F.inp id (b.τ i)).1) = Z.fold tb d e (i + 1) := fun i => by
    induction i with
    | zero => intro; rw [Y.h_eq, s0]; rfl
    | succ i ih => intro h; rw [Y.h_eq, s1 i h, ih (by omega)]; rfl
  have f : F.dig id c (S.D id i (b.τ i)) = F.at' id i (F.inp id (b.τ i)).1 (F.inp id (b.τ i)).2 := by
    have := fit i hi
    cases i with
    | zero => exact this.1.2.2
    | succ i => simpa only [Body.τ, Fmt.inp, round_τ] using this.2
  rw [← inj.eq_iff, f, pl i hi, Fmt.at', Prod.ext_iff, cut, at', top_rise (nd i), a i hi]
  simp
end

/-- A last coin that draws t strata and a point in each has the covering bound fac (Θ/ℓ)^t. -/
theorem cov_draw {D St Pt Ω Q : Type} [Fintype St] [Fintype Pt] [Fintype Ω] {t : ℕ} (pt : St × Pt ↪ D)
    (draw : Ω → ClaimLayer.Coin7 St Pt t) {fac : ℝ} (h0 : 0 ≤ fac) (h : ClaimLayer.Near draw fac) (op : Ω → Q → D)
    (ho : ∀ ρ, ∀ a ∈ (draw ρ).1.1, ∃ q, op ρ q = pt (a, (draw ρ).2 a)) {Θ : ℕ} (G : Finset D) (hG : #G ≤ Θ) :
    AllButCoins.AllBut (fac * (Θ / Fintype.card (St × Pt) : ℝ) ^ t) fun ρ => ¬ ∀ q, op ρ q ∈ G := by
  have a : ClaimLayer.Pr (fun ρ => ¬ ¬ ∀ q, op ρ q ∈ G) ≤ fac * (Θ / Fintype.card (St × Pt) : ℝ) ^ t :=
    (ClaimLayer.Pr_mono fun ρ x a ha => by obtain ⟨q, e⟩ := ho ρ a ha; exact e ▸ not_not.mp x q).trans
      ((ClaimLayer.strata_cover pt draw h0 h (· ∈ G)).trans (by
        gcongr; exact (card_le_card fun a ha => (@mem_filter _ _ (_) _ _).mp ha |>.2).trans hG))
  rcases isEmpty_or_nonempty Ω with e | e
  · exact .all (by positivity) fun ρ => e.elim ρ
  · have := (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mp a
    unfold AllButCoins.AllBut; convert this
end LoggedLedger
