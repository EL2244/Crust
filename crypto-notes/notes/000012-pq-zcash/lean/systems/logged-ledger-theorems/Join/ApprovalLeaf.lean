import Join.SevenRoundLeaf
import Join.ColumnKnowledgeLemmas
/-! The leaf property for the approval: a leaf type that runs the approval's IOP has bad sets, cov and Dec. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.ApprovalProof
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys

namespace Three
variable {B L : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L]
def Coins {Hd Port Msg Sym Chal : Type} (Z : Three Hd Port Msg Sym Chal B L) [Fintype Chal] (law : ℕ → Law Chal) : Prop :=
  Unif (law 0) Z.c1 ∧ Unif (law 1) Z.c2 ∧ Unif (law 2) Z.c3
abbrev Over (S : Car) (B L : Type) [Field B] [Field L] [Algebra B L] := Three S.Hd S.Port S.Msg S.Sym S.Chal B L
section
variable {S : Car} (Z : Over S B L)
def acc (hd : S.Hd) (f : ℕ → S.Sym) : S.T → List S.Step → S.Chal → Prop
  | .next (.next (.first q _) m1) m2, [e1, e0] => fun ρ =>
    AccT (Z.n hd q) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw (Z.ok hd q e0.ρ e1.ρ m1) (Z.pre hd q e0.ρ e1.ρ m1 m2) (Z.orc f) univ
      (Z.c3 ρ)
  | _, _ => fun _ => False
/-- The bad sets; rounds count from 0. -/
def bad (ε : ℕ → ℝ) (hd : S.Hd) (f : ℕ → S.Sym) : S.T → List S.Step → S.Chal → Prop
  | .first q _, [] => fun ρ => off (ε 0) (G1 (Z.n hd q) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw Z.dl (Z.chk hd q) ε (Z.orc f))
      (Z.c1 ρ)
  | .next (.first q _) m1, [e0] => fun ρ => off (ε 1) (G2 (Z.n hd q) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw Z.dl (Z.chk hd q) ε
      (Z.orc f) (Z.c1 e0.ρ) (Z.mR m1) (Z.my hd q e0.ρ m1) (Z.mT hd q e0.ρ m1)) (Z.c2 ρ)
  | _, _ => fun _ => False
noncomputable def dec (ps : List (ℕ × S.Sym)) : Z.D → Z.I → B :=
  syms Z.x (Dec Z.d {a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1)} fun a => (Z.orc (Six.look ps) a).2)
theorem acc_local {hd f f' τ l ρ} (h : ∀ p ∈ Z.pos ρ, f p = f' p) (a : acc Z hd f τ l ρ) : acc Z hd f' τ l ρ := by
  unfold acc at a ⊢
  split at a
  · exact Z.Acc_local h a
  · exact a.elim
end
variable {S : Sys} (Z : Over S.toCar B L) (id : S.Ty)
/-- Type id is a leaf that runs Z. EQ: solutions of gates and claims give witnesses. -/
structure Leaf (wit : S.Hd → (Z.D → Z.I → B) → S.Wit) : Prop where
  sound : Z.Sound (S.ε id)
  last : S.last id = 2
  coins : Z.Coins (S.law id)
  bad : ∀ (p : S.Pre) c R, p.id = id → S.B p c R = bad Z (S.ε id) p.hd p.f p.τ p.past
  V : ∀ (p : S.Pre) nv ρ, p.id = id → S.V p nv ρ → acc Z p.hd p.f p.τ p.past ρ
  ix : Set.InjOn Z.ix (univ.map Z.pt : Finset B)
  pos : S.pos id = Z.pos
  v : S.v id = Z.A ∧ Z.d + 1 + 2 * S.e id ≤ Z.A
  Dec : ∀ hd τ l cl ps, S.Dec id hd τ l cl ps = wit hd (dec Z ps)
  EQ : ∀ hd q w, (Z.n hd q).Wit w → S.Rel id hd q (wit hd w)
variable {Z id} {wit} (h : Leaf Z id wit)
include h
theorem small (p : S.Pre) (c R) (e : p.id = id) : (S.law p.id p.past.length).P (S.B p c R) ≤ S.ε p.id p.past.length := by
  rw [h.bad p c R e, e]
  obtain ⟨u1, u2, -⟩ := h.coins
  have e0 := h.sound.ε0
  generalize p.τ = τ, p.past = l
  unfold bad; split
  exacts [(unif_pr u1 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)), (unif_pr u2 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)),
    (Law.P_false _).trans_le (e0 _)]
theorem cov (A : Finset ℕ) (hA : #A < S.v id) :
    (S.law id (S.last id)).P (fun ρ => S.pos id ρ ⊆ A) ≤ S.ε id (S.last id) := by
  rw [h.last, h.pos]
  refine (Law.P_mono _ fun ρ s => ?_).trans ((unif_pr h.coins.2.2 fun ω => ClaimLayer.Opens Z.pt (Z.draw ω) (Z.ix · ∈ A)).trans_le
    (h.sound.last _ ?_))
  · exact fun a ha => s (mem_image_of_mem _ ha)
  · have : #{a ∈ univ.map Z.pt | Z.ix a ∈ A} < Z.A := (card_le_card_of_injOn Z.ix (fun a ha => (mem_filter.mp ha).2)
      (h.ix.mono (filter_subset _ _))).trans_lt (h.v.1 ▸ hA)
    convert this
/-- The leaf property with v = A and d + 1 + 2e ≤ A. -/
theorem hasL (r : S.Rec) (b f c) (e : r.id = id)
    (nb : S.NoBad r b f c [] (S.last r.id)) (big : S.ε r.id (S.last r.id) <
      (S.law r.id (S.last r.id)).P (fun ρ => ∃ nv, S.V (r.pre (b.τ (S.last r.id)) f (S.last r.id)) nv ρ))
    (ps : List (ℕ × S.Sym)) (nd : (ps.map (·.1)).Nodup) (len : ps.length = S.v r.id)
    (few : ps.countP (fun x => ¬ S.Clean (r.pre (b.τ (S.last r.id)) f (S.last r.id)) x) ≤ S.e r.id) :
    S.Rel r.id r.hd b.y (S.Dec r.id r.hd (b.τ (S.last r.id)) (r.past (S.last r.id)) (r.st (S.last r.id)).cl ps) := by
  subst e
  rw [h.last] at nb big few ⊢
  have nb' : ∀ i < 2, ¬ bad Z (S.ε r.id) r.hd f (b.τ i) (r.past i) (r.st i).ρ :=
    fun i hi z => nb i hi ((h.bad (r.pre (b.τ i) f i) c [] rfl).symm ▸ z)
  have n0 := nb' 0 (by omega); have n1 := nb' 1 (by omega)
  simp only [Body.τ, Rec.past, bad] at n0 n1
  have k : ∀ {β : Type} [Fintype β] {e : ℝ} {L : β → Prop} {x}, ¬ off e L x → ClaimLayer.Off e L → L x :=
    fun n a => not_not.mp fun l => n ⟨a, l⟩
  have g : G3 (Z.n r.hd b.y) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw (S.ε r.id) (Z.orc f)
      (Z.ok r.hd b.y (r.st 0).ρ (r.st 1).ρ (b.m 1)) (Z.pre r.hd b.y (r.st 0).ρ (r.st 1).ρ (b.m 1) (b.m 2)) :=
    k n1 (k n0 (knows_G (Z.orc f) (h.sound.knows r.hd b.y)) _ _ _) _
  clear n0 n1 nb nb' k
  have V : ∀ nv ρ, S.V (r.pre (b.τ 2) f 2) nv ρ → AccT (Z.n r.hd b.y) Z.κ Z.x Z.M Z.Γ Z.d Z.pt Z.draw
      (Z.ok r.hd b.y (r.st 0).ρ (r.st 1).ρ (b.m 1)) (Z.pre r.hd b.y (r.st 0).ρ (r.st 1).ρ (b.m 1) (b.m 2)) (Z.orc f) univ (Z.c3 ρ) := fun nv ρ v => by
    simpa only [Rec.pre, Body.τ, Rec.past, acc] using h.V _ nv ρ rfl v
  rw [h.Dec]
  have big' := big.trans_le (Law.P_mono _ fun ρ v => v.elim fun nv v => V nv ρ v)
  rw [unif_pr h.coins.2.2] at big'
  have g' := g big' {a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1)} (Z.orc (Six.look ps))
  refine h.EQ _ _ _ (g' ?_)
  clear g g' big big'
  have c1 : #{a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1)} ≤ ps.length := (card_le_card_of_injOn Z.ix
    (fun p hp => List.mem_toFinset.mpr (mem_filter.mp hp).2) (h.ix.mono (filter_subset _ _))).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map _))
  have c3 := List.length_eq_countP_add_countP (l := ps) fun x => S.Clean (r.pre (b.τ 2) f 2) x
  simp only [decide_eq_true_eq] at c3
  have := h.v
  refine le_trans (b := 2 * ps.countP (S.Clean (r.pre (b.τ 2) f 2))) (by omega) (Nat.mul_le_mul_left _ ?_)
  rw [List.countP_eq_length_filter, ← List.length_map (·.1), ← List.toFinset_card_of_nodup
    (nd.sublist (List.filter_sublist.map _))]
  refine (card_le_card fun n hn => ?_).trans (card_image_le (f := Z.ix))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨e, nv, ρ, v, m⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨a, ha, hq⟩ := mem_image.mp ((congrFun h.pos ρ).le m)
  have mx := (List.mem_filter.mp hx).1
  have ex : ∃ s, (x.1, s) ∈ ps := ⟨x.2, mx⟩
  refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ _),
    hq ▸ List.mem_map_of_mem (f := (·.1)) mx⟩, ?_, ((V nv ρ v).2.2 a ha).2⟩, hq⟩
  rw [orc, orc, hq, Six.look, dif_pos ex, (Prod.mk.inj (List.inj_on_of_nodup_map nd ex.choose_spec mx rfl)).2]
  exact congrArg _ e
end Three
end LoggedLedger.ApprovalProof
