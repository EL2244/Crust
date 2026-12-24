import Vrf.Ring.Quantum.Proof.SoundWorlds
import Vrf.Vole.Quantum.Proof.Both
/-! # A planting and several chains, beside an ideal primitive -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Select Vrf.Vole Symmetric.Keys Function Fintype
open Quantum (Tabled)
open scoped ENNReal
variable {U Z Z' G K D Y α ι : Type} {V : Z → Type} {V' : Z' → Type} {RG : G → Type} (μ : PMF U) (t : U → Table V')
  (ν : (z : Z) → PMF (V z)) (P : PublicCoin (Two V' V) α Y) (l : List Z) (p : Prog ((Z' ⊕ Z) ⊕ G) (Two (Two V' V) RG) α)

/-- The attacker and the verifier at the draw u, and then a reading of the points of l. -/
def played (u : U) : Prog (Z ⊕ G) (Two V RG) (Option Y × Table V) :=
  (P.play (filler μ t ν) p).via (fixIdeal t u) >>= fun y => Core.left ((y, ·) <$> readAll l fun z => (ν z).support_nonempty.some)
theorem passes_sum [Fintype ι] (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α) (T : α → Prop) (A : ι → α → Prop) (h : ∀ y, T y → ∃ i, A i y) :
    passes ν E p T ≤ ∑ i, passes ν E p (A i) := by
  simp only [passes, law_map, ← mean_ind_true, Common.mean_map]
  exact (mean_ind_mono _ fun y _ k => by simpa using h y k).trans (mean_ind_exists_le Finset.univ _ fun i y => A i y)
variable {P} [∀ z, Fintype (V z)] [Fintype D] [Nonempty D] [Fintype ι] {J : ℕ} (C : ι → U → Select.Chain V K fun _ : Fin J => D)
  [∀ i u k, Fintype ((C i u).Cell k)]
  {who : {Z G α : Type} → {V : Z → Type} → {RG : G → Type} → (G → Bool) → (Z → Bool) → Prog (Z ⊕ G) (Two V RG) α → Prop}
  {bound : (ε M : ℝ) → ℕ → ℝ}
theorem core (H : OnChains True who bound) {E : Env G RG} {a o o' n} (tb : Tabled E a) (okP : P.Ok o' n) {ε : ι → ℝ} {M b₀ : ℝ}
    (win : U → Table V → Y → Prop) (pick : U → Table V → Y → ι × (Fin J → Z) × K) (h0 : ∀ i, 0 ≤ ε i) (hM : 0 < M) (b0 : 0 ≤ b₀)
    (b1 : ∀ i, 0 ≤ bound (ε i) M J) (hD : M ≤ card D) (ok : ∀ i u, (C i u).Ok ν o (ε i) ∧ (C i u).Apart)
    (near : ∀ u g g' y, (∀ z ∈ l, g' z = g z) → pick u g' y = pick u g y ∧ (win u g' y ↔ win u g y))
    (w : ∀ i u, who a (o ∘ (C i u).cell) (played μ t ν P l p u))
    (hard : mean μ (fun u => passes ν E (played μ t ν P l p u) fun y => ∃ v, y.1 = some v ∧ win u y.2 v) ≤ .ofReal b₀)
    (f : P.ForcesIdeal t ν fun u g y => win u g y ∨ (C (pick u g y).1 u).Hit g (pick u g y).2.1 (pick u g y).2.2) :
    P.cheatsIdeal μ t ν E p ≤ b₀ + ∑ i, bound (ε i) M J := by
  have b2 := Finset.sum_nonneg (s := Finset.univ) fun i _ => b1 i
  obtain ⟨x₀, -⟩ := ((Core.beside (Core.beside (Core.table μ t) (.random ν)) E).law p).support_nonempty
  let y₀ := P.view (fun z => (filler μ t ν z).support_nonempty.some) x₀
  rw [cheatsIdeal_eq]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg b0 b2) ?_
  have e (u) : passes ν E ((P.play (filler μ t ν) p).via (fixIdeal t u)) (·.isSome) = passes ν E (played μ t ν P l p u) (·.1.isSome) := by
    simp only [passes, played, left_map]; rw [law_drop _ _ _ fun x : Option Y => x.isSome = true]
  simp only [e]
  rw [ENNReal.ofReal_add b0 b2]
  refine (mean_mono _ fun u _ => passes_split _ _ fun y : Option Y × Table V => ∃ v, y.1 = some v ∧ win u y.2 v).trans ((mean_add ..).le.trans (add_le_add ?_ ?_))
  · exact le_trans (mean_mono _ fun u _ => by
      simp only [passes, law_map, ← mean_ind_true, Common.mean_map]; exact mean_mono _ fun y _ => ind_mono And.right) hard
  · refine mean_le _ fun u _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => b1 i]
    refine le_trans (passes_sum ν E (played μ t ν P l p u) (fun y => y.1.isSome ∧ ¬ ∃ v, y.1 = some v ∧ win u y.2 v)
      (fun i y => (y.1.isSome ∧ ¬ ∃ v, y.1 = some v ∧ win u y.2 v) ∧ (pick u y.2 (y.1.getD y₀)).1 = i)
      fun y k => ⟨(pick u y.2 (y.1.getD y₀)).1, k, rfl⟩) (Finset.sum_le_sum fun i _ => ?_)
    have imp : Implies ν E (played μ t ν P l p u)
        (fun y => (y.1.isSome ∧ ¬ ∃ v, y.1 = some v ∧ win u y.2 v) ∧ (pick u y.2 (y.1.getD y₀)).1 = i) fun g y =>
        False ∨ (C i u).Hit g (pick u y.2 (y.1.getD y₀)).2.1 (pick u y.2 (y.1.getD y₀)).2.2 := fun g hg y hy k => by
        rw [played, law_then E g _ fun y => noDraw_map _ (readAll_plain l _), given_fix] at hy
        obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        simp only [val_map] at k ⊢
        obtain ⟨x, a1, a2, rfl⟩ := play_val _ okP p _ hy' k.1.1
        have nr := near u g _ (P.view (tabs t id (u, g)) x) fun z hz => readAll_val g (fun z => (ν z).support_nonempty.some) hz
        rw [Option.getD_some, nr.1] at k ⊢
        exact .inr (k.2 ▸ (f u g x hg a1 a2).resolve_left fun v => k.1.2 ⟨_, rfl, nr.2.2 v⟩)
    have := H Z G K (Option Y × Table V) V RG J (fun _ => D) (C i u) ν E a o (played μ t ν P l p u) _
      (fun y => (pick u y.2 (y.1.getD y₀)).2) ∅ (fun _ => False) (ε i) M 0
      (h0 i) hM le_rfl (by simp) (fun _ => hD) (ok i u).1 (fun _ => (ok i u).2) tb (w i u) imp
    rwa [add_zero] at this
omit [∀ z, Fintype (V z)]
variable {l p} {a : G → Bool} {o : Z → Bool} {n : ℕ} (okP : P.Ok (Sum.elim Qrom.all o) n) (hl : ∀ z ∈ l, ¬ o z)
include okP hl
theorem played_player {q d h} (c : Select.Player a (Sum.elim Qrom.all o) q d h p) (u) : Select.Player a o q d (h + n) (played μ t ν P l p u) :=
  Counted.bind (n := 0) (player_fix t (PublicCoin.play_player _ okP c) u) fun _ => calls_left (lawCalls_map _ (readAll_calls hl _))
theorem played_calls {h} (c : Law.Calls (Sum.elim (Sum.elim Qrom.all o) fun _ => false) p h) (u) :
    Law.Calls (Sum.elim o fun _ => false) (played μ t ν P l p u) (h + n) := by
  refine lawCalls_bind (b := 0) ?_ fun _ => calls_left (lawCalls_map _ (readAll_calls hl _))
  have := lawCalls_bind c (PublicCoin.play_calls (G := G) (RG := RG) (filler μ t ν) okP)
  change Law.Calls _ (P.play (filler μ t ν) p) _ at this
  change Law.Calls _ _ (h + n)
  generalize P.play (filler μ t ν) p = r, h + n = m at this ⊢
  induction r generalizing m with
  | ret => trivial
  | draw r k ih => exact fun b hb => ih b _ (this b hb)
  | ask x k ih =>
    rcases x with (z | z) | z
    · exact lawCalls_mono (ih _ _ (this.2 _)) (Nat.sub_le ..)
    · exact ⟨this.1, fun v => ih v _ (this.2 v)⟩
    · exact ⟨this.1, fun v => ih v _ (this.2 v)⟩
end Vrf.Ring
