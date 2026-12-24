import WrittenTop.TopChainInstance
import MaskedHiding.SpareMasks
/-! The main theorems for the block prover that also draws the mask words which its format does not use.
E holds their values.  It is one type for all formats, so it may hold more words than a format leaves unused.
An input gives a valid family of tables for each value. -/
open Finset Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
variable {K Msg Cell S X P0 Val Nn Sn St Wd Dg Rc Sp B Rq' NS NF Wd' Dg' D₁ Ws Sl E : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] [Nonempty Cell]
  [LinearOrder Nn] [Finite Dg] [Fintype B] [Finite Val] [Nonempty Val] [Finite E] [Nonempty E]
  {t : X → TowerProofs.TopB K Msg Cell S Nn} {c : (P0 → Val) → X → Chunk Val Cell Nn Sn St Sp}
  {Hs : (P0 → Val) → ∀ x, Hsh ((t x).M × Sp) Val Nn St Wd (t x).J (t x).A (Fin 5 → K) Dg Rc}
  {n N d T' C' Tq C : ℕ} {Emp} (h : TopC t c Hs n Emp)

theorem finite_spare (t : X → TowerProofs.TopB K Msg Cell S Nn) [Finite X] : Finite (Σ x, {w : E → (t x).W // ∀ e, (t x).R (w e)}) :=
  have := fun x => Finite.of_injective (fun (w : {w : E → (t x).W // ∀ e, (t x).R (w e)}) e => (⟨w.1 e, w.2 e⟩ : {D // (t x).R D}))
    fun _ _ y => Subtype.ext (funext fun e => congrArg Subtype.val (congrFun y e))
  inferInstance

include h
theorem wi_top_spare {Out : Type} (H : Pts P0 St Wd Sn Nn → Val) :
    let I := fun x => (topC t c Hs (fun p => H (.inl p)) x).spare E
    ∀ 𝒜 : Adv _ Val _ Rc Out, 𝒜.Reqs N →
      SD (WI I Hs H false 𝒜) (WI I Hs H true 𝒜) ≤ √(2 * (N * (n * (1 / 2 ^ 384)))) :=
  fun 𝒜 hN => wi_true_coins (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) _ Hs
    (fun x => (top_chain_premises h _ x).2.1.spare) (by positivity) (top_delta h) H 𝒜 hN

variable [Finite NS] [Finite NF] [Finite Wd'] [Nonempty Wd'] [Finite Dg'] [Finite X] [Finite D₁] [Nonempty D₁]
  [Finite Ws] [Nonempty Ws] [Finite Sl] [Nonempty Sl]
theorem seeded_pattern_top_spare {Pt Val' : Type} (H : Pts P0 St Wd Sn Nn → Val) :
    let I := fun x => (topC t c Hs (fun p => H (.inl p)) x).spare E
    have : Finite (Rq I) := finite_spare t
    ∀ cut, Cut I cut → ∀ (𝒜 ψ) (u : Pt → Val') (name o dg) (two : Rq' → Σ x, Bool → {w // (I x).R w})
      (G : Wd' → Wd' → Dg' → D₁ × Ws) (sl : Ws → Sl),
    let g : Bool → QSeeded B Unit Pt Val' Rq' Rc NS NF Wd' (Rq I) Dg' (D₁ × Sl) := fun b =>
      ⟨ret (), 𝒜, ψ, fun _ => u, name, o, fun q => ⟨(two q).1, (two q).2 b⟩, fun _ => dg, fun _ => seedAtt I Hs cut H⟩
    ‖ψ‖ = 1 → 𝒜.Total d T' C' N →
    𝒜.Always (fun q' q => (g false).tri q' = (g false).tri q ↔ (g true).tri q' = (g true).tri q) [] →
    |(g false).real G sl - (g true).real G sl| ≤ √(2 * (N * (n * (1 / 2 ^ 384))))
      + ((g false).prfs G sl + (g false).col) + ((g true).prfs G sl + (g true).col) :=
  by
  intro I _ _ hc 𝒜 ψ u name o dg two G sl
  exact seeded_pattern_whole (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) _ Hs hc (fun x => (top_chain_premises h _ x).2.1.spare)
    (by positivity) (top_delta h) H 𝒜 ψ u name o dg two G sl

variable [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn]
theorem seeded_quantum_top_spare {Pb : Type} :
    let R := fun x (w : E → (t x).W) => ∀ e, (t x).R (w e)
    let I := fun H0 x => (topC t c Hs H0 x).spare E
    have : Finite (Σ x, {w // R x w}) := finite_spare t
    ∀ cut, (∀ H0, Cut (I H0) cut) →
    ∀ (𝒜 : QAdv B (Pb ⊕ Pts P0 St Wd Sn Nn) Val Rq' Rc Bool) (ψ : Vec B) (hb : Pb → Val) (name o inp dg)
      (G : Wd' → Wd' → Dg' → D₁ × Ws) (sl : Ws → Sl), ‖ψ‖ = 1 → 𝒜.Total d T' C' N → 𝒜.Early Tq C 0 0 →
    let g : QSeeded B _ _ Val Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg' (D₁ × Sl) :=
      ⟨unif _, 𝒜, ψ, fun H => Sum.elim hb H, name, o, inp, dg, attH R I Hs cut⟩
    let p : ℝ := 1 / 2 ^ 256
    |g.real G sl - (unif _).E fun H => 𝒜.win (fun s => Sum.elim hb (rdH H s.1))
        (replay g.tri inp (simH R I Hs H)) (fun _ => none, []) ψ|
      ≤ g.prfs G sl + g.col + √(2 * N * (n * (1 / 2 ^ 384)))
        + (2 * √(2 * N * (Tq + C + 7 * N) * p) + 2 * √(2 * N * (Tq + C + 7 * N) * p ^ 2)) := by
  intro R I _ cut hc 𝒜 ψ hb name o inp dg G sl a b e g p
  have u : ∀ H0, under R I H0 = I H0 := fun _ => rfl
  have := seeded_wi_top_long (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) (δ := p ^ 2) (p := p) R I Hs
    (fun H0 => by rw [u]; exact hc H0) (fun H0 x => by rw [u]; exact (top_chain_premises h H0 x).1.spare) (by positivity)
    (top_delta h) (by positivity) (by positivity) (fun H0 x => by rw [u]; exact (top_chain_premises h H0 x).2.2.spare) Emp
    (fun H0 x => by rw [u]; exact h.sep H0 x) 𝒜 ψ hb name o inp dg G sl a b e
  have k : ∀ q : ℝ, 0 ≤ q → √(2 * (N * ((Tq + C + N) * q))) ≤ √(2 * N * (Tq + C + 7 * N) * q) := fun q l =>
    Real.sqrt_le_sqrt (by have : (0 : ℝ) ≤ N * N * q := by positivity
                          nlinarith)
  have k1 := k p (by positivity); have k2 := k (p ^ 2) (by positivity)
  refine this.trans ?_
  rw [mul_assoc 2 (N : ℝ) (n * _), add_assoc (g.prfs G sl + g.col)]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  rw [mul_add, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left k1 two_pos.le) (mul_le_mul_of_nonneg_left k2 two_pos.le)
end MaskedHiding.HidingStatements

namespace TowerProofs.ReferenceVerifier.SmallClient
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel Reproofs Reproofs.Law MaskedHiding MaskedHiding.HidingStatements
attribute [local irreducible] instFintypeQ PadCensus.cenB
theorem last_unused : ∀ g < 7, 32768 + 935 ∉ used g ∧ 32768 + 81 ∉ used g ∧ 32768 + 82 ∉ used g := by decide +kernel
/-- In each of the seven formats, each of the small program's two tables gives an input for the prover that draws every mask word: a valid family of
tables for each value e of the 936 pad words.  It agrees with the table off the mask and product words, and every client reads e w in the pad slot of a
single or pair word w that the format does not use.  The last single and the last pair are such words. -/
theorem spare_instance {g} (l : g < 7) (b : Bool) :
    let a := built ansCoin (·.getD · 0) (·.getD · 0) id (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820)
      (fun _ => (kl (fmt g)).x 0) oneItem 0 []
    (∃ W : (Fin 936 → Q) → a.Z.La a.N a.Y → ℕ → Q, ∀ e, a.Z.Bd a.N a.dX a.Rel a.Y a.x a.Fq a.p0 (W e) ∧
      (∀ α i, ∀ c < 32, Coin.cdQ (W e α i) c = Coin.cdQ (table g b i) c ∨ Free g i c) ∧
      ∀ α, ∀ j < 2 ^ g, ∀ w : Fin 936, (w.1 < 84 → w.1 % 3 ≠ 2) → 32768 + w.1 ∉ used g →
        a.P.val (a.P.env (a.dX a.x) a.N.nJ (a.N.bits (W e α)) j) 3 (brev 20 (32768 + w.1)) = e w) ∧
    32768 + 935 ∉ used g ∧ 32768 + 81 ∉ used g ∧ 32768 + 82 ∉ used g := by
  intro a
  refine ⟨?_, last_unused g l⟩
  have := fun e : Fin 936 → Q => bdS_spare (Msg := List Q) (c := ansCoin) (dK := (·.getD · 0)) (·.getD · 0) (fun n => ex0 e (word n)) (good l 0) (sides l).1.1 le_rfl (sides l).2.1 0 oneItem 0 ([] : List Q) _ (census l) (table g b)
    (table_hon (c := ansCoin) _ _ l le_rfl id 0 [] b) fun i k => if_neg fun e => by have := (seg_lt g l b).1; omega
  choose W w1 w2 w3 using this
  refine ⟨W, fun e => ⟨w1 e, w2 e, fun α j lj w p u => ?_⟩⟩
  have lw := w.2
  have r : reads 3 (32768 + w.1) = w.1 + 1 := by unfold reads; rw [if_pos rfl, if_pos (by omega)]; omega
  refine (w3 e α j lj (32768 + w.1) (show _ < 2 ^ 20 by omega) (place w.1) ?_ ?_ (.inr ?_)).trans (by simp [word_place, ex0])
  · exact (rd_eq' (by omega) _).2.trans (by rw [r, if_pos (by omega)]; rfl)
  · rw [prod, word_place, if_neg (by omega)]
  · rw [role, word_place, if_neg (by omega), if_neg (by omega), add_comm w.1, List.idxOf_eq_length u]
    exact Nat.add_le_add_right (le_of_eq (by simp only [used, List.length_map, tT_eq]; rfl)) 3
end TowerProofs.ReferenceVerifier.SmallClient
