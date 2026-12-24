import Vrf.Transparency.Quantum.Statement.Hashed
import Vrf.Transparency.Quantum.Proof.Blank
import Vrf.Transparency.Main.Running
import Vrf.Vole.QuantumHide.Main
/-! The list proof meets the premises of the simulator with tests. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
open Common.Prog (Same)
variable {F : Whole} {T R J W Wit G α : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z} (U : L.Use Wit)
  {RG : G → Type}

theorem blank_ok : (blank U).Ok U.rel := fun s w h => by
  refine ⟨(U.honest s w h).2, rfl, fun u l l' hs n => ?_⟩
  show (z.steps[l'.length - 1]?).elim (0 : Fin 2 → F.G.K) _ = (z.steps[l'.length - 1]?).elim (0 : Fin 2 → F.G.K) (pads _)
  cases e : z.steps[l'.length - 1]? with
  | none => rfl
  | some t =>
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 e
    have pos : 0 < l'.length := List.length_pos_iff.2 n
    have i : z.steps.idxOf t + 1 = l'.length := by
      have := z.count.2.2.2.1.idxOf_getElem _ h1
      rw [e1] at this; omega
    have d : l.drop (l.length - l'.length) = l' := (List.suffix_iff_eq_drop.1 hs).symm
    funext k
    by_cases hk : k.val < t.size
    · have : Fin.ofNat 2 k.val = k := by fin_cases k <;> rfl
      have sh : (blank U).shift s w l ⟨t, k, hk⟩ = ((blank U).say s w).2 0 l' k := by simp only [blank, i, d, this]
      show _ + pads u t k = pads (u + (blank U).shift s w l) t k
      simp only [pads, dif_pos hk, Pi.add_apply, sh]
      rw [add_comm]; congr 1
      show _ = (z.steps[l'.length - 1]?).elim (0 : Fin 2 → F.G.K) _ k
      rw [e]; show _ = _ + pads (0 : z.Pad → F.G.K) t k; simp [pads]
    · show _ + pads u t k = pads (u + (blank U).shift s w l) t k
      simp only [pads, dif_neg hk, add_zero]
      cases t <;> fin_cases k <;> first | rfl | simp [Size.Step.size] at hk
variable {X : Space (S := (wrap F L).S)} {Tr : Trees (wrap F L).S (Pt.Ans (R := L.rel) (X := X)) X.Salt} {e C sa co}
theorem blind (K : Faker (hashed Tr e C sa co)) (m w) :
    (hashedTells K ⟨fun _ _ => none, fun _ _ _ => none⟩).guess ((blank U).unshift m w) =
      (hashedTells K ⟨fun _ _ => none, fun _ _ _ => none⟩).guess m := funext fun z => by cases z <;> rfl
theorem wits_valid (nz : U.Nonzero) {wit : L.St → Option Wit} (h : ∀ s, ∀ w ∈ wit s, U.rel s w) : ((blank U).wits RG wit).Valid := fun s =>
  ⟨trivial, fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨L.complete s _ (U.honest s w (h s w hw)).1, fun _ => nz s w (h s w hw)⟩⟩
/-- With fresh coins, the real world of `Vole.QHides` is that of `Post.gap`. -/
theorem real_same (K : Faker (hashed Tr e C sa .fresh)) (once t) (κ : L.St → X.Key) (wit : L.St → Option Wit)
    (p : Asker RG Pt.Ans L.St Unit (Proof (hashed Tr e C sa .fresh)) α) :
    (p.via (Vole.proving ((blank U).wits RG wit) fun x => rekeyed (κ x.1) x)).Same
      (p.via (proving ((hashed Tr e C sa .fresh).system K U.outer once t) wit)) := by
  refine .via_host _ fun c => ?_
  rcases c with g | y | s
  iterate 2 exact .refl _
  simp only [Vole.proving, proving, Blank.wits, Core.left, via_pure, pure_bind]
  cases wit s with
  | none => exact .refl _
  | some w =>
    refine Same.via (Same.trans (.of_eq ?_) (Same.sample_pure _ _).symm) _
    exact (congrArg (· <$> _) (funext fun π => by cases π <;> rfl)).trans (id_map _)
theorem hides_of {K : Faker (hashed Tr e C sa .fresh)} {ε : ℝ → ℝ → ℝ → ℝ} (nz : U.Nonzero) (once t)
    (H : QHides K ⟨fun _ _ => none, fun _ _ _ => none⟩ true ε) :
    Hides ((hashed Tr e C sa .fresh).system K U.outer once t)
      ((blank U).tester (hashedTells K ⟨fun _ _ => none, fun _ _ _ => none⟩) False) (.random Pt.law) false
      fun q d h n => ε (Core.work q d h) n (Core.work q d (h + n + 1)) := fun G RG E wit B q d h n st v pl => by
  have := H G Unit RG E ((blank U).wits RG wit) (fun _ => ()) B 1 q d h n st (wits_valid U nz v) pl fun _ => le_rfl
  have a (μ : PMF (Unit → X.Key)) := ((Same.right (sample μ) fun κ => real_same U K once t (fun _ => κ ()) wit B).trans
    (Same.sample_const _ _)).pr (rom E Pt.law)
  have b := (blanks _ _ _ _ G Prop _ RG _ K (hashedTells K ⟨fun _ _ => none, fun _ _ _ => none⟩) (blank U) U.rel False wit B
    (blank_ok U) v (blind U K)).pr (rom E Pt.law)
  have c (p : World RG (Pt.Ans (R := L.rel) (X := X)) Prop) : (Core.beside E (.random Pt.law)).Pr p = (rom E Pt.law).Pr p := by
    rw [Env.Pr, Math.law_beside, ← rom_law]; rfl
  rw [Nat.cast_one, one_mul] at this
  simp only [gap, kept, c]
  exact (congrArg₂ (fun x y => |x - y|) (a _).symm b).trans_le this
end Vrf.Transparency.Post
