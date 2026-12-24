import Vrf.Transparency.Statement.Directory
import Vrf.Transparency.Proof.Pieces
import Vrf.Transparency.Main.Joined
import Vrf.Vole.Sound.Main
import Vrf.Vole.Proof.CompleteFigures
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
theorem theorem1 : Theorem1 := theorem1_of wholeExtracts
section
variable {F : Whole} {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} (e : C.Exact (F.dm + 1)) {rel : S → Key × Key → Prop}
  {J : I → Job C rel} {r : ℕ} (hr : ∀ i, (J i).z.steps.length ≤ r)
include hr
theorem nv_le (i) : nv (wrap F (((J i).live F).lists C)).S (((J i).live F).lists C).rel ≤ calls F r :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hr i)) _) _
theorem piece_lawful (i) : ((J i).piece F e).Γ.Lawful F.t (calls F r + 2 * F.z.counters) (calls F r) (calls F r) :=
  let a := wholeLawful (wrap F (((J i).live F).lists C)) _ _ _ (((J i).live F).use (((J i).live F).faithful e) (J i).π).outer
  ⟨a.refl, a.start, a.plain, a.guesses, fun s w => lawCalls_mono (a.prove s w) (Nat.add_le_add_right (nv_le hr i) _),
    fun s π => lawCalls_mono (a.verify s π) (nv_le hr i), fun s u => lawCalls_mono (a.simulate s u) (nv_le hr i)⟩
end
theorem serves : Serves := fun F Key Pub U Y S I _ C e rel J r p hr => by
  obtain ⟨once, rest⟩ := joins _ _ _ rel fun i => (J i).piece F e
  obtain ⟨l, -, x⟩ := rest _ _ _ _ (piece_lawful e hr)
  refine ⟨once fun _ => id, rfl, l, fun G α RG E q n m X f g => ?_⟩
  have := x (fun _ => extErr F r) (fun i G α RG E X q n m c =>
    (theorem1 F _ _ _ _ _ _ _ _ p (((J i).live F).fit e p.two) (((J i).live F).use_reads _ _) G α RG E X q n m c).trans (by
      have := (Nat.cast_le (α := ℝ)).2 (nv_le hr i); simp only [extErr]; gcongr)) G α RG E q n m X f g
  simpa [directory, directoryLaw] using this
theorem conceals_of (hid : Hiding) : Conceals := fun F Key Pub U Y S I _ C e rel J r p hr big t => by
  have := ((joins _ _ _ rel fun i => (J i).piece F e).2 _ _ _ _ (piece_lawful e hr)).2.1 (fun _ => zkErr F r)
    fun i => ⟨rfl, fun G RG E B q n c =>
      (hid F _ _ _ _ _ _ _ _ p (((J i).live F).fit e p.two) (((J i).live F).use_nonzero _ _ (·.2)) (by
        rw [card_sum, card_prod]
        exact big.trans ((Nat.le_mul_of_pos_left _ card_pos).trans (Nat.le_add_right _ _))) t G RG E B q n c).trans (by
          have := (Nat.cast_le (α := ℝ)).2 (nv_le hr i); simp only [zkErr]; gcongr)⟩
  simpa [directory, directoryLaw] using this
theorem stuck : Stuck := fun _ => hashedStuck ..
theorem completes : Completes := fun F Key Pub U Y S I _ C e rel J G RG E q B p ne ne' c l => by
  have := joinsComplete _ _ _ rel (fun i => (J i).piece F e) (fun _ => stall F.z (valid F.G F.z (Fits F.G F.tree F.cap)))
    (fun i => ⟨ne i, wholeComplete _ _ _ _ _ _ _ (wrap F (((J i).live F).lists C)).z _ _ _ _ _ _ _ _ _ _ _ _ _ _ p.exact
      ((((J i).live F).fit e p.two).graded p) (.inl rfl) (Use.honest' _) (Use.carries _)⟩) G RG E q B c l ne'
  simpa [directory, directoryLaw] using this
end Vrf.Transparency
