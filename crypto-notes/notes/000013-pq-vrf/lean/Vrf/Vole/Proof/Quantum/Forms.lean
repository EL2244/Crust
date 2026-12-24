import Vrf.Vole.Proof.Quantum.Gaps
/-! # The bounds for a form whose simulator is given by name -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Function
theorem tag_inj {z : Sizes} (h : z.covers) {S : Shape} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops] :
    Injective (z.space S N NO Tops).tag := fun _ _ e => by simpa [h] using e
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {t : X.Tops ≃ T.Tops}
  {sa : Salting R.St X.Sent X.Salt} {co : Coins X.Key X.Sent} [Fintype (Pt R X)] {H : Paths T} {ζ : Ending X} (fine : ζ.Ok R)
include fine
theorem form_direct (e : Script R X.Salt ↪ X.D) {ε} (ok : H.Ok ε) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    {F : Faker (hashed T t (ζ.running R e) sa co)} {A} (af : H.After F A ε) (h0 : 0 ≤ ε) (und : co.Underived)
    (hF : ∃ path, F = ζ.fakerOn e rfl H.short H.opening path) (lb : H.Labels ε) (di : ∃ es, sa = .direct es) :
    ζ.QHides F A false fun stuck W n W' => √(W * (max ε (1 / card S.Com ^ S.τ) + stuck)) + 2 * (n * stuck + meet sa co n W') + √(W * co.load) := by
  obtain ⟨es, he⟩ := di
  obtain ⟨path, rfl⟩ := hF
  exact Kit.direct_gap (κ := runKitAt e fine t sa co H path A) ok hS hR af h0 (runKitAt_runs ..) lb und he
theorem form_salted (e : Script R X.Salt ↪ X.D) {N : ℝ} (ok : H.Ok (1 / N)) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    {F : Faker (hashed T t (ζ.running R e) sa co)} {A} (af : H.After F A (1 / N)) (h0 : 0 ≤ 1 / N) (und : co.Underived)
    (hF : ∃ path, F = ζ.fakerOn e rfl H.short H.opening path) (inj : Injective X.tag) {η β} (M : Marks T η β) (hη : 0 ≤ η) (hβ : 0 ≤ β) :
    ζ.QHides F A true fun stuck W n W' => salted N η β co.load stuck W n (meet sa co n W') := by
  obtain ⟨path, rfl⟩ := hF
  have := Kit.salted_gap (κ := runKitAt e fine t sa co H path A) ok hS hR af h0 (runKitAt_runs ..) inj und M hη hβ
  simp only [mul_one_div] at this
  exact this
theorem form_digests (D : DigestStep) {N : ℝ} (ok : H.Ok (1 / N)) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    {F : Faker (hashed T t (ζ.chain R) sa co)} {A} (af : H.After F A (1 / N)) (h0 : 0 ≤ 1 / N) (und : co.Underived)
    (hF : ∃ path, F = ζ.fakerOn id rfl H.short H.opening path) (inj : Injective X.tag) {η β} (M : Marks T η β) (hη : 0 ≤ η) (hβ : 0 ≤ β) :
    ζ.QHides F A true fun stuck W n W' => salted N η β co.load stuck W n (meet sa co n W') + chained (R.more + 3) (card X.D) W n := by
  obtain ⟨path, rfl⟩ := hF
  have := Kit.both_gap (κ := digestKitAt fine t sa co H path A) ok hS hR af h0 (digestKitAt_placed ..) und
    (fun W n W' => 2 * (√(W * η) + β + meet sa co n W') + chained (R.more + 3) (card X.D) W n)
    fun G RG side wit p j q d h n => D _ _ _ _ fine _ _ _ _ _ _ _ _ _ _ M G RG side wit p j q d h n ok inj hη hβ
  intro G U _ RG E wit owner p j q d h n hE hw hp hj
  refine (this G U RG E wit owner p j q d h n hE hw hp hj).trans_eq ?_
  simp only [salted, mul_one_div]
  ring
end Vrf.Vole
