import NoAdvice.General.Family
import NoAdvice.General.OneBit
import ThreeXors.GeneralTheorem.Parameters.GeneratorAtOneScale

/-! # The generator at one scale

A public string describes a set system. If its windows have large intersections, which is tested, then the quadratic
generator at a cut stretches its seed by one bit. The construction and the count of its seed are those of Three XORs. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Filter Finset Pke Pke.Schemes Pke.Keys Pke.IndependentFactors Pke.Split Unif Time

/-- **The generator** of Proposition 20.7. It is computed from the tree B and a public string, and it is pseudorandom
wherever the quadratic generators on B are secure. -/
theorem draws_generator {ka k m : ℕ} [NeZero k] (hka : 42 ≤ ka) (hk : ka * 5 < k) (cells : Sig.c₀ (2 * ka + 1) < k)
    (long : Sig.frameLen (2 * ka + 1) 24 ≤ k) (km : k ≤ m) {α : Type} {e : α → Unif.Tree} {B : α → Base ka m}
    {J : α → ℕ} (lam : α → ℕ) (h : UBase e B) (hJ : PTime e J) (wide : ∀ a, 2 * k + 2 ≤ (B a).u) :
    Nonempty (DrawnGenerator e J fun _ _ e' ψ => BaseLaws e' (fun a => B (ψ a)) k fun a => lam (ψ a)) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have few (a) : k ≤ 2 ^ ((B a).u / 2) := le_trans (by have := wide a; omega) Nat.lt_two_pow_self.le
  have codes (a) : (Sig.codes (2 * ka + 1) k ((B a).u / 2)).Small m 1 (B a).u :=
    Sig.small_codes km (cells.trans_le km) (Nat.div_le_self ..) ((Nat.mul_le_mul_right _ (cells.le.trans
      (few a))).trans ((pow_add ..).ge.trans (pow (by omega))))
  -- Draw a set system, and test its intersections.
  obtain ⟨w, label, col, hw, hσ, rare⟩ :=
    h.exists_drawn (uCodes_sig (b := 2 * ka + 1) (k := k) h.halves) hJ (hk.trans_le km)
  let Q (x : Σ a, V (w a)) :=
    (Shape.system (B x.1).floor (label x.1 x.2) (col x.1 x.2)).Meets ka (10 * ((B x.1).ω * (B x.1).u))
  have test : PDec (ext e fun a => V (w a)) Q := hσ.meets _ ((PTime.const 10).mulNat (h.ω.mulNat h.u)).weaken
  have down : PTree (sub (ext e fun a => V (w a)) Q) fun x => e x.1.1 := ptree_ext.pull _ ptree_sub
  have h' := h.pull _ down
  -- Compute the names that the quadratic generator uses, and from them its windows.
  have third (x : {x // Q x}) {i i' : ℕ} (h : 3 * i ≤ i') : 2 ^ (i * (B x.1.1).u) ≤ 2 ^ (i' * ((B x.1.1).u / 2)) :=
    pow (le_trans (Nat.mul_le_mul_left i (by have := wide x.1.1; omega))
      ((mul_assoc i 3 _).ge.trans (Nat.mul_le_mul_right _ (mul_comm i 3 ▸ h))))
  obtain ⟨Φ, hΦ, frame⟩ := exists_uframe_sig (b := 2 * ka + 1) (k := k) (m := 24) (by omega)
    (h'.u.divNat (.const 2)) h'.halves h'.shape.nodes h'.index (.fin h'.chunks) (.fin (h'.chunks.two_pow_mul 8))
    (fun x => (B x.1.1).fit.card_node.trans (by simpa using third x (i := 1) le_rfl))
    (fun x => (B x.1.1).fit.card_index.trans (by simpa using third x (i := 1) (by omega)))
    (fun x => by simpa using third x (i := 1) (by omega)) (fun x => by simpa using third x (i := 8) le_rfl) long
    fun x => few _
  have len (x) : (Φ x).len ≤ k := (frame x).2.2.2.trans_le long
  have sources := uSources_sig (b := 2 * ka + 1) (k := k) h'.halves (.const false) (.const false)
  have levels := h'.shape.uLevels (fun x => label x.1.1 x.1.2) (fun x => col x.1.1 x.1.2) h'.floor
  obtain ⟨N, c, G, step, safe⟩ := exists_step_of_cutLaw
    (sources.cutWindows hΦ (hσ.pull _ ptree_sub) levels (fun x => lam x.1.1) fun _ => rfl) h'.n h'.points.pbound
    (.const (β := Sig.Ow _) none)
    (.lam (f := fun x _ => (Φ x).tag true) (.const (Fin k)) (hΦ.tag.app _ _ (.const true)).weaken)
  refine ⟨⟨w, Q, hw, test, fun a => rare a (codes a)⟩, N, c, G, step, fun γ _ e' ψ hψ laws => ?_⟩
  refine safe ψ hψ (fun x => ?_) ((laws .refl _ _ (hσ.pull (fun x => (ψ x).1) hψ)).2 (fun _ => rfl) _ _
    (levels.pull ψ hψ) (hΦ.pull ψ hψ) (sources.pull ψ hψ) fun _ => ⟨len _, (codes _).chunk⟩)
  -- There are at most 2^(u + ku) thin tables, and each is blind to more than u + ku coordinates.
  obtain ⟨⟨a, y⟩, meets⟩ := ψ x
  have high : k * (B a).u ≤ (B a).ω * (B a).u := Nat.mul_le_mul_right _ (km.trans (B a).le)
  have pos : (B a).u ≤ k * (B a).u := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hk)
  have := wide a
  refine ⟨ka, (B a).u + k * (B a).u, 10 * ((B a).ω * (B a).u), ?_, by omega, hka, meets⟩
  have types := Quad.card_ty_le (2 * ka + 1)
  have big := long.trans (few a)
  have := Nat.lt_two_pow_self (n := 2 * ka + 1)
  rw [Fintype.card_fun, Fintype.card_fin (Φ _).len, pow_add]
  exact Nat.mul_le_mul (le_trans (by unfold Sig.frameLen at big; omega) (pow (Nat.div_le_self _ 2)))
    ((pow_le_pow_mul (codes a).chunk _).trans (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (len _)))))

end NoAdvice
