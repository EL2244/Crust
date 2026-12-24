import Vrf.Vole.Gadget.Depths
import Vrf.Vole.Gadget.Main
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole.Crt

section
open Classical Polynomial Vrf.Math
/-- The claims on the tables, and the six sets. -/
theorem heads_tables :
  (∀ τ m b n lead p P, Fit (τ := τ) (m := m) b n lead p P → (tables b n lead p P).Exact) ∧
  (∀ τ (n : Fin τ → ℕ) (p : Fin τ → F2[X]) b, (∀ i, (p i).IsMonicOfDegree (n i + 1)) →
  (Pairwise fun i j => IsCoprime (p i) (p j)) → (∀ i k, IsCoprime (p i) (poly (places k).modulus)) →
  ∑ i, (n i + 1) = b → 8 ≤ b → b ≤ 128 → (tables b n (fun _ => True) p places).Exact) ∧
  (∀ s ∈ sets, (even s.1 s.2).Exact ∧ Nat.card (even s.1 s.2).E = 312 ∧
  Nat.card (even s.1 s.2).Chal = 2 ^ s.2 ∧ Nat.card (even s.1 s.2).Spare = 128 - s.2) ∧
  ((∀ τ (d : Fin τ → ℕ), (∀ i, 7 ≤ d i ∧ d i ≤ 22) → 8 ≤ ∑ i, d i → ∑ i, d i ≤ 128 → (ofDepths d).Exact) ∧
  ∀ τ b, 7 * τ ≤ b → b ≤ 22 * τ → 8 ≤ b → b ≤ 128 → (even τ b).Exact ∧ Nat.card (even τ b).Chal = 2 ^ b) ∧
  (sets =
  ([(9, 112), (14, 117), (7, 109), (8, 110), (11, 121), (16, 120)] : List (ℕ × ℕ))) ∧
  (∀ S : Gadget, S.Exact ↔ (∀ (ρ c : S.Chal) x,
    ∑ p, Gadget.spot c p • S.treeWeight p (Gadget.cutAt (Gadget.join ρ (S.res (Gadget.mask ρ x))) p.1) +
    ∑ e, (S.f e (Gadget.mask ρ x) * Gadget.form e c) • S.weight e = Gadget.mask ρ x * S.lift c) ∧ Function.Injective S.lift ∧
    (Function.Bijective fun y : S.Chal × Bits S.Spare => Gadget.mask y.1 y.2) ∧ ∀ e, S.g e ≠ 0) :=
  ⟨general,
    atPlaces_exact,
    exact_sets,
    depths,
    rfl,
    fun _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩⟩
/-- All that is asked of moduli and places, where some groups may serve the masks alone. -/
theorem terms_fit :
  (∀ (τ m b : ℕ) (n : Fin τ → ℕ) (lead : Fin τ → Prop) (p : Fin τ → F2[X]) (P : Fin m → Place), (∀ i, (p i).IsMonicOfDegree (n i + 1)) →
    (∀ k, (P k).Good) → (Pairwise fun i j => IsCoprime (p i) (p j)) → (∀ i k, ¬ (P k).inf → IsCoprime (p i) (poly (P k).modulus)) →
    (Pairwise fun k l => ¬ (P k).inf → ¬ (P l).inf → IsCoprime (poly (P k).modulus) (poly (P l).modulus)) →
    (∀ k l, (P k).inf → (P l).inf → k = l) → ∑ i with lead i, (n i + 1) = b → (∀ k, (P k).deg ≤ b) → b ≤ 128 →
    127 + b ≤ ∑ i, (n i + 1) + ∑ k, (P k).deg → Fit b n lead p P) ∧
  (∀ P : Place, P.modulus ≠ 0 → (P.inf → P.modulus = 2 ^ P.deg) → Function.Injective P.squares → (∀ t, P.target t ∈ P.squares.range) →
    (∀ e, P.form e ≠ 0) → P.Good) :=
  ⟨fun _ _ _ _ _ _ _ a b c d e f g h i j => ⟨a, b, c, d, e, f, g, h, i, j⟩,
    fun _ a b c d e => ⟨a, b, c, d, e⟩⟩
/-- Lists of words that pass the check give each table. -/
theorem terms_words :
  (∀ {τ : ℕ} {d w : Fin τ → ℕ}, fits d w → ∀ W : Words, W.check d w → let G := ofWords d w
    (∀ c, G.lift c = ∑ x, c x • Gf.ofWord (W.lift.getD (pos x.1) 0)) ∧
    (∀ y, G.free y = Gf.ofWord W.modulus * ∑ s, y s • Gf.ofWord (2 ^ s.val)) ∧
    (∀ i : Fin τ, d i ≤ (W.tree.getD i []).length ∧
      ∀ j < (W.tree.getD i []).length, unit d w i j = Gf.ofWord ((W.tree.getD i []).getD j 0)) ∧
    (∀ x ρ, G.treeWeight x ρ = ∑ s, ρ s • unit d w x.1 (s.val + x.2.val)) ∧
    (∀ e u, G.f e u = ∑ j : Fin 128, bit (W.f.getD (index e) 0) j * bit u.word j) ∧
    (∀ e x, G.g e x = bit (W.g.getD (index e) 0) (pos x.1)) ∧ ∀ e, G.weight e = Gf.ofWord (W.weight.getD (index e) 0)) :=
  fun h _ c => have k := words_hold h c; ⟨k.lift, k.free, fun i => ⟨k.long i, k.tree i⟩, k.rows, k.f, k.g, k.weight⟩
end
end Vrf.Vole.Crt
