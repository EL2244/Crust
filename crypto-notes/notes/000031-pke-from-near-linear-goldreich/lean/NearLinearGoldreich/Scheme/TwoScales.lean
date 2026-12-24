import ThreeXors.GeneralTheorem.ExplicitTree.JoiningTwoScales
import ThreeXors.GeneralTheorem.ExplicitTree.SchemesForAllSettings

/-! # Compression and a small generator give encryption (Section 12.3)

The generator is computed from a code e' that is much shorter than the code e of the compression scheme. If compression
saves more than a fixed power of the length of e' and of the inverse bias, then Three XORs builds an encryption scheme
from the two (`ccaFamily`). Here we draw their public strings together and state the condition in one line. -/
noncomputable section
namespace NearLinearGoldreich.Scheme
open Pke Pke.Keys Pke.IndependentFactors Pke.Unif Pke.WeakPrfs.Lin Pke.Schemes
open Pke.GeneralProof (gens_long ccaFamily)

/-- Tables have n coordinates, the bias is 2^-p and the saving is 2^ℓ. Both public strings fail with probability at most
2^-(J + 1). If `ok` and `ok'` hold, then compression and the generator are secure at the level L. -/
theorem encryption_of_two_scales {α : Type} {e e' : α → Unif.Tree} {n p ℓ J L : α → ℕ} {ok ok' : α → Prop}
    (compression : HasNoisyEncoding e n p ℓ (fun a => J a + 1) L ok) (generator : HasGenerator e' (fun a => J a + 1) L ok')
    (he : PTree e e') (points : PTime e fun a => 2 ^ n a) (hJ : PTime e' J) :
    ∃ i, ExistsUCca e fun a _ _ _ _ E => ∀ x, 0 < n a → (e a).size + 1 ≤ 2 ^ (4 * n a) →
      n a ≤ 2 ^ x → p a < x → (e' a).size + 1 ≤ 2 ^ x → i * x ≤ ℓ a →
      E.Correct (4 * (1 / 2 ^ J a)) ∧ ∀ β, i * (β + n a) ≤ L a → ok a → ok' a → E.Secure (2 ^ β) (lv β + 3 * (1 / 2 ^ J a)) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨w₁, Q₁, n₁, n₂, d, σ, Ω, K, K', A, R, X, hw₁, hp, hQ₁, tables, rare₁, good₁⟩ := compression
  obtain ⟨w₂, Q₂, N, c, G, -, hw₂, hQ₂, progs, rare₂, -, good₂⟩ := gens_long generator hJ.succ
  have hn : PTime e n := points.log2.congr fun _ => Nat.log2_two_pow.symm
  have hw₂' : PTime e w₂ := hw₂.pull id he
  have hw := hw₁.addNat hw₂'
  -- One public string, whose halves go to the two objects.
  let Q (x : Σ a, V (w₁ a + w₂ a)) := Q₁ ⟨x.1, left x.2⟩ ∧ Q₂ ⟨x.1, right x.2⟩
  have first : PTree (ext e fun a => V (w₁ a + w₂ a)) fun x => ext e (fun a => V (w₁ a)) ⟨x.1, left x.2⟩ :=
    ptree_ext.node (show PTime _ _ by ptime)
  have second : PTree (ext e fun a => V (w₁ a + w₂ a)) fun x => ext e' (fun a => V (w₂ a)) ⟨x.1, right x.2⟩ :=
    (he.pull _ ptree_ext).node (show PTime _ _ by ptime)
  let t (x : {x // Q x}) : {x // Q₁ x} := ⟨_, x.2.1⟩
  let s (x : {x // Q x}) : {x // Q₂ x} := ⟨_, x.2.2⟩
  -- Everything that has to be small compared with the saving.
  let small (x : {x // Q x}) : Unif.Tree := .node (Coded.enc (n x.1.1, 2 ^ p x.1.1, n₁ (t x), n₂ (t x))) (ext e' (fun a => V (w₂ a)) (s x).1)
  replace tables := tables.pull (e' := sub (ext e fun a => V (w₁ a + w₂ a)) Q) t (first.pull _ ptree_sub)
  have nums : PTime small fun x => (n x.1.1, 2 ^ p x.1.1, n₁ (t x), n₂ (t x)) := PTree.self.fst
  have low : PTree small fun x => e' x.1.1 := PTree.self.snd.fst
  have down : PTree (sub (ext e fun a => V (w₁ a + w₂ a)) Q) fun x => e x.1.1 := ptree_ext.pull _ ptree_sub
  have le : PTree (sub (ext e fun a => V (w₁ a + w₂ a)) Q) small := PTree.node
    ((hn.pull _ down).pair ((hp.pull _ down).pair (tables.rows.pair tables.cols))) (second.pull _ ptree_sub)
  obtain ⟨b₁, ⟨k₁, hb₁⟩, string₁⟩ := (PBound.size (e := ext e fun a => V (w₁ a + w₂ a))).exists_forall_le (PSpace.cube hw).bounded
  obtain ⟨b₂, ⟨k₂, hb₂⟩, string₂⟩ := (PBound.size (e := ext e' fun a => V (w₂ a))).exists_forall_le (PSpace.cube hw₂).bounded
  obtain ⟨i, _, _, _, _, E, time, scheme⟩ := ccaFamily (n := n) (p := p) (J := J) (Q := Q) (Ω := pullSpaces Ω t) (K := pullSpaces K t)
    (K' := pullSpaces K' t) (A := pullSpaces A t) (R := pullSpaces R t) (X := fun x => X (t x)) (G := fun x => G (s x))
    (4 * k₁ + 1) hw points ((hQ₁.pull _ first).and (hQ₂.pull _ second)) tables le nums.snd.snd.fst nums.snd.snd.snd nums.fst
    nums.snd.fst (hJ.pull _ low) (progs.pull (e' := small) s PTree.self.snd)
  refine ⟨i * (k₂ + 5), _, _, _, _, E, time, fun a x pos code few bias code' saving => ?_⟩
  obtain ⟨correct, secure⟩ := scheme a (ℓ a) pos
    (rare_halves (P := fun y => Q₁ ⟨a, y⟩) (P' := fun y => Q₂ ⟨a, y⟩) (rare₁ a) (rare₂ a))
    (fun y => ((string₁ ⟨a, y⟩).trans ((hb₁ a).trans (pow_le_pow_mul code k₁))).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by rw [show (4 * k₁ + 1) * n a = 4 * n a * k₁ + n a by ring]; omega)))
    fun y pass => by
      obtain ⟨fits, correct, cost, compresses, -⟩ := good₁ (t ⟨⟨a, y⟩, pass⟩)
      refine ⟨?_, Nat.le_of_succ_le (good₂ (s ⟨⟨a, y⟩, pass⟩)).1, correct, cost, compresses⟩
      have size := small_size (n a) (2 ^ p a) (n₁ (t ⟨⟨a, y⟩, pass⟩)) (n₂ (t ⟨⟨a, y⟩, pass⟩)) (ext e' (fun a => V (w₂ a)) ⟨a, right y⟩)
      have string := (string₂ ⟨a, right y⟩).trans ((hb₂ a).trans ((pow_le_pow_mul code' k₂).trans (pow (Nat.le_add_right _ x))))
      have := few.trans (pow (Nat.le_add_left x (x * k₂)))
      have := pow (show p a ≤ x * k₂ + x by omega)
      replace fits : _ ≤ n a := fits
      refine (pow_le_pow_mul (u := 2) (k := x * k₂ + x + 4) ((Nat.succ_le_succ size.le).trans (by rw [pow_add _ _ 4]; omega)) i).trans
        (pow (le_trans ?_ saving))
      exact (Nat.mul_le_mul_right i (show _ ≤ x * k₂ + 5 * x by omega)).trans_eq (by ring)
  exact ⟨correct, fun β level fine fine' => secure (L a) β
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right i (Nat.succ_pos _))).trans level)
    fun y pass => ⟨(good₁ (t ⟨⟨a, y⟩, pass⟩)).2.2.2.2 fine, (good₂ (s ⟨⟨a, y⟩, pass⟩)).2 fine'⟩⟩

end NearLinearGoldreich.Scheme
