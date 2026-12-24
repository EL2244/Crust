import Vrf.Transparency.Cipher.Proof.Sound
import Vrf.Transparency.Cipher.Proof.Hides
import Vrf.Transparency.Cipher.Proof.JoinHides
import Vrf.Transparency.Cipher.Proof.Sizes
import Vrf.Transparency.Quantum.Proof.Hashed
/-! The directory's proofs on trees from an ideal cipher. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Ctr
section List
variable {F : Whole} {K : Blocks F} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
  [Fintype L.St] [Nonempty L.St] (Y : Layout K L) (U : L.Use Wit) (p : Covered F) (f : Fit F L) {b r : ℕ} (hb : Y.b + 2 ≤ b) (hr : z.steps.length ≤ r)
include hr in
theorem Layout.nv_le : Y.nv' ≤ calls F r := by
  show 4 * ∑ i, 2 ^ (F.G.n i + 1) + 2 * card F.G.E + 2 * z.steps.length + 16 ≤ _
  unfold calls; omega
include hb hr
theorem Layout.shares : (∀ t w, Law.Calls Sum.isLeft ((Y.system U).prove t w) (b * calls F r)) ∧
    ∀ t u, Law.Calls Sum.isLeft ((Y.tester U).simulate t u) (b * calls F r) :=
  have k := Nat.mul_le_mul hb (Y.nv_le hr)
  ⟨fun _ _ => lawCalls_mono (calls_via_mul Y.cipher_grow (Y.prove_tree _ _)) k, fun t u => lawCalls_mono (calls_mark (Y.keep_calls U t u)) k⟩
theorem Layout.lawful' : Lawful (Y.system U) (Y.tester U) (b * (calls F r + 2 * F.z.counters)) (b * calls F r) (b * calls F r) :=
  have k := Nat.mul_le_mul hb (Y.nv_le hr)
  have l := Y.lawful U
  ⟨l.plain, fun _ _ => lawCalls_mono (l.prove _ _) (Nat.mul_le_mul hb (Nat.add_le_add_right (Y.nv_le hr) _)),
    fun _ _ => lawCalls_mono (l.verify _ _) k, fun _ _ => lawCalls_mono (l.simulate _ _) k⟩
include p f
theorem Layout.sound' (rd : U.Reads) : Sound (Y.system U) (Core.beside (cipher F) (.random Pt.law))
    fun q d h => 3 * Core.work q d (h + 2 * (b * calls F r : ℕ)) / 2 ^ 128 := fun G RG E a B q d h tab cnt => by
  refine (Y.sound U p.toSized f rd G RG E a B q d h tab cnt).trans ?_
  have k := Nat.mul_le_mul hb (Y.nv_le hr)
  have k' : Y.nv' ≤ b * calls F r := (Nat.le_mul_of_pos_left _ (by omega)).trans k
  have : Core.work q d (h + ((Y.b + 2) * Y.nv' : ℕ) + Y.nv') ≤ Core.work q d (h + 2 * (b * calls F r : ℕ)) :=
    Vole.work_le _ _ (by norm_cast; omega)
  dsimp only; gcongr
omit hr in
theorem Layout.hides' (nz : U.Nonzero) (hB : card K.B = 2 ^ 96) (hτ : F.G.τ ≤ 11) (hc : F.cap ≤ 128) (b' : b ≤ 512) :
    Hides (Y.system U) (Y.tester U) (Core.beside (cipher F) (.random Pt.law)) true
      fun q d h n => cipherErr F.faker.stuck (Core.work q d h) n := fun G RG E wit B q d h n st v pl => by
  have l : (F.tree.1.leaves ++ F.tree.2.leaves).length ≤ 2 ^ 15 := F.formed.1.length_le_card.trans ((card_leaves ..).trans_le p.leaves)
  have fin : Finite Y.form.Pts := @Finite.of_fintype _ Y.points
  refine (Y.hides U ⟨p.exact, f.graded p.toSized, fin, trivial, rfl⟩ ?_ nz 2 G RG E wit B q d h n st v pl).trans ?_
  · rw [p.seed]
    exact (Nat.mul_le_mul (show 2 + (Y.b + 2) ≤ 514 by omega) l).trans_lt (by norm_num)
  · have := bound_le Y.form n p.seed hB card_unit (show 2 * (F.cap + F.G.τ) + (Y.b + 2) * F.G.τ ≤ _ by
      have := Nat.mul_le_mul (hb.trans b') hτ; omega) ⟨Nat.le_add_left .., hb.trans b'⟩ l p.com rfl (Qrom.work_nonneg q d h)
    rw [show card (Unit × K.B) = 2 ^ 96 by rw [card_prod, card_unit, one_mul, hB]]
    exact_mod_cast this
end List
theorem cipherTrees : CipherTrees := fun F K Key Pub U Y S I _ C e rel J a r b p hB hτ hc hb hJ => by
  have fit (i) := ((J i).live F).fit e p.two
  obtain ⟨x, y, w⟩ := sharedJoins S _ _ I _ rel (fun i => (a i).part e) (cipher F)
  refine ⟨?_, ?_, w _ _ _ fun i => @Layout.lawful' _ _ _ _ _ _ _ _ _ _ _ (a i).fin (a i).ne _ _ _ _ (hJ i).1 (hJ i).2⟩
  · have := x _ fun i => @Layout.sound' _ _ _ _ _ _ _ _ _ _ _ (a i).fin (a i).ne _ (use F e (J i)) p (fit i) _ _ (hJ i).1 (hJ i).2
      (((J i).live F).use_reads _ _)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; exact this
  · have := y true (b * calls F r) _ fun i =>
      have s := @Layout.shares _ _ _ _ _ _ _ _ _ _ _ (a i).fin (a i).ne _ (use F e (J i)) _ _ (hJ i).1 (hJ i).2
      ⟨⟨fun _ _ _ => rfl, s.1, s.2⟩, @Layout.hides' _ _ _ _ _ _ _ _ _ _ _ (a i).fin (a i).ne _ (use F e (J i)) p (fit i) _ (hJ i).1
        (((J i).live F).use_nonzero _ _ (·.2)) hB hτ hc hb⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul] at this ⊢; exact this
end Vrf.Transparency.Post
