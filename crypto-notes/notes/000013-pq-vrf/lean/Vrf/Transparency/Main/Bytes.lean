import Vrf.Transparency.Proof.BytesText
import Vrf.Transparency.Proof.BytesKeys
import Vrf.Transparency.Proof.BytesBuilds
import Vrf.Transparency.Proof.Bytes.Hide.Top
import Vrf.Transparency.Proof.Bytes.Back.Complete
import Vrf.Transparency.Main.AsconSystem
import Vrf.Transparency.Proof.Histories.Published
/-! # The proof system on the hashes of ref.py and of the crate -/
namespace Vrf.Transparency.Bytes
theorem separates : Separates := text_injective
theorem keys_exact : KeysExact := keysExact
theorem builds (long : Bool) : Builds long := Gates.builds_ok long
theorem theorem1 : Extracts := extracts keys_exact
theorem counts : Lawful := lawful
theorem isCrate : Crate := crate
theorem same : SameMeans := sameMeans
theorem conceals : Hides := hides keys_exact
theorem complete : Complete := Back.complete keys_exact
theorem givesUp : GivesUp := Back.givesUp
theorem keeps (cap h long D t c) : Nizk.Laws.Keeps (system (cap := cap) h D t c) (law cap)
    ((system h D t c).comap (sizeHom long) id fun _ w => (Nizk.pick long w).getD (0, 0)) (law cap) :=
  (Nizk.moves _ _ _ _ _ _ _ _ _).1 _ _ _ _ _ _ _ fun _ _ _ => congrArg (Option.getD · _) (dif_pos rfl)
theorem theorem2 : Theorem2 := by
  intro X cap h long N _ D t c q n cut L Γ W A hc ht hn cu hf
  have k := keeps cap h long D t c
  obtain ⟨stray, fr⟩ := fresh_alternating X _ _ (Word 127) Math.F320 _ (Nets.E (long := long)) (law cap)
  have := privacy _ X _ _ _ _ _ _ _ _ _ N L Γ id cut (.random Alternating.keyLaw) (fun _ => Common.unif Math.F320) _ _ _ _ _ _ _ q n A id
    (k.1 _ _ _ _ (counts cap h D t c).2) (k.2.2.1 _ (conceals cap h D t c hc ht hn)) (fun _ => rfl) cu stray hf
  erw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg abs (fr _ _).1] at this
  rw [max_eq_left (Nat.le_add_left ..), key_share] at this
  refine this.trans_eq ?_
  have : ((q + n * (c + most D) : ℕ) : ℝ) + 2 * n * most D = q + n * c + 3 * n * most D := by push_cast; ring
  rw [this]; rfl
theorem published : Agreement.Published.Agree := Agreement.Published.agree_proof
theorem audit : Audit := by
  intro G A N R H cap h long D t c q p T L Γ W M ε hc hD
  have law := (keeps cap h long D t c).1 _ _ _ _ (counts cap h D t c).2
  have x := (keeps cap h long D t c).2.2.2.2.2 _ (theorem1 cap h D t c hc hD)
  have e : ∀ {a : ℝ}, a ≤ 3 * (q + ((0 : ℕ) + p) * most D) / 2 ^ 128 + 7 * (q + ((0 : ℕ) + p) * most D) ^ 2 / 2 ^ 256 → a ≤ ε := fun a => by
    simpa only [Nat.cast_zero, zero_add] using a
  refine ⟨fun B a b => ?_, fun B h a b => ?_⟩
  · obtain ⟨u, v⟩ := (published _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L T Γ W).1 B
    exact (u law.start).trans (add_le_add_left (e (x _ _ _ H _ q 0 p (v q p a b).1)) _)
  · obtain ⟨u, v⟩ := (published _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L T Γ W).2 B
    exact (u (Agreement.one_to_one.1 _ _ _ _) h law.start).trans (add_le_add_left (e (x _ _ _ H _ q 0 p (v q p a b).1)) _)
end Vrf.Transparency.Bytes
