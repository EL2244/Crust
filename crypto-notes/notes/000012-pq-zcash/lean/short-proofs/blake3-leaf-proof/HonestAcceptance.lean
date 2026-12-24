import MainShapeInstance
/-! The premise of shape_sound_zk can be met: at the main shape, with its grinding, some commitment leads to an
accepted transcript with no bad challenge, and the zero commitment does not. -/
open Finset Classical LeafProofGame
namespace CorrAgreeCount

theorem true_statement : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2)
    (w : ∀ v : Lv, Fin v.t × Fin (2 ^ v.d) → F) (K : Subfield F) (x : F) (bits : _) (node : _) (rt : _) (pos : _),
    let R : Rel F (Idx (11 + 8 - ksum [level0, level1]) ([level1].map (·.k))) level0.k := blockRel x bits node rt pos
    let g := iopZK (sched 11 512 w [level0, level1]) ([level1].map (·.k)) R
    (Fintype.card F = q ∧ Nat.card K = 2 ^ 64 ∧ x ∈ K) ∧ (∀ u ∈ [level0, level1], Function.Injective (w u)) ∧
    R.Good ∧ Sized R 11 ∧
    (∀ a ∈ K, ∑ i, R.bits a i * R.β i = a) ∧ (∀ x, w level0 x ∈ K) ∧
    ∀ pad pad8, (∃ u uG, (∀ i x, u i x ∈ K) ∧ AcceptNoBad (g pad pad8 u uG)) ∧
      ∀ uG, ¬ AcceptNoBad (g pad pad8 0 uG) := by
  obtain ⟨s, F, _, _, _, w, K, x, bits, node, rt, pos, ⟨hq, hc⟩, hw, hR, hS, hK, hwK, -, h⟩ := main_shape_instance
  refine ⟨F, inferInstance, inferInstance, inferInstance, w, K, x, bits, node, rt, pos, ⟨hq, hc⟩, hw, hR, hS, hK, hwK,
    fun pad pad8 => ⟨?_, fun uG a => ?_⟩⟩
  · obtain ⟨u, uG, hu, hv⟩ := (h pad pad8).1
    refine ⟨u, uG, hu, by_contra fun n => ?_⟩
    have := hv.trans (val_le_rounds (by positivity) _ 62 n
      (shape_sound_zk s hq w hw _ hR hS K hK hwK pad pad8 u uG hu).1
      (piop_rounds _ _ (9 + 1 + 6 + 1 + 6) _ _ _ true fun _ _ => folds_rounds _ _ _ _ fun _ _ =>
        ⟨Nat.succ_pos _, fun _ _ => tail_rounds _ _ _ _ _⟩))
    norm_num at this
  · obtain ⟨W, -, -, hV, -, h0⟩ := (shape_sound_zk s hq w hw _ hR hS K hK hwK pad pad8 0 uG fun _ _ => K.zero_mem).2 a
    have := hV.2.2.2 (false, false, false, ())
    rw [h0 _ rfl] at this
    exact zero_ne_one this

/-- All hypotheses of mca_soundness_zk, mca_soundness_plain and their certified forms at once, for blockRel at the
main shape. The zero table is not a valid witness. -/
theorem cert_hypotheses : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2)
    (w : ∀ v : Lv, Fin v.t × Fin (2 ^ v.d) → F) (K : Subfield F) (x : F) (bits : _) (node : _) (rt : _) (pos : _),
    let par := parOf 512 w [level0, level1]
    let R : Rel F (Idx 9 [4]) 6 := blockRel x bits node rt pos
    Fintype.card F = q ∧ Nat.card K = 2 ^ 64 ∧ ¬ R.Valid 0 ∧
    (∀ ks, ks <:+ [4] → Arith (par ks) (512 * 2 ^ ks.sum - 1) ∧ (par ks).Good (512 * 2 ^ ks.sum - 1)) ∧
    R.Good ∧ (∀ a ∈ K, ∑ i, R.bits a i * R.β i = a) ∧ (∀ x, (par [4]).w x ∈ K) ∧
    (∀ pad pad8, ∃ u uG, (∀ i x, u i x ∈ K) ∧ AcceptNoBad (iopZK (rs 9 512 par) [4] R pad pad8 u uG)) ∧
    ∃ u, (∀ i x, u i x ∈ K) ∧ AcceptNoBad (iop0 (rs 9 512 par) [4] R u) := by
  obtain ⟨F, _, _, _, w, K, x, bits, node, rt, pos, ⟨hq, hc, hx⟩, hw, hR, hS, hK, hwK, h⟩ := true_statement
  have s : ShapeOK 128 11 1 512 [level0, level1] := shape9
  have a := (shape_good s hq w hw _ hS).1
  refine ⟨F, inferInstance, inferInstance, inferInstance, w, K, x, bits, node, rt, pos, hq, hc,
    fun hV => zero_ne_one (hV.2.2.2 (false, false, false, ())), fun ks hk => ⟨a ks hk, (a ks hk).good⟩, hR, hK, hwK, fun pad pad8 => (h pad pad8).1, ?_⟩
  obtain ⟨u, uG, hu, acc⟩ := (h (fun _ _ => 0) fun _ => 0).1
  obtain ⟨W, G, ⟨S, -, hW⟩, hV, hWK, -⟩ := (shape_sound_zk s hq w hw _ hR hS K hK hwK _ _ u uG hu).2 acc
  have ne : ∀ (l : List Lv) ks, Nonempty (Fin (parOf 512 w l ks).t → Fin (parOf 512 w l ks).s) := fun l ks => by
    induction l with
    | nil => exact ⟨id⟩
    | cons v r ih => rw [parOf]; split_ifs; exacts [⟨fun _ => ⟨0, Nat.two_pow_pos _⟩⟩, ih]
  have hu' : ∀ i y, ((sched 11 512 w [level0, level1]).code [4]).enc (W i) y ∈ K := fun i y =>
    enc_mem _ K _ (hWK i) y fun p => ten_mem K 9 [4] _ (hwK y) p
  refine ⟨_, hu', by_contra fun n => ?_⟩
  have lo : (1 : ℝ) / 2 ^ 37 ≤ _ := iop0_complete (sched 11 512 w [level0, level1]) (ne _) _ _ hR W hV
    (fun r => (hW (.inl r)).1) fun r p => hK _ (hWK r p)
  have := lo.trans (val_le_rounds (by positivity) _ 59 n (shape_sound_plain s hq w hw _ hR hS K hK hwK _ hu').1
    (piop_rounds _ _ (9 + 1 + 6 + 6) _ _ _ false fun _ _ => folds_rounds _ _ _ _ fun _ _ => tail_rounds _ _ _ _ _))
  norm_num at this

#print axioms cert_hypotheses
#print axioms true_statement
end CorrAgreeCount
