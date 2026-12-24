import RecursiveGate.Interface
import WideChildText.SubCubeFolds
/-! What the three claims of a child say, for every shape and cube of the registry. -/
open Finset
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider
theorem len_Rn {α} (n) (f : ℕ → α) : (Rn n f).length = n := by simp [Rn]
theorem Rn_add {α} (m n) (f : ℕ → α) : Rn (m + n) f = Rn m f ++ Rn n fun i => f (m + i) := by simp [Rn, List.range_add]
theorem rp_len (G s) : ∀ l n a, chain s l n → (rp G s l a).length = n.m
  | [], _, _, h => by simp only [rp, cns, List.length_append, len_Rn, h.2.2]; omega
  | _ :: l, _, _, h => by simp only [rp, cns, List.length_append, len_Rn, h.2.2.1, rp_len G s l _ _ h.2.2.2.2]
theorem ru_len (G o) : ∀ l n a, chainU l n → (ru G o l n a).length = n.m
  | [], _, _, _ => len_Rn ..
  | _ :: l, _, _, h => by simp only [ru, cnf, List.length_append, len_Rn, h.2.2.1, ru_len G o l _ _ h.2.2.2.2]
theorem pt_len (G) {S} (k : Sx.Ok S) : let p := pt G S; let n := (Sx.s S).nb; p.xz.length = n + 8 ∧ p.rl.length = 8 ∧ p.rw.length = n + 8 ∧ (S.isRight → p.gp.length = n - 11 + 15 ∧ n - 10 = n - 11 + 1) := by
  obtain ⟨e, ⟨s, rfl, h⟩ | ⟨w, rfl, h⟩⟩ | ⟨w, e, h, r⟩ := k.cases <;> rw [pt, e]
  · have := h.2.2.2.1; simp [ptP, Sx.s, rp, cns, len_Rn]; omega
  · have := h.2.2.1; have := h.2.2.2.1; simp [ptP, Sx.s, cns, len_Rn, rp_len _ _ _ _ _ h.2.1]; omega
  · have a := h.2.1; have b := h.2.2; rw [← (Sx.un_s e).1, r]; split at b <;> simp [ptU, cns, cnf, len_Rn, ru_len _ _ _ _ _ h.1, *] <;> omega
theorem Rg.claims {R : Rg} (o : R.Ok) {i p} {y : Nm} (a : i ∈ R.ids) (b : p ∈ R.kids i) (c : y.id ∈ p)
    (h : ∀ j < 3, [dE (y.m.drop 10) (R.np y.id), dE y.v1 0, dE y.v2 0].getD j 0 = ip (R.np i) (R.wt i y j) (Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C))) : R.Dec y.id y.m ∧ R.Tru y := by
  obtain ⟨⟨-, -, n, -⟩, -, -, -, k⟩ := o.2.2 i a; obtain ⟨k, k1, k2, k3, k4⟩ := k p b _ c; obtain ⟨⟨z, -⟩, s, t, -⟩ := o.2.2 _ k
  obtain ⟨l1, l2, l3, l4⟩ := pt_len y.G s; change _ = (R.s y.id).nb + 8 at l1 l3
  refine ⟨(h 0 (by omega)).trans ((sub_ip (by simp only [len_Rn, true_and]; omega)).trans ?_), (h 1 (by omega)).trans ?_, (h 2 (by omega)).trans ((w2G_ip (by simpa using k1) _ (by simp; omega) (by omega)).trans ?_)⟩
  · rw [Rg.np, Rn_add (_ + 8), Rn_add (_ + R.nb _) 8, Rn_add (R.nb _ + 2)]; simp only [len_Rn, List.append_assoc, zero_add]
  · unfold Rg.wt Rg.np; simp only [one_ne_zero, if_true, if_false]; split
    · next e => erw [(l4 e).2]; exact w1W_ip (by omega) (fun q u r v => by
        obtain ⟨w, e⟩ := Sum.isRight_iff.1 e; rw [Mt_wide o.2.1 u v _ w (fun _ _ _ => []) []]; simp only [Rg.kl, e, Sum.elim_inr]) _ (l4 e).1 l2 _
    · next e => exact Fr.w1_ip (N := R.fr y.id) (by omega) (fun q u => by obtain ⟨w, e⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 e); rw [Mt_blk w q u]; simp only [Rg.kl, e, Sum.elim_inl]) _ _ l2 _
  · exact congrArg _ (funext fun _ => sum_congr rfl fun q m => by rw [Mt_id z (mem_range.1 m), (hG t).1])
#print axioms Rg.claims
end RecursiveGate
