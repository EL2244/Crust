import Vrf.Qrom.Statement.Checked
import Vrf.Qrom.Proof.Hide.Core
import Quantum.Puncture.Proof.Top
/-! # The prober on a tree: counts, and the weight of queries on which two hosts differ -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Common Quantum Quantum.Reset Quantum.Puncture Matrix
open Quantum.Textbook (M M_measure measure measure_keeps)
open scoped ENNReal
variable {Q G α β γ σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (c : Q → Bool)

theorem caps_probe {t : Tree S Q R α} {c' ok ok' q d n} (ht : t.Caps c' ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s i) : (probe h c t s i).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s i
  | ask x k ih =>
    rw [probe]; split_ifs
    exacts [trivial, caps_after_none fun r => ih r.1 (ht.2 r.1) r.2 _]
  | act m op k ih => exact ⟨ht.1, fun j => ih j (ht.2 j) s i⟩
  | layer l f k ih =>
    rw [probe]; cases l.toList[i]?
    exacts [⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s _⟩, ⟨measure_keeps, fun _ => trivial⟩]
theorem calls_probe {mark : G → Bool} (t : Tree S Q R α) (s i) {N} (u : Law.Calls mark (t.skel.serve h s) N) :
    Law.Calls mark (probe h c t s i).skel N := by
  induction t generalizing s N i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s i (u b hb)
  | ask x k ih =>
    rw [probe]; split_ifs
    · trivial
    · rw [skel_after]; exact Law.calls_bind.2 ((Law.calls_bind.1 u).imp fun r _ u => ih r.1 r.2 _ u)
  | act m op k ih => exact fun o ho => ih o s i (u o ho)
  | layer l f k ih =>
    rw [probe]; cases l.toList[i]?
    exacts [ih s _ u, fun _ _ => trivial]
/-- With no layer there is no slot. -/
theorem caps_flat {t : Tree S Q R α} {ok q n} (ht : t.Caps c ok q 0 n) : t.Caps c ok 0 0 n := by
  induction t generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun j => ih j (ht.2 j)⟩
  | layer l f k ih => exact absurd ht.2.2.1 (by simp)

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
/-- The host with what lies below it, and the values of routines there. -/
def joined (x : Q) (u : σ × ε) : PMF (R x × σ × ε) := (lawWith E (h x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
def valued (u : σ × ε) (f : Prog Q R S.V) : S.V := val u.2 (Prod.fst <$> f.serve h u.1)
theorem form_after (p : Prog G RG γ) (k : γ → Tree S G RG β) (φ ψ e) :
    (after p k).form E val φ ψ e = ∑' r, lawWith E p e r * (k r.1).form E val φ ψ r.2 := by
  induction p generalizing e with
  | ret b => exact (tsum_pure_mul' (b, e) fun r => (k r.1).form E val φ ψ r.2).symm
  | draw p f ih => rw [after_draw, Tree.form, lawWith, tsum_bind_mul']; exact tsum_congr fun b => by rw [ih]
  | ask x f ih =>
    rw [lawWith, tsum_bind_mul']
    exact tsum_congr fun r => congrArg (E x e r * ·) (ih r.1 r.2)
theorem form_joined (fin : α → σ → Prog G RG β) (φ : β → ℝ≥0∞) (t : Tree S Q R α) (ψ s e) :
    fm E val (t.serve h fin s) φ ψ e = t.form (joined h E) (valued h val)
      (fun y => avg (lawWith E (fin y.1 y.2.1) y.2.2) fun r => φ r.1) ψ (s, e) := by
  induction t generalizing ψ s e with
  | ret a => simp only [Tree.serve, fm_after, fm_ret, Tree.form, avg, ← mul_assoc, ENNReal.tsum_mul_right]; rfl
  | draw p k ih => simp only [Tree.serve, fm_draw, Tree.form, ih]
  | ask x k ih => simp only [Tree.serve, fm_after, Tree.form, ih, joined, tsum_map_mul]
  | act m op k ih => simp only [Tree.serve, fm_act, Tree.form, ih]
  | layer l f k ih => exact ih _ s e
theorem measured_at (z : S.Basis) : (Finset.univ.filter fun z' =>
    (Fintype.equivFin _ z').castSucc = (Fintype.equivFin _ z).castSucc).toList.head? = some z := by
  rw [show Finset.univ.filter _ = {z} by ext; simp, Finset.toList_singleton]; rfl
/-- The queries on which the hosts differ weigh at most what the probes find. -/
theorem weights_probe {bad : σ × ε → Q → Prop} {hit : σ × ε → Prog Q R S.V → Prop} {Φ : Option (Q × σ) × ε → ℝ≥0∞} {ok}
    (hb : ∀ u x, bad u x → c x ∧ 1 ≤ Φ (some (x, u.1), u.2))
    (hh : ∀ u f, ok f → hit u f → ∃ x k, f = .ask x k ∧ 1 ≤ Φ (some (x, u.1), u.2))
    {t : Tree S Q R α} {q d n N} (ht : t.Caps c ok q d n) (hN : q + n ≤ N) (ψ s e) :
    Stop.hits (joined h E) (valued h val) bad hit t ψ (s, e) + Stop.lost (joined h E) (valued h val) bad t ψ (s, e) ≤
      ∑ i ∈ Finset.range N, (probe h c t s i).form E val Φ ψ e := by
  induction t generalizing q d n N ψ s e with
  | ret a => simp [Stop.hits, Stop.lost]
  | draw p k ih =>
    simp only [Stop.hits, Stop.lost, probe, Tree.form, ← wsum_add, ← Textbook.wsum_sum]
    exact wsum_le fun y hy => ih y (ht y hy) hN ψ s e
  | ask x k ih =>
    have go {n N} (hk : ∀ r, (k r).Caps c ok q d n) (hN : q + n ≤ N) (b : ¬ bad (s, e) x) :
        Stop.hits (joined h E) (valued h val) bad hit (.ask x k) ψ (s, e) + Stop.lost (joined h E) (valued h val) bad (.ask x k) ψ (s, e) ≤
        ∑ i ∈ Finset.range N, (after (h x s) fun r => probe h c (k r.1) r.2 i).form E val Φ ψ e := by
      simp only [Stop.hits, Stop.lost, b, if_false, ← wsum_add, form_after, ← Textbook.wsum_sum, joined, tsum_map_mul]
      exact wsum_le fun y _ => ih _ (hk _) hN ψ _ _
    by_cases cx : c x
    · have one : 1 ≤ n := by simpa [cx] using ht.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
      rw [Finset.sum_range_succ']
      by_cases b : bad (s, e) x
      · simp only [Stop.hits, Stop.lost, b, if_true, zero_add, probe, cx, and_self, Tree.form]
        exact le_add_left (le_mul_of_one_le_left' (hb _ _ b).2)
      · refine le_add_right ((go (n := n - 1) (N := N) (fun r => by simpa [cx] using ht.2 r) (by omega) b).trans_eq ?_)
        simp [probe, cx]
    · refine (go (fun r => by simpa [cx] using ht.2 r) hN fun b => cx (hb _ _ b).1).trans_eq ?_
      simp [probe, cx]
  | act m op k ih =>
    simp only [Stop.hits, Stop.lost, probe, Tree.form, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o (ht.2 o) hN _ s e
  | layer l f k ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (show l.card ≤ N by have := ht.2.1; omega)
    rw [Finset.sum_range_add, Stop.hits, Stop.lost, add_assoc]
    refine add_le_add ?_ ((ih ht.2.2.2 (by have := ht.2.1; omega) _ s e).trans_eq (Finset.sum_congr rfl fun i _ => ?_))
    · rw [Textbook.part]
      have (i) (hi : i ∈ Finset.range l.card) : (probe h c (.layer l f k) s i).form E val Φ ψ e =
          ∑ z, (l.toList[i]?.elim 0 fun u => Φ (match f (z.1 u) with | .ask x _ => some (x, s) | _ => none, e)) * .ofReal (‖ψ z‖ ^ 2) := by
        rw [probe, List.getElem?_eq_getElem (by simpa using hi)]
        simp only [Option.elim, Tree.form]
        simp only [← M.eq_1, M_measure, Textbook.part, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (Fintype.equivFin S.Basis z).castSucc (fun n _ hn => by simp [Textbook.ind, hn.symm]) (by simp), measured_at]
        simp only [Textbook.ind, if_true, one_mul, Option.bind_some]
        cases f (z.1 _) <;> rfl
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_mul, Textbook.ind]
      refine mul_le_mul_left ?_ _
      split_ifs with hz
      · obtain ⟨u, hu, hz⟩ := hz
        obtain ⟨x, k', e', one⟩ := hh _ _ (ht.1 _) hz
        obtain ⟨i, hi, ei⟩ := List.getElem_of_mem (Finset.mem_toList.2 hu)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 (show i < l.card by simpa using hi)))
        rw [List.getElem?_eq_getElem hi, ei, Option.elim, e']; exact one
      · exact zero_le
    · rw [probe, List.getElem?_eq_none (by simp), Nat.add_sub_cancel_left]; rfl
end Vrf.Qrom.Normal
