import Vrf.Ring.Quantum.Proof.HonestBlinds
import Vrf.Ring.Quantum.Proof.HonestLifts
import Vrf.Select.Main
/-! # Part 4: a collision of the outer hash, and uniform strings with an opening -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
open scoped ENNReal
/-- Two points with one answer. -/
theorem collision {Z Y α : Type} [Fintype Z] [Fintype Y] [Nonempty Y] [Fintype (Z → Y)]
    (p : Prog (Z ⊕ Empty) (Two (fun _ => Y) fun _ => Unit) α) (pt : α → Z × Z) {q d h}
    (c : Counted (Sum.elim all all) (Sum.elim all fun _ => false) 1 q d h p) :
    mean (unif (Z → Y)) (fun H => mean (fixed (Math.join H fun _ => ()) p) fun a => ind ((pt a).1 ≠ (pt a).2 ∧ H (pt a).1 = H (pt a).2)) ≤
      .ofReal (Core.work q d (h + 1) ^ 2 / Fintype.card Y) := by
  let verify (a : α) : Prog (Z ⊕ Empty) (Two (fun _ => Y) fun _ => Unit) (Y × Y) :=
    .ask (.inl (pt a).1) fun y => .ask (.inl (pt a).2) fun y' => .ret (y, y')
  let P : Select.Places (fun _ : Z => Y) Y 2 := ⟨fun _ _ => True, fun _ _ y => y, fun _ _ => (Fintype.card Y : ℝ≥0∞)⁻¹⟩
  have run (H : Z → Y) : fixed (Math.join H fun _ => ()) (Select.checked p verify) =
      (fixed (Math.join H fun _ => ()) p).map fun a => (a, H (pt a).1, H (pt a).2) := Math.fixed_seq ..
  have := Select.tuplesAfter Z Empty Y α (Y × Y) (fun _ => Y) (fun _ => Unit) (fun _ => unif Y) .closed all all 2 P {y | y 0 = y 1} p verify
    (fun r => (pt r.1).1 ≠ (pt r.1).2 ∧ r.2.1 = r.2.2) (fun a => ![(pt a).1, (pt a).2]) q d h
    (fun _ _ _ => ⟨rfl, fun y => by rw [show (unif Y).map (fun y => y) = unif Y from PMF.map_id _, unif_apply]⟩)
    (stillTabled _ _ _ _ fun _ _ _ => ⟨(), rfl⟩) c fun H _ y hy t => by
      rw [Env.closed, Env.law_fixed, Select.given, fixed_via (f := Math.join H fun _ => ()) (by rintro (z | z); exacts [rfl, z.elim]), run] at hy
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      refine ⟨fun i j e => ?_, fun _ => trivial, t.2⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact (t.1 e).elim | exact (t.1 e.symm).elim
  rw [Select.passes, ← mean_ind_true, Env.closed, (drawn_random (A := Z)).mean_beside (drawn_fixed _)] at this
  simp only [mean_pure, Math.fixed_map, mean_map, id, run] at this
  have pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine this.trans ?_
  rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, div_eq_mul_inv]
  refine mul_le_mul_right ?_ _
  have := fresh_hit (S := (∅ : Set (Fin 2))) (e := 0) id (fun _ => Classical.arbitrary Y) (fun g => {g 1}) 1 (by simp) (by simp)
  simp only [merge_empty, Nat.cast_one, one_div] at this
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
  rw [unif_apply]; simp [P, ENNReal.inv_pow]

variable {W : Ideal.World} {K X M V Y α τ : Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed) [Fintype K] [Nonempty K]
  (P : Fake S U τ) (ω : W.Ω) (t₀ : τ) [Fintype X] [Fintype V] [Nonempty V]
/-- The members, with all but the outer hash built in. -/
def onOuter (f : Fin U × Option X → V) : S.Back U Y (Two (fun _ : X × V => Y) fun _ : Empty => Unit) where
  σ := τ
  start := pure t₀
  oracle u
    | .inl c => pure (Math.join (W.g ω) (P.ask u) c)
    | .inr a => call (R := Two (fun _ : X × V => Y) fun _ : Empty => Unit) (.inl a)
  value _ e := pure (f e)
  prove i s p u := sample (P.sim i s p u)
theorem outer_collision [Fintype Y] [Nonempty Y] (f) (p : Prog _ (L.Reply (Y := Y) (U := U)) α) (pt : α → (X × V) × X × V) {q d h n}
    (hq : Counted Sum.isLeft onOut 1 q d h p) (hn : Law.Calls (!·.isLeft) p n) :
    mean (unif (X × V → Y)) (fun H => mean (lawWith (plain L P ω f H) p ([], [], t₀)) fun r =>
      ind ((pt r.1).1 ≠ (pt r.1).2 ∧ H (pt r.1).1 = H (pt r.1).2)) ≤ .ofReal (Core.work q d (h + n + 1) ^ 2 / Fintype.card Y) := by
  have c := (Pays.free (B := onOuter (Y := Y) P ω t₀ f) (o' := Sum.elim all fun _ => false) L trivial (fun _ _ => trivial) (v₀ := 0) (fun _ _ => trivial)
    (v := 0) (fun _ _ _ => trivial) (fun _ _ => Hop.calls_one _) (c := 0) fun _ _ _ _ => Hop.calls_sample _).counted (a' := Sum.elim all all)
    (A := fun _ => p) (k := 1) (w := 1) ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 p hq)
    (by rintro u (c | a); exacts [trivial, reads_call rfl le_rfl]) (fun _ => hn) fun x => by split <;> simp
  have := collision _ pt (c.mono le_rfl le_rfl le_rfl (h' := h + n) (by omega))
  push_cast at this
  refine le_trans (mean_mono _ fun H _ => le_of_eq ?_) this
  have b : Backs L P ω (onOuter P ω t₀ f) (steady (Math.join H fun _ => ())) (·, ()) f H :=
    ⟨by rintro t (c | a); exacts [rfl, lawWith_call ..], fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  rw [fixed_still, mean_map]
  exact (b.law (fun _ => p) t₀ fun a => ind ((pt a.1).1 ≠ (pt a.1).2 ∧ H (pt a.1).1 = H (pt a.1).2)).symm
/-- The values with an opening, and those of the other members. -/
def rare (e : Fin U × X) (g : Fin U × X → V) : Set V := (Set.range fun k => (S.F k (some e.2)).val ω) ∪ others e g
omit [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] in
theorem range_card (a) : (Set.range fun k => (S.F k a).val ω).encard ≤ Fintype.card K := by
  rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
theorem rare_value (pk) (H : X × V → Y) (p : Prog _ (L.Reply (Y := Y) (U := U)) α) (pt : α → Fin U × X) {n} (hn : Law.Calls (!·.isLeft) p n) :
    mean (unif (Fin U × X → V)) (fun f => mean (lawWith (model L P ω pk f (fun e => H (e.2, f e)) fun _ => H) p ([], [], t₀)) fun r =>
      ind (f (pt r.1) ∈ rare (S := S) ω (pt r.1) f)) ≤ (n + 1) * ((Fintype.card K + U : ℕ) / Fintype.card V) := by
  have hk (e : Fin U × X) (g) : (rare (S := S) ω e g).encard ≤ (Fintype.card K + U : ℕ) :=
    (Set.encard_union_le ..).trans (by push_cast; exact add_le_add (range_card ω _) (others_card e g))
  have hT (e : Fin U × X) (g g') (h : ∀ j, j ≠ e → g j = g' j) : rare (S := S) ω e g = rare (S := S) ω e g' := by
    rw [rare, rare, others_congr e g g' h]
  let h (f : Fin U × X → V) := model L P ω pk f (fun e => H (e.2, f e)) fun _ => H
  let seen (s : Mid U X τ) := {e | e ∈ s.1 ∨ e ∈ s.2.1}
  let reads (c : L.Call' Y U) (s : Mid U X τ) := {e | e ∈ asked L c s ∨ e ∈ shown L pk c s}
  have sub (c s) : seen s ⊆ reads c s := fun e => Or.imp (sub_asked c s ·) (sub_shown pk c s ·)
  have loc (t t' c s) (e : ∀ e ∈ reads c s, t e = t' e) : h t c s = h t' c s :=
    model_congr pk c s (fun _ _ => rfl) (fun a ha => by rw [e a (.inl ha)]) fun a ha => e a (.inr ha)
  have next (t c s) : ∀ r ∈ (h t c s).support, seen r.2 = reads c s := fun r hr => by
    simp only [seen, reads, (model_next pk c s r hr).1, (model_next pk c s r hr).2]
  have s₀ : seen ([], [], t₀) = ∅ := by simp [seen]
  have a := ever_hidden h seen reads sub loc next (Meets L (rare (S := S) ω)) (!·.isLeft) _
    (fun t c s => meets_rare hk hT _ t c s fun _ h => h) p n ([], [], t₀) (fun _ => Classical.arbitrary V) hn
  have b := end_hidden h seen reads sub loc next (fun f (r : α × Mid U X τ) => ind (pt r.1 ∉ seen r.2 ∧ f (pt r.1) ∈ rare (S := S) ω (pt r.1) f))
    ((Fintype.card K + U : ℕ) / Fintype.card V) (fun t r => by
      by_cases e : pt r.1 ∈ seen r.2
      · simp [e, ind]
      · exact (mean_ind_mono _ fun _ _ => And.right).trans (fresh_hit e t _ _ (hk _) fun g v => hT _ _ _ fun j n => by simp [n]))
    p ([], [], t₀) fun _ => Classical.arbitrary V
  simp only [s₀, merge_empty] at a b
  refine le_trans (mean_mono _ fun f _ => inv_until (Inv := Clear (rare (S := S) ω) f) (clear_next pk) p (fun _ => ind_le_one _)
    (fun r i => ind_mono fun m => ⟨fun e => i _ e m, m⟩) _ (by simp [Clear])) ((mean_add ..).trans_le ((add_le_add b a).trans_eq (by ring)))
omit [Nonempty K] in
theorem rare_key : mean (unif (Fin U × Option X → V)) (fun f => ind (∃ i k, (S.F k none).val ω = f (i, none))) ≤
    .ofReal (U * Fintype.card K / Fintype.card V) :=
  calc _ ≤ ∑ i : Fin U, mean (unif (Fin U × Option X → V)) fun f => ind (f (i, none) ∈ Set.range fun k => (S.F k none).val ω) :=
        (mean_ind_mono _ fun f _ ⟨i, k, e⟩ => ⟨i, Finset.mem_univ i, k, e⟩).trans (mean_ind_exists_le Finset.univ _ _)
    _ ≤ ∑ _i : Fin U, (Fintype.card K : ℝ≥0∞) / Fintype.card V := Finset.sum_le_sum fun i _ => by
        simpa only [merge_empty] using fresh_hit (S := ∅) (e := (i, (none : Option X))) id (fun _ => Classical.arbitrary V)
          (fun _ => Set.range fun k => (S.F k none).val ω) _ (fun _ => range_card ω _) fun _ _ => rfl
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_mul (by positivity)]
        simp [mul_div_assoc]
end Vrf.Ring.QHonest
