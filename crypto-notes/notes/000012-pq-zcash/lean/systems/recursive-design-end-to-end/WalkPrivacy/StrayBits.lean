import WalkPrivacy.StrayFormTestDefs
import WalkPrivacy.StrayFormCore
namespace WalkPrivacy
open PrunedLedger
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
theorem narrow_sub {U} (P : Params) (s) (E : Env U ℕ) (h R cm Y) (a : narrow P s E h R cm Y) : stray P s E h R cm Y := by
  rcases a with ⟨a, b, v, m, c⟩ | ⟨a, r, m, b, c⟩
  · exact ⟨a, .inl ⟨b, v, List.mem_append_right _ m, .inl ⟨.inl c.1, c.2⟩⟩⟩
  · exact ⟨a, .inr ⟨r, m, b, fun d => c d.2⟩⟩
theorem stray_sub {U} (P : Params) (s) (E : Env U ℕ) (h R cm Y) (a : stray P s E h R cm Y) : wide P s E h R cm Y :=
  ⟨a.1, a.2.imp_left fun ⟨b, v, m, c⟩ => ⟨b, v, m, c.imp_left And.left⟩⟩
theorem silent {H D} (c : (0 :: D.dedup.map (Call.val H)).Nodup) : (finder H D).isSome ↔ False := by
  rw [List.nodup_cons] at c
  rw [iff_false, Option.not_isSome_iff_eq_none, finder_none]
  exact ⟨fun a m b m' e => List.inj_on_of_nodup_map c.2 (List.mem_dedup.2 m) (List.mem_dedup.2 m') e,
    fun a m e => c.1 (List.mem_map.2 ⟨a, List.mem_dedup.2 m, e⟩)⟩
instance eCounts {U} (P : Params) (R : Rec U) (B cm m) : Decidable (Counts P R B cm m) := by unfold Counts; infer_instance
instance eVCell (P : Params) (H x w) : Decidable (VCell P H x w) := by unfold VCell; infer_instance
instance eUnlike {U} (P : Params) (E h) (R : Rec U) (Y) : Decidable (Unlike P E h R Y) := by unfold Unlike; infer_instance
namespace StrayFormTests
open PrunedLedger.ToySizeRuns
theorem reach (E s) : ∀ l : List (Pair 2), (∀ x ∈ l.tails, ∀ m ∈ x.head?,
    Counts P (after E s x.tail).1 ⟨[], []⟩ (fun x => (x.tri E.H).cm E.H) m) → Reach P S s E (after E s l).1 (after E s l).2
  | [], _ => .init
  | m :: l, c => .step _ _ m (reach E s l fun x a => c x (.tail _ a)) (c (m :: l) (.head _) m rfl)
theorem reachH : ∀ s, Reach P S s (env H) (after (env H) s moves).1 (after (env H) s moves).2 := fun s =>
  reach _ s _ (by revert s; decide +kernel)
theorem reachConst : ∀ s, Reach P S s (env HConst) (after (env HConst) s moves).1 (after (env HConst) s moves).2 := fun s =>
  reach _ s _ (by revert s; decide +kernel)
def bits (E : Env 2 ℕ) (s : Bool) (W : WForm) : List Bool := let x := after E s moves
  [N1 P W.toForm, x.1.Admits ⟨[], []⟩ W.toForm, ∀ j < W.eff.c, VCell P E.H (W.inst P 0 j) (W.v j), W.WitS P E.H S,
    x.1.Foreign (fun x => (x.tri E.H).cm E.H) W.toForm, x.1.Released W.toForm, Unlike P (host E) x.2 x.1 W.toForm,
    (0 :: (calls P (host E) x.2 x.1 s W).dedup.map (Call.val E.H)).Nodup,
    ∃ a, ¬ NoForgery E.H S (signed P (host E) x.2 x.1) (E.K a).avk W]
theorem case_of {E s W} {b v sg fo re un cl fg : Bool} (r : Reach P S s E (after E s moves).1 (after E s moves).2)
    (h : bits E s W = [true, b, v, sg, fo, re, un, cl, fg]) (c : fo || un || re) (d : cl || (b && v && sg && fo && !fg)) :
    Case E s W b v sg (fo || un) (!cl) fg := by
  simp only [bits, List.cons.injEq, and_true] at h
  obtain ⟨n, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at n c d ⊢
  refine ⟨r, n, .rfl, .rfl, .rfl, ⟨fun a => a.2.elim (fun a => c.resolve_right a.1) .inr,
    fun a => a.elim (fun a => narrow_sub _ _ _ _ _ _ _ (.inl a)) fun a => ⟨fun e => ?_, .inr a⟩⟩,
    ⟨fun a b => (silent b).1 a, fun a => ?_⟩, .rfl⟩
  · have x := n.2.2.1; have y := n.1; rw [e] at x; exact absurd (y.trans x.ge) (by simp)
  · obtain ⟨⟨⟨⟨b, v⟩, g⟩, f⟩, u⟩ := d.resolve_left a
    exact (stray_form_core P_ok r n b (stray_sub _ _ _ _ _ _ _ (narrow_sub _ _ _ _ _ _ _ (.inl f))) ⟨v, g⟩).resolve_right u
theorem bitsH : ∀ s, let E := env H; let W := form E s 1 (own E) [] 0
    bits E s W = [true, true, true, true, true, false, false, true, true] ∧
    bits E s {W with sw := W.sw.map fun x => {x with sig := 0}} = [true, true, true, false, true, false, false, true, false] ∧
    bits E s (form E s 0 (fun _ => 3) [] 1) = [true, false, true, true, true, false, false, true, false] ∧
    bits E s {form E s 0 (own E) [] 1 with cms := 12} = [true, true, false, true, false, true, true, true, false] ∧
    bits E s (form E s 0 (own E) [[], [], [], []] 2) = [true, true, true, true, false, true, false, true, false] := by
  decide +kernel
theorem bitsConst : ∀ s, bits (env HConst) s (strange HConst) = [true, true, true, true, true, false, false, false, false] := by
  decide +kernel
end StrayFormTests
end WalkPrivacy
