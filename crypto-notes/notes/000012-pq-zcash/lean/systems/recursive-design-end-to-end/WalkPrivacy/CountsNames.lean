import WalkPrivacy.FixedAnswerRuns
import WalkPrivacy.WalletRecord
/-! No hidden stop in Counts: the names that Counts adds are valid, and the table cm holds the true commitments. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open PrunedLedger WalkPrivacy
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {R : Rec U}

theorem more_names (hP : P.Ok) {s E h} (r : Reach P S s E R h) (t m) : ∀ N ∈ R.more t m, (R.note t N).isSome := by
  have i := r.iv hP
  have k : ∀ x ∈ R.rels, ∀ fee, ∀ N ∈ R.makes t x.1 fee, (R.note t N).isSome := fun x a fee N b => by
    obtain ⟨e, u, -⟩ := i.rel x a
    have : x.1 < R.plans.length := i.len ▸ (List.getElem?_eq_some_iff.1 u).1
    rcases List.mem_cons.mp b with rfl | b
    · simpa [Rec.note] using this
    · obtain ⟨j, c, rfl⟩ := List.mem_map.mp b
      simpa [Rec.note, this] using c
  intro N b
  rcases List.mem_append.1 b with b | b <;> obtain ⟨x, a, b⟩ := List.mem_flatMap.1 b
  · exact k x a _ N b
  · obtain ⟨-, -, y, a, -, e⟩ := mem_pending.1 a
    exact k y a _ N (e ▸ b)

theorem table_true (H : Hash ℕ) (B m) :
    let cm := cmOf H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let cm' := fun x : Note ℕ => (x.tri H).cm H
    (Counts P R B cm m ↔ Counts P R B cm' m) ∧
      ∀ s E h, ∀ Y ∈ m.chains.flatten.flatten, stray P s E h R cm Y ↔ stray P s E h R cm' Y := by
  intro cm cm'
  have v : ∀ l x, x ∈ l → cmOf H l x = cm' x := fun l x => by
    induction l with
    | nil => nofun
    | cons a l ih =>
      intro m; unfold cmOf; split
      · subst x; rfl
      · exact ih ((List.mem_cons.1 m).resolve_left ‹_›)
  have k : ∀ t, ∀ N ∈ R.names t m, ∀ x, R.plain t N = some x → cm x = cm' x := fun t N a x e =>
    v _ x (List.mem_flatMap.2 ⟨t, by cases t <;> simp, List.mem_filterMap.2 ⟨N, a, e⟩⟩)
  have l : ∀ t, ∀ N ∈ R.names t m, R.leaf t cm N = R.leaf t cm' N ∧ R.cmOf t cm N = R.cmOf t cm' N := fun t N a => by
    refine ⟨funext fun b => ?_, ?_⟩ <;> simp only [Rec.leaf, Rec.cmOf] <;> split <;> first | rfl | rw [k t N a _ ‹_›]
  clear_value cm cm'
  have d : ∀ t, R.verdict P t cm m = R.verdict P t cm' m := fun t => by
    cases m with
    | credit x => simp only [Rec.verdict, Rec.accept, (l t _ (.head _)).1]
    | plan x =>
      simp only [Rec.verdict, List.map_congr_left fun y (a : y ∈ (x t).2.1.ins) => (l t _ (List.mem_map_of_mem a)).2]
    | release p ch ℓ fee =>
      refine decide_eq_decide.2 (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun y a => ?_)
      simp only [Rec.accept, (l t _ (List.mem_append_left _ (List.mem_map_of_mem a))).1]
    | _ => rfl
  refine ⟨and_congr_right fun _ => and_congr (by rw [d, d]) ?_, fun s E h Y a => and_congr_right fun _ =>
    or_congr_left (and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ => or_congr_left
      (and_congr_right fun _ => forall₃_congr fun t x b => ?_))⟩
  · cases m with
    | release p ch ℓ fee =>
      refine and_congr_right fun _ => and_congr (forall₃_congr fun t y a => ?_) (by rw [d])
      rw [(l t _ (List.mem_append_left _ (List.mem_map_of_mem a))).1]
    | _ => rfl
  · obtain ⟨N, b, e⟩ := List.mem_filterMap.1 b
    rw [k t N _ x e]
    cases m with
    | credit => exact .tail _ (List.mem_append_left _ b)
    | release => exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ b))
    | _ => cases a
end WalkPrivacy.WalkResults
