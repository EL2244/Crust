import Ledger.TaggedReductions
import Ledger.CallsMatchNames
import Ledger.GameOverTerms
import Ledger.DatabaseDiscipline
import Ledger.FixedHashTheorem
/-! No pair is compared twice, so the counters count distinct pairs -/
namespace PrunedLedger
open Hide KeyedHops Classical
open scoped BigOperators
noncomputable def T1.once : T1 → List (T × T) → T1
  | .val x s k, C => .val x s fun v => (k v).once C
  | .neq x y k, C => if (x, y) ∈ C then k.once C else .neq x y (k.once ((x, y) :: C))
  | t, _ => t
variable {Z N : Nat} {H : Hash Nat} {b : Bool}
theorem Good.congr {V W W' C C'} (g : Good V W C) (w : W' ⊆ W) (c : C ⊆ C') : Good V W' C' := by
  have s : ∀ {x}, x ∈ V ++ W' → x ∈ V ++ W := fun m => List.mem_append.2 ((List.mem_append.1 m).imp_right (w ·))
  refine ⟨fun x t a m => g.order x t a (s m), fun x j m => g.clear x j (s m), fun x m h => g.shown x m (w h),
    fun x x' t a a' k m m' s1 s2 k1 k2 l1 l2 => (g.apart x x' t a a' k (s m) (s m') s1 s2 k1 k2 l1 l2).imp_right
      (.imp_right fun ⟨i, u, u', p, q, r⟩ => ⟨i, u, u', p, q, r.imp_right fun ⟨p, q, r⟩ => ⟨p, q, r.imp (c ·) (c ·)⟩⟩),
    fun x m => g.tags x (s m)⟩
theorem once_disc (t : T1) : ∀ V W W' C C', t.Disc V W C → W' ⊆ W → C ⊆ C' → (t.once C').Disc V W' C' := by
  induction t with
  | val x s k ih => exact fun V W W' C C' h w c => ⟨h.1, h.2.1, h.2.2.1.congr w c, fun v m => ih v _ _ _ _ _ (h.2.2.2 v m) w c⟩
  | neq x y k ih =>
    intro V W W' C C' h w c; simp only [T1.once]; split
    · exact ih _ _ _ _ _ h.2.2 (fun _ m => .tail _ (.tail _ (w m))) (List.cons_subset.2 ⟨‹_›, c⟩)
    · have w' := List.cons_subset_cons x (List.cons_subset_cons y w)
      exact ⟨h.1, h.2.1.congr w' c, ih _ _ _ _ _ h.2.2 w' (List.cons_subset_cons _ c)⟩
  | _ => intros; trivial
def Met (Z : Nat) (X : List T) (C : List (T × T)) : Prop := Fits Z X ∧ ∀ p ∈ C, subss [p.1, p.2] ⊆ X
theorem Met.ext {X C l} (m : Met Z X C) (f : Fits Z (meet X l)) : Met Z (meet X l) C :=
  ⟨f, fun p h => List.Subset.trans (m.2 p h) (meet_pre l).subset⟩
theorem meet_eq {X l : List T} (h : l ⊆ X) : meet X l = X := by
  rw [meet, List.filter_eq_nil_iff.2 fun a m => by simpa using h m]; simp
theorem once_same (t : T1) : ∀ X C, Met Z X C → let g := t.named Z X; let g' := (t.once C).named Z X
    g'.wt N (good b) = g.wt N (good b) ∧ g'.stops N = g.stops N ∧ (∀ d, g.Drawn H d → g'.Drawn H d) ∧
    ∀ ρ, (∀ p ∈ C, (ann Z X p.1).ev H keyPos [] ρ ≠ (ann Z X p.2).ev H keyPos [] ρ) →
      (g.pg b).run H keyPos [] ρ → (g'.pg b).run H keyPos [] ρ := by
  have ex : ∀ {X C l ρ}, Met Z X C → (∀ p ∈ C, (ann Z X p.1).ev H keyPos [] ρ ≠ (ann Z X p.2).ev H keyPos [] ρ) →
      ∀ p ∈ C, (ann Z (meet X l) p.1).ev H keyPos [] ρ ≠ (ann Z (meet X l) p.2).ev H keyPos [] ρ := fun m h p q => by
    rw [ann_ext (meet_pre _) _ (List.Subset.trans (subss_mem (by simp)) (m.2 p q)),
      ann_ext (meet_pre _) _ (List.Subset.trans (subss_mem (by simp)) (m.2 p q))]; exact h p q
  induction t with
  | val x s k ih =>
    intro X C m; simp only [T1.once, T1.named]; split; swap; simp
    have ih := fun v => ih v _ C (m.ext ‹_›)
    refine ⟨by simp only [G1.wt, fun v => (ih v).1], by simp only [G1.stops, fun v => (ih v).2.1],
      fun d h v => (ih v).2.2.1 _ (h v), fun ρ h => ?_⟩
    simp only [G1.pg, Pg.run]; split
    exacts [id, (ih _).2.2.2 ρ (ex m h)]
  | neq x y k ih =>
    intro X C m; simp only [T1.once]; split
    · rename_i c
      have ih := ih X C m
      simp only [T1.named, meet_eq (m.2 _ c), if_pos m.1]
      exact ⟨ih.1, ih.2.1, ih.2.2.1, fun ρ h => by simpa [G1.pg, Pg.run, h _ c] using ih.2.2.2 ρ h⟩
    · simp only [T1.named]; split; swap; simp
      have ih := ih _ ((x, y) :: C) ⟨‹_›, List.forall_mem_cons.2 ⟨meet_sub _, (m.ext ‹_›).2⟩⟩
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun ρ h => ?_⟩
      simp only [G1.pg, Pg.run, Bool.or_eq_true, decide_eq_true_eq]
      exact fun r => (Classical.em _).imp_right fun n =>
        ih.2.2.2 ρ (List.forall_mem_cons.2 ⟨n, ex m h⟩) (r.resolve_left n)
  | _ => intro X C m; simp [T1.once]
variable {P : Params} {S : Scheme Nat} {U : Nat}
theorem met0 : Met Z [] [] := ⟨⟨Nat.zero_le _, nofun⟩, nofun⟩
end PrunedLedger
