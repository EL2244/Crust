import Ledger.CallsMatchNames
/-! The reductions ask only the tags of the table -/
namespace PrunedLedger
open Hide KeyedHops Classical
def _root_.KeyedHops.Dist.Only {X} (p : X → Prop) : KeyedHops.Dist X → Prop
  | .ret _ => True | .ask x k => p x ∧ ∀ v, (k v).Only p
def T1.Tagged : T1 → Prop
  | .val x s k => PrunedLedger.Tagged x ∧ ∀ v ∉ s, (k v).Tagged
  | .neq x y k => PrunedLedger.Tagged x ∧ PrunedLedger.Tagged y ∧ k.Tagged | _ => True
theorem T1.Disc.tagged : ∀ {t : T1} {V W C}, t.Disc V W C → t.Tagged
  | .val .., _, _, _, h => ⟨h.2.2.1.tags _ (.head _), fun v m => (h.2.2.2 v m).tagged⟩
  | .neq .., _, _, _, h => ⟨h.2.1.tags _ (by simp), h.2.1.tags _ (by simp), h.2.2.tagged⟩
  | .ret _, _, _, _, _ | .pre _, _, _, _, _ | .stop, _, _, _, _ => trivial
variable {Z : Nat} {X : List T} {K : Nm Z} {S : List (Nm Z)} {H : Hash Nat} {b : Bool} {g : Nat → Bool} {ρ : Nm Z → Nat}
set_option quotPrecheck false in
local notation "On" q:max => KeyedHops.Dist.Only (fun x : Tag × List Nat => x.1 ∈ tagsOf K.1) (Qt.dist g ρ q)
theorem qs_on : ∀ (l : List T), (∀ x ∈ l, ∀ f : Nat → Qt _ _, (∀ v, On (f v)) → On ((ann Z X x).q H keyPos S K f)) →
    ∀ f : List Nat → Qt _ _, (∀ v, On (f v)) → On (KT.qs H keyPos S K (l.map (ann Z X)) f)
  | [], _, _, h => h _
  | x :: l, a, _, h => a x (.head _) _ fun _ => qs_on l (fun y m => a y (.tail _ m)) _ fun _ => h _
theorem q_on (p : 1 ≤ (K.1 : Nat)) : ∀ x, Tagged x → ∀ f : Nat → Qt _ _, (∀ v, On (f v)) → On ((ann Z X x).q H keyPos S K f) :=
  tind (fun _ _ _ h => h _) (fun _ _ _ h => h _) fun t a ih o f h => by
  have ih := fun x m => ih x m fun t' a' k s => o t' a' k (s.trans (.one m))
  cases e : keyOf (.h t a) with
  | none => rw [ann_plain e]; exact qs_on a ih _ fun _ => h _
  | some k =>
    have ih' := fun x (m : x ∈ a.eraseIdx (keyPos t)) => ih x (List.mem_of_mem_eraseIdx m)
    rw [ann_key e, KT.q]; split_ifs with _ n
    · exact h _
    · have kd : kindT k = K.1 := by rw [(ann_name n).1, nm_kind]
      exact qs_on _ ih' _ fun _ => ⟨kd ▸ o t a k (.refl _) e (by omega), h⟩
    · exact ih k (key_mem e) _ fun _ => qs_on _ ih' _ fun _ => h _
theorem pg_on (p : 1 ≤ (K.1 : Nat)) (t : T1) : ∀ X, t.Tagged → On (((t.named Z X).pg b).q H keyPos S K) := by
  induction t with
  | val x s k ih =>
    intro X h; simp only [T1.named]; split; swap; trivial
    exact q_on p x h.1 _ fun v => by simp only []; split; exacts [trivial, ih v _ (h.2 v ‹_›)]
  | neq x y k ih =>
    intro X h; simp only [T1.named]; split; swap; trivial
    have ts : ∀ X v, On (.test v (((k.named Z X).pg b).q H keyPos S K)) := fun X v => by
      simp only [Qt.dist]; split; exacts [trivial, ih _ h.2.2]
    simp only [G1.pg, Pg.q]; split_ifs
    exacts [q_on p y h.2.1 _ (ts _), q_on p x h.1 _ (ts _), q_on p x h.1 _ fun _ => q_on p y h.2.1 _ fun _ => by
      split; exacts [trivial, ih _ h.2.2]]
  | _ => intros; trivial
theorem red_only (tn : K :: S <:+ keyList Z) {t : T1} (h : t.Tagged) (ρ) :
    (((t.named Z []).pg b).red H keyPos S K ρ (vacant K.1)).Only (·.1 ∈ tagsOf K.1) :=
  ⟨by obtain ⟨-, a, b, -⟩ := turn tn; revert a b; generalize K.1 = j; revert j; decide,
    fun _ => pg_on (turn tn).2.1 t _ h⟩
end PrunedLedger
