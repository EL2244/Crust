import Vrf.Symmetric.Written.Statement.Quantum
import Vrf.Symmetric.Written.Proof.Coded
import Vrf.Symmetric.Crate.Proof.Joined
/-! # The reduction that holds the private oracles -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Qrom Quantum Function
variable {I J Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs} {ν : (z : Z) → PMF (V z)} {a m : Q → Bool}
theorem filling_same {p : Prog (Q ⊕ Z) (Two R V) α} {k : _ → Tree S Q R α} {ψ} (l : List Z) (T : Side V)
    (h : ∀ T', Qrom.Ext T T' → (∀ z ∈ l, ∃ v, T' z = some v) → Same (low ν p T') ((k T').shadow ψ)) :
    Same (low ν p T) ((filling ν l T k).shadow ψ) := by
  induction l generalizing T with
  | nil => exact h T (fun _ _ => id) nofun
  | cons z l ih =>
    rw [filling]
    split
    · rename_i e
      refine (low_early z p e).trans (.draw _ fun v _ => ih _ fun T' x y => h T' (fun w c u => x w c ((update_of_ne ?_ ..).trans u)) ?_)
      · rintro rfl; rw [e] at u; cases u
      · exact List.forall_mem_cons.2 ⟨⟨v, x z v (update_self ..)⟩, y⟩
    · rename_i e
      obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e
      exact ih _ fun T' x y => h T' x (List.forall_mem_cons.2 ⟨⟨v, x z v e⟩, y⟩)
theorem filling_keeps {P : Tree S Q R α → Prop} (hP : ∀ {γ : Type} (p : PMF γ) f, (∀ b, P (f b)) → P (.draw p f))
    {k : _ → Tree S Q R α} (h : ∀ T, P (k T)) (l : List Z) (T) : P (filling ν l T k) := by
  induction l generalizing T with
  | nil => exact h T
  | cons z l ih => rw [filling]; split; exacts [hP _ _ fun _ => ih _, ih _]
theorem held_bind {T : Side V} {p : Prog (Q ⊕ Z) (Two R V) α} {f : α → Prog (Q ⊕ Z) (Two R V) β} (u : Held T p) (v : ∀ b, Held T (f b)) :
    Held T (p.bind f) := by
  induction p with
  | ret b => exact v b
  | draw q k ih => exact fun b => ih b (u b)
  | ask y k ih =>
    rcases y with y | z
    · exact fun r => ih r (u r)
    · exact let ⟨w, e, x⟩ := u; ⟨w, e, ih w x⟩
theorem held_each {T : Side V} : ∀ (n : ℕ) (f : Fin n → Prog (Q ⊕ Z) (Two R V) β), (∀ i, Held T (f i)) → Held T (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => held_bind (h 0) fun _ => held_bind (held_each n _ fun i => h i.succ) fun _ => trivial
theorem held_one {T : Side V} {c : Q ⊕ Z → Bool} {p : Prog (Q ⊕ Z) (Two R V) β} (u : Law.Plain c p 1)
    (h : ∀ z ∈ ownPoint p, ∃ v, T z = some v) : Held T p := by
  rcases p with _ | _ | ⟨x, k⟩
  · trivial
  · exact u.elim
  · have stop (r) : Held T (k r) := by
      have := u.2.2 r
      generalize k r = e at this
      rcases e with _ | _ | _
      exacts [trivial, this.elim, absurd this.2.1 (by simp)]
    rcases x with x | z
    · exact stop
    · exact let ⟨v, e⟩ := h z rfl; ⟨v, e, stop v⟩
theorem holding_same {t : Tree S (Q ⊕ Z) (Two R V) α} {c e q d h} (u : t.Caps c (Law.Plain e · 1) q d h) (T : Side V) (ψ) :
    Same (low ν (t.shadow ψ) T) ((holding ν t T).shadow ψ) := by
  induction t generalizing q d h T ψ with
  | ret b => exact .refl _
  | draw p k ih => exact .draw p fun b hb => ih b (u b hb) T ψ
  | ask x k ih =>
    rcases x with x | z
    · exact .ask x fun r => ih r (u.2 r) T ψ
    · rw [holding]
      cases e : T z with
      | some v => exact .trans (.of_eq (low_some ν _ e)) (ih v (u.2 v) T ψ)
      | none => exact .trans (.of_eq (low_none ν _ e)) (.draw _ fun v _ => ih v (u.2 v) _ ψ)
  | act m op k ih => exact .draw _ fun i _ => ih i (u.2 i) T _
  | layer l f k ih =>
    refine filling_same _ T fun T' _ y => ?_
    have held : Held T' (every f) := held_bind (held_each _ _ fun n => held_one (u.1 _) fun z hz =>
      y z (List.mem_filterMap.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), hz⟩)) fun _ => trivial
    refine .trans (.of_eq (low_held held _)) ?_
    rw [fixSide_every]
    exact Same.bind (.refl _) fun v => ih u.2.2.2 T' _
theorem plain_fix (g : (z : Z) → V z) {f : Prog (Q ⊕ Z) (Two R V) β} {j} (u : Law.Plain (Sum.elim a all) f j) :
    Law.Plain a (fixSide g f) j := by
  induction f generalizing j with
  | ret b => trivial
  | draw q k ih => exact u
  | ask y k ih =>
    rcases y with y | z
    · exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
    · exact (ih _ (u.2.2 _)).mono (Nat.sub_le ..)
theorem holding_caps {t : Tree S (Q ⊕ Z) (Two R V) α} {c q d h} (u : t.Caps c (Law.Plain (Sum.elim a all) · 1) q d h) (T) :
    (holding ν t T).Caps (fun _ => false) (Law.Plain a · 1) q d 0 := by
  induction t generalizing q d h T with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨le_rfl, fun r => ih r (u.2 r) T⟩
    · rw [holding]
      cases T z; exacts [fun v _ => ih v (u.2 v) _, ih _ (u.2 _) T]
  | act m op k ih => exact ⟨u.1, fun i => ih i (u.2 i) T⟩
  | layer l f k ih =>
    rw [holding]
    refine filling_keeps (P := (Tree.Caps _ _ · q d 0)) (fun _ _ x b _ => x b) (fun T' => ?_) _ T
    exact ⟨fun x => plain_fix _ (u.1 x), u.2.1, u.2.2.1, ih u.2.2.2 T'⟩
theorem holding_calls {t : Tree S (Q ⊕ Z) (Two R V) α} {n} (u : Law.Calls (Sum.elim m fun _ => false) t.skel n) (T) :
    Law.Calls m (holding ν t T).skel n := by
  induction t generalizing n T with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨u.1, fun r => ih r (u.2 r) T⟩
    · rw [holding]
      cases T z; exacts [fun v _ => ih v (u.2 v) _, ih _ (u.2 _) T]
  | act m op k ih => exact fun i hi => ih i (u i hi) T
  | layer l f k ih =>
    rw [holding]
    refine filling_keeps (P := (Law.Calls m ·.skel n)) (fun _ _ x b _ => x b) (fun T' => ?_) _ T
    exact ih u T'
/-- A layer keeps the counts if it answers a call by one call, and its first and last steps call nothing. -/
theorem keeps_of {L : Layer I R α J RG β} {o m : Q → Bool} {o' m' : G → Bool} (first : ∀ j, ∃ y, L.first j = pure y)
    (last : ∀ a s, ∃ b, L.last a s = pure b) (pw : Law.Pointwise o (Sum.elim o' all) 1 L.host)
    (ho : ∀ x s, Law.Calls (Sum.elim o' fun _ => false) (L.host x s) (o x).toNat)
    (hm : ∀ x s, Law.Calls (Sum.elim m' fun _ => false) (L.host x s) (m x).toNat) : Keeps L o m o' m' := fun A q d h n u => by
  have caps (j) : ((A.through L).tree j).Caps (fun _ => false) (Law.Plain (Sum.elim o' all) · 1) q d 0 :=
    caps_after_none fun y => caps_serve _ (u.1.2 y.1) (fun f s v => plain_served pw v s) _
  have calls {c c' k} (e : ∀ x s, Law.Calls (Sum.elim c' fun _ => false) (L.host x s) (c x).toNat)
      (v : ∀ i, Law.Calls c (A.tree i).skel k) (j) : Law.Calls c' ((within L A).tree j).skel k := by
    refine holding_calls ?_ _
    obtain ⟨y, f⟩ := first j
    show Law.Calls _ (after (L.first j) _).skel k
    rw [f]
    show Law.Calls _ ((A.tree y.1).serve L.host L.last y.2).skel k
    rw [skel_served]
    exact Vole.lawCalls_bind (b := 0) (Core.Proof.calls_serve e (v _) _) fun r => by obtain ⟨b, f⟩ := last r.1 r.2; rw [f]; trivial
  refine ⟨⟨⟨u.1.1, fun j => caps_of_skel (holding_caps (caps j) _) (calls ho (fun i => (u.1.2 i).skel) j)⟩, calls hm u.2⟩, fun j => ?_⟩
  refine .trans (Same.aside L.ν ?_) (.trans (.of_eq (aside_eq_low L.ν _)) (holding_same (caps j) _ _))
  refine .trans (Same.bind (.refl _) fun y => ?_) (.of_eq (shadow_after (L.first j) _ A.start).symm)
  exact same_of_alike (shadow_serve L.last (u.1.2 y.1) (fun f v => stays_plain pw v) _ _)
end Vrf.Symmetric
