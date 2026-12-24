import Vrf.Transparency.Quantum.Proof.Hidden.Lifts
import Vrf.Transparency.Quantum.Proof.Bound
import Vrf.Math.SteadyLaws
/-! # Theorem 4 from hiding -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Function Anchored
variable {X Key S F Sh C Sd Z P α β : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ} (c : Cipher Key F Sh)
def Names (Post : α → List (Pub S F) → Prop) (p : Server X Key S F Sh C P Sd V N α) (m : List (Pub S F)) : Prop :=
  (named Anchored.Says.pubs).Keeps Post (sealed c p) m
variable {c}
theorem Names.bind {Post : α → _ → Prop} {Post₂ : β → _ → Prop} {p : Server X Key S F Sh C P Sd V N α} {f m} (h : Names c Post p m)
    (h' : ∀ a m, Post a m → Names c Post₂ (f a) m) : Names c Post₂ (p >>= f) m := by
  unfold Names sealed; rw [via_bind]; exact Order.Keeps.bind h h'
theorem Names.then {Post₂ : β → _ → Prop} {p : Server X Key S F Sh C P Sd V N α} {f m} (h : Names c (fun _ m' => m' = m) p m)
    (h' : ∀ a, Names c Post₂ (f a) m) : Names c Post₂ (p >>= f) m := h.bind fun a _ e => e ▸ h' a
theorem Names.mapM {f : α → Server X Key S F Sh C P Sd V N β} {m} (h : ∀ a, Names c (fun _ m' => m' = m) (f a) m) (l : List α) :
    Names c (fun _ m' => m' = m) (l.mapM f) m := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact (h a).then fun _ => ih.then fun _ => rfl
theorem Names.each {m} : ∀ (n : ℕ) {f : Fin n → Server X Key S F Sh C P Sd V N β}, (∀ a, Names c (fun _ m' => m' = m) (f a) m) →
    Names c (fun _ m' => m' = m) (each n f) m
  | 0, _, _ => rfl
  | n + 1, f, h => by rw [each_succ]; exact (h 0).then fun _ => (each n fun i => h i.succ).then fun _ => rfl
variable (c) (dig : Placed S F C → F) (le : F → F → Bool) (cutA : List (AnchorRow F) → List (List (AnchorRow F)))
  (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh))) (first : ℕ) (hidden : X → Prop) (b : Bool) [Inhabited C]
theorem server_named (q) (t : Desk X Key S F C N) (m) (h : t.pub ∈ m) :
    Names c (fun r m => r.2.pub ∈ m) (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) m := by
  have pl (j : Fin N) (p x y z k com e m) : Names c (fun _ m' => m' = m)
    (place dig first hidden j p x y z k com e : Server X Key S F Sh C P Sd V N _) m := ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩⟩
  have one {p : Pub S F} {m} (h : p ∈ m) : [p] ⊆ m := by simpa using h
  cases q with
  | pass q => exact ⟨trivial, fun _ => h⟩
  | put new x₀ x₁ com e =>
    rw [server_put]; split; exact h
    rcases t.slots.find? _ with _ | s
    · refine Names.then ⟨trivial, fun _ => rfl⟩ fun _ => Names.then ⟨trivial, fun _ => rfl⟩ fun _ => ?_
      split; exacts [h, (pl ..).then fun _ => h]
    · simp only [Option.elim, renew]; split; exacts [h, (pl ..).then fun _ => h]
  | audit ys => rw [server]; split; exacts [h, ⟨one h, fun _ => h⟩]
  | lookup x => rw [server]; split; exacts [h, ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨one h, fun _ => h⟩⟩⟩]
  | steal j => rw [server]; split; exacts [⟨trivial, fun _ => h⟩, h]
  | rotate e =>
    rw [server_rotate]; split; swap; exact h
    refine Names.then ⟨one h, fun _ => rfl⟩ fun _ => Names.bind (Post := fun p m' => m' = p :: m) ⟨trivial, fun _ => rfl⟩ fun p _ e => e ▸ ?_
    have g : p ∈ p :: m := List.mem_cons_self
    have h' := List.mem_cons_of_mem p h
    generalize p :: m = m at g h'
    refine Names.then (.mapM (fun _ => by exact ⟨trivial, fun _ => rfl⟩) _) fun ys => ?_
    split; exact h'
    refine Names.then (.mapM (fun _ => by exact (pl ..).then fun _ => rfl) _) fun r => ?_
    unfold carry
    refine Names.then ⟨one g, fun _ => rfl⟩ fun _ => Names.then ⟨trivial, fun _ => rfl⟩ fun _ =>
      Names.then (.each _ fun _ => by exact ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩) fun _ => ?_
    exact Names.then (.mapM (fun _ => by exact ⟨List.cons_subset.2 ⟨h', one g⟩, fun _ => rfl⟩) _) fun _ =>
      Names.then (.mapM (fun _ => by exact ⟨List.cons_subset.2 ⟨g, one g⟩, fun _ => rfl⟩) _) fun _ =>
      Names.then (.mapM (fun _ => by exact ⟨one g, fun _ => rfl⟩) _) fun _ => g
theorem run_named [NeZero N] (A : Anchored.Attacker X Key S F Sh C P Sd V N) :
    Names c (fun _ _ => True) (Anchored.run c dig le cutA cut first hidden b A) [] := by
  refine ⟨trivial, fun p => ?_⟩
  change Order.Keeps _ _ (Prog.via _ (Prod.fst <$> _)) _
  rw [via_map, via_serve]
  exact .map ((Order.Keeps.serve (J := fun (t : Desk X Key S F C N) m => t.pub ∈ m)
    (server_named c dig le cutA cut first hidden b) A List.mem_cons_self).mono fun _ _ _ => trivial)
end Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Function Entries Anchored
theorem hiddenBound : HiddenBound := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ _ _ _ V _ N _ c Γ T keep dig le cutA cut first hid E₀ ε a u l s q d h A M B L W
    set hc sA sC hA hC hides hW ord ask
  refine (hidden X Key S F Sh C Sd Z P K V N c Γ T keep dig le cutA cut first hid E₀ a A set hc sA sC ord.1).trans
    (add_le_add_left (add_le_add_left (add_le_add_left ?_ _) _) _)
  have cnt (g : Ora S F C P) : Countable (Ora.Ans S F C P Sd g) := by rcases g with (_ | _) | _ | _ <;> infer_instance
  have w : W = Post.world (.random oraLaw) argLaw E₀ := by unfold W anchoredWorld; congr 1
  have one b : max (gap Γ T W (only c.rel) (kept keep (asker L Anchored.Says.pubs (sealed c (M b)))))
      (gap Γ T W (only c.rel) (kept keep (asker L Anchored.Says.pubs (Not <$> sealed c (M b))))) +
      doubles L.opens W (namer L Γ Anchored.Says.pubs keep (sealed c (M b))) ≤
      ε q d h (u + l + (N - 1) * (3 * s + 2)) + ∑ j : Fin N, lonely L W j := by
    have f := ((hiddenLifts X Key S F Sh C Sd Z P V N c T keep dig le cutA cut first hid b a u l s 0 A hA hC ord).1 .proofs _ q d h
      (fun x => by rcases x with ((_ | _ | _) | _) | _ <;> rfl) ask).1
    have g (F' : Below X Key S F Sh C P Sd V N Prop) {x y n} (f : Fronts Sum.isRight q d h x y n F') := hides _ _ _ (only c.rel) (asker L Anchored.Says.pubs F') q d h n
      ((Math.steady_random oraLaw).beside argLaw) (fun s w e => by
        rw [only] at e; split at e
        · cases e; exact (Exists.choose_spec ‹∃! _, _›).1
        · cases e) (asker_lifts L _ f.counted f.proofs)
    exact add_le_add (max_le (w ▸ g _ f) (w ▸ g _ (f.map _))) (doubles_namer L Γ keep (Entries.run_named c dig le cutA cut first hid b A)
      (Math.steady_of_whole (Core.Proof.whole_beside (Core.Proof.whole_beside (Core.Proof.whole_random _) (Core.Proof.whole_random _)) hW)))
  rw [Fintype.sum_bool]; linarith [one false, one true]
end Vrf.Transparency.Post
