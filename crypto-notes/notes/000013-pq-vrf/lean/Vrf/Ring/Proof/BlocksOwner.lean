import Vrf.Ring.Proof.BlocksExact
import Vrf.Nizk.Proof.DigestsTurn
/-! # The owner's games on the code's calls -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Nizk Vrf.Math
variable {W : Ideal.World} {K X M V Y B T α γ σ Q : Type} {R : Q → Type}
abbrev Draws := Prog Empty fun _ => Unit
/-- The program with its calls answered from a table. -/
def onTable (t : (x : Q) → R x) (p : Prog Q R α) : Draws α := p.via fun x => pure (t x)
theorem flat_val (t : (x : Q) → R x) {p : Prog Q R α} (h : NoDraw p) : onTable t p = pure (Vole.val t p) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem fixed_le {Q' : Type} {R' : Q' → Type} {t : (x : Q) → R x} {t' : (x : Q') → R' x} {p p'} (h : Twin (· → ·) (onTable t p) (onTable t' p')) :
    fixed t p True ≤ fixed t' p' True := by
  have := Digests.Twin.law_eq h (Env.fixed fun _ => ()) (A := id) (B := id) fun _ _ e => e
  rwa [id_map, id_map, Env.law_fixed, Env.law_fixed, onTable, onTable, fixed_via _ _ t (fun _ => rfl), fixed_via _ _ t' fun _ => rfl] at this
theorem Twin.forEach {T : α → γ → Prop} {ι κ : Type} {U : ι → κ → Prop} {Q' : Type} {R' : Q' → Type}
    {h : (x : Q) → σ → Draws (R x × σ)} {h' : (x : Q') → σ → Draws (R' x × σ)} {f : ι → Prog Q R α} {f' : κ → Prog Q' R' γ}
    (e : ∀ a b s, U a b → Twin (fun r r' => T r.1 r'.1 ∧ r.2 = r'.2) ((f a).serve h s) ((f' b).serve h' s)) {l l'}
    (i : List.Forall₂ U l l') (s) :
    Twin (fun r r' => List.Forall₂ T r.1 r'.1 ∧ r.2 = r'.2) ((forEach l f).serve h s) ((forEach l' f').serve h' s) := by
  induction i generalizing s with
  | nil => exact .ret ⟨.nil, rfl⟩
  | cons u _ ih =>
    simp only [Ring.forEach, List.foldr_cons, serve_seq, serve_pure] at ih ⊢
    exact (e _ _ s u).bind fun r r' a => a.2 ▸ (ih r.2).bind fun _ _ b => .ret ⟨.cons a.1 b.1, b.2⟩
theorem forall₂_mem {T : α → γ → Prop} {l l'} (h : List.Forall₂ T l l') {a} (ha : a ∈ l) : ∃ b ∈ l', T a b := by
  induction h with
  | nil => cases ha
  | cons i _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, .head _, i⟩
    · obtain ⟨b, hb, i⟩ := ih ha; exact ⟨b, .tail _ hb, i⟩
namespace Scheme
variable {S : Scheme W K X M V} {β : Blocks S.RZ} {tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T} (h : β.Exact S.ν)
include h
theorem recut_pr [∀ z, Countable (S.RZ z)] {p' : W.Ω → (S.recut β tag).Base Prop} {p : W.Ω → S.Base Prop}
    {P : W.Ω → ((b : β.B) → β.E b) → S.Base Prop}
    (k : ∀ ω, Keeps (fun b => unif (β.E b)) (p ω) (P ω)) :
    ((∀ ω g x, Twin (· → ·) (onTable (join (W.g ω) (β.table g x)) (p' ω)) (onTable (join (W.g ω) g) (P ω x))) → (S.recut β tag).Pr p' ≤ S.Pr p) ∧
    ((∀ ω g x, Twin (· → ·) (onTable (join (W.g ω) g) (P ω x)) (onTable (join (W.g ω) (β.table g x)) (p' ω))) → S.Pr p ≤ (S.recut β tag).Pr p') := by
  have a := fun ω => Blocks.pr_le h ((k ω).via (fill (W.g ω))) (p' := (p' ω).via (fill (W.g ω)))
  simp only [fixed_fill] at a
  simp only [Pr, Ideal.World.Pr, fixed_aside, ← mean_ind_true (PMF.bind ..), mean_bind, mean_ind_true, ← Env.ofReal_pr]
  have n : ∀ f : W.Ω → ℝ, (∀ ω, f ω ≤ 1) → mean W.μ (fun ω => ENNReal.ofReal (f ω)) ≠ ⊤ := fun f b =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun ω => ENNReal.ofReal_le_one.2 (b ω))
  constructor <;> intro i <;> refine ENNReal.toReal_mono (n _ fun _ => Env.pr_le_one ..) (mean_mono _ fun ω _ => ENNReal.ofReal_le_ofReal ?_)
  exacts [(a ω).1 fun g x => fixed_le (i ω g x), (a ω).2 fun g x => fixed_le (i ω g x)]
variable (ω : W.Ω) (g : (z : S.Z) → S.RZ z) (x : (b : β.B) → β.E b)
theorem flat_run (p : Prog S.Z S.RZ α) : onTable (join (W.g ω) (β.table g x)) (own (p.via β.run)) = onTable (join (W.g ω) g) (own p) := by
  simp only [onTable, own, via_via]
  congr 1; funext z
  exact (flat_val (β.table g x) (p := β.run z) (Vole.noDraw_map _ (Vole.noDraw_each fun _ => Vole.noDraw_call _))).trans (congrArg _ (Blocks.val_run h g x z))
/-- A host that answers the model's hashes from `g` answers the code's from its table. -/
theorem serve_back {Q' : Type} {R' : Q' → Type} {k : (c : Q) → σ → Prog Q' R' (R c × σ)} {j : (z : S.Z) → Prog Q R (S.RZ z)}
    (e : ∀ z s, (j z).serve k s = pure (g z, s)) (y s) :
    ((β.backBy j y).via (Keeps.plug x)).serve k s = pure (β.table g x y, s) := by
  have : ∀ {α} (p : Prog S.Z S.RZ α), NoDraw p → (p.via j).serve k s = pure (Vole.val g p, s) := fun p n => by
    induction p with
    | ret a => rfl
    | draw => exact n.elim
    | ask z f ih => exact (serve_seq ..).trans (by rw [e]; exact ih _ (n _))
  simp only [Blocks.backBy, Blocks.back, via_bind, via_via, up, via_call, Keeps.plug, via_pure, pure_bind, serve_seq, via_self,
    this _ (h.plain _), serve_pure]
  rfl
omit h in
theorem flat_up (t : (z : β.Call) → β.Ans z) (p : Prog W.Z W.R α) :
    onTable (join (W.g ω) t) (up p) = onTable (join (W.g ω) g) (up p) := by simp only [onTable, up, via_via]; rfl
omit h in
theorem flat_own_val {p : Prog S.Z S.RZ α} (n : NoDraw p) : onTable (join (W.g ω) g) (own p) = pure (Vole.val g p) := by
  rw [← flat_val g n, onTable, own, via_via]; rfl
theorem flat_check (ht : ∀ s π, NoDraw (tag s π)) (s π) : Twin (fun a b => a = true → b = true)
    (onTable (join (W.g ω) (β.table g x)) (own ((S.recut β tag).Γ.verify s π))) (onTable (join (W.g ω) g) (own (S.Γ.verify s π.1))) := by
  rw [flat_run h, ← bind_pure (onTable _ (own (S.Γ.verify ..))), own_bind, onTable, via_bind]
  refine (Twin.refl _).bind fun ok _ e => ?_
  rw [own_bind, via_bind, show Prog.via _ (own (tag ..)) = _ from flat_own_val ω g (ht ..)]
  exact .ret fun a => e ▸ (Bool.and_eq_true_iff.1 a).1
theorem flat_verify (ht : ∀ s π, NoDraw (tag s π)) (s π) : Twin (fun a b => a = true → b = true)
    (onTable (join (W.g ω) (β.table g x)) ((S.recut β tag).verify s π)) (onTable (join (W.g ω) g) (S.verify s π.1)) := by
  rw [verify, verify, onTable, onTable, via_bind, via_bind]
  exact (flat_up ω g _ _ ▸ Twin.refl _ : Twin Eq (onTable _ _) (onTable _ _)).bind fun c _ e => e ▸ flat_check h ω g x ht _ π

variable [Fintype Y] [Nonempty Y] (μ : PMF B) (L : Labeller S.F)
omit h
def flatOwner (S : Scheme W K X M V) (L : Labeller S.F) (ω) (t : (z : S.Z) → S.RZ z) (c) (s) :=
  onTable (join (W.g ω) t) (S.ownerHost (Y := Y) μ L ω c s)
omit [Fintype Y] [Nonempty Y] in
theorem lift_bind (S : Scheme W K X M V) (p : S.Base α) (f : α → S.Base γ) :
    (S.lift (p >>= f) : S.Owns Y B γ) = S.lift p >>= fun a => S.lift (f a) := via_bind ..
theorem lift_own (S : Scheme W K X M V) (L : Labeller S.F) (t) (p : Prog S.Z S.RZ α) (s) :
    (S.lift (own p)).serve (flatOwner (Y := Y) μ S L ω t) s = (·, s) <$> onTable (join (W.g ω) t) (own p) := by
  simp only [lift, own, onTable, via_via, serve_via]
  exact serve_still (fun z => pure (t z)) p s
theorem lift_up (t) (p : Prog W.Z W.R α) (s) : ((S.recut β tag).lift (up p)).serve (flatOwner (Y := Y) μ (S.recut β tag) L ω t) s =
    (S.lift (up p)).serve (flatOwner (Y := Y) μ S L ω g) s := by simp only [lift, up, via_via, serve_via]; rfl
include h
theorem owner_twin (ht : ∀ s π, NoDraw (tag s π)) (A : (S.recut β tag).Owner Y B) (s) :
    Twin (fun r r' => (∀ u ∈ r.1, (S.recutSub β tag u.1, u.2) ∈ r'.1) ∧ r.2 = r'.2)
      (((S.recut β tag).accepted A).serve (flatOwner μ (S.recut β tag) L ω (β.table g x)) s)
      ((List.map (S.recutSub β tag) <$> (A.via (S.recutAct β tag)).via (Keeps.plug x) >>= fun a => forEach a S.announce >>= fun l =>
        (·.filterMap id) <$> forEach l S.accept).serve (flatOwner μ S L ω g) s) := by
  have e : ((A.via (S.recutAct β tag)).via (Keeps.plug x)).serve (flatOwner μ S L ω g) s =
      A.serve (flatOwner μ (S.recut β tag) L ω (β.table g x)) s := by
    rw [via_via, serve_via]
    congr 1; funext c s
    cases c with
    | hash y => exact serve_back h g x (fun _ _ => rfl) y s
    | _ => simp only [recutAct, Keeps.up_plug, act, serve_call, flatOwner, ownerHost, onTable, via_map, via_call, via_pure, via_sample, lookup] <;>
      first | rfl | (split <;> rfl)
  simp only [accepted, serve_seq, serve_map, e, bind_map_left]
  refine (Twin.refl _).bind fun r _ e => e ▸ (Twin.forEach (U := fun u u' => u' = S.recutSub β tag u)
    (T := fun u u' => u' = (S.recutSub β tag u.1, u.2)) (fun u _ s e => ?_) (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl)) _).bind
    fun l l' e => e.2 ▸ (Twin.forEach (T := fun a b => ∀ u ∈ a, (S.recutSub β tag u.1, u.2) ∈ b) (fun u _ s e => ?_) e.1 _).map
      fun r r' e => ⟨fun u hu => ?_, e.2⟩
  · subst e
    simp only [announce, serve_seq, serve_map]
    refine (Twin.forEach (U := Eq) (T := fun _ _ => True) (fun a _ s e => e ▸ .ret ⟨trivial, rfl⟩) (List.forall₂_refl _) s).bind fun r r' e => ?_
    rw [e.2]
    simp only [act, serve_call, flatOwner, ownerHost, onTable, via_map, lookup, Functor.map_map, recutSub]
    split
    · exact .ret ⟨rfl, rfl⟩
    · exact .draw _ fun _ => .ret ⟨rfl, rfl⟩
  · subst e
    simp only [accept, serve_seq, serve_pure, lift_up ω g μ L]
    refine (Twin.refl _).bind fun r _ e => e ▸ ?_
    simp only [verify, lift_bind, serve_seq, lift_up ω g μ L, lift_own]
    refine ((Twin.refl _).bind (U := fun a b => (a.1 = true → b.1 = true) ∧ a.2 = b.2) fun c _ e =>
      e ▸ lift_own (Y := Y) ω μ (S.recut β tag) L _ _ _ ▸ (flat_check h ω g x ht _ u.1.π).map fun _ _ i => ⟨i, rfl⟩).bind fun a b i => .ret ⟨fun v hv => ?_, i.2⟩
    dsimp only at hv ⊢
    split at hv
    · cases hv; rw [if_pos (i.1 ‹_›)]; rfl
    · cases hv
  · obtain ⟨a, ha, e'⟩ := List.mem_filterMap.1 hu
    obtain ⟨b, hb, i⟩ := forall₂_mem e.1 ha
    exact List.mem_filterMap.2 ⟨b, hb, i u e'⟩
theorem recut_owned_le [∀ z, Countable (S.RZ z)] (ht : ∀ s π, NoDraw (tag s π)) (A : (S.recut β tag).Owner Y B) {win' win}
    (w : ∀ ω l l' s, (∀ u ∈ l, (S.recutSub β tag u.1, u.2) ∈ l') → win' ω l s → win ω l' s) :
    (S.recut β tag).owned μ L A win' ≤ S.owned μ L (S.recutOwner β tag A) win := by
  refine (recut_pr h fun ω => (((((Keeps.base _).map _).after _).serve _ _).map _)).1 fun ω g x => ?_
  simp only [onTable, via_map, via_serve]
  exact (owner_twin h ω g x μ L ht A _).map fun r r' e i => e.2 ▸ w ω _ _ _ e.1 i
omit h [Fintype Y] [Nonempty Y]
theorem calls_spare {o : Q → Bool} {p : Prog (Q ⊕ β.B) (Two R β.E) α} {n} (c : p.Calls (Sum.elim o fun _ => false) n) :
    (β.spare p).Calls o n := by
  refine .map ((one_mul n) ▸ Prog.Calls.serve (fun x s => ?_) c _)
  rcases x with x | b
  · exact .map ((Prog.Calls.call x).mono (by simp))
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]
theorem calls_lifted {Q' : Type} {R' : Q' → Type} {o : Q ⊕ Q' → Bool} {p : Prog Q R α} {n} (c : p.Calls (fun x => o (.inl x)) n) :
    (up p : Prog _ (Two R R') α).Calls o n :=
  (one_mul n) ▸ Prog.Calls.via (fun x => (Prog.Calls.call _).mono (one_mul _).ge) c
theorem calls_backBy (h : β.Exact S.ν) {o : Q → Bool} {j : (z : S.Z) → Prog Q R (S.RZ z)} {k} (c : ∀ z, (j z).Calls o k) (y) {n}
    (l : k * 2 ≤ n) :
    (β.backBy j y).Calls (Sum.elim o fun _ => false) n := by
  have b : (β.back y).Calls Sum.isLeft 2 := (calls_lifted (h.cost _)).bind (b := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩
  refine (Prog.Calls.via (fun z => ?_) b).mono l
  rcases z with z | b
  exacts [calls_lifted ((c z).mono (by simp)), .call_zero rfl _]
end Scheme
open Scheme in
theorem recutAnyKey : RecutAnyKey := fun W K X M V Y B T _ _ S β tag μ A _ h ht => by
  refine ⟨recut_owned_le h μ _ ht A ?_, fun L => recut_owned_le h μ L ht A ?_, fun Φ i => recut_owned_le h μ _ ht A fun ω l l' s m => i _ _ _ ?_,
    fun o a hh q s n c f => ?_⟩
  · rintro ω l l' s m ⟨x, k, a, b, c⟩
    refine ⟨x, k.map fun u => (S.recutSub β tag u.1, u.2), fun u hu => ?_, fun u hu => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu; exact m v (a hv)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu; exact b v hv
    · rwa [List.flatMap_map, List.map_map]
  · rintro ω l l' s m ⟨u, a, b⟩; exact ⟨_, m u a, b⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact List.mem_map.2 ⟨_, m u hu, rfl⟩
  · have k : ∀ {o : Act W.Z S.Z X V → Bool} {o' : Act W.Z β.Call X V → Bool} {n} (d : ℕ), (A.Calls o' n) →
        (∀ c, (S.recutAct (Y := Y) (B := B) β tag c).Calls (Sum.elim o fun _ => false) (d * (o' c).toNat)) →
        (S.recutOwner β tag A).Calls o (d * n) := fun d c e => .map (calls_spare (.via e c))
    refine ⟨one_mul a ▸ k 1 f.world fun c => ?_, k 2 f.hash fun c => ?_, one_mul q ▸ k 1 f.out fun c => ?_,
      one_mul s ▸ k 1 f.shows fun c => ?_, leaves_map_iff.2 (leaves_map_iff.2 (leaves_mono (leaves_served (leaves_via f.proofs _) _ _) ?_))⟩
    iterate 4
      cases c with
      | hash y => first
        | exact calls_backBy h (j := fun z => S.act (.hash z)) (k := 0) (fun _ => ⟨le_rfl, fun _ => trivial⟩) y (Nat.zero_le _)
        | exact calls_backBy h (j := fun z => S.act (.hash z)) (k := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) y le_rfl
      | _ => exact calls_lifted ((Prog.Calls.call _).mono (by simp))
    intro l hl
    exact ⟨by simpa using hl.1, fun u hu => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu; exact hl.2 v hv⟩
end Vrf.Ring
