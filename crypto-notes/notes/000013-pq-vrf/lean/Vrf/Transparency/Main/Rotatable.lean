import Vrf.Transparency.Proof.Correct.Along
import Vrf.Transparency.Main.Trees
import Vrf.Transparency.Proof.Order
/-! # The rotatable directory passes its audit -/
noncomputable section
namespace Vrf.Transparency.Agreement
open Classical Common Vrf.Nizk Vrf.Core Vrf.Math Function Merkle
variable {G X U Y Key Pub Pk D M Z P K : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
theorem find_mem {l : List (Y × D)} (nd : (l.map (·.1)).Nodup) {a} (h : a ∈ l) : find l a.1 = some a.2 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 h with rfl | h
    · simp [find]
    · have : b.1 ≠ a.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem h)
      simpa [find, this] using ih nd.2 h
theorem find_ne (l : List (Y × D)) (y) : find l y ≠ none ↔ y ∈ l.map (·.1) := by simp [find]
variable (L : Labelling R U Y Key Pub) (g : (q : (G ⊕ X) ⊕ Z) → Hashes R X U V q) (k : Fin N → Key × Pub) (b : Bool) (p : Pub)
def lab (x : Key × Pub) (a : X) : Y := L.label x.1 x.2 (g (.inl (.inr a)))
/-- The labels of the view are those of a key that was made. -/
def Fair (v : Pub × List (X × Y)) (x : Key × Pub) : Prop := (∃ j, Made L g j x) ∧ v.1 = x.2 ∧ ∀ e ∈ v.2, e.2 = lab L g x e.1
def Fact (l : Backlog R X U Y Key Pub V P (Says U Y Pub) N) (v : Pub × List (X × Y)) :
    (Σ q : Call ((G ⊕ X) ⊕ Z) X N, q.Reply (Hashes R X U V) Y Key Pub P) → Prop
  | ⟨.rotate, some t⟩ => (∃ f : X → Y, t.2.1 = v.2.map fun e => (e.2, f e.1)) ∧
      ∀ r ∈ t.2.1, ∃ s j j' f π, r ∈ s ∧ ⟨.prove (.rotate v.1 t.1 s) j j' f, π⟩ ∈ l
  | ⟨.lookup xs, some a⟩ => ∃ x, Fair L g v x ∧ a.2.1 = xs.map (lab L g x) ∧
      ∃ j j' f π, ⟨.prove (.direct v.1 (xs.map fun a => (g (.inl (.inr a)), lab L g x a))) j j' f, π⟩ ∈ l
  | _ => True
theorem Fact.up {l l' : Backlog R X U Y Key Pub V P (Says U Y Pub) N} {v c} (h : Fact L g l v c) (s : l ⊆ l') : Fact L g l' v c := by
  rcases c with ⟨_ | _ | _ | _ | _ | _, r⟩ <;> try trivial
  · rcases r with _ | a; trivial
    obtain ⟨x, a, b, j, j', f, π, i⟩ := h; exact ⟨x, a, b, j, j', f, π, s i⟩
  · rcases r with _ | a; trivial
    exact ⟨h.1, fun r i => let ⟨u, j, j', f, π, a, b⟩ := h.2 r i; ⟨u, j, j', f, π, a, s b⟩⟩
def Past (m : Calls R X U Y Key Pub V P N) (l : Backlog R X U Y Key Pub V P (Says U Y Pub) N) : Prop :=
  (∀ m', m' <:+ m → (∃ x, Fair L g (view b p m') x) ∧ (view b p m').2.map (·.1) <+: (view b p m).2.map (·.1)) ∧
  ∀ c m', c :: m' <:+ m → Fact L g l (view b p m') c
structure Keeps (m : Calls R X U Y Key Pub V P N) (t : Books X Y Pub N) (l : Backlog R X U Y Key Pub V P (Says U Y Pub) N) : Prop where
  (eq : view b p m = (t.pub, t.entries)) (older : ∀ j ≤ t.gen, Begun j l) (made : Made L g t.gen (k t.gen)) (fair : Fair L g (t.pub, t.entries) (k t.gen))
  past : Past L g b p m l
variable {L g k b p}
theorem Keeps.begun {m} {t : Books X Y Pub N} {l : Backlog R X U Y Key Pub V P (Says U Y Pub) N} (h : Keeps L g k b p m t l) : Begun t.gen l :=
  h.older _ le_rfl
theorem Keeps.next {m} {t t' : Books X Y Pub N} {l l' : Backlog R X U Y Key Pub V P (Says U Y Pub) N} {c} (h : Keeps L g k b p m t l) (s : l ⊆ l')
    (e : view b p (c :: m) = (t'.pub, t'.entries)) (bg : ∀ j ≤ t'.gen, Begun j l') (md : Made L g t'.gen (k t'.gen))
    (fr : Fair L g (t'.pub, t'.entries) (k t'.gen)) (pre : t.entries.map (·.1) <+: t'.entries.map (·.1))
    (f : Fact L g l' (t.pub, t.entries) c) : Keeps L g k b p (c :: m) t' l' := by
  refine ⟨e, bg, md, fr, fun m' i => ?_, fun c' m' i => ?_⟩ <;> rcases List.suffix_cons_iff.1 i with i | i
  · subst i; exact ⟨⟨_, e ▸ fr⟩, List.prefix_rfl⟩
  · exact ⟨(h.past.1 m' i).1, (h.past.1 m' i).2.trans (by rwa [e, h.eq])⟩
  · cases i; rwa [h.eq]
  · exact (h.past.2 c' m' i).up L g s
theorem Keeps.same {m} {t t' : Books X Y Pub N} {l l' : Backlog R X U Y Key Pub V P (Says U Y Pub) N} {c} (h : Keeps L g k b p m t l) (s : l ⊆ l')
    (e : view b p (c :: m) = view b p m) (f : Fact L g l' (t.pub, t.entries) c)
    (e' : t'.gen = t.gen ∧ t'.pub = t.pub ∧ t'.entries = t.entries := by exact ⟨rfl, rfl, rfl⟩) : Keeps L g k b p (c :: m) t' l' := by
  obtain ⟨a, a', a''⟩ := e'
  exact h.next s (by rw [e, h.eq, a', a'']) (a ▸ fun j i => (h.older j i).up s) (a ▸ h.made) (by rw [a, a', a'']; exact h.fair) (a'' ▸ List.prefix_rfl) f
theorem _root_.Vrf.Transparency.Made.opens {j x} (h : Made L g j x) : L.opens x.2 x.1 ∧ L.fits j x.2 := fixed_leaves _ (L.honest j) x h
variable {cut : List (Y × Y) → List (List (Y × Y))} (hc : ∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s)
include hc
theorem front_along (q) (m) (t : Books X Y Pub N) (l) (h : Keeps L g k b p m t l) : Along (must L.rel k) (answers L g k)
    (fun r => Keeps (P := P) L g k b p (⟨q, r.1⟩ :: m) r.2) (front cut b q t) l := by
  have add {x y c t'} (e : y = lab L g (k t.gen) x) (v : view b p (c :: m) = ((view b p m).1, (view b p m).2 ++ [(x, y)]))
      (f : ∀ l v, Fact L g l v c) (e' : t'.gen = t.gen ∧ t'.pub = t.pub ∧ t'.entries = t.entries ++ [(x, y)]) (d) :
      Keeps L g k b p (c :: m) t' (d :: l) := by
    obtain ⟨a, a', a''⟩ := e'
    refine h.next (List.subset_cons_self ..) (by rw [v, h.eq, a', a'']) (a ▸ fun j i => (h.older j i).up (List.subset_cons_self ..)) (a ▸ h.made) ?_ (by simp [a'']) (f ..)
    rw [a, a', a'']
    exact ⟨h.fair.1, h.fair.2.1, fun z i => (List.mem_append.1 i).elim (h.fair.2.2 z) fun i => List.mem_singleton.1 i ▸ e⟩
  have pb : (k t.gen).2 = t.pub := h.fair.2.1.symm
  cases q with
  | pass c => exact ⟨trivial, fun _ _ => h.same (List.subset_cons_self ..) rfl trivial⟩
  | insert x =>
    rw [front]; split; exact h.same (.refl _) rfl trivial
    exact ⟨h.begun, fun y e => by
      show Keeps L g k b p (⟨.insert x, some y⟩ :: m) ⟨_, _, _, _, _, _, _, _⟩ _
      refine add e ?_ (fun _ _ => ?_) ?_ _; exacts [rfl, trivial, ⟨rfl, rfl, rfl⟩]⟩
  | challenge x₀ x₁ =>
    rw [front]; split; exact h.same (.refl _) rfl trivial
    exact ⟨h.begun, fun y e => by
      show Keeps L g k b p (⟨.challenge x₀ x₁, some y⟩ :: m) ⟨_, _, _, _, _, _, _, _⟩ _
      refine add e ?_ (fun _ _ => ?_) ?_ _; exacts [rfl, trivial, ⟨rfl, rfl, rfl⟩]⟩
  | steal j =>
    rw [front]; split
    exacts [⟨h.older j (And.left ‹_›), fun _ _ => h.same (List.subset_cons_self ..) rfl trivial⟩, h.same (.refl _) rfl trivial]
  | lookup xs =>
    rw [front]; split; exact h.same (.refl _) rfl trivial
    refine (Along.mapM_eq (fun a => (g (.inl (.inr a)), lab L g (k t.gen) a)) xs fun a _ l' s => ?_).bind fun r l' ⟨s, e⟩ => ?_
    · exact ⟨trivial, fun u e => ⟨(h.begun.up s).up (List.subset_cons_self ..), fun y e' =>
        ⟨List.subset_cons_of_subset _ (List.subset_cons_self ..), by cases e; cases e'; rfl⟩⟩⟩
    subst e
    refine ⟨⟨h.begun.up s, h.begun.up s, pb ▸ h.made.opens.1, rfl, by simp [lab, pb]⟩, fun π _ =>
      h.same (List.subset_cons_of_subset _ s) rfl ⟨_, h.fair, by simp, _, _, _, π, List.mem_cons_self⟩⟩
  | rotate =>
    rw [front]; split; swap; exact h.same (.refl _) rfl trivial
    rename_i lt
    have hj : ((⟨_, lt⟩ : Fin N) : ℕ) = t.gen + 1 := rfl
    generalize (⟨_, lt⟩ : Fin N) = j at hj ⊢
    refine ⟨trivial, fun p' ⟨e, md⟩ => ?_⟩
    subst e
    have bg : Begun j (⟨.pub j t.first.isSome, (k j).2⟩ :: l) := ⟨_, _, List.mem_cons_self⟩
    refine (Along.mapM_eq (fun e => (e.1, e.2, lab L g (k j) e.1)) t.entries fun a _ l' s => ?_).bind fun r l₁ ⟨s₁, e⟩ => ?_
    · exact ⟨bg.up s, fun y e' => ⟨List.subset_cons_self .., by cases e'; rfl⟩⟩
    subst e
    have s₀ := List.Subset.trans (List.subset_cons_self ..) s₁
    refine (Along.mapM (D := fun s π l => ⟨.prove (.rotate t.pub (k j).2 s) t.gen j t.first.isSome, π⟩ ∈ l) (fun _ _ _ _ i s => s i) _
      fun s hs l' s' => ?_).bind fun πs l₂ ⟨s₂, e⟩ => ?_
    · refine ⟨⟨(h.begun.up s₀).up s', (bg.up s₁).up s', pb ▸ h.made.opens.1, md.opens.1,
        ⟨_, pb ▸ h.made.opens.2, hj ▸ md.opens.2⟩, fun r i => ?_⟩, fun π _ => ⟨List.subset_cons_self .., List.mem_cons_self⟩⟩
      obtain ⟨a, ha, rfl⟩ : ∃ a ∈ t.entries, (a.2, lab L g (k j) a.1) = r := by simpa using (hc _ r).2 ⟨s, hs, i⟩
      exact ⟨_, by rw [h.fair.2.2 a ha, lab, pb], rfl⟩
    refine h.next (List.Subset.trans s₀ s₂) ?_ (fun i d => d.eq_or_lt.elim (· ▸ (bg.up s₁).up s₂) fun d =>
      ((h.older i (Nat.lt_succ_iff.1 (lt_of_lt_of_eq d hj))).up s₀).up s₂) md ⟨⟨_, md⟩, rfl, by simp +contextual [eq_comm]⟩ (by simp [comp_def]) ⟨⟨lab L g (k j), by simp⟩, fun r i => ?_⟩
    · simp [view, h.eq, List.zip_map']
    · obtain ⟨s, hs, i⟩ := (hc _ r).1 i
      obtain ⟨π, -, d⟩ := forall₂_right e.flip s hs
      exact ⟨s, _, _, _, π, i, d⟩
omit hc
theorem emits_along [NeZero N] (hc : ∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) (A : Attacker R X U Y Key Pub V P N) :
    Along (must L.rel k) (answers L g k) (fun a l => Past L g b a.2.1 a.2.2 l) (emits cut b A) [] := ⟨trivial, fun p ⟨e, md⟩ => .map
  ((Along.serve (J := Keeps L g k b p) (front_along hc) A ⟨rfl, fun _ d => Fin.le_zero_iff'.1 d ▸ ⟨_, _, List.mem_cons_self⟩, md,
    ⟨⟨_, md⟩, e, by simp⟩, fun m i => by cases List.suffix_nil.1 i; exact ⟨⟨_, ⟨_, md⟩, e, by simp [view]⟩, List.prefix_rfl⟩,
    fun _ _ i => nomatch List.suffix_nil.1 i⟩).mono fun _ _ h => h.past)⟩
theorem correct : Correct := by
  intro G X U Y Key Pub Pk D M Z P K R V N _ L Γ cut b g pub strip T val A hash
  refine ⟨?_, fun inj ap hc st r hr => ?_⟩
  · simp only [emits, run, _root_.map_bind, Functor.map_map]
    congr 1; funext p
    conv_rhs => rw [← record_fst A [], serve_map, Functor.map_map]
  obtain ⟨pr, h⟩ := real_ends L g Γ (fun _ => emits_along hc A) r hr
  intro proofs calls now pk leaves
  refine ⟨pr, fun all nd => ?_⟩
  have suf i : (calls.take i).reverse <:+ r.1.2.2 := List.reverse_prefix.1 (by simpa using List.take_prefix ..)
  have step {i c} (e : calls[i]? = some c) : (calls.take (i + 1)).reverse = c :: (calls.take i).reverse := by simp [List.take_add_one, e]
  have fact {i c} (e : calls[i]? = some c) : Fact L g r.2 (now i) c := h.2 c _ (step e ▸ suf (i + 1))
  have pb i : pub (pk i) = (now i).1 := by
    obtain ⟨x, ⟨j, a⟩, e, -⟩ := (h.1 _ (suf i)).1; rw [show pk i = strip x.2 from congrArg strip e, st j x a]; exact e.symm
  have hashes i : ((now i).2.map fun e => hash e.1).Nodup := by
    have := (h.1 _ (suf i)).2.sublist.map hash
    simp only [List.map_map] at this
    exact List.Nodup.sublist this (by simpa only [now, List.take_length, calls, List.reverse_reverse, comp_def] using nd)
  have dis i : ((leaves i).map (·.1)).Nodup := by
    obtain ⟨x, -, -, e⟩ := (h.1 _ (suf i)).1
    have := (hashes i).map (inj x.1 x.2)
    simp only [leaves, List.map_map] at this ⊢
    rwa [List.map_congr_left (g := L.label x.1 x.2 ∘ fun e => hash e.1) e]
  refine ⟨fun o e₁ e₂ e₃ e₄ => ⟨fun i _ => e₂ ▸ dis i, fun i _ => by rw [e₁, e₂, e₃], fun i _ n => ?_, fun i _ rows n => ?_⟩, fun i xs a e => ?_⟩
  · have : (now (i + 1)).1 = (now i).1 ∧ (now i).2 ⊆ (now (i + 1)).2 := by
      rw [e₄] at n
      rcases e : calls[i]? with _ | c
      · simp [now, List.take_add_one, e]
      · simp only [now, step e]
        rcases c with ⟨_ | _ | _ | _ | _ | _, y⟩ <;> (try cases y) <;> simp_all [view]
    rw [e₁, e₂]
    exact ⟨congrArg strip this.1, List.map_subset _ this.2⟩
  · rw [e₄] at n
    obtain ⟨t, e, rfl⟩ : ∃ t, calls[i]? = some ⟨.rotate, some t⟩ ∧ t.2.1 = rows := by
      dsimp only at n; split at n
      exacts [⟨_, ‹_›, Option.some.inj n⟩, nomatch n]
    obtain ⟨⟨f, e'⟩, pf⟩ := fact e
    have nx : now (i + 1) = (t.1, (now i).2.map fun a => (a.1, f a.1)) := by
      simp only [now, step e, view]; rw [e']; simp [now, List.zip_map']
    rw [e₁, e₂, pb, pb, nx]
    refine ⟨⟨fun y => ?_, fun y => ?_, fun r m => ?_⟩, fun r m => let ⟨s, _, _, _, _, a, b⟩ := pf r m; ⟨s, mem_made all b, a⟩⟩
    · simp [find_ne, e', leaves]
    · simp [find_ne, e', leaves, nx]
    · rw [e'] at m; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
      exact (find_mem (dis _) (a := (f a.1, val a.1)) (by simp only [leaves, nx, List.map_map]; exact List.mem_map_of_mem ha)).trans
        (find_mem (dis i) (a := (a.2, val a.1)) (List.mem_map_of_mem ha)).symm
  · obtain ⟨x, fr, e', _, _, _, _, pf⟩ := fact e
    refine ⟨by simp [e'], fun z m => ?_⟩
    obtain ⟨a', ha, rfl⟩ : ∃ a' ∈ xs, (a', lab L g x a') = z := by
      rw [e'] at m; simpa [show xs.zip (xs.map (lab L g x)) = xs.map fun a => (a, lab L g x a) by simpa using List.zip_map' (f := id)] using m
    have c := Merkle.complete _ _ _ _ T (pk i) (leaves i) (lab L g x a') ap (dis i)
    refine ⟨⟨⟨_, pb i ▸ mem_made all pf, c.2.1.symm ▸ List.mem_map_of_mem ha⟩, c.1⟩, c.2.2.trans ?_⟩
    simp only [find, leaves, List.find?_map, Option.map_map]
    congr 1
    exact List.find?_congr fun z m => by simp [fr.2.2 z m, lab, (inj _ _).eq_iff, hash]
end Vrf.Transparency.Agreement
