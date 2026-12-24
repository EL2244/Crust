import OTThreshold.Interaction.Makes

/-! # Logarithmically many levels

In a level of distillation the parties take a constant number of samples from the level below, make an announcement each, and
keep one output. So `L` levels form a tree, which has polynomially many leaves if `2 ^ L` is polynomial. The parties keep a
table of their outputs at the current level, and climb one level in each exchange. -/

noncomputable section
namespace OTThreshold
open Complexity

/-- Each party announces `say` of its output, and computes its `next` output from the old one and both announcements. -/
abbrev Source.announce {U M U' : Type} (say : U → M) (next : U × M × M → U') (S : Source U U) : Source U' U' :=
  (S.talk fun x y => (say x, say y)).map next next

open Source

/-! ## One step, many times -/

namespace Loop
variable {U M : Type} (say : U → M) (next : U × M × M → U)

/-- A party's output after the announcements `t`. -/
def replay (x : U) (t : List (M × M)) : U := t.foldl (fun x m => next (x, m)) x

/-- The announcements in the first `k` steps, if the parties start from `x` and `y`. -/
def said (x y : U) : ℕ → List (M × M)
  | 0 => []
  | k + 1 => said x y k ++ [(say (replay next x (said x y k)), say (replay next y (said x y k)))]

/-- The steps amount to one long conversation. -/
theorem covers_said (S : Source U U) (k : ℕ) : ((announce say next)^[k] S).Covers
    ((S.talk fun x y => said say next x y k).map (fun w => replay next w.1 w.2) fun w => replay next w.1 w.2) := by
  induction k with
  | zero => exact .of_views (S := S) (·, []) (·, []) rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((ih.talk _).map next next).trans <| .of_views (fun v => (v.1.1, v.1.2 ++ [v.2]))
      (fun v => (v.1.1, v.1.2 ++ [v.2])) rfl (fun _ => List.foldl_append) fun _ => List.foldl_append

theorem covers_iterate {S S' : Source U U} (h : S.Covers S') (k : ℕ) :
    ((announce say next)^[k] S).Covers ((announce say next)^[k] S') := by
  induction k generalizing S S' with
  | zero => exact h
  | succ k ih => exact ih ((h.talk _).map next next)

end Loop

section
open Loop
variable {α X Y : Type} [Coded X] [Coded Y] {e : α → Tree} {U M : α → Type} [∀ a, Coded (U a)] [∀ a, Coded (M a)] {L : α → ℕ}
  {say : ∀ a, U a → M a} {next : ∀ a, U a × M a × M a → U a} (hL : PTime e L) (hU : Bounded e U) (hM : Bounded e M)
  (hsay : PTime (ext e U) fun p => say p.1 p.2) (hnext : PTime (ext e fun a => U a × M a × M a) fun p => next p.1 p.2)
include hL hU hM hsay hnext

theorem Talks.loop : Talks e L fun a x y => said (say a) (next a) x y (L a) := by
  let Ω := Σ a, U a × U a
  let t (ω : Ω) := said (say ω.1) (next ω.1) ω.2.1 ω.2.2
  let f (ω : Ω) (k : ℕ) := say ω.1 (replay (next ω.1) ω.2.1 (t ω k))
  let g (ω : Ω) (k : ℕ) := say ω.1 (replay (next ω.1) ω.2.2 (t ω k))
  have speak : PTime (ext (ext e U) fun p => List (M p.1 × M p.1)) fun q => say q.1.1 (replay (next q.1.1) q.1.2 q.2) := by
    unfold replay
    ptime
  have merged (ω : Ω) (k : ℕ) : t ω k = .ofFn (before (fun j => (f ω j, g ω j)) k) := eq_ofFn_before rfl fun _ _ _ => rfl
  have merge {γ : Type} {c : γ → Tree} {ω : γ → Ω} {k : γ → ℕ} (hf : PTime c fun x => before (f (ω x)) (k x))
      (hg : PTime c fun x => before (g (ω x)) (k x)) : PTime c fun x => t (ω x) (k x) :=
    .congr (.ofFn (.of_listed_fin hf.listed) (hf.unlam.pair hg.unlam)) fun _ => merged ..
  refine .of_messages f g hL ?_
    (fun _ _ ω k knows own other => ptime_on speak (fun x => ⟨(ω x).1, (ω x).2.1⟩) knows (merge own other))
    (fun _ _ ω k knows own other => ptime_on speak (fun x => ⟨(ω x).1, (ω x).2.2⟩) knows (merge other own))
    ⟨fun _ _ ω _ ht => ?_, fun _ _ ω _ h => merge h.fst h.snd⟩
  · obtain ⟨b, hb, short⟩ := hM.prod hM
    refine PTime.recurrence_of_small (σ := t)
      (f := fun ω _ t => t ++ [(say ω.1 (replay (next ω.1) ω.2.1 t), say ω.1 (replay (next ω.1) ω.2.2 t))])
      (fun _ _ _ => rfl) hL.weaken .nil (by unfold replay; ptime)
      (((hL.pbound.mul (hb.add (.const 1))).add (.const 1)).pull _ ptree_ext) fun ω k le => ?_
    grw [size_enc_list_le fun m _ => short ω.1 m, merged, List.length_ofFn, le]
  · have all := ptime_of_ofFn (ht.congr fun _ => (merged ..).symm)
    exact .pair (.lam all.listed all.unlam.fst) (.lam all.listed all.unlam.snd)

theorem Makes.loop {F : ∀ a, Source X Y → Source (U a) (U a)} (h : Makes e F) (few : PBound e fun a => 2 ^ L a) :
    Makes e fun a S => (announce (say a) (next a))^[L a] (F a S) :=
  have output : PTime (ext e fun a => U a × List (M a × M a)) fun p => replay (next p.1) p.2.1 p.2.2 := by
    unfold replay
    ptime
  .of_covers (more := fun _ _ => covers_said ..) ((h.talk (.loop hL hU hM hsay hnext) few).map output output)

end

/-! ## A tree of steps

The table has an entry for each word `w` of length `n`. With `L` levels to go, that entry is the output at the node which is
named by the first `L` letters of `w`. So the table never changes its shape, and all its entries end up equal. -/

namespace Loop
variable {ι U M : Type} [Finite ι] (say : (ι → U) → M) (next : (ι → U) × M × M → U) {n L : ℕ}

/-- One level. -/
abbrev level (S : Source U U) : Source U U := announce say next (S.iid ι)

/-- The entries for the children of the node at `w`, whose names have one more letter in front. -/
def children (x : (Fin n → ι) → U) (w : Fin n → ι) (j : ι) : U := x fun i => Fin.cons (α := fun _ => ι) j w i.castSucc

/-- One level, at all the entries of a table. -/
abbrev climb : Source ((Fin n → ι) → U) ((Fin n → ι) → U) → Source ((Fin n → ι) → U) ((Fin n → ι) → U) :=
  announce (fun x w => say (children x w)) fun p w => next (children p.1 w, p.2.1 w, p.2.2 w)

/-- The table with independent samples of `S` at the nodes of depth `L`. -/
abbrev leaves (le : L ≤ n) (S : Source U U) : Source ((Fin n → ι) → U) ((Fin n → ι) → U) :=
  (S.iid (Fin L → ι)).map (fun x w => x (w ∘ Fin.castLE le)) fun y w => y (w ∘ Fin.castLE le)

/-- One climb turns a table of samples of `S` into a table of samples of the next level. -/
theorem covers_climb (lt : L < n) (S : Source U U) :
    (leaves lt.le (level say next S)).Covers (climb say next (leaves lt S)) :=
  let regroup {V : Type} (v : (Fin L → ι) → (ι → V) × M × M) :=
    (fun q : Fin (L + 1) → ι => (v (Fin.tail q)).1 (q 0), fun w : Fin n → ι => (v (w ∘ Fin.castLE lt.le)).2.1,
      fun w : Fin n → ι => (v (w ∘ Fin.castLE lt.le)).2.2)
  .of_views regroup regroup <| by
    have words := iid_words S.views ι L
    simp only [Law.iid] at words
    simp only [Law.pi_map, words]
    rfl

/-- After `L` climbs, every entry of the table holds the output of `L` levels. -/
theorem covers_levels (w : Fin n → ι) (le : L ≤ n) (S : Source U U) :
    ((level say next)^[L] S).Covers (((climb say next)^[L] (leaves le S)).map (· w) (· w)) := by
  induction L generalizing S with
  | zero =>
    refine .of_views (S := S) (S' := (leaves le S).map (· w) (· w)) (fun v _ => v) (fun v _ => v) ?_
    change (S.views.iid _).map _ = _
    rw [iid_unique S.views (Fin.elim0 : Fin 0 → ι), Law.map_map]
  | succ L ih =>
    exact (ih (Nat.le_of_succ_le le) (level say next S)).trans ((covers_iterate _ _ (covers_climb say next le S) L).map ..)

end Loop

/-- **Logarithmically many levels are efficient.** -/
theorem Makes.levels {α X Y ι U M : Type} [Coded X] [Coded Y] [Coded ι] [Coded U] [Coded M] [Finite ι] [Finite U] [Finite M]
    [Inhabited ι] {e : α → Tree} {F : α → Source X Y → Source U U} {L : α → ℕ} (h : Makes e F) (say : (ι → U) → M)
    (next : (ι → U) × M × M → U) (hL : PTime e L) (few : PBound e fun a => 2 ^ L a) :
    Makes e fun a S => (Loop.level say next)^[L a] (F a S) := by
  have words : Listed e fun a => Fin (L a) → ι := .words hL few
  refine .of_covers (more := fun a S => Loop.covers_levels say next (fun _ => default) le_rfl (F a S)) (.map ?_)
  refine .loop hL (by ptime) (by ptime) ?_ ?_ (h.iid _ words) few <;> unfold Loop.children
  · ptime [ptime_table say]
  · ptime [ptime_table next]

end OTThreshold
