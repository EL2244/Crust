import VrfRefine.Raw.Statement.Cells
import Vrf.Math.Apart
import Vrf.Math.Lazy
import Common.Tools.Given
/-! # Both worlds read one random oracle on cells -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Function Vrf.Core Vrf.Core.Proof Vrf.Math Hop
variable {S Q Z ι α γ : Type} {B : S → Type} {R : Q → Type} {V : Z → Type}

theorem tabled_random (ν : (z : Z) → PMF (V z)) : Quantum.Tabled (Env.random ν) fun _ => true := whole_tabled (whole_random ν) _
theorem law_of_fixed {E : Env Z V} (hE : Quantum.Tabled E fun _ => true) {p p' : Prog Z V α} (h : ∀ g, fixed g p = fixed g p') :
    E.law p = E.law p' := PMF.ext fun a => by
  have := pr_eq hE (p := (· = a) <$> p) (p' := (· = a) <$> p') fun g => by
    rw [← Env.law_fixed, ← Env.law_fixed, Env.law_map, Env.law_map, Env.law_fixed, Env.law_fixed, h]
  rw [Env.Pr, Env.Pr, ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Env.law_map, Env.law_map,
    ← mean_ind_true, ← mean_ind_true, mean_map, mean_map, mean_ind_eq, mean_ind_eq] at this
  exact this
theorem bind_given_map (p : PMF α) (f : α → γ) :
    (p.map f).bind (fun v => (given p (f · = v)).map (v, ·)) = p.map fun a => (f a, a) := ext_mean fun φ => by
  rw [mean_bind, mean_map (f := fun a => (f a, a))]
  have e (v : γ) : p.map f v * mean ((given p (f · = v)).map (v, ·)) φ = mean p fun y => if f y = v then φ (v, y) else 0 := by
    rw [mean_map, ← mul_mean_given p (f · = v) fun y => φ (v, y), ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f y) fun v hv => if_neg hv.symm, if_pos rfl]
theorem lazy_mapM {ν : (z : Z) → PMF (V z)} (e : ι → Z) (f : (i : ι) → V (e i) → γ) (l : List ι) (nd : (l.map e).Nodup)
    (k : List γ → Prog Z V α) (hk : ∀ v, Avoids (· ∈ l.map e) (k v)) (T : Tab V) (new : ∀ i ∈ l, T (e i) = none) :
    lazy ν (l.mapM (fun i => f i <$> call (e i)) >>= k) T = (l.mapM fun i => (ν (e i)).map (f i)).bind fun v => lazy ν (k v) T := by
  induction l generalizing k T with
  | nil => rw [List.mapM_nil, List.mapM_nil]; exact (PMF.pure_bind [] fun v => lazy ν (k v) T).symm
  | cons i l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    simp only [List.mapM_cons, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left]
    refine (lazy_ask_none _ (new i (by simp))).trans ?_
    show _ = PMF.bind (PMF.bind _ _) _
    rw [PMF.bind_bind, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    refine (ih nd.2 (fun w => k (f i v :: w)) (fun w => (hk _).mono fun z h => by simp only [List.map_cons, List.mem_cons]; exact .inr h) _
      fun j hj => ?_).trans ?_
    · rw [update_of_ne fun h => nd.1 (by rw [← h]; exact List.mem_map_of_mem hj), new j (by simp [hj])]
    · show _ = PMF.bind (PMF.bind _ _) _
      rw [PMF.bind_bind]
      refine congrArg _ (funext fun w => .trans ?_ (PMF.pure_bind _ _).symm)
      exact Vrf.Apart.lazy_congr (hk _) fun z hz => update_of_ne (fun h => hz (by simp [h])) ..
theorem noDraw_mapM (l : List ι) {f : ι → Prog Z V γ} (h : ∀ i, NoDraw (f i)) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
theorem avoids_mapM {C : Z → Prop} (l : List ι) {f : ι → Prog Z V γ} (h : ∀ i ∈ l, Avoids C (f i)) : Avoids C (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact (h i (by simp)).bind fun _ => (ih fun j hj => h j (by simp [hj])).bind fun _ => trivial
theorem eval_mapM (g : (z : Z) → V z) (l : List ι) (f : ι → Prog Z V γ) : eval g (l.mapM f) = l.map fun i => eval g (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, eval_bind, eval_pure, ih, List.map_cons]

variable (K : Cells B R) (β : (s : S) → PMF (B s)) (ν : (x : Q) → PMF (R x)) [∀ s, Inhabited (B s)]
abbrev Cell : K.C ⊕ S ⊕ Q → Type := Two (fun _ => Named R × Named B) (Two B R)
theorem pick_map (g : (x : Q) → R x) {x : Q} (d : R x) {l : List Q} (h : x ∈ l) : pick x d (l.map fun y => ⟨y, g y⟩) = g x := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    by_cases e : y = x
    · subst e; simp [pick]
    · simp only [List.map_cons, pick, dif_neg e]; exact ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))
def toCell : (y : S ⊕ Q) → Prog _ (Cell K) (Two B R y)
  | .inl s => if h : ∃ c, s ∈ K.strings c then (pick s default ·.2) <$> call (R := Cell K) (.inl h.choose)
      else call (R := Cell K) (.inr (.inl s))
  | .inr x => (K.home x).elim (call (R := Cell K) (.inr (.inr x))) fun c => (pick x (K.cut x []) ·.1) <$> call (R := Cell K) (.inl c)
abbrev Mixed := Prog (S ⊕ Q) (Two B R)
abbrev Typed := Prog (Q ⊕ K.Spare) (Two R (Cells.Spare.Ans K))
def fromRaw : (i : K.C ⊕ S ⊕ Q) → Mixed (S := S) (B := B) (R := R) (Cell K i)
  | .inl c => (fun l => (K.cuts c l, l)) <$> (K.strings c).mapM fun s => Sigma.mk s <$> call (R := Two B R) (.inl s)
  | .inr (.inl s) => if ∃ c, s ∈ K.strings c then pure default else call (R := Two B R) (.inl s)
  | .inr (.inr x) => if K.home x = none then call (R := Two B R) (.inr x) else pure (K.cut x [])
def look (c : K.C) : Typed K (Named R) := (K.points c).mapM fun x => Sigma.mk x <$> call (R := Two R (Cells.Spare.Ans K)) (.inl x)
def fromTyped : (i : K.C ⊕ S ⊕ Q) → Typed K (Cell K i)
  | .inl c => look K c >>= fun v => (v, ·) <$> call (R := Two R (Cells.Spare.Ans K)) (.inr (.inl (c, v)))
  | .inr (.inl s) => if ∃ c, s ∈ K.strings c then pure default else call (R := Two R (Cells.Spare.Ans K)) (.inr (.inr s))
  | .inr (.inr x) => if K.home x = none then call (R := Two R (Cells.Spare.Ans K)) (.inl x) else pure (K.cut x [])
def cellLaw : (i : K.C ⊕ S ⊕ Q) → PMF (Cell K i)
  | .inl c => (drawn β (K.strings c)).map fun l => (K.cuts c l, l)
  | .inr (.inl s) => if ∃ c, s ∈ K.strings c then .pure default else β s
  | .inr (.inr x) => if K.home x = none then ν x else .pure (K.cut x [])
def spare : (z : K.Spare) → PMF (Cells.Spare.Ans K z) := (K.bridge β).ζ
/-- The world on strings, with a further oracle at the points with no home. -/
def rawHost : (y : S ⊕ Q) → Mixed (S := S) (B := B) (R := R) (Two B R y)
  | .inl s => call (R := Two B R) (.inl s)
  | .inr x => if K.home x = none then call (R := Two B R) (.inr x) else left ((K.bridge β).read x)
def typedHost : (y : S ⊕ Q) → Typed K (Two B R y)
  | .inl s => if h : ∃ c, s ∈ K.strings c then look K h.choose >>= fun v =>
        pick s default <$> call (R := Two R (Cells.Spare.Ans K)) (.inr (.inl (h.choose, v)))
      else call (R := Two R (Cells.Spare.Ans K)) (.inr (.inr s))
  | .inr x => call (R := Two R (Cells.Spare.Ans K)) (.inl x)
theorem ideal_cells (p : Mixed (S := S) (B := B) (R := R) α) : (K.bridge β).ideal p = aside (spare K β) (p.via (typedHost K)) := by
  refine congrArg (aside _) (.trans (congrArg (fun h => Prod.fst <$> p.serve h ()) (funext fun y => funext fun t => ?_))
    ((congrArg (Prod.fst <$> ·) (serve_still (typedHost K) p ())).trans (by simp)))
  cases y <;> rfl

variable {K β ν} {k : ℕ}
theorem law_raw (h : K.Sound β ν k) (p : Prog _ (Cell K) α) :
    (Env.random (twoLaws β ν)).law (p.via (fromRaw K)) = (Env.random (cellLaw K β ν)).law p := by
  refine Vrf.Apart.law_eq (C := fun
    | .inl c, z => ∃ s ∈ K.strings c, z = .inl s | .inr (.inl s), z => (¬ ∃ c, s ∈ K.strings c) ∧ z = .inl s
    | .inr (.inr x), z => z = .inr x) ?_ ?_ ?_ ?_ p
  · rintro (c | s | x)
    · exact noDraw_map _ (noDraw_mapM _ fun _ _ => trivial)
    all_goals (dsimp only [fromRaw]; split; all_goals first | trivial | exact fun _ => trivial)
  · rintro (c | s | x)
    · exact (avoids_mapM _ fun s hs => (Avoids.call fun n => n ⟨s, hs, rfl⟩).map _).map _
    · dsimp only [fromRaw]; split; exacts [trivial, Avoids.call fun n => n ⟨‹_›, rfl⟩]
    · dsimp only [fromRaw]; split; exacts [Avoids.call fun n => n rfl, trivial]
  · rintro (c | s | x) (c' | s' | x') z a b <;> dsimp only at a b
    · obtain ⟨s, m, rfl⟩ := a; obtain ⟨s', m', e⟩ := b; cases e; rw [h.apart _ _ _ m m']
    · obtain ⟨s, m, rfl⟩ := a; obtain ⟨n, e⟩ := b; cases e; exact absurd ⟨_, m⟩ n
    · obtain ⟨s, m, rfl⟩ := a; cases b
    · obtain ⟨s, m, rfl⟩ := b; obtain ⟨n, e⟩ := a; cases e; exact absurd ⟨_, m⟩ n
    · obtain ⟨_, rfl⟩ := a; cases b.2; rfl
    · obtain ⟨_, rfl⟩ := a; cases b
    · obtain ⟨s, m, rfl⟩ := b; cases a
    · obtain ⟨_, rfl⟩ := b; cases a
    · subst a; cases b; rfl
  · rintro (c | s | x)
    · refine (lazy_mapM (ν := twoLaws β ν) Sum.inl Sigma.mk _ ((h.once c).1.map Sum.inl_injective)
        (fun l => pure (K.cuts c l, l)) (fun _ => trivial) _ fun _ _ => rfl).trans ?_
      rfl
    all_goals (dsimp only [fromRaw, cellLaw]; split; all_goals first | rfl | exact PMF.bind_pure _)
theorem law_typed (h : K.Sound β ν k) (p : Prog _ (Cell K) α) :
    (Env.random (twoLaws ν (spare K β))).law (p.via (fromTyped K)) = (Env.random (cellLaw K β ν)).law p := by
  refine Vrf.Apart.law_eq (C := fun
    | .inl c, z => (∃ x ∈ K.points c, z = .inl x) ∨ ∃ v, z = .inr (.inl (c, v)) | .inr (.inl s), z => z = .inr (.inr s)
    | .inr (.inr x), z => K.home x = none ∧ z = .inl x) ?_ ?_ ?_ ?_ p
  · rintro (c | s | x)
    · exact noDraw_bind (noDraw_mapM _ fun _ _ => trivial) fun _ _ => trivial
    all_goals (dsimp only [fromTyped]; split; all_goals first | trivial | exact fun _ => trivial)
  · rintro (c | s | x)
    · exact (avoids_mapM _ fun s hs => (Avoids.call fun n => n (.inl ⟨s, hs, rfl⟩)).map _).bind fun v =>
        (Avoids.call fun n => n (.inr ⟨v, rfl⟩)).map _
    · dsimp only [fromTyped]; split; exacts [trivial, Avoids.call fun n => n rfl]
    · dsimp only [fromTyped]; split; exacts [Avoids.call fun n => n ⟨‹_›, rfl⟩, trivial]
  · have away {c x} (m : x ∈ K.points c) (n : K.home x = none) : False := by rw [(h.homes _ _).2 m] at n; cases n
    rintro (c | s | x) (c' | s' | x') z a b <;> dsimp only at a b
    · rcases a with ⟨x, m, rfl⟩ | ⟨v, rfl⟩ <;> rcases b with ⟨x', m', e⟩ | ⟨v', e⟩ <;> cases e
      · rw [Option.some.inj (((h.homes _ _).2 m).symm.trans ((h.homes _ _).2 m'))]
      · rfl
    · rcases a with ⟨x, m, rfl⟩ | ⟨v, rfl⟩ <;> cases b
    · rcases a with ⟨x, m, rfl⟩ | ⟨v, rfl⟩ <;> cases b.2; exact (away m b.1).elim
    · rcases b with ⟨x, m, rfl⟩ | ⟨v, rfl⟩ <;> cases a
    · subst a; cases b; rfl
    · subst a; cases b.2
    · rcases b with ⟨x, m, rfl⟩ | ⟨v, rfl⟩ <;> cases a.2; exact (away m a.1).elim
    · subst b; cases a.2
    · obtain ⟨_, rfl⟩ := a; cases b.2; rfl
  · rintro (c | s | x)
    · refine (lazy_mapM (ν := twoLaws ν (spare K β)) Sum.inl Sigma.mk _ ((h.once c).2.1.map Sum.inl_injective)
        _ (fun v => (Avoids.call (by simp)).map _) _ fun _ _ => rfl).trans ?_
      exact (congrArg (PMF.bind · _) (h.law c).symm).trans (bind_given_map _ _)
    all_goals (dsimp only [fromTyped, cellLaw]; split; all_goals first | rfl | exact PMF.bind_pure _)

theorem fixed_of_eval {g : (z : Z) → V z} {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') (e : eval g p = eval g p') :
    fixed g p = fixed g p' := by rw [fixed_eval _ h, fixed_eval _ h', e]
theorem noDraw_read (x) : NoDraw ((K.bridge β).read x) := noDraw_map _ (noDraw_mapM _ fun _ _ => trivial)
theorem eval_read (G : (s : S) → B s) (x) : eval G ((K.bridge β).read x) = K.cut x (((K.home x).elim [] K.strings).map fun s => ⟨s, G s⟩) := by
  simp only [Cells.bridge, eval_map, eval_mapM, eval_call]
theorem core (h : K.Sound β ν k) (p : Mixed (S := S) (B := B) (R := R) α) : (Env.random (twoLaws β ν)).law (p.via (rawHost K β)) =
    (Env.random ν).law ((K.bridge β).ideal p) := by
  rw [ideal_cells, law_aside, law_random_two]
  refine .trans ?_ ((law_raw h (p.via (toCell K))).trans ((law_typed h _).symm.trans ?_)) <;> rw [via_via] <;>
    refine law_of_fixed (tabled_random _) fun g => Vrf.Lazy.fixed_via_congr g ?_ p
  · rintro (s | x)
    · dsimp only [rawHost, toCell]
      split
      · rename_i m
        rw [Common.via_map, via_call]
        refine fixed_of_eval (noDraw_call _) (noDraw_map _ (noDraw_map _ (noDraw_mapM _ fun _ _ => trivial))) ?_
        simp only [fromRaw, eval_map, eval_mapM, eval_call]
        exact (pick_map (fun s => g (.inl s)) _ m.choose_spec).symm
      · rw [via_call, fromRaw, if_neg ‹_›]
    · dsimp only [rawHost, toCell]
      rcases e : K.home x with _ | c
      · rw [if_pos rfl, Option.elim, via_call, fromRaw, if_pos e]
      · rw [if_neg nofun, Option.elim, Common.via_map, via_call]
        refine fixed_of_eval (noDraw_via (noDraw_read x) fun _ _ => trivial)
          (noDraw_map _ (noDraw_map _ (noDraw_mapM _ fun _ _ => trivial))) ?_
        rw [left, eval_via, eval_read, e]
        simp only [fromRaw, eval_map, eval_mapM, eval_call, Cells.cuts]
        exact (pick_map (fun x => K.cut x _) _ ((h.homes _ _).1 e)).symm
  · rintro (s | x)
    · dsimp only [typedHost, toCell]
      split
      · rw [Common.via_map, via_call, fromTyped]; simp only [_root_.map_bind, Functor.map_map]
      · rw [via_call, fromTyped, if_neg ‹_›]
    · dsimp only [typedHost, toCell]
      rcases e : K.home x with _ | c
      · rw [Option.elim, via_call, fromTyped, if_pos e]
      · rw [Option.elim, Common.via_map, via_call]
        refine fixed_of_eval (noDraw_map _ (noDraw_bind (noDraw_mapM _ fun _ _ => trivial) fun _ _ => trivial)) (noDraw_call _) ?_
        simp only [fromTyped, look, eval_map, eval_bind, eval_mapM, eval_call]
        exact pick_map (fun x => g (.inl x)) _ ((h.homes _ _).1 e)
end VrfRefine.Raw.Proof
