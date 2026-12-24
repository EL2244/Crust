import AnyHardCode.Exponential.Cycle.TwoCycles

/-! # A lost pivot forces many images (Lemma 13.10)

If the pivot can be moved to `h` options that are kept, then either these moves send `s` to different points, or the pivot is
kept as well. The batches of the side `true` supply the paper's inner cells, and those of the side `false` its outer cells. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Equiv.Perm Finset

namespace Setting
variable {c : ℕ} (S : Setting c)

/-- The anchors `z`, and the options of the batches in `T`. -/
@[efficient] def still (T : Finset (Bool × Fin S.h)) : Finset S.W :=
  univ.filter fun w => (∃ β γ, w = S.anchor (.pair none β γ)) ∨ ∃ b ∈ T, S.batchOf w = some b

/-- The batches of one side. -/
@[efficient] def side (β : Bool) : Finset (Bool × Fin S.h) := univ.filter fun b => b.1 = β

section
variable {S} {T T' : Finset (Bool × Fin S.h)} {b : Bool × Fin S.h} {v w : S.W}

@[simp] theorem mem_side {β : Bool} : b ∈ S.side β ↔ b.1 = β := by simp [side]

@[simp] theorem anchor_mem_still {a : Anchor} : S.anchor a ∈ S.still T ↔ ∃ β γ, a = .pair none β γ := by
  simp [still, -Bool.exists_bool]

theorem mem_still_iff (h : S.batchOf w = some b) : w ∈ S.still T ↔ b ∈ T := by
  have option (a : Anchor) : w ≠ S.anchor a := by rintro rfl; simp at h
  simp [still, h, option, -Prod.exists]

theorem still_mono (subset : T ⊆ T') (h : w ∈ S.still T) : w ∈ S.still T' :=
  mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.imp_right (Exists.imp fun _ => And.imp_left (subset ·))⟩

theorem real_of_still (h : w ∈ S.still T) : w ∈ S.real :=
  mem_real.2 (by constructor <;> rintro rfl <;> simp [Anchor.pair] at h)

/-- Swapping the pivot with an option of another batch leaves these names alone. -/
theorem swap_still (batch : S.batchOf v = some b) (outside : b ∉ T) (h : w ∈ S.still T) : swap (S.anchor .pivot) v w = w :=
  swap_apply_of_ne_of_ne (by rintro rfl; simp [Anchor.pair] at h) (by rintro rfl; exact outside ((mem_still_iff batch).1 h))

end

/-- Lemma 13.3 for families that move the pivot to a kept option, one family for each batch of the side `β`. -/
@[efficient] def countKept {I : Fin S.h → Type} [∀ m, Fintype (I m)] [∀ m, Coded (I m)] {j total : ℕ} {s : S.P}
    {B₀ B₁ B₂ : Finset S.P} (β : Bool) (T T' : Finset (Bool × Fin S.h)) (w : ∀ m, I m → S.W)
    (sum : 0 < j ∧ j * S.h = total) (batch : ∀ m a, S.batchOf (w m a) = some (β, m))
    (batches : (∀ m, (β, m) ∈ T ∧ (β, m) ∉ T') ∧ T' ⊆ T) (points : B₁ ⊆ insert s B₀ ∧ B₂ ⊆ B₀) :
    (⋀ m, ⋁ a, S.kept none (w m a) B₁ ⋏ S.images j (swap (S.anchor .pivot) (w m a))
      (insert (S.anchor .pivot) (S.still (T.erase (β, m)))) s B₀ (S.kept none (S.anchor .pivot) B₁)) ⊢
      S.images total 1 (S.still T') s B₂ (S.kept none (S.anchor .pivot) B₁) :=
  have pairs (m a γ δ) : swap (S.anchor .pivot) (w m a) (S.anchor (.pair none γ δ)) = S.anchor (.pair none γ δ) :=
    swap_still (batch m a) (notMem_empty _) (anchor_mem_still.2 ⟨γ, δ, rfl⟩)
  (derive families => families.map fun _ family => family.cases fun a => assume kept & images =>
    kept.cases fun γ cycle => .intro (a, γ) (cycle.cast (by simp only [swap_apply_left, pairs]) & images)) ≫
  S.count (E := fun m => I m × Bool) (fun m e => swap (S.anchor .pivot) (w m e.1)) (fun _ _ => S.anchor .pivot)
    (fun _ e => S.anchor (.pair none e.2 true)) (fun _ e => S.anchor (.pair none e.2 false))
    (fun m => insert (S.anchor .pivot) (S.still (T.erase (β, m)))) sum
    (fun m e => by
      have inside (γ δ T) : S.anchor (.pair none γ δ) ∈ insert (S.anchor .pivot) (S.still T) :=
        mem_insert_of_mem (anchor_mem_still.2 ⟨γ, δ, rfl⟩)
      simp only [forall_mem_insert, mem_singleton, forall_eq, swap_apply_left, pairs, inside, mem_insert_self, and_self,
        implies_true, and_true, true_and]
      intro m' other e'
      have mem : w m e.1 ∈ S.still (T.erase (β, m')) :=
        (mem_still_iff (batch m e.1)).2 (by simp [other.symm, batches.1 m])
      exact ⟨mem_insert_of_mem mem, swap_still (batch m' e'.1) (notMem_erase _ _) mem⟩)
    (fun m e _ hv => ⟨mem_insert_of_mem (still_mono (subset_erase.2 ⟨batches.2, (batches.1 m).2⟩) hv),
      swap_still (batch m e.1) (batches.1 m).2 hv⟩) points
    fun _ e => derive cycle => .intro e.2 cycle

/-- Of two good options, each with some further property `X`, one is kept. -/
@[efficient] def duel {I : Bool → Type} [∀ β, Fintype (I β)] [∀ β, Coded (I β)] {B : Finset S.P} (κ : Option Bool)
    (w : ∀ β, I β → S.W) (X : ∀ β, I β → Line F2) (distinct : (∀ β a, S.Movable (w β a)) ∧ ∀ a a', w true a ≠ w false a') :
    S.background B ⋏ (⋀ β, ⋁ a, S.good (w β a) B ⋏ X β a) ⊢
      ⋀ s, ⋁ x : Σ β, I β, X x.1 x.2 ⋏ S.kept κ (w x.1 x.2) (insert s B) :=
  derive background & options => (pairCases _ _ ⟮options.at true, options.at false⟯).cases fun a =>
    assume (good & first) & (good' & second) =>
      (S.eitherKept κ B _ _ ⟨distinct.1 _ _, distinct.1 _ _, distinct.2 a.1 a.2⟩ ⟮background, good, good'⟯).map
        fun _ kept => kept.elim (fun kept => .intro ⟨true, a.1⟩ (first & kept)) fun kept => .intro ⟨false, a.2⟩ (second & kept)

/-- A name that has a 3-cycle with a row or column of the anchors `u` can be moved to either anchor in it. -/
@[efficient] def toPair (κ : Bool) (w : S.W) (B : Finset S.P) (T : Finset (Bool × Fin S.h))
    (free : S.Movable w ∧ w ∉ S.still T) :
    S.kept (some κ) w B ⊢ ⋁ β, ⋀ γ, S.claim (swap w (S.anchor (.pair (some κ) β γ))) (insert w (S.still T)) B.diag :=
  have movable (β γ) := free.1 _ (Anchor.pair_ne_pivot (some κ) β γ)
  have apart {v} (h : v ∈ S.still T) : v ≠ w ∧ ∀ β γ, v ≠ S.anchor (.pair (some κ) β γ) :=
    ⟨ne_of_mem_of_not_mem h free.2, by rintro β γ rfl; cases κ <;> simp [Anchor.pair] at h⟩
  inGate _ fun β => each fun γ =>
    if first : γ = true then S.widen <| forall_mem_insert .. |>.2
      ⟨by simp [first, threeCycle, swap_apply_of_ne_of_ne, movable],
        fun v h => by simp [threeCycle, swap_apply_of_ne_of_ne, apart h]⟩
    else S.invert <| forall_mem_insert .. |>.2
      ⟨by simp [Bool.eq_false_iff.2 first, threeCycle], fun v h => by simp [threeCycle, swap_apply_of_ne_of_ne, apart h]⟩

/-- A symmetry over `B` moves the pivot to `w`, and leaves alone the batches other than `b`. -/
@[efficient] abbrev receives (w : S.W) (b : Bool × Fin S.h) (B : Finset S.P) : Line F2 :=
  S.claim (swap (S.anchor .pivot) w) (insert (S.anchor .pivot) (S.still (univ.erase b))) B.diag

/-- A row meets a column. So if the pivot is kept with a row and an option with a column, the option can receive the
pivot. -/
@[efficient] def movePivot {w : S.W} {b : Bool × Fin S.h} {B : Finset S.P} (option : S.Movable w ∧ S.batchOf w = some b) :
    S.kept (some true) (S.anchor .pivot) B ⋏ S.kept (some false) w B ⊢ S.receives w b B :=
  derive row & column =>
    have row := S.toPair true _ B (univ.erase b) (by simp [Anchor.pair]) ⟮row⟯
    have column := S.toPair false w B (univ.erase b) ⟨option.1, by simp [mem_still_iff option.2]⟩ ⟮column⟯
    (pairCases _ _ ⟮row, column⟯).cases fun β => assume row & column =>
      S.divide (forall_mem_insert .. |>.2 ⟨by simp [Anchor.pair], fun v h => by
        have apart : v ≠ w ∧ v ≠ S.anchor .pivot ∧ v ≠ S.anchor (.u β.1 β.2) := by
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [Anchor.pair, mem_still_iff option.2] at h
        simp [swap_apply_of_ne_of_ne, Anchor.pair, apart, h]⟩) (by grind) ⟮column.at β.1, row.at β.2⟯

/-- Some symmetry that fixes `B` and the inner cells takes `p` to `p'`, and the pivot is kept when both are fixed. This is
the paper's `Y`. -/
@[efficient] abbrev detour (B : Finset S.P) (p p' : S.P) : Line F2 :=
  S.claim 1 (S.still (S.side true)) (insert (p, p') B.diag) ⋏
    S.kept (some true) (S.anchor .pivot) (insert p' (insert p B))

/-- The options of one of the four inner cells of batch `m`. -/
abbrev Inner (m : Fin S.h) (β γ : Bool) : Type := S.Opt ((true, m), .inr (β, γ))

/-- In each of two pairs of inner cells, some good option can receive the pivot over `B + p'`. -/
@[efficient] def innerPair (B : Finset S.P) (p' : S.P) (m : Fin S.h) (β : Bool) :
    S.background B ⋏ S.kept (some true) (S.anchor .pivot) (insert p' B) ⊢
      ⋁ a : Σ γ, S.Inner m β γ, S.good a.2.1 B ⋏ S.receives a.2.1 (true, m) (insert p' B) :=
  derive background & pivot =>
    have options : ⋀ γ, ⋁ a : S.Inner m β γ, S.good a.1 B ⋏ S.good a.1 B :=
      .all fun γ => (background.left.right.at ((true, m), .inr (β, γ))).map fun _ good => good & good
    have winner := S.duel (I := S.Inner m β) (some false) (fun _ a => a.1) (fun _ a => S.good a.1 B)
      ⟨fun _ _ => by simp, fun _ _ => by simp⟩ ⟮background, options⟯
    (winner.at p').map fun _ => assume good & kept => good & S.movePivot (by simp) ⟮pivot, kept⟯

/-- One of these two options is kept over `B + p' + s`, since the detour takes this set to one of the form `B + p + t`. -/
@[efficient] def innerOption (B : Finset S.P) (p p' : S.P) (m : Fin S.h) :
    S.background (insert p B) ⋏ S.detour B p p' ⊢ ⋀ s, ⋁ a : Σ β γ, S.Inner m β γ,
      S.kept none a.2.2.1 (insert s (insert p' B)) ⋏ S.receives a.2.2.1 (true, m) (insert p' (insert p B)) :=
  derive background & (detour & pivot) =>
    have options := Known.all fun β => S.innerPair (insert p B) p' m β ⟮background, pivot⟯
    have winners := S.duel (I := fun β => Σ γ, S.Inner m β γ) none (fun _ a => a.2.1)
      (fun _ a => S.receives a.2.1 (true, m) (insert p' (insert p B))) ⟨fun _ _ => by simp, fun _ _ => by simp⟩
      ⟮background, options⟯
    have back : S.claim 1 (S.still (S.side true)) (insert (p', p) B.diag) := S.invert (by simp) ⟮detour⟯
    .all fun s => (S.extend s ⟮back⟯).lookUp winners fun _ back winner => winner.map fun a => assume receives & kept =>
      S.pullKept none ⟨⟨(mem_still_iff (S.batchOf_option a.2.2)).2 (by simp), rfl⟩,
        fun β γ => ⟨anchor_mem_still.2 ⟨β, γ, rfl⟩, rfl⟩⟩ ⟮back, kept⟯ & receives

/-- **Lemma 13.10(a).** Each point `s` has `h` images over `B + p`, unless the pivot is kept over `B + p' + s`. -/
@[efficient] def manyImages (B : Finset S.P) (p p' : S.P) :
    S.background (insert p B) ⋏ S.detour B p p' ⊢ ⋀ s, S.images S.h 1 (S.still (S.side false)) s (insert p B)
      (S.kept none (S.anchor .pivot) (insert s (insert p' B))) :=
  derive premises =>
    have options := Known.all fun m => S.innerOption B p p' m ⟮premises⟯
    .all fun s =>
      have families := options.map fun _ option => (option.at s).map fun _ => assume kept & receives =>
        kept & S.oneImage s (S.kept none (S.anchor .pivot) (insert s (insert p' B))) ⟮receives⟯
      S.countKept (I := fun m => Σ β γ, S.Inner m β γ) true univ (S.side false) (fun _ a => a.2.2.1) ⟨one_pos, one_mul _⟩
        (fun _ _ => by simp) (by simp) (by grind) ⟮families⟯

end Setting

end AnyHardCode
