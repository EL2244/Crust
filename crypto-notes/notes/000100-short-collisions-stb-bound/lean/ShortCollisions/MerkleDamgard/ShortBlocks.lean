import ShortCollisions.MerkleDamgard.Typical
import Shared.Probability.Part

/-!
# Blocks of `2 lg N` bits are enough

The `S` runs use at most `S T` blocks, and a random map to `(S T)²` shorter blocks usually keeps these distinct. This is why the bounds
do not depend on `M`.
-/

noncomputable section
namespace ShortCollisions.MD
open Fintype

variable {V Block Short : Type} {S T B : ℕ} (g : Block → Short)

/-- The same run, with `g` applied to every block. -/
def renameRun (A : Strategy (V × Block) V (List (V × Block))) : Strategy (V × Short) V (List (V × Short)) :=
  ⟨fun l => Prod.map id g (A.next l), fun l => (A.output l).map (Prod.map id g)⟩

section
variable (A : Strategy (V × Block) V (List (V × Block))) (H : V × Short → V) (t : ℕ)

theorem view_renameRun : (renameRun g A).view H t = A.view (H ∘ Prod.map id g) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Strategy.view, ih]; rfl

theorem result_renameRun : (renameRun g A).result H t = (A.result (H ∘ Prod.map id g) t).map (Prod.map id g) := by
  rw [Strategy.result, view_renameRun]; rfl

end

/-- The same for the runs on all the salts. -/
def rename (finder : Finder (V × Block) V V T B) : Finder (V × Short) V V T B where
  run a := renameRun g (finder.run a)
  short a H := by rw [result_renameRun, List.length_map]; exact finder.short a _
  asks a H q hq := by
    rw [result_renameRun] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨t, lt, rfl⟩ := finder.asks a _ x hx
    exact ⟨t, lt, by rw [Strategy.query, view_renameRun]; rfl⟩

/-- A winning run still wins after the renaming, if `g` keeps the blocks that it queries distinct. -/
theorem wins_rename {finder : Finder (V × Block) V V T B} {H : V × Short → V} {a : V}
    (inj : ∀ x y, (finder.run a).Asks (H ∘ Prod.map id g) T x → (finder.run a).Asks (H ∘ Prod.map id g) T y →
      g x.2 = g y.2 → x.2 = y.2) :
    finder.Wins (construction V Block) (H ∘ Prod.map id g) a → (rename g finder).Wins (construction V Short) H a := by
  have walk (u : V) (m : List Block) : (construction V Short).walk H u (m.map g) =
      ((construction V Block).walk (H ∘ Prod.map id g) u m).map (Prod.map id g) := by
    induction m generalizing u with
    | nil => rfl
    | cons b m ih => simp [Iterated.walk, ih]
  have distinct (m m' : List Block) (u u' : V) (h : IsWalk (H ∘ Prod.map id g) ((finder.run a).Asks (H ∘ Prod.map id g) T) u m)
      (h' : IsWalk (H ∘ Prod.map id g) ((finder.run a).Asks (H ∘ Prod.map id g) T) u' m') (e : m.map g = m'.map g) : m = m' := by
    induction m generalizing m' u u' with
    | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
    | cons b m ih =>
      obtain _ | ⟨b', m'⟩ := m'
      · simp at e
      · exact congrArg₂ _ (inj _ _ h.1 h'.1 (List.cons.inj e).1) (ih _ _ _ h.2 h'.2 (List.cons.inj e).2)
  rintro ⟨m, m', ⟨ne, len, len', hash⟩, sub, sub'⟩
  refine ⟨m.map g, m'.map g, ⟨fun e => ne (distinct m m' a a ?_ ?_ e), by simpa using len, by simpa using len', ?_⟩, ?_⟩
  · exact isWalk_iff.2 fun x hx => finder.asks a _ x (sub hx)
  · exact isWalk_iff.2 fun x hx => finder.asks a _ x (sub' hx)
  · simpa [Iterated.hash, Iterated.final, List.foldl_map] using hash
  · simp only [walk, rename, result_renameRun]
    exact ⟨List.map_subset _ sub, List.map_subset _ sub'⟩

variable [Fintype V] [Nonempty V] [Fintype Block] [Fintype Short] [Nonempty Short]

/-- The birthday bound: half of all maps keep the blocks in `K` distinct. -/
theorem pr_injOn_ge (K : Finset Block) (room : K.card ^ 2 ≤ card Short) :
    1 / 2 ≤ (unif (Block → Short)).pr fun g => Set.InjOn g K := by
  have birthday := pr_not_injective_le_choose (ι := K) (α := Short)
  have few : (K.card.choose 2 : ℝ) / card Short ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.2 card_pos), Nat.cast_choose_two]
    linarith [show (K.card : ℝ) ^ 2 ≤ card Short by exact_mod_cast room, K.card.cast_nonneg (α := ℝ)]
  rw [Law.pr_not, card_coe, ← pr_unif_comp (law_restrict Subtype.val_injective) Function.Injective] at birthday
  exact le_trans (by linarith) (Law.pr_mono _ (E := fun g : Block → Short => Function.Injective fun b : K => g b)
    fun _ => Set.injOn_iff_injective.2)

/-- **Shortening the blocks** costs the `S` runs together a factor of two. -/
theorem exists_short_blocks (room : (S * T) ^ 2 ≤ card Short) (finder : Finder (V × Block) V V T B) :
    ∃ short : Finder (V × Short) V V T B, ((unif (V × Block → V)).ex fun H => finder.chance (construction V Block) H ^ S) / 2 ≤
      (unif (V × Short → V)).ex fun H => short.chance (construction V Short) H ^ S := by
  classical
  -- Take a renaming that is as good as a random one, and compare the two sides for fixed salts `a`.
  obtain ⟨g, best⟩ := (unif (Block → Short)).exists_ex_le fun g =>
    (unif (V × Short → V)).ex fun H => (rename g finder).chance (construction V Short) H ^ S
  refine ⟨rename g finder, le_trans ?_ best⟩
  have power (wins : V → Prop) : (unif V).pr wins ^ S = (unif (Fin S → V)).ex fun a => ind (∀ ρ, wins (a ρ)) := by
    rw [ex_ind, pr_unif_forall, card_fin]
  simp only [Finder.chance, power, Law.ex_comm _ (unif (Fin S → V))]
  rw [← Law.ex_div_const]
  refine Law.ex_mono _ fun a => ?_
  let E := offlineQueries (fun ρ => finder.run (a ρ)) T
  let K (H : V × Block → V) : Finset (V × Block) := Finset.univ.image (E.query H)
  let keeps (g : Block → Short) (H : V × Block → V) : Prop := Set.InjOn g ((K H).image Prod.snd)
  -- Half of the time `g` keeps the blocks of the transcript distinct, and then the renamed runs win too.
  calc _ ≤ (unif (V × Block → V)).ex fun H => (unif (Block → Short)).ex fun g =>
          ind ((∀ ρ, finder.Wins (construction V Block) H (a ρ)) ∧ keeps g H) := by
        simp only [← Law.ex_div_const, ind_and, Law.ex_const_mul]
        refine Law.ex_mono _ fun H => (div_eq_mul_one_div _ _).le.trans (ind_mul_le_ind_mul fun _ => pr_injOn_ge _ ?_)
        exact (Nat.pow_le_pow_left (Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))) 2).trans room
    _ ≤ _ := by
        rw [Law.ex_comm]
        refine Law.ex_mono _ fun g => le_trans (pr_le_of_fibres E.Same (fun H => E.Same (H ∘ Prod.map id g)) zero_le_one ?_)
          (one_mul _).le
        rintro H₀ - ⟨won, inj⟩
        have blocks {x y} (hx : x ∈ K H₀) (hy : y ∈ K H₀) (e : g x.2 = g y.2) : x.2 = y.2 :=
          inj (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) e
        have same (H) : E.Same H₀ H ↔ ∀ x : K H₀, H x = H₀ x := by
          simp only [Subtype.forall, K, Finset.forall_mem_image, Finset.mem_univ, forall_const]; rfl
        simp only [classes_eq_iff E.same_equivalence, one_mul]
        -- The transcript has the same probability before and after the renaming.
        rw [Law.pr_congr _ same, pr_fun_forall_eq Subtype.val_injective, ← pr_fun_forall_eq
          (x := fun x : K H₀ => Prod.map id g x.1) (fun x y e =>
            Subtype.ext (Prod.ext (Prod.ext_iff.1 e).1 (blocks x.2 y.2 (Prod.ext_iff.1 e).2))) (H₀ ·)]
        refine Law.pr_mono _ fun H agree => ?_
        have agree := (same (H ∘ Prod.map id g)).2 agree
        have views := Exploration.inOrder_same.1 agree
        have asked {ρ x} (h : (finder.run (a ρ)).Asks (H ∘ Prod.map id g) T x) : x ∈ K H₀ := by
          obtain ⟨t, lt, e⟩ := Strategy.asks_eq (views ρ) ▸ h
          exact Finset.mem_image.2 ⟨(ρ, ⟨t, lt⟩), Finset.mem_univ _, e⟩
        exact ⟨agree, fun ρ => wins_rename g (fun x y hx hy => blocks (asked hx) (asked hy))
          (finder.wins_of_view_eq _ (views ρ) (won ρ))⟩

end ShortCollisions.MD
