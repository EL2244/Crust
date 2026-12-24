import SixRounds.Birthday.Risk.Random

/-!
# Both moves consist of trials

The `2 w` entries that fill a gap are determined by the vertex in its middle, which is uniform. Seen from either end of the gap,
the first `w` of them are therefore distributed like successive draws.
-/

noncomputable section
namespace SixRounds.Birthday.State
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {d : Bool} {s : State net} {c : Link r K X}

/-- A step of a path, read backwards. -/
theorem exists_step_back {B : List (Entry r Tag W)} {σ τ : Vertex r K X} {y : W} (pos : 0 < ahead d σ)
    (mem : (net.point d σ, y) ∈ B) (next : net.next d σ y = τ) :
    ∃ y', (net.point (!d) τ, y') ∈ net.both B ∧ net.next (!d) τ y' = σ :=
  next ▸ ⟨_, by rw [net.point_next pos]; exact flip_mem_both (mem_both.2 (.inl mem)), net.next_next pos y⟩

theorem round_eq_of_level {σ : Vertex r K X} {i : Fin r} (h : before d i + ahead d σ = r) : (net.point d σ).1 = i :=
  before_injective (d := d) (by have := before_not d i; have := net.round_point (d := d) (σ := σ) (by omega); omega)

variable [Finite W] [Nonempty W]

/-! ## A uniform path from `a` to `b` -/

section
variable {C : Finset (Point r Tag W)} {a b : Vertex r K X} {i : Fin r} (chosen : net.point d a ∈ C)
  (chosen' : net.point (!d) b ∈ C)
include chosen chosen'

/-- Of two entries, the first is drawn at `a`, and the second might as well have been drawn at `b`. -/
theorem hasTrial_of_two {B : W → List (Entry r Tag W)} (gap : ahead d a + ahead (!d) b = r + 2)
    (path : ∀ y, ∃ y₂, B y = net.path d a [y, y₂] ∧ net.walk d a [y, y₂] = b)
    (round : r ≤ before d i + ahead d a ∧ before d i + ahead d a < r + 2) : net.HasTrial C B i := by
  have := ahead_le (!d) b
  have steps (y) : ∃ y', (net.point d a, y) ∈ net.both (B y) ∧ (net.point (!d) b, y') ∈ net.both (B y) ∧
      net.next (!d) b y' = net.next d a y := by
    obtain ⟨y₂, eq, arrive⟩ := path y
    have := net.ahead_next (d := d) (σ := a) (by omega) y
    obtain ⟨y', h⟩ := exists_step_back (B := B y) (σ := net.next d a y) (y := y₂) (d := d) (net := net)
      (by omega) (by simp [eq, Network.path]) arrive
    exact ⟨y', mem_both.2 (.inl (by simp [eq, Network.path])), h⟩
  choose y' first last meet using steps
  have uniform : law y' = unif W := law_bijective <| Finite.injective_iff_bijective.1 fun y₁ y₂ h =>
    net.word_next_injective (d := d) (σ := a) (by omega) (by simp only [← meet, h])
  have := before_not d i
  by_cases h : before d i + ahead d a = r
  · exact ⟨_, .drawn chosen law_id, fun y => ⟨first y, round_eq_of_level h⟩⟩
  · exact ⟨_, .drawn chosen' uniform, fun y => ⟨last y, round_eq_of_level (by omega)⟩⟩

/-- Of four Feistel entries, the first two are drawn from `a` on, and the last two might as well have been drawn from `b` on. -/
theorem hasTrial_of_four {B : W × W → List (Entry r Tag W)} (w : net.w = 2) (gap : ahead d a + ahead (!d) b = r + 4)
    (path : ∀ p, ∃ y₃ y₄, B p = net.path d a [p.1, p.2, y₃, y₄] ∧ net.walk d a [p.1, p.2, y₃, y₄] = b)
    (round : r ≤ before d i + ahead d a ∧ before d i + ahead d a < r + 4) : net.HasTrial C B i := by
  have := ahead_le d a
  have := ahead_le (!d) b
  have one := net.ahead_next (d := d) (σ := a) (by omega)
  -- The path leaves `σ` with the answers `p'`.
  let Leaves (p : W × W) e σ (p' : W × W) :=
    (net.point e σ, p'.1) ∈ net.both (B p) ∧ (net.point e (net.next e σ p'.1), p'.2) ∈ net.both (B p)
  have steps (p) : ∃ p', Leaves p d a p ∧ Leaves p (!d) b p' ∧
      net.next (!d) (net.next (!d) b p'.1) p'.2 = net.next d (net.next d a p.1) p.2 := by
    obtain ⟨y₃, y₄, eq, arrive⟩ := path p
    have := one p.1
    have := net.ahead_next (d := d) (σ := net.next d a p.1) (by omega) p.2
    have := net.ahead_next (d := d) (σ := net.next d (net.next d a p.1) p.2) (by omega) y₃
    obtain ⟨u, mem, back⟩ := exists_step_back (B := B p) (d := d) (net := net)
      (σ := net.next d (net.next d (net.next d a p.1) p.2) y₃) (y := y₄) (by omega) (by simp [eq, Network.path]) arrive
    obtain ⟨v, mem', back'⟩ := exists_step_back (B := B p) (by omega) (by simp [eq, Network.path]) back.symm
    exact ⟨(u, v), by constructor <;> exact mem_both.2 (.inl (by simp [eq, Network.path])), ⟨mem, mem'⟩, back'⟩
  choose p' first last meet using steps
  -- The answers on either side determine the middle vertex, and are determined by it.
  have uniform : law p' = unif (W × W) := law_bijective <| Finite.injective_iff_bijective.1 fun (x, y) (x', y') h => by
    have middle := (meet (x, y)).symm.trans (h ▸ meet (x', y'))
    have := one x
    have := one x'
    have back := congrArg (net.point !d) middle
    rw [net.point_next (by dsimp only; omega), net.point_next (by dsimp only; omega), net.flip_eq w, net.flip_eq w] at back
    obtain rfl : x = x' := net.word_next_injective (d := d) (σ := a) (by omega) (congrArg (·.2.2) back)
    exact congrArg _ (net.word_next_injective (d := d) (σ := net.next d a x) (by omega)
      (congrArg (fun σ => (net.point d σ).2.2) middle))
  have half {e σ} {f : W × W → W × W} (chosen : net.point e σ ∈ C) (uniform : law f = unif (W × W))
      (leaves : ∀ p, Leaves p e σ (f p)) (two : 2 ≤ ahead e σ)
      (h : before e i + ahead e σ = r ∨ before e i + ahead e σ = r + 1) : net.HasTrial C B i := by
    rcases h with h | h
    · exact ⟨_, .drawn (y := fun p => (f p).1) chosen ((law_comp uniform Prod.fst).trans ((law_fst id).trans law_id)),
        fun p => ⟨(leaves p).1, round_eq_of_level h⟩⟩
    · exact ⟨_, .blind (f := fun y => net.point e (net.next e σ y)) w
        (fun _ _ h => net.word_next_injective two (congrArg (·.2.2) h)) uniform,
        fun p => ⟨(leaves p).2, round_eq_of_level (by have := net.ahead_next (d := e) (σ := σ) (by omega) (f p).1; omega)⟩⟩
  have := before_not d i
  by_cases h : before d i + ahead d a ≤ r + 1
  exacts [half chosen law_id first (by omega) (by omega), half chosen' uniform last (by omega) (by omega)]

end

/-! ## The two moves -/

variable [Fintype K] [Fintype X]

/-- A draw is one trial. -/
theorem random_draw {z : Point r Tag W} (hz : z ∉ net.points s.table) : s.Random {z} {z.1} fun y : W => [(z, y)] :=
  ⟨batch_draw hz, by simp, fun i hi => ⟨_, .drawn (Finset.mem_singleton_self z) law_id,
    fun y => ⟨mem_both.2 (by simp), (Finset.mem_singleton.1 hi).symm⟩⟩⟩

/-- The filling of a gap is one trial in each of its rounds. -/
theorem random_fill (hs : s.Sound) (hc : c ∈ s.links) (six : net.reach s.table d (c d) + net.reach s.table (!d) (c !d) = 6) :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (ys : Ω → List W) (J : Finset (Fin r)),
      words W net.w = law ys ∧ s.Random (s.gapEnds c) J fun ω => s.gapFill c d (ys ω) := by
  have path {ys} := hs.gapFill_eq (ys := ys) hc six
  have chosen := (mem_gapEnds (s := s) (c := c) d).2 (.inl rfl)
  have chosen' := (mem_gapEnds (s := s) (c := c) d).2 (.inr rfl)
  have ha := hs.link_reach hc d
  have hb := hs.link_reach hc !d
  generalize net.tip s.table d (c d) = a at *
  generalize net.tip s.table (!d) (c !d) = b at *
  have := net.rounds
  let J : Finset (Fin r) := Finset.univ.filter fun i => r ≤ before d i + ahead d a ∧ before d i + ahead d a < r + 2 * net.w
  have rounds {ys} (len : ys.length = net.w) : ∀ e ∈ s.gapFill c d ys, e.1.1 ∈ J := fun e he => by
    obtain ⟨zs, -, eq, len, le, -⟩ := path len
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, len ▸ round_of_mem_path le (eq ▸ he)⟩
  rcases net.width with w | w
  · refine ⟨W, ‹_›, ‹_›, ([·]), J, by rw [w]; rfl, fun _ => batch_fill hs hc six w.symm, fun _ => rounds w.symm, fun i hi => ?_⟩
    refine hasTrial_of_two chosen chosen' (by omega) (fun y => ?_) (by have := (Finset.mem_filter.1 hi).2; omega)
    obtain ⟨_, ⟨zs, rfl⟩, eq, len, -, arrive⟩ := path (ys := [y]) w.symm
    match zs, show zs.length = 1 by simpa [w] using len with
    | [y₂], _ => exact ⟨y₂, eq, arrive⟩
  · refine ⟨W × W, inferInstance, inferInstance, fun p => [p.1, p.2], J, by rw [w, law_prod]; rfl,
      fun _ => batch_fill hs hc six w.symm, fun _ => rounds w.symm, fun i hi => ?_⟩
    refine hasTrial_of_four chosen chosen' w (by omega) (fun p => ?_) (by have := (Finset.mem_filter.1 hi).2; omega)
    obtain ⟨_, ⟨zs, rfl⟩, eq, len, -, arrive⟩ := path (ys := [p.1, p.2]) w.symm
    match zs, show zs.length = 2 by simpa [w] using len with
    | [y₃, y₄], _ => exact ⟨y₃, y₄, eq, arrive⟩

end SixRounds.Birthday.State
