import Toolkit.ModelTests.WordRAM.Storage
/-!
# Compiling the built-in rules of `Program`

A program of `c` steps becomes at most `15 c` instructions, and takes at most `c` more words of memory.
-/
namespace Toolkit.RAM
open Classical Law Complexity.WordRAM
variable {q w c d : ℕ} {X Y Z ι : Type} [Layout X] [Layout Y] [Layout Z]

variable (q w) in
/-- The word RAM carries out `f` at cost `c`. Once the draws are fixed, `f` is a function, and the draws are a stream of
words. Wherever the input is stored, there is code that reads this stream and stores the value of the function. -/
def Simulated (f : X → Law Y) (c : ℕ) : Prop :=
  ∃ draws : Law (List ℕ × (X → Y)), (∀ x, f x = draws.map (·.2 x)) ∧
    ∀ (top : ℕ) (place : Cell X → ℕ), Nonempty X → Placed q top place → top + c ≤ 2 ^ w →
      ∃ (code : Code) (result : Cell Y → ℕ), code.length ≤ 15 * c ∧ Placed q (top + c) result ∧
        ∀ ω ∈ draws.support, ∀ input x (M : Memory w), Holds q M place x →
          Runs input code ω.1 top M fun _ M' => Holds q M' result (ω.2 x)

theorem forall_support_map {α β : Type} {μ : Law α} {g : α → β} {P : β → Prop} (h : ∀ a ∈ μ.support, P (g a)) :
    ∀ b ∈ (μ.map g).support, P b := by simpa using h

theorem forall_support_bind {α β : Type} {μ : Law α} {g : α → Law β} {P : β → Prop}
    (h : ∀ a ∈ μ.support, ∀ b ∈ (g a).support, P b) : ∀ b ∈ (μ >>= g).support, P b := fun b drawn =>
  let ⟨a, first, second⟩ := mem_support_bind.1 drawn
  h a first b second

namespace Simulated

theorem le {f : X → Law Y} (h : Simulated q w f c) (more : c ≤ d) : Simulated q w f d := by
  obtain ⟨draws, law, compile⟩ := h
  refine ⟨draws, law, fun top place inhabited placed room => ?_⟩
  obtain ⟨code, result, short, placed', runs⟩ := compile top place inhabited placed (by omega)
  exact ⟨code, result, by omega, placed'.mono (by omega), runs⟩

/-! ## Rules that only rename addresses -/

/-- Every cell of the output is a cell of the input. -/
theorem of_wiring {g : X → Y} (source : Cell Y → Cell X) (same : ∀ x j, word q (g x) j = word q x (source j))
    (placed : ∀ top (place : Cell X → ℕ), Placed q top place → Placed q top (place ∘ source)) :
    Simulated q w (fun x => pure (g x)) 0 :=
  ⟨pure ([], g), fun _ => rfl, fun top place _ h _ => ⟨[], place ∘ source, le_rfl, placed top place h, fun ω drawn => by
    obtain rfl : ω = ([], g) := by simpa using drawn
    exact fun _ x _ holds => .nil fun _ j => (holds (source j)).trans (congrArg _ (same x j).symm)⟩⟩

/-! ## Rules that run several programs -/

theorem comp {f : X → Law Y} {g : Y → Law Z} (hf : Simulated q w f c) (hg : Simulated q w g d) :
    Simulated q w (fun x => f x >>= g) (c + d) := by
  obtain ⟨draws, law, compile⟩ := hf
  obtain ⟨draws', law', compile'⟩ := hg
  refine ⟨draws >>= fun ω => draws'.map fun ω' => (ω.1 ++ ω'.1, ω'.2 ∘ ω.2),
    fun x => by dsimp only; rw [law, funext law']; rfl, fun top place ⟨x₀⟩ placed room => ?_⟩
  obtain ⟨first, middle, short, placed₁, runs⟩ := compile top place ⟨x₀⟩ placed (by omega)
  obtain ⟨second, result, short', placed₂, runs'⟩ := compile' _ middle (f x₀).nonempty placed₁ (by omega)
  refine ⟨first ++ second, result, by rw [List.length_append]; omega, placed₂.mono (by omega), ?_⟩
  exact forall_support_bind fun ω drawn => forall_support_map fun ω' drawn' input x M holds =>
    (runs ω drawn input x M holds).append (Nat.le_add_right _ _) fun _ M' _ => runs' ω' drawn' input _ M'

theorem pair {f : X → Law Y} {g : X → Law Z} (hf : Simulated q w f c) (hg : Simulated q w g d) :
    Simulated q w (fun x => do pure (← f x, ← g x)) (c + d) := by
  obtain ⟨draws, law, compile⟩ := hf
  obtain ⟨draws', law', compile'⟩ := hg
  refine ⟨draws >>= fun ω => draws'.map fun ω' => (ω.1 ++ ω'.1, fun x => (ω.2 x, ω'.2 x)),
    fun x => by dsimp only; rw [law, law']; rfl, fun top place inhabited placed room => ?_⟩
  obtain ⟨first, left, short, placed₁, runs⟩ := compile top place inhabited placed (by omega)
  obtain ⟨second, right, short', placed₂, runs'⟩ := compile' (top + c) place inhabited (placed.mono (by omega)) (by omega)
  refine ⟨first ++ second, Sum.elim left right, by rw [List.length_append]; omega,
    ⟨placed₁.mono (by omega), placed₂.mono (by omega)⟩, ?_⟩
  refine forall_support_bind fun ω drawn => forall_support_map fun ω' drawn' input x M holds =>
    (runs ω drawn input x M holds).append le_rfl fun _ M' agree holdsLeft => ?_
  exact (runs' ω' drawn' input x M' (holds.keep placed agree)).mono (by omega) fun _ _ agree' holdsRight =>
    Sum.rec (holdsLeft.keep placed₁ agree') holdsRight

variable [NeZero q]

/-- Entries that are stored anywhere become an array. If they are single cells, they are copied into a fresh block. -/
theorem gather [Fintype ι] {top : ℕ} {entry : ι → Cell Y → ℕ} (placed : ∀ i, Placed q top (entry i))
    (room : top + Fintype.card ι ≤ 2 ^ w) :
    ∃ (code : Code) (result : Cell (ι → Y) → ℕ), code.length ≤ 4 * Fintype.card ι ∧ Placed q (top + Fintype.card ι) result ∧
      ∀ input (y : ι → Y) (M : Memory w), (∀ i, Holds q M (entry i) (y i)) →
        Runs input code [] top M fun _ M' => Holds q M' result y := by
  by_cases single : cells Y = 1
  · have size : cells (ι → Y) = Fintype.card ι := by rw [cells_array, single, mul_one]
    refine ⟨fill (fun j : Cell (ι → Y) => [.const 0 (entry j.1 j.2), .load 0 0]) top (offset q), (top + offset q ·),
      (length_fill (L := 2) (fun _ => le_rfl) _ _).trans (by rw [card_cell, size]; omega),
      .block top (fun _ => rfl) fun j => Nat.add_lt_add_left (size ▸ offset_lt q j) _, fun input y M holds => ?_⟩
    refine Runs.fill_pure (word q y) (offset_injective q) (offset_lt q) (size ▸ room) fun j M' agree => ?_
    execute [(holds j.1).keep (placed j.1) agree j.2, word]
  · exact ⟨[], fun j => entry j.1 j.2, Nat.zero_le _, ⟨fun i => (placed i).mono (by omega), (absurd · single)⟩,
      fun _ y M holds => .nil fun _ j => holds j.1 j.2⟩

theorem array [Fintype ι] {f : ι → X → Law Y} {c : ι → ℕ} (h : ∀ i, Simulated q w (f i) (c i)) :
    Simulated q w (fun x => pi fun i => f i x) (∑ i, (c i + 1)) := by
  choose draws law compile using h
  refine ⟨(pi draws).map fun ω => (forEach fun i => (ω i).1, fun x i => (ω i).2 x),
    fun x => by simp only [law, pi_map draws fun _ ω => ω.2 x, Law.map_map], fun top place inhabited placed room => ?_⟩
  -- First compute the entries, one after another.
  have entries (l : List ι) : ∀ top, Placed q top place → top + (l.map c).sum ≤ 2 ^ w →
      ∃ (code : Code) (entry : ι → Cell Y → ℕ), code.length ≤ 15 * (l.map c).sum ∧
        (∀ i ∈ l, Placed q (top + (l.map c).sum) (entry i)) ∧
        ∀ ω : ι → List ℕ × (X → Y), (∀ i, ω i ∈ (draws i).support) → ∀ input x (M : Memory w), Holds q M place x →
          Runs input code (l.flatMap fun i => (ω i).1) top M fun _ M' => ∀ i ∈ l, Holds q M' (entry i) ((ω i).2 x) := by
    induction l with
    | nil => exact fun _ _ _ => ⟨[], 0, le_rfl, nofun, fun _ _ _ _ _ _ => .nil nofun⟩
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      intro top placed room
      obtain ⟨first, new, short, placedNew, runs⟩ := compile i top place inhabited placed (by omega)
      obtain ⟨rest, entry, short', placedRest, runs'⟩ := ih (top + c i) (placed.mono (by omega)) (by omega)
      refine ⟨first ++ rest, fun k => if k ∈ l then entry k else new, by rw [List.length_append]; omega, fun k _ => ?_,
        fun ω drawn input x M holds => (runs _ (drawn i) input x M holds).append le_rfl fun _ M' agree holdsNew =>
          (runs' ω drawn input x M' (holds.keep placed agree)).mono (by omega) fun _ M'' agree' holdsRest k hk => ?_⟩
      · dsimp only; split_ifs with later
        exacts [(placedRest k later).mono (by omega), placedNew.mono (by omega)]
      · dsimp only; split_ifs with later
        exacts [holdsRest k later, (List.mem_cons.1 hk).resolve_right later ▸ holdsNew.keep placedNew agree']
  -- Then make an array of them.
  have total : ∑ i, (c i + 1) = (Finset.univ.toList.map c).sum + Fintype.card ι := by simp [Finset.sum_add_distrib]
  obtain ⟨compute, entry, short, placedAll, runs⟩ := entries Finset.univ.toList top placed (by omega)
  obtain ⟨copy, result, short', placedArray, copies⟩ := gather (w := w) (fun i => placedAll i (by simp)) (by omega)
  refine ⟨compute ++ copy, result, by rw [List.length_append]; omega, placedArray.mono (by omega),
    forall_support_map fun ω drawn input x M holds => ?_⟩
  have both := (runs ω (mem_support_pi.1 drawn) input x M holds).append (Nat.le_add_right _ _)
    fun _ M' _ holdsAll => copies input _ M' fun i => holdsAll i (by simp)
  rwa [List.append_nil] at both

/-! ## Rules that compute each cell of the output separately -/

/-- It is enough to compute each cell of the output with `L` instructions. -/
theorem of_random_cells {Ω : Type} (μ : Law Ω) (g : Ω → X → Y) (words : Ω → Cell Y → List ℕ) (L : ℕ)
    (fits : Nonempty X → cells Y ≤ c ∧ cells Y * (L + 2) ≤ 15 * c)
    (compile : ∀ top (place : Cell X → ℕ), Nonempty X → Placed q top place → top + c ≤ 2 ^ w → ∀ j, ∃ code : Code,
      code.length ≤ L ∧
      ∀ ω input x (M : Memory w), Holds q M place x → Yields input code (words ω j) (top + cells Y) M (word q (g ω x) j)) :
    Simulated q w (fun x => μ.map (g · x)) c := by
  refine ⟨μ.map fun ω => (forEach (words ω), g ω), fun _ => rfl, fun top place inhabited placed room => ?_⟩
  choose code short yields using compile top place inhabited placed room
  obtain ⟨small, fast⟩ := fits inhabited
  exact ⟨fill code top (offset q), (top + offset q ·), (length_fill short _ _).trans (by rwa [card_cell]),
    .block top (fun _ => rfl) fun j => Nat.add_lt_add_left ((offset_lt q j).trans_le small) _,
    forall_support_map fun ω _ input x M holds => Runs.fill (offset_injective q) (offset_lt q) (by omega) fun j M' agree =>
      yields j ω input x M' (holds.keep placed agree)⟩

/-- The same, without draws. -/
theorem of_cells {g : X → Y} (L : ℕ) (fits : Nonempty X → cells Y ≤ c ∧ cells Y * (L + 2) ≤ 15 * c)
    (compile : ∀ top (place : Cell X → ℕ), Nonempty X → Placed q top place → top + c ≤ 2 ^ w → ∀ j, ∃ code : Code,
      code.length ≤ L ∧
      ∀ input x (M : Memory w), Holds q M place x → Yields input code [] (top + cells Y) M (word q (g x) j)) :
    Simulated q w (fun x => pure (g x)) c :=
  of_random_cells (pure ()) (fun _ => g) (fun _ _ => []) L fits
    fun top place inhabited placed room j => (compile top place inhabited placed room j).imp fun _ h => ⟨h.1, fun _ => h.2⟩

/-- A draw is read from the stream. -/
theorem draw (μ : Law Y) : Simulated q w (fun _ : X => μ) (cells Y) :=
  of_random_cells μ (fun y (_ : X) => y) (fun y j => [word q y j]) 1 (by omega) fun _ _ _ _ _ j =>
    ⟨[.draw 0], le_rfl, fun _ _ _ _ _ => by execute []⟩

/-- An entry of one cell is at the address `base + i`. -/
theorem lookup_cell [Finite ι] (single : cells Y = 1) : Simulated q w (fun p : (ι → Y) × ι => pure (p.1 p.2)) 2 := by
  refine of_cells 5 (by omega) fun top place _ placed _ j => ?_
  obtain ⟨base, consecutive⟩ := placed.1.2 single
  refine ⟨[.const 0 (place (.inr ())), .load 0 0, .const 1 base, .op .add 0 1 0, .load 0 0], le_rfl,
    fun input x M holds => ?_⟩
  have entry := holds (.inl (x.2, j))
  rw [show place (.inl (x.2, j)) = _ from consecutive x.2 j, BitVec.ofNat_add] at entry
  execute [holds (.inr ()), word, entry]

/-- For each cell of a wider entry, that cell of every entry is copied to a scratch block, and one of the copies is read. -/
theorem lookup_wide [Finite ι] (wide : cells Y ≠ 1) :
    Simulated q w (fun p : (ι → Y) × ι => pure (p.1 p.2)) (2 + Nat.card ι * (cells Y - 1)) := by
  have := Fintype.ofFinite ι
  have sizes (inhabited : Nonempty ((ι → Y) × ι)) (pos : 0 < cells Y) : ∃ a b, Nat.card ι = a + 1 ∧ cells Y = b + 2 :=
    have : Nonempty ι := inhabited.map (·.2)
    ⟨Nat.card ι - 1, cells Y - 2, by have := Nat.card_pos (α := ι); omega⟩
  refine of_cells (Nat.card ι * 4 + 5) (fun inhabited => ?_) fun top place inhabited placed room j => ?_
  · rcases (cells Y).eq_zero_or_pos with none | pos
    · simp [none]
    · obtain ⟨a, b, ha, hb⟩ := sizes inhabited pos
      rw [ha, hb, show b + 2 - 1 = b + 1 from rfl]
      constructor <;> ring_nf <;> omega
  have scratch : top + cells Y + Nat.card ι ≤ 2 ^ w := by
    obtain ⟨a, b, ha, hb⟩ := sizes inhabited (Nat.zero_lt_of_lt (offset_lt q j))
    refine le_trans ?_ room
    rw [ha, hb, show b + 2 - 1 = b + 1 from rfl]
    ring_nf; omega
  let copy := fill (fun i : ι => [.const 0 (place (.inl (i, j))), .load 0 0]) (top + cells Y) (number q)
  refine ⟨copy ++ [.const 0 (place (.inr ())), .load 0 0, .const 1 (top + cells Y), .op .add 0 1 0, .load 0 0], ?_,
    fun input x M holds => ?_⟩
  · rw [List.length_append, Nat.card_eq_fintype_card]
    exact Nat.add_le_add_right (length_fill (L := 2) (fun _ => le_rfl) _ _) 5
  have kept {M'} (agree : Agree (top + cells Y) M M') := holds.keep (placed.mono (Nat.le_add_right _ _)) agree
  have copies : Runs input copy [] _ M _ :=
    Runs.fill_pure (fun i => word q (x.1 i) j) (number_injective q) (number_lt q) scratch fun i M' agree => by
      execute [kept agree (.inl (i, j)), word]
  refine copies.append (words' := []) le_rfl fun _ M' agree copied => ?_
  have entry := copied x.2
  rw [BitVec.ofNat_add] at entry
  execute [kept agree (.inr ()), word, entry]

end Simulated

/-- If the word RAM can carry out the operations, then it can carry out every program. -/
theorem simulated_of_program [NeZero q] {B : Operations}
    (operations : ∀ (X Y : Type) [Layout X] [Layout Y] (f : X → Law Y) c, B X Y f c → Simulated q w f c)
    {f : X → Law Y} (program : Program B f c) : Simulated q w f c := by
  induction program with
  | prim offered => exact operations _ _ _ _ offered
  | le _ more ih => exact ih.le more
  | comp _ _ first second => exact first.comp second
  | id => exact .of_wiring id (fun _ _ => rfl) fun _ _ h => h
  | const y => exact .draw (pure y)
  | pair _ _ left right => exact left.pair right
  | fst => exact .of_wiring Sum.inl (fun _ _ => rfl) fun _ _ h => h.1
  | snd => exact .of_wiring Sum.inr (fun _ _ => rfl) fun _ _ h => h.2
  | array _ entries => exact .array entries
  | get i => exact .of_wiring (i, ·) (fun _ _ => rfl) fun _ _ h => h.1 i
  | @lookup ι Y _ _ =>
    by_cases single : cells Y = 1
    exacts [(Simulated.lookup_cell single).le (Nat.le_add_right _ _), .lookup_wide single]

end Toolkit.RAM
