import SixRounds.Birthday.Forest.Chains
import SixRounds.Birthday.Paths

/-!
# Closing the gaps

When the distinguisher stops, the chains of some of its cipher queries still have `Gaps`. We draw entries at the ends of the gaps,
which makes them narrower and separates those that share an endpoint (`Gaps.draw`). Once a gap has only `w` rounds, there is one
way to close it, and this does not disturb the others (`Gaps.close`). This is the closing part of the paper's intermediate game.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography Finset

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {C : (Point r Tag W → W) → K × Bool × X → X}
  {primitive : Law (Point r Tag W → W)} {F : Point r Tag W → W} {T B : List (Entry r Tag W)} {l : Link r K X} {d : Bool}
  {σ : Vertex r K X} {z : Point r Tag W} {y : W}

/-- Disjoint cases of an event, one for each outcome of a uniform choice. -/
theorem ex_pr_le {α Ω : Type} [Finite Ω] [Nonempty Ω] (μ : Law α) {P : Ω → α → Prop} {Q : α → Prop}
    (sub : ∀ ω a, P ω a → Q a) (disjoint : ∀ ω ω' a, P ω a → P ω' a → ω = ω') :
    ((unif Ω).ex fun ω => Nat.card Ω * μ.pr (P ω)) ≤ μ.pr Q := by
  have := Fintype.ofFinite Ω
  rw [Law.ex_const_mul, Nat.card_eq_fintype_card, ← sum_eq_card_mul_ex_unif, ← Law.ex_card_filter, Law.pr_eq]
  gcongr with a
  split_ifs with h
  · exact_mod_cast card_le_one.2 fun ω k ω' k' => disjoint ω ω' a (mem_filter.1 k).2 (mem_filter.1 k').2
  · simp [fun ω => mt (sub ω a) h]

namespace Network

theorem Describes.answer (h : net.Describes C primitive) (hF : F ∈ primitive.support) (hT : Agrees F T)
    (hz : z ∈ net.points T) : F z = net.answer T z :=
  (mem_both.1 (answer_mem hz)).elim (hT _) fun k => by
    simpa [hT _ k, net.flip_flip] using h.flip F hF (net.flip (z, net.answer T z)).1

/-- The primitives follow the chains of a table that they agree with. -/
theorem Describes.run_of_joins (h : net.Describes C primitive) (hF : F ∈ primitive.support) (hT : Agrees F T)
    (start : ∀ d, ahead d (l d) = r) (joins : net.Joins T l) (d : Bool) : net.run F d r (l d) = l !d := by
  have follow (σ) : net.run F d (net.reach T d σ) σ = net.tip T d σ := by
    induction σ using net.chain_induction T d with
    | stop σ o => rw [reach_of_not_open o, tip_of_not_open o]; rfl
    | step σ o ih =>
      rw [← o.reach_move, ← o.tip_move, ← ih, run, Function.iterate_succ_apply, h.answer hF hT o.2]; rfl
  have : ahead d (l !d) = 0 := by have := start (!d) ▸ ahead_not d (l !d); omega
  simpa only [reach, joins d, start, this, Nat.sub_zero] using follow (l d)

/-- The primitives agree with a table of `n` entries with probability at least `1 / |W| ^ n`. -/
theorem Describes.pr_agrees [Finite W] [Nonempty W] (h : net.Describes C primitive) (hT : net.Valid T) :
    1 ≤ Nat.card W ^ T.length * primitive.pr (Agrees · T) := by
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton T e ih =>
    rw [List.length_append, List.length_singleton, pow_succ, mul_assoc]
    exact (ih hT.left).trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀' (by exact_mod_cast Nat.card_pos)).1 (h.likely T e hT)) (by positivity))

variable (net) in
/-- This end of the gap of `l` has the same point as an end of another gap. -/
def Shared (L : Finset (Link r K X)) (ends : Link r K X → Link r K X) (l : Link r K X) (d : Bool) : Prop :=
  ∃ l' ∈ L, l' ≠ l ∧ ∃ e, net.point e (ends l' e) = net.point d (ends l d)

variable (net) in
/-- The chains of the links `L` stop at `ends`. Each gap has `w` rounds, and one more for each shared endpoint. -/
structure Gaps (T : List (Entry r Tag W)) (L : Finset (Link r K X)) (ends : Link r K X → Link r K X) : Prop where
  valid : net.Valid T
  start : ∀ l ∈ L, ∀ d, ahead d (l d) = r
  key : ∀ l ∈ L, (l false).2.1 = (l true).2.1
  unique : ∀ l ∈ L, ∀ l' ∈ L, ∀ d, l d = l' d → l = l'
  tip : ∀ l ∈ L, ∀ d, net.tip T (!d) (ends l d) = l d
  stop : ∀ l ∈ L, ∀ d, net.point d (ends l d) ∉ net.points T
  room : ∀ l ∈ L, r + net.w + sides (net.Shared L ends l) ≤ ahead true (ends l true) + ahead false (ends l false)

/-- The number of rounds in a gap. -/
def gap (c : Link r K X) : ℕ := ahead true (c true) + ahead false (c false) - r

variable (net) in
/-- The ends after the answer `y` at `z`. -/
def shift (ends : Link r K X → Link r K X) (z : Point r Tag W) (y : W) (l : Link r K X) (d : Bool) : Vertex r K X :=
  if net.point d (ends l d) = z then net.next d (ends l d) y else ends l d

variable (net) in
/-- The point is neither defined nor an endpoint of a gap. -/
def Free (T : List (Entry r Tag W)) (L : Finset (Link r K X)) (ends : Link r K X → Link r K X) (z : Point r Tag W) : Prop :=
  z ∉ net.points T ∧ ∀ l ∈ L, ∀ d, net.point d (ends l d) ≠ z

variable {L : Finset (Link r K X)} {ends : Link r K X → Link r K X}

/-- A point that is uniform among `|W|` points of one round and sign is usually free. -/
theorem pr_not_free [Finite W] [Nonempty W] {f : W → Point r Tag W} {b : ℕ} (size : ∀ i, count T i + 2 * L.card ≤ b)
    (inj : Function.Injective f) (round : ∀ y y', (f y).1 = (f y').1)
    (sign : net.w = 1 → ∀ y y', net.sign (f y).2.1 = net.sign (f y').2.1) :
    ((unif W).pr fun y => ¬net.Free T L ends (f y)) ≤ b / Nat.card W := by
  have := Fintype.ofFinite W
  obtain ⟨S, card, cover⟩ := net.exists_cover T (f (Classical.arbitrary W))
  rw [pr_unif, Nat.card_eq_fintype_card]
  gcongr
  calc _ ≤ (S ∪ (L ×ˢ (univ : Finset Bool)).image fun p => net.point p.2 (ends p.1 p.2)).card := by
        refine card_le_card_of_injOn f
          (fun y hy => by_contra fun n => (mem_filter.1 hy).2 ⟨fun h => ?_, fun l hl d e => ?_⟩) inj.injOn
        · exact n (mem_union_left _ (cover _ h (round ..) (sign · ..)))
        · exact n (mem_union_right _ (mem_image.2 ⟨(l, d), mem_product.2 ⟨hl, mem_univ _⟩, e⟩))
    _ ≤ S.card + (L ×ˢ (univ : Finset Bool)).card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    _ ≤ b := by have := size (f (Classical.arbitrary W)).1; rw [card_product, card_univ, Fintype.card_bool]; omega

theorem round_next (two : 2 ≤ ahead d σ) (y : W) :
    before d (net.point d (net.next d σ y)).1 = before d (net.point d σ).1 + 1 := by
  have pos : 0 < ahead d σ := by omega
  have := net.round_point pos
  have := net.ahead_next pos y
  have := net.round_point (d := d) (σ := net.next d σ y) (by omega)
  omega

namespace Gaps
variable (G : net.Gaps T L ends)
include G

/-- A gap of `w` rounds can be closed without touching the others. -/
theorem close (hl : l ∈ L) (tight : gap (ends l) = net.w) :
    ∃ B, B.length = net.w ∧ net.Joins (T ++ B) l ∧ net.Gaps (T ++ B) (L.erase l) ends := by
  have w := net.width
  have := ahead_not true (ends l true)
  have := ahead_not true (ends l false)
  simp only [gap, Bool.not_true] at *
  have len := net.length_solve true (ends l true) (ends l false).2.2
  have le : (net.solve true (ends l true) (ends l false).2.2).length ≤ ahead true (ends l true) := by omega
  have arrive : net.walk true (ends l true) (net.solve true (ends l true) (ends l false).2.2) = ends l false :=
    vertex_eq (d := true) (by have := net.ahead_walk le; omega)
      (by rw [key_walk]; simpa only [← G.tip l hl true, ← G.tip l hl false, key_tip] using (G.key l hl).symm)
      (net.walk_solve (by omega) _)
  generalize net.solve true (ends l true) (ends l false).2.2 = ys at *
  have nodup := nodup_path (net := net) le
  have same := arrive ▸ (valid_of_nodup nodup).tip_walk (fun _ h => h) le
  have o : ∀ d, net.Open (net.path true (ends l true) ys) d (ends l d) :=
    Bool.forall_bool.2 ⟨open_of_tip_eq (same _).symm (by omega), open_of_tip_eq (same _) (by omega)⟩
  -- The new entries match only the two endpoints of the gap.
  have own {z} (h : z ∈ net.points (net.path true (ends l true) ys)) : ∃ d, z = net.point d (ends l d) := by
    obtain ⟨d, round, sign⟩ : ∃ d, before d z.1 + ahead d (ends l d) = r ∧ (net.w = 1 → net.sign z.2.1 = d) := by
      have := round_of_mem_points_path le h
      have := before_not true z.1
      rw [Bool.not_true] at this
      cases net.sign z.2.1 <;> simp <;> omega
    exact ⟨d, point_unique (d := d) nodup h (o d).2 (by have := net.round_point (o d).1; omega)
      fun w => by rw [sign w, net.sign_point w]⟩
  have hT := G.valid.append (valid_of_nodup nodup) fun z h => by obtain ⟨d, rfl⟩ := own h; exact G.stop l hl d
  have tip (l') (hl : l' ∈ L) (d) : net.tip (T ++ net.path true (ends l true) ys) (!d) (ends l' d) = l' d := by
    rw [← hT.tip_append _ !d, G.tip l' hl, tip_start (G.start l' hl d)]
  have sub {l'} (h : l' ∈ L.erase l) := mem_of_mem_erase h
  refine ⟨_, (net.length_path ..).trans len, fun d => ?_, hT, fun _ h => G.start _ (sub h), fun _ h => G.key _ (sub h),
    fun _ h _ h' => G.unique _ (sub h) _ (sub h'), fun _ h => tip _ (sub h), fun l' hl' e h => ?_, fun l' hl' => ?_⟩
  · have same := arrive ▸ hT.tip_walk (fun _ h => List.mem_append_right _ h) le
    rw [← tip l hl d, ← tip l hl !d, hT.tip_tip]
    cases d <;> simp [same]
  · obtain ⟨d, eq⟩ := own ((List.mem_append.1 (points_append ▸ h)).resolve_left (G.stop l' (sub hl') e))
    have := G.room l hl
    rw [sides_eq _ d, ite_eq_left ⟨l', sub hl', ne_of_mem_erase hl', e, eq⟩] at this
    omega
  · have := G.room l' (sub hl')
    have := sides_mono (p := net.Shared (L.erase l) ends l') (p' := net.Shared L ends l') fun d ⟨a, ha, k⟩ => ⟨a, sub ha, k⟩
    omega

/-- If some gap is wider, there is an endpoint at which every gap that ends there has a round to spare. -/
theorem exists_spare (hl : l ∈ L) (wide : gap (ends l) ≠ net.w) : ∃ d, ∀ l' ∈ L,
    r + net.w + sides (fun e => net.Shared L ends l' e ∨ net.point e (ends l' e) = net.point d (ends l d)) ≤
      ahead true (ends l' true) + ahead false (ends l' false) := by
  have room := G.room l hl
  have := net.width
  have ne : net.point false (ends l false) ≠ net.point true (ends l true) := fun e => by
    rcases net.width with w | w
    · simpa [net.sign_point w] using congrArg (fun z => net.sign z.2.1) e
    have := ahead_le true (ends l true)
    have := ahead_le false (ends l false)
    have := e ▸ net.round_point (d := false) (σ := ends l false) (by omega)
    have := net.round_point (d := true) (σ := ends l true) (by omega)
    have : before false _ + _ + 1 = r := before_not true (net.point true (ends l true)).1
    omega
  obtain ⟨d, own⟩ : ∃ d, r + net.w + sides (fun e => net.Shared L ends l e ∨ net.point e (ends l e) = net.point d (ends l d)) ≤
      ahead true (ends l true) + ahead false (ends l false) := by
    unfold gap at wide
    by_cases a : net.Shared L ends l true
    · exact ⟨true, by simpa [sides, a, ne] using room⟩
    · refine ⟨false, ?_⟩
      simp [sides, a, ne.symm] at room ⊢
      omega
  refine ⟨d, fun l' hl' => if e : l = l' then e ▸ own else le_trans ?_ (G.room l' hl')⟩
  exact Nat.add_le_add_left (sides_mono fun _ h => h.elim id fun k => ⟨l, hl, e, d, k.symm⟩) _

/-- A draw that sends every end at `z` to a free point leaves none of them shared. -/
theorem draw (spare : ∀ l ∈ L, r + net.w + sides (fun d => net.Shared L ends l d ∨ net.point d (ends l d) = z) ≤
      ahead true (ends l true) + ahead false (ends l false))
    (two : ∀ l ∈ L, ∀ d, net.point d (ends l d) = z → 2 ≤ ahead d (ends l d)) (hz : z ∉ net.points T)
    (back : net.w = 1 → net.Free T L ends (net.flip (z, y)).1)
    (forth : ∀ l ∈ L, ∀ d, net.point d (ends l d) = z → net.Free T L ends (net.point d (net.next d (ends l d) y))) :
    net.Gaps (T ++ [(z, y)]) L (net.shift ends z y) := by
  have new {z'} (h : z' ∈ net.points [(z, y)]) : z'.1 = z.1 ∧ (z' = z ∨ net.Free T L ends z') := by
    obtain rfl | rfl : z' = z ∨ z' = (net.flip (z, y)).1 := by simpa [points_singleton] using h
    exacts [⟨rfl, .inl rfl⟩, ⟨net.round_flip _, net.width.symm.imp (fun w => by rw [net.flip_eq w]) back⟩]
  have hT := G.valid.append (valid_singleton (z, y)) fun z' h => (new h).2.elim (· ▸ hz) (·.1)
  have pos {l} (hl : l ∈ L) {d} (hit) := Nat.two_pos.trans_le (two l hl d hit)
  have shared {l} (hl : l ∈ L) (d) : net.Shared L (net.shift ends z y) l d →
      net.Shared L ends l d ∧ net.point d (ends l d) ≠ z := by
    rintro ⟨l', hl', ne, e, eq⟩
    unfold shift at eq
    split_ifs at eq with hit' hit hit
    · exfalso
      rcases Bool.eq_or_eq_not e d with rfl | rfl
      · have := net.ahead_next (pos hl hit) y
        have := net.ahead_next (pos hl' hit') y
        have := two l hl e hit
        have := two l' hl' e hit'
        have := ahead_not e (net.next e (ends l' e) y)
        have := ahead_le e (ends l' e)
        have same := net.eq_of_points (by omega) (by omega) (by omega) eq
          (by rw [net.point_next (pos hl hit), net.point_next (pos hl' hit'), hit, hit'])
        refine ne (G.unique l' hl' l hl e ?_)
        rw [← G.tip l hl, ← G.tip l' hl', ← net.next_next (pos hl' hit') y, same, hit', ← hit, net.next_next (pos hl hit)]
      · have a := round_next (net := net) (two l hl _ hit) y
        have b := round_next (net := net) (two l' hl' _ hit') y
        rw [hit] at a
        rw [eq, hit'] at b
        have := before_not d z.1
        have := before_not d (net.point d (net.next d (ends l d) y)).1
        omega
    exacts [((forth l' hl' e hit').2 l hl d eq.symm).elim, ((forth l hl d hit).2 l' hl' e eq).elim, ⟨⟨l', hl', ne, e, eq⟩, hit⟩]
  refine ⟨hT, G.start, G.key, G.unique, fun l hl d => ?_, fun l hl d => ?_, fun l hl => ?_⟩
  · have old : net.tip (T ++ [(z, y)]) (!d) (ends l d) = l d := by
      rw [← hT.tip_append _ !d, G.tip l hl, tip_start (G.start l hl d)]
    unfold shift
    split_ifs with hit
    exacts [(hT.tip_walk (ys := [y]) (by simp [path, hit]) (pos hl hit) _).trans old, old]
  · rw [points_append, List.mem_append, not_or, shift]
    split_ifs with hit
    · refine ⟨(forth l hl d hit).1, fun h => ?_⟩
      have := round_next (net := net) (two l hl d hit) y
      rw [(new h).1, hit] at this
      omega
    · exact ⟨G.stop l hl d, fun h => (new h).2.elim hit fun k => k.2 l hl d rfl⟩
  · have side (d) : (if net.Shared L (net.shift ends z y) l d then 1 else 0) + ahead d (ends l d) ≤
        ahead d (net.shift ends z y l d) + if net.Shared L ends l d ∨ net.point d (ends l d) = z then 1 else 0 := by
      have := shared hl d
      have := fun hit => net.ahead_next (pos hl (d := d) hit) y
      rw [shift]
      clear shared pos spare two back forth new
      grind
    have := side true
    have := side false
    have := spare l hl
    simp only [sides] at *
    clear side shared pos spare two back forth new
    grind

end Gaps
end Network
end SixRounds.Birthday
