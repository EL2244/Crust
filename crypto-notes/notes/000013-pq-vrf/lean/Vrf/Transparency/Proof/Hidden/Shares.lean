import Vrf.Transparency.Proof.Hidden.Place
/-! # The shares of a late rotation can be drawn without the links -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable {ω : Type} (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) {hidden : X → Prop} [Inhabited C] {k : Key} {H : Host (Mid.Ans X Key S F Sh C P Sd V N) ω} {seen : ω → List (Pk S F × F)}

/-- The cipher with `G = 0`. -/
def Cipher.flat : Cipher Key F Sh := { c with P := fun _ => 0 }
def Item.blank (a : Item F C) : Item F C := { a with gives := 0, takes := 0 }
def Item.bare (a : Item F C) : Item F C := { a with gives := 0, takes := (a.takes.1, 0, 0) }
def masks (j : Fin N) (s : Sd) (n : ℕ) : Server X Key S F Sh C P Sd V N (Fin n → F × F) := each n fun i => do
  let a ← hashOf (.mask s i); let z : F ← back' (.label j (first ≤ j) (.mask s i)); pure (a, z)
def proofsOf (i : Fin N) (q : Pub S F) (j : Fin N) (p : Pub S F) (γ : Fin 4 → F) (l l' : List (CarryRow F Sh)) (l'' : List (AnchorRow F)) :
    Server X Key S F Sh C P Sd V N (List Sh × List (Option P)) := do
  let π₁ ← (cut l).mapM fun l => back' (.prove (.carry q p γ l) i j (first ≤ j))
  let π₂ ← (cut l').mapM fun l => back' (.prove (.carry p p γ l) j j (first ≤ j))
  let π₃ ← (cutA l'').mapM fun l => back' (.prove (.anchors p l) j j (first ≤ j))
  pure ((l ++ l').map (·.share), π₁ ++ π₂ ++ π₃)
def shown (π₀ : Option P) (i : Fin N) (q : Pub S F) (j : Fin N) (p : Pub S F) (old new : List (Item F C)) (n o : ℕ) : Server X Key S F Sh C P Sd V N (Turn S F Sh C P) := do
  let known := (π₀, ← back' (.prove (.direct p []) j j (first ≤ j)))
  let γ : (Fin 4 → F) × Sd ← back' (.pass (Sum.inl (Sum.inl (Sum.inr (Sum.inr
    (pk q, pk p, old.map fun a => (a.y, a.entry), new.map fun a => (a.y, a.entry, a.takes.1), known))))))
  let m ← masks first j γ.2 n
  (fun x => (p, new.map fun a => (a.y, a.entry, a.takes.1), known, x)) <$> proofsOf cutA cut first i q j p γ.1
    (old.zipIdx.map (carryRow c dig q γ.1 m true)) ((new.zipIdx o).map (carryRow c dig p γ.1 m false)) (new.map (·.anchorRow))
def sorted (l : List (Item F C)) := l.mergeSort fun a a' => le a.y a'.y
theorem bind_map_congr {Q γ : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R γ} {f' : α → Prog Q R β} {g : β → γ}
    (h : ∀ a, f a = g <$> f' a) : p >>= f = g <$> (p >>= f') := by rw [_root_.map_bind, funext h]
theorem carry_eq (π₀) (t : Desk X Key S F C N) (j p r) : carry (V := V) (P := P) (Sd := Sd) c dig le cutA cut first π₀ t j p r =
    (fun x => (some x, turned le t j p r)) <$> shown c dig cutA cut first π₀ t.gen t.pub j p (sorted le t.items) (sorted le (r.map (·.2.1)))
      (t.items.length + r.length) t.items.length := by
  rw [show t.items.length = (sorted le t.items).length by simp [sorted], show r.length = (sorted le (r.map (·.2.1))).length by simp [sorted]]
  unfold carry shown
  iterate 3 refine bind_map_congr fun _ => ?_
  rw [Functor.map_map]; unfold proofsOf
  iterate 3 refine bind_map_congr fun _ => ?_
  rfl
theorem shown_flat (π₀) (i : Fin N) (q j p) (old new : List (Item F C)) (n o) :
    shown (X := X) (V := V) (P := P) (Sd := Sd) c.flat dig cutA cut first π₀ i q j p old new n o =
    shown c.flat dig cutA cut first π₀ i q j p (old.map (·.blank)) (new.map (·.bare)) n o := by
  have a (γ) (m : Fin n → F × F) : (carryRow c.flat dig q γ m true ∘ Prod.map Item.blank id) = carryRow c.flat dig q γ m true := by
    funext a; simp only [carryRow, Cipher.flat, Cipher.G, map_zero, ite_self, comp]; rfl
  have b (γ) (m : Fin n → F × F) : (carryRow c.flat dig p γ m false ∘ Prod.map Item.bare id) = carryRow c.flat dig p γ m false := by
    funext a; simp only [carryRow, Cipher.flat, Cipher.G, map_zero, ite_self, comp]; rfl
  have e : ((old.map (·.blank)).map fun a => (a.y, a.entry)) = old.map fun a => (a.y, a.entry) := List.map_map
  have e' : ((new.map (·.bare)).map fun a => (a.y, a.entry, a.takes.1)) = new.map fun a => (a.y, a.entry, a.takes.1) := List.map_map
  unfold shown; rw [e, e']
  simp only [List.map_map, List.zipIdx_map, a, b]; rfl
theorem sorted_map (f : Item F C → Item F C) (h : ∀ a, (f a).y = a.y) (l) : (sorted le l).map f = sorted le (l.map f) :=
  List.map_mergeSort fun a _ b _ => by rw [h, h]

theorem cycle (set : Setting F Sh) (as : List F) (z : c.short as.sum = 0) (i : ℕ) (hi : i < as.length) :
    c.short ((as.take i).sum + (as.take ((i + 1) % as.length)).sum) = c.short as[i] := by
  have := set.1
  by_cases e : i + 1 < as.length
  · rw [Nat.mod_eq_of_lt e, List.sum_take_succ _ _ hi, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · have : as.length = i + 1 := by omega
    rw [← List.take_length (l := as), this, List.sum_take_succ _ _ hi, map_add] at z
    rw [this, Nat.mod_self, List.take_zero, List.sum_nil, add_zero, ← add_zero (c.short _), ← set.2 (c.short as[i]), ← add_assoc, z, zero_add]
/-- What a row adds to its masks, before the cut to the first bits. -/
def part (γ : Fin 4 → F) (old : Bool) (a : Item F C) : F :=
  let g (l : Link F) := c.P (γ 0 * l.1 + γ 1 * l.2.1 + γ 2 * l.2.2 + γ 3)
  (if old then g a.gives else 0) + if !old || a.entry.kind = .update then g a.takes else 0
theorem row_shift (set : Setting F Sh) (as : List F) (z : c.short as.sum = 0) (p : Pub S F) (γ old) (m : Fin as.length → F × F)
    (a : Item F C × ℕ) (hi : a.2 < as.length) (e : as[a.2] = part c γ old a.1) :
    carryRow c dig p γ (fun i => ((m i).1, (as.take i).sum + (m i).2)) old a = carryRow c.flat dig p γ m old a := by
  have hj : (a.2 + 1) % as.length < as.length := Nat.mod_lt _ (by omega)
  have := cycle c set as z a.2 hi
  simp only [carryRow, hi, hj, dif_pos, CarryRow.mk.injEq, true_and, and_true]
  rw [add_add_add_comm, map_add, this, e, ← add_assoc]
  have h : (if old then c.G γ a.1.gives else 0) + (if (!old || decide (a.1.entry.kind = .update)) then c.G γ a.1.takes else 0) =
      c.short (part c γ old a.1) := by simp only [part, Cipher.G, map_add, apply_ite c.short, map_zero]
  rw [h, set.2]; simp [Cipher.flat, Cipher.G]
variable (nice : Nice hidden k H seen)
include nice
theorem masks_shift {j : Fin N} (hj : first ≤ j) (s n) (δ : ℕ → F) (u) (ψ : _ → ℝ≥0∞) : mean (lawWith H (masks first j s n) u) ψ =
    mean (lawWith H (masks first j s n) u) fun r => ψ (fun i => ((r.1 i).1, δ i + (r.1 i).2), r.2) := by
  refine each_shift H n _ (fun i x => (x.1, δ i + x.2)) (fun i u => ext_mean fun ψ => ?_) u ψ
  rw [decide_eq_true hj]
  simp only [mean_lawWith_map, mean_lawWith_seq, back', lawWith_call, mean_lawWith_pure, nice.lab j (.mask s i) _ trivial, mean_map]
  exact mean_congr _ fun r _ => mean_unif_equiv (Equiv.addLeft (δ i)) fun z => ψ ((r.1, z), r.2)
theorem shown_law (set : Setting F Sh) {j : Fin N} (hj : first ≤ j) (π₀ i q p) (old new : List (Item F C))
    (z : ∀ γ, c.short (old.map (part c γ true) ++ new.map (part c γ false)).sum = 0) (u) (ψ : _ → ℝ≥0∞) :
    mean (lawWith H (shown c dig cutA cut first π₀ i q j p old new (old.length + new.length) old.length) u) ψ =
    mean (lawWith H (shown c.flat dig cutA cut first π₀ i q j p old new (old.length + new.length) old.length) u) ψ := by
  simp only [shown, mean_lawWith_seq]
  refine mean_congr _ fun _ _ => mean_congr _ fun γ _ => ?_
  set as := old.map (part c γ.1.1 true) ++ new.map (part c γ.1.1 false) with has
  rw [show old.length + new.length = as.length by simp [has], masks_shift first nice hj _ _ fun i => (as.take i).sum]
  refine mean_congr _ fun m _ => ?_
  congr 4 <;> refine List.map_congr_left fun a ha => ?_
  · obtain ⟨h, e⟩ := List.mem_zipIdx' ha
    exact row_shift c dig set as (z _) _ _ _ _ a (by simp [has]; omega) (by simp [has, List.getElem_append_left, h, e])
  · obtain ⟨h, h', e⟩ := List.mem_zipIdx ha
    exact row_shift c dig set as (z _) _ _ _ _ a (by simp [has]; omega) (by simp [has, List.getElem_append_right, h, e])
/-- The end of a late rotation shows the same for any links that cancel. -/
theorem carry_law (set : Setting F Sh) {j : Fin N} (hj : first ≤ j) {b} {t : Desk X Key S F C N} (h : Neat Sh b t) {l l'} (π₀ p) {r r'}
    (e : t.items.map (·.blank) = l.map (·.blank)) (e' : r.map (·.2.1.bare) = r'.map (·.2.1.bare))
    (z : r.map (·.2.1.takes) = t.slots.map (·.last)) (u) (ψ : _ → ℝ≥0∞) :
    mean (lawWith H (carry c dig le cutA cut first π₀ t j p r) u) ψ =
    mean (lawWith H (carry c.flat dig le cutA cut first π₀ { t with items := l, slots := l' } j p r') u) fun x =>
      ψ ((x.1.1, turned le t j p r), x.2) := by
  have n : l.length = (sorted le t.items).length := by simpa [sorted] using (congrArg List.length e).symm
  have n' : r'.length = (sorted le (r.map (·.2.1))).length := by simpa [sorted] using (congrArg List.length e').symm
  have E : (sorted le t.items).map (·.blank) = (sorted le l).map (·.blank) := by
    rw [sorted_map le Item.blank fun _ => rfl, sorted_map le Item.blank fun _ => rfl, e]
  have E' : (sorted le (r.map (·.2.1))).map (·.bare) = (sorted le (r'.map (·.2.1))).map (·.bare) := by
    rw [sorted_map le Item.bare fun _ => rfl, sorted_map le Item.bare fun _ => rfl, List.map_map, List.map_map]
    exact congrArg _ e'
  simp only [carry_eq, mean_lawWith_map]
  rw [show t.items.length = (sorted le t.items).length by simp [sorted], show r.length = (sorted le (r.map (·.2.1))).length by simp [sorted],
    shown_law c dig cutA cut first nice set hj, shown_flat, shown_flat (old := sorted le l), n, n']
  · rw [E, E']
  intro γ
  have s (l : List (Item F C)) (f : Item F C → Sh) : ((sorted le l).map f).sum = (l.map f).sum := ((List.mergeSort_perm _ _).map f).sum_eq
  have := h.links (c.G γ)
  rw [map_list_sum, List.map_append, List.sum_append, List.map_map, List.map_map, s, s,
    show (c.short ∘ part c γ true) = fun a : Item F C => c.G γ a.gives + if a.entry.kind = .update then c.G γ a.takes else 0 from
      funext fun a => by simp [part, Cipher.G, apply_ite c.short],
    show (c.short ∘ part c γ false) = (c.G γ ∘ fun a : Item F C => a.takes) from funext fun a => by simp [part, Cipher.G],
    List.sum_map_add, this, ← List.map_map, List.map_map (l := r), show r.map ((fun a => a.takes) ∘ fun x => x.2.1) = _ from z, List.map_map, add_assoc (_ + _)]
  exact set.2 _
end Vrf.Transparency.Anchored
