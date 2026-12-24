import ThresholdCircuits.Tower.Angles
import ThresholdCircuits.Tower.Walks

/-!
# Shears of a sequence

The generators of the tower act on sequences `v₀, v₁, …` over a field. A generator of colour `k` adds a multiple of `vₘ`
to `vₘ₊₁` for all `m ≡ k` modulo `h`. A generator without a colour adds a constant to `v₀`. Up to notation, the coloured
ones are the paper's elementary matrices over a polynomial ring.

Neighbouring colours generate a Heisenberg group, and the others commute. If one colour is removed, the sequence falls
apart into blocks of length `h` that are all treated alike.
-/

namespace ThresholdCircuits.Tower

variable {F : Type} [Field F] {h : ℕ} {k l : Option (ZMod h)} {m : ℕ}

/-- The colour of the generators that change the coordinate `m`. -/
def shade (h : ℕ) : ℕ → Option (ZMod h)
  | 0 => none
  | m + 1 => some m

/-- The colour of the next coordinate. -/
def next : Option (ZMod h) → Option (ZMod h)
  | none => some 0
  | some k => some (k + 1)

/-- The coordinate before `m`. Before the first one comes the constant 1. -/
def prev (v : ℕ → F) : ℕ → F
  | 0 => 1
  | m + 1 => v m

/-- The action of a generator, which is given by a colour and a multiplier. -/
def shear (g : Option (ZMod h) × F) (v : ℕ → F) (m : ℕ) : F := v m + if shade h m = g.1 then g.2 * prev v m else 0

theorem shade_succ : shade h (m + 1) = next (shade h m) := by cases m <;> simp [shade, next]

theorem prev_congr {u v : ℕ → F} (e : ∀ j < m, u j = v j) : prev u m = prev v m := by
  cases m
  exacts [rfl, e _ (Nat.lt_succ_self _)]

theorem prev_shear (ne : shade h m ≠ next k) (c : F) (v : ℕ → F) : prev (shear (k, c) v) m = prev v m := by
  cases m with
  | zero => rfl
  | succ m => exact add_eq_left.2 (ite_eq_right fun e => ne (by rw [shade_succ, e]))

@[simp] theorem shear_zero (v : ℕ → F) : shear (k, 0) v = v := by funext m; simp [shear]

section
variable (two : (2 : ZMod h) ≠ 0)
include two

theorem ne_next_next (k : Option (ZMod h)) : k ≠ next (next k) := by
  cases k with
  | none => simp [next]
  | some k => exact fun e => two (by linear_combination -Option.some.inj e)

theorem ne_next (k : Option (ZMod h)) : k ≠ next k := fun e => ne_next_next two k (by rw [← e, ← e])

theorem isAction_shear (k : Option (ZMod h)) : IsAction fun c : F => shear (k, c) := by
  refine ⟨shear_zero, fun a b v => funext fun m => ?_⟩
  rw [shear, shear, shear]
  split_ifs with e
  · rw [prev_shear (e.trans_ne (ne_next two k))]; ring
  · ring

omit two in
/-- Colours that are not neighbours commute. -/
theorem commutes_shear (hk : k ≠ next l) (hl : l ≠ next k) :
    Commutes (fun c : F => shear (k, c)) fun c => shear (l, c) := by
  intro a b v
  funext m
  have h₁ (e : shade h m = k) := prev_shear (e.trans_ne hk) b v
  have h₂ (e : shade h m = l) := prev_shear (e.trans_ne hl) a v
  simp only [shear]
  rw [ite_congr rfl (fun e => congrArg (a * ·) (h₁ e)) fun _ => rfl,
    ite_congr rfl (fun e => congrArg (b * ·) (h₂ e)) fun _ => rfl]
  ring

/-- Neighbouring colours generate a Heisenberg group. -/
theorem heisenberg_shear (k : Option (ZMod h)) : Heisenberg (fun c : F => shear (k, c)) fun c => shear (next k, c) := by
  -- The commutator adds a multiple of `D v`, which looks two coordinates back.
  let D (v : ℕ → F) : ℕ → F := fun | 0 => 0 | m + 1 => if shade h m = k then prev v m else 0
  have D_congr {u v : ℕ → F} (e : ∀ m, shade h m = k → prev u m = prev v m) : D u = D v := by
    funext m
    cases m
    exacts [rfl, ite_congr rfl (e _) fun _ => rfl]
  have D_zero (v : ℕ → F) {m : ℕ} (ne : shade h m ≠ next k) : D v m = 0 := by
    cases m
    exacts [rfl, ite_eq_right fun e => ne (by rw [shade_succ, e])]
  have prev_X (a : F) (v m) : prev (shear (k, a) v) m = prev v m + a * D v m := by
    cases m with
    | zero => simp [prev, D]
    | succ m => exact congrArg (v m + ·) (by simp [D])
  obtain ⟨Z, hZ⟩ : ∃ Z : F → (ℕ → F) → ℕ → F, ∀ c v m, Z c v m = v m + c * D v m := ⟨_, fun _ _ _ => rfl⟩
  clear_value D
  have prev_Z (c v) {m : ℕ} (ne : shade h m ≠ next (next k)) : prev (Z c v) m = prev v m := by
    cases m with
    | zero => rfl
    | succ m => simp only [prev, hZ, D_zero v (m := m) fun e => ne (by rw [shade_succ, e]), mul_zero, add_zero]
  have DX (a : F) (v) : D (shear (k, a) v) = D v := D_congr fun m e => prev_shear (e.trans_ne (ne_next two k)) _ _
  have DY (b : F) (v) : D (shear (next k, b) v) = D v :=
    D_congr fun m e => prev_shear (e.trans_ne (ne_next_next two k)) _ _
  have DZ (c v) : D (Z c v) = D v := D_congr fun m e => prev_Z _ _ (e.trans_ne (ne_next_next two k))
  refine ⟨Z, ⟨fun v => funext fun m => by simp [hZ], fun a b v => funext fun m => by simp only [hZ, DZ]; ring⟩,
    fun c a v => funext fun m => ?_, fun c b v => funext fun m => ?_, fun a b v => funext fun m => ?_⟩
  · simp only [hZ, DX, shear]
    split_ifs with e
    · rw [prev_Z _ _ (e.trans_ne (ne_next_next two k))]; ring
    · ring
  · simp only [hZ, DY, shear]
    split_ifs with e
    · rw [prev_Z _ _ (e.trans_ne (ne_next two _))]; ring
    · ring
  · simp only [hZ, DY, shear, prev_X]
    split_ifs with e e' e'
    · exact absurd (e.symm.trans e') (ne_next two k)
    · rw [prev_Z _ _ (e.trans_ne (ne_next_next two k)), prev_shear (e.trans_ne (ne_next_next two k)), D_zero v e']; ring
    · ring
    · rw [D_zero v e']; ring

end

/-- Make the generators of colour `i` do nothing. -/
def without (i : ZMod h) (g : Option (ZMod h) × F) : Option (ZMod h) × F := (g.1, if g.1 = some i then 0 else g.2)

/-- Without the colour `i`, a word is determined by what it does to the first `2h` coordinates. -/
theorem walk_eq_of_prefix [NeZero h] (i : ZMod h) {w w' : List (Option (ZMod h) × F)}
    (e : ∀ v, ∀ m < 2 * h, walk (shear ∘ without i) w v m = walk (shear ∘ without i) w' v m) (v : ℕ → F) :
    walk (shear ∘ without i) w v = walk (shear ∘ without i) w' v := by
  have shift (w : List (Option (ZMod h) × F)) (u v : ℕ → F) (huv : ∀ m > i.val, u m = v (h + m)) :
      ∀ m > i.val, walk (shear ∘ without i) w u m = walk (shear ∘ without i) w v (h + m) := by
    induction w generalizing u v with
    | nil => exact huv
    | cons g w ih =>
      refine ih _ _ fun m hm => ?_
      obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have same : shade h (h + (m + 1)) = shade h (m + 1) := by simp [← add_assoc, shade]
      simp only [Function.comp, shear, huv _ hm, same]
      refine congrArg _ (ite_congr rfl (fun hg => ?_) fun _ => rfl)
      obtain rfl | hm := (Nat.le_of_lt_succ hm).eq_or_lt
      · have : g.1 = some i := by simpa [shade, without] using hg.symm
        simp [without, this]
      · exact congrArg _ (huv m hm)
  funext m
  induction m using Nat.strong_induction_on generalizing v with | _ m ih
  by_cases hm : m < 2 * h
  · exact e v m hm
  have := ZMod.val_lt i
  obtain ⟨m, rfl⟩ : ∃ j, m = h + j := ⟨m - h, by omega⟩
  rw [← shift w _ v (fun _ _ => rfl) m (by omega), ← shift w' _ v (fun _ _ => rfl) m (by omega), ih m (by omega)]

end ThresholdCircuits.Tower
