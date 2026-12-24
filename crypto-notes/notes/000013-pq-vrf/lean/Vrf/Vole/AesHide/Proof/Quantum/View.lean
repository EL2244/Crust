import Vrf.Vole.AesHide.Proof.Quantum.Plan
import Vrf.Vole.AesHide.Proof.Quantum.Answer
import Vrf.Vole.AesHide.Proof.Miss
/-! # The simulator's answers are the entries of the planted table -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function
variable {P : Params} {G β γ : Type} {RG : G → Type} (side : Qrom.Table RG) (wit : Wits (S := P.S) P.R RG) (g : Ω P)

def witOf (s : P.St) : Option (Bits P.S.Wit) := (val side (wit s)).map (·.1)
/-- The value of a routine of the simulator on tables. -/
def ev (p : Sim P RG β) : β := val (Math.join side (tab g)) (p.via (replies wit))
theorem ev_pure (b : β) : ev side wit g (pure b) = b := rfl
theorem ev_bind (p : Sim P RG β) (f : β → Sim P RG γ) : ev side wit g (p >>= f) = ev side wit g (f (ev side wit g p)) := by
  simp only [ev, via_bind, val_bind]
theorem ev_plainly (z) : ev side wit g (plainly z) = tab g z := rfl
theorem val_side (p : Prog G RG β) : val (Math.join side (tab g)) (Core.left p : World RG (V P) β) = val side p := val_via ..
def Trial.Passes (w : Bits P.S.Wit) : Trial P → Prop | .inl t => w ∘ .inl = t.2 | .inr t => t.2.1 w = t.2.2
def Trial.st : Trial P → P.St | .inl t => t.1 | .inr t => t.1
variable {side wit}
theorem ev_trying {t : Trial P} {w} (h : witOf side wit t.st = some w) (yes : _ → Sim P RG β) (no) :
    ev side wit g (trying t yes no) = if t.Passes w then ev side wit g (yes w) else ev side wit g no := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  rcases t with t | t <;> rw [trying, ev_bind]
  · have : ev side wit g (call (R := Replies P RG) (.inl (.test t.1 t.2))) = if x.1 ∘ .inl = t.2 then some x.1 else none := by
      simp only [ev, via_call, replies, Wits.answer, val_map, val_side]; erw [hx]; rfl
    rw [this, Trial.Passes]; split <;> rfl
  · have : ev side wit g (call (R := Replies P RG) (.inr t)) = if t.2.1 x.1 = t.2.2 then some x.1 else none := by
      simp only [ev, via_call, replies, val_map, val_side]; erw [hx]; rfl
    rw [this, Trial.Passes]; split <;> rfl

theorem moved {a b x : Blk} : a = x + b ↔ x = b + a := by
  constructor <;> rintro rfl
  · rw [add_comm x, ← add_assoc, blk_add_self, zero_add]
  · rw [add_comm b, add_assoc, blk_add_self, add_zero]
theorem swap_fwd (π : Equiv.Perm Blk) (a b x) :
    (Equiv.swap (π a) b * π) x = if x = a then b else if π x = b then π a else π x := by
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, EmbeddingLike.apply_eq_iff_eq]
theorem swap_inv (π : Equiv.Perm Blk) (a b x) :
    (Equiv.swap (π a) b * π).symm x = if x = b then a else if π.symm x = a then π.symm b else π.symm x := by
  rw [Equiv.symm_apply_eq, swap_fwd]
  split_ifs <;> simp_all [eq_comm]
namespace Kept
variable (y : Kept P) (w : Bits P.S.Wit)
theorem told_arg (j) : (y.told w).arg j = (y.told 0).arg j + w ∘ .inl := by
  have : (0 : Bits P.S.Wit) ∘ (Sum.inl : Fin 128 → _) = 0 := rfl
  rcases j with p | p | e <;> simp only [told, Made.arg, Made.seed, Made.δ, this] <;> abel
theorem passes_arg (j x) : (y.isArg j x).Passes w ↔ x = (y.told w).arg j := by rw [told_arg]; exact moved
theorem passes_ans (j x) : (y.isAns j x).Passes w ↔ x = y.ans w j := by
  rcases j with p | j
  swap; · rcases j with j | j <;> exact eq_comm
  set f := fun s : Blk => orth s + (part y.m.c p.1 p.2.succ + 1) • s
  have add (a b : Blk) : orth (a + b) = orth a + orth b := funext fun i => by
    simp only [orth, Pi.add_apply]; split; exacts [by ring, rfl]
  have node : (y.told w).node p = (y.told 0).node p + f (w ∘ .inl) := by
    have : (0 : Bits P.S.Wit) ∘ (Sum.inl : Fin 128 → _) = 0 := rfl
    simp only [told, Made.node, Made.seed, Made.δ, leanHidden, this, zero_add, add, smul_add, f]; abel
  have inj : Injective f := orth_inj _
  show w ∘ .inl = invFun f (x + (y.told 0).node p) ↔ x = (y.told w).node p
  rw [node, ← moved]
  constructor
  · intro e; rw [e]; exact invFun_eq ((Finite.injective_iff_surjective.1 inj) _)
  · intro e; rw [← e]; exact (leftInverse_invFun inj _).symm
theorem κ_inj : Injective y.κ := fun a b h => add_left_cancel (a := y.pad) (funext fun i => by
  have := congrFun h ⟨i + 128, by omega⟩
  simpa [κ, halves] using this)
def head (K : Dg) : Blk := fun i => K ⟨i, by omega⟩
theorem head_κ (δ) : head (y.κ δ) = y.tag := funext fun i => by simp [head, κ, halves]
variable (u : Ω P)
theorem apply_hash (z : Pt P) (h : z ≠ .coins y.D.1 (w ∘ .inl)) : (y.apply w u).1 z = (y.shown (.inl z)).getD (u.1 z) := by
  simp only [apply, lay, update_of_ne h, stamp, shown]
  by_cases a : ∃ e ∈ y.log, e.1 = .inl z <;> cases z <;>
    simp [a, cover, patch, Links.five, Links.at, Links.places, Links.Starts, region, tab] <;> split <;> simp [*]
theorem apply_coins : (y.apply w u).1 (.coins y.D.1 (w ∘ .inl)) = y.κ (w ∘ .inl) := by simp [apply, lay]
theorem apply_hi (K x) (h : K ≠ y.κ (w ∘ .inl)) :
    tab (y.apply w u) (.inr (.inr (K, x))) = (y.shown (.inr (.inr (K, x)))).getD (tab u (.inr (.inr (K, x)))) := by
  simp only [tab, apply, lay, update_of_ne h, stamp, shown, patch, Links.at, Links.places, Links.Starts, region]
  by_cases a : K = y.D.1 ∨ K = y.D.2.2.2 <;> simp [a]
theorem apply_κ : (y.apply w u).2.2 (y.κ (w ∘ .inl)) = y.coins w (y.κ (w ∘ .inl)) := by simp [apply, lay]
theorem apply_lo (k) : (y.apply w u).2.1 k = if h : ∃ j, y.m.key j = k then
    Equiv.swap (u.2.1 k ((y.told w).arg h.choose)) (y.ans w h.choose) * u.2.1 k else u.2.1 k := by
  have e : (fun j => j ∈ (univ : Finset (Slot P)) ∧ y.m.key j = k) = fun j => y.m.key j = k := by simp
  simp only [apply, lay, stamp, patch, Links.places, region, or_self, if_false, e]
end Kept

variable (side wit) in
/-- The table after the requests of l. -/
def view : Shelf P → Ω P | [] => g | y :: l => after y.1 ((witOf side wit y.1).getD 0) y.2.1 y.2.2 (view l)
variable (side wit) in
def Shelf.Ok (l : Shelf P) : Prop := ∀ e ∈ l, ∀ y ∈ e.2.2, y.m.s = e.1 ∧ (witOf side wit e.1).isSome
def Shelf.keyed (l : Shelf P) (k : Blk) : ℕ := l.countP fun e => @decide (∃ y ∈ e.2.2, ∃ j, y.m.key j = k) (propDecidable _)
def Shelf.tagged (l : Shelf P) (t : Blk) : ℕ := l.countP fun e => @decide (∃ y ∈ e.2.2, y.tag = t) (propDecidable _)
def Shelf.load (l : Shelf P) : Z P → ℕ | .inl _ => 0 | .inr (.inl x) => l.keyed x.1 | .inr (.inr x) => l.tagged (Kept.head x.1)
theorem load_cons (e) (l : Shelf P) (z) : l.load z ≤ Shelf.load (e :: l) z := by
  rcases z with z | z | z; exacts [le_rfl, List.countP_cons.ge.trans' (Nat.le_add_right ..), List.countP_cons.ge.trans' (Nat.le_add_right ..)]
theorem ev_answer (l : Shelf P) (ok : l.Ok side wit) : ∀ ν z, l.load z ≤ ν → ev side wit g (answer ν l z) = tab (view side wit g l) z := by
  induction l with
  | nil => exact fun ν z _ => by rw [answer_nil]; rfl
  | cons e l ih =>
    replace ih := ih fun e he => ok e (.tail _ he)
    obtain ⟨s, σ, _ | y⟩ := e
    · intro ν z hν
      have hν := (load_cons ..).trans hν
      by_cases h : ∃ s', z = .inl (.salt s')
      · obtain ⟨s', rfl⟩ := h
        rw [answer_salt]
        split
        · next e => subst e; exact (update_self (Pt.salt s') σ (view side wit g l).1).symm
        · next e => rw [ih _ _ hν]; simp [view, after, setSalt, tab, update_of_ne (fun x => e (Pt.salt.inj x))]
      · rw [answer_none _ _ _ _ _ fun s' e => h ⟨s', e⟩, ih _ _ hν]
        rcases z with z | z | z; swap; rfl; swap; rfl
        exact (update_of_ne (fun e => h ⟨s, congrArg _ e⟩) _ _).symm
    obtain ⟨rfl, hw⟩ := ok _ (.head _) y rfl
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
    have vw : view side wit g ((y.m.s, σ, some y) :: l) = y.apply w (view side wit g l) := by simp [view, after, hw]
    have rest (ν z) (hν : Shelf.load l z ≤ ν) : ev side wit g (below ν l y z) = (y.shown z).getD (tab (view side wit g l) z) := by
      unfold below; cases y.shown z; exacts [ih _ _ hν, rfl]
    rw [vw]
    set u := view side wit g l
    rintro ν (z | ⟨k, f, x⟩ | ⟨K, x⟩) hν <;> have hl := (load_cons ..).trans hν
    · by_cases e : z = .coins y.D.1 (w ∘ .inl)
      · subst e
        rw [answer_coins, if_pos rfl, ev_trying g (t := .inl _) hw, if_pos (show Trial.Passes w (.inl (y.m.s, w ∘ .inl)) from Eq.refl _)]; exact (y.apply_coins w u).symm
      refine .trans ?_ ((rest ν _ hl).trans (y.apply_hash w u z e).symm)
      by_cases h : ∃ σ' δ, z = .coins σ' δ
      · obtain ⟨σ', δ, rfl⟩ := h
        rw [answer_coins]
        split
        · next a => rw [ev_trying g (t := .inl _) hw, if_neg fun b : Trial.Passes w (.inl (_, δ)) => e (by rw [a, ← show _ = δ from b])]
        · rfl
      · rw [answer_hash _ _ _ _ _ _ fun a b e => h ⟨a, b, e⟩]
    · by_cases h : ∃ j, y.m.key j = k
      · have : Shelf.keyed l k + 1 ≤ ν := le_of_eq_of_le (List.countP_cons_of_pos (by simpa using h)).symm hν
        obtain ⟨ν, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
        have old (f x) : ev side wit g (older ν l k f x) = Core.both (u.2.1 k) (f, x) := ih ν _ (Nat.le_of_succ_le_succ this)
        have sa (j x) : witOf side wit (y.isArg j x).st = some w := hw
        have sb (j x) : witOf side wit (y.isAns j x).st = some w := by rcases j with j | j | j <;> exact hw
        show _ = Core.both ((y.apply w u).2.1 k) (f, x)
        rw [y.apply_lo, dif_pos h]
        cases f
        · rw [answer_inv _ _ _ _ _ _ _ h, ev_trying g (sb ..), ev_bind, ev_trying g (sa ..), old, old, y.passes_ans, y.passes_arg]
          refine .trans ?_ (swap_inv ..).symm; congr!
        · rw [answer_fwd _ _ _ _ _ _ _ h, ev_trying g (sa ..), ev_bind, ev_trying g (sb ..), old, old, y.passes_ans, y.passes_arg]
          refine .trans ?_ (swap_fwd ..).symm; congr!
      · rw [answer_lo _ _ _ _ _ _ _ _ h, ih _ _ hl]
        show _ = Core.both ((y.apply w u).2.1 k) (f, x)
        rw [y.apply_lo, dif_neg h]; rfl
    · by_cases h : ∃ δ, K = y.κ δ
      · have : Shelf.tagged l (Kept.head K) + 1 ≤ ν := le_of_eq_of_le (List.countP_cons_of_pos (by
          obtain ⟨δ, rfl⟩ := h; simp [Kept.head_κ])).symm hν
        obtain ⟨ν, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
        rw [answer_hi_succ _ _ _ _ _ _ _ h, ev_trying g (t := .inl _) hw]
        split
        · next e =>
          have e : K = y.κ (w ∘ .inl) := h.choose_spec.trans (congrArg _ (Eq.symm e))
          show _ = Core.both ((y.apply w u).2.2 K) x
          rw [e, y.apply_κ]; rfl
        · next e => rw [rest ν (.inr (.inr (K, x))) (Nat.le_of_succ_le_succ this), y.apply_hi w u K x fun a => e (y.κ_inj (a.symm.trans h.choose_spec))]
      · rw [answer_hi _ _ _ _ _ _ _ h, rest _ _ hl, y.apply_hi w u K x fun a => h ⟨_, a⟩]
end Vrf.Vole.Cipher
