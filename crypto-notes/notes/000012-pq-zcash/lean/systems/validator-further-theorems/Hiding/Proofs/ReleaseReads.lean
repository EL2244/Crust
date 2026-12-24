import Hiding.GroupProver
import Validator.ValidatorProofs.Base
/-! A release reads of its groups only what it shows. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator
theorem tries_congr {α : Type} {b ask co} {e e' : _ → Q α} {y} (n : e none = e' none) (s : ∀ no l, e (some (no, l, y)) = e' (some (no, l, y)))
    (h1 : ∀ a, co 0 a = none → ∀ a, ∀ z ∈ co 1 a, z = y) : ∀ f no k, (∀ a, ∀ z ∈ co k a, z = y) → tries b ask co e f no k = tries b ask co e' f no k
  | 0, _, _, _ => n
  | f + 1, no, k, h => congrArg _ (funext fun a => by
    rw [tries_congr n s h1 f _ k h]
    refine if_congr .rfl rfl ?_
    split
    · rename_i z u; rw [h a z u, s]
    · exact if_ctx_congr .rfl (fun _ => n) fun u => tries_congr n s h1 f _ 1 (h1 a ((by omega : k = 0) ▸ ‹_›)))
theorem foldr_rel {ι β : Type} {F F' : ι → β → β} (R : List ι → β → β → Prop) {t z z'} (e : R t z z')
    (h : ∀ p i b b', p ++ [i] <+: t → R (p ++ [i]) b b' → R p (F i b) (F' i b')) : ∀ l p, p ++ l = t → R p (l.foldr F z) (l.foldr F' z')
  | [], p, u => by rw [List.append_nil] at u; exact u ▸ e
  | i :: l, p, u => h _ _ _ _ ⟨l, by simpa using u⟩ (foldr_rel R e h l _ (by simpa using u))
theorem snoc_pre {ι α : Type} (g : List α → ι → α) : ∀ (l : List ι) (a : List α), let r := l.foldl (fun l i => l ++ [g l i]) a; a <+: r ∧ r.length = a.length + l.length
  | [], _ => ⟨List.prefix_refl _, rfl⟩
  | i :: l, a => let ⟨u, v⟩ := snoc_pre g l (a ++ [g a i]); ⟨(List.prefix_append ..).trans u, v.trans (by simp; omega)⟩
theorem snoc_take {ι α : Type} (g : List α → ι → α) {p t : List ι} (h : p <+: t) :
    p.foldl (fun l i => l ++ [g l i]) [] = (t.foldl (fun l i => l ++ [g l i]) []).take p.length := by
  obtain ⟨s, rfl⟩ := h
  rw [List.foldl_append, ← zero_add p.length, ← show _ = 0 + _ from (snoc_pre g p []).2]
  exact List.prefix_iff_eq_take.1 (snoc_pre g s _).1
/-- The seven coins that a lot names. -/
def Lot.co {Fl : Type} (B : Prover Fl) (fl : Fl) (x : Stmt) (A : Fin 7 → Fin 2 → Ans) : List Str :=
  (List.finRange 7).foldl (fun l i => l ++ [(A i (if B.plain fl x (l ++ [(A i 0).out 32704 1]) then 0 else 1)).out 32704 1]) []
abbrev Gp := Str × Str × (List Str → Str) × (ℕ → Str) × List Str
variable {α Fl : Type} (B : Prover Fl) (n : ℕ) (c : Cfg) (fl : Fl) (x : Stmt)
/-- What a release holds of a group; the rounds. -/
def gpOf (κ nx : Str) (po : ℕ) (lv : ℕ → Str) (m : List Str → Str) (cs : ℕ → Str) : Gp := let lv := (Array.range 65536).map lv
  (κ, nx ++ le 1696 po ++ H (frame 31 (5 * 2 ^ 40) (le 112 (po / 2 ^ 13568) ++ (List.range 64).flatMap (tn 29 (lv[·]!) 10))), m, cs, lv.toList)
def Lot.gp (L : Lot) (z : Grp × ℕ) : Gp := let y := z.1; let co := Lot.co B fl x L.ans; let j := Fin.ofNat 8 z.2
  let b := if n < 3 then B.core c fl y (L.sy j) else B.sim fl y.x y.po co (L.sy j); let cs := fun p => (L.salt j (.ofNat _ p)).1 ++ b.1 p
  gpOf (L.key j).1 x.nx y.po (fun p => if n < 2 ∨ p ∈ B.places co[6]! then H (frame 28 0 (cs p)) else L.leaf j (.ofNat _ p)) b.2 cs
theorem gp_same {κ nx po lv lv' m m' cs cs'} (h : lv = lv') : let a := gpOf κ nx po lv m cs; let b := gpOf κ nx po lv' m' cs'; a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2.2 = b.2.2.2.2 :=
  h ▸ ⟨rfl, rfl, rfl⟩
def relG (L : Lot) (e : List Str → Q α) (G : List Gp) : Q α := let rd := fun a : Ans => a.out 32704 1
  let tl := fun i s => (H s).take 60 ++ le 3 (x.g / 8) ++ le 1 (i + 1)
  let c1 := fun κ s => H (frame 30 (2 ^ 32) (κ ++ s)); let w := G.map fun y => c1 y.1 y.2.1
  let w' := (sheaf 0 0 ((G.take 1).map (c1 L.key' ·.2.1) ++ w.tail) 2 0).take 128
  (List.finRange 7).foldr (fun (i : Fin 7) f (w : List Str) l ds ns cs => let b := if i = 6 then 20 else 18
    tries b (fun no k => let s := sheaf i no w 2 0; callQ 4 "q" (x.ty ++ x.nx ++ x.nr ++ l ++ ds ++ tl i s)
        (some ⟨1, x.pre, s, s, w', if n < 1 then none else L.ans i k⟩))
      (fun k a => some (rd (if n < 1 then a else L.ans i k)) |>.filter fun y => B.plain fl x (cs ++ [y]))
      (·.elim (e []) fun (no, l, y) => let cs := cs ++ [y]; f ((w.zip G).map fun (u, g) => H (two 30 ((i + 2) * 2 ^ 32) u
        (H (frame 31 (6 * 2 ^ 40 + i + 2) (x.nx ++ g.2.2.1 cs))))) l (ds ++ tl i (sheaf i no w 2 0)) (ns ++ le 4 no) cs) (2 ^ (b + 11)) 0 0)
    (fun _ _ ds ns cs => let o := B.places cs[6]!; e (ds :: ns :: G.flatMap fun g => g.1 :: (List.range 6).map (fun i => g.2.2.1 (cs.take (i + 1))) ++
      g.2.2.2.2 ++ ((List.range 65536).filter (· ∈ o)).map g.2.2.2.1)) w (zero 32) [] [] []
theorem release_gp (L J) (e : List Str → Q α) : let x := (J.map (·.x)).headD default
    release B n c fl L J e = relG B n fl x L e (J.zipIdx.map (L.gp B n c fl x)) := rfl
variable {B n c fl x}
attribute [local irreducible] tries H frame two List.range Array.range Ans.out sheaf in
theorem relG_congr {ι : Type} (L : Lot) (e : List Str → Q α) {l : List ι} {φ ψ : ι → Gp} (h : let co := Lot.co B fl x L.ans; ∀ z ∈ l, ((φ z).1 = (ψ z).1 ∧ (φ z).2.1 = (ψ z).2.1 ∧
    (φ z).2.2.2.2 = (ψ z).2.2.2.2) ∧ (∀ p ∈ B.places co[6]!, (φ z).2.2.2.1 p = (ψ z).2.2.2.1 p) ∧ ∀ i, (φ z).2.2.1 (co.take (i + 1)) = (ψ z).2.2.1 (co.take (i + 1))) :
    relG B 2 fl x L e (l.map φ) = relG B 2 fl x L e (l.map ψ) := by
  have a : ∀ (m) (F : Str → Str → Str), ((l.map φ).take m).map (fun y => F y.1 y.2.1) = ((l.map ψ).take m).map fun y => F y.1 y.2.1 := fun m F => by
    simp only [← List.map_take, List.map_map]
    exact List.map_congr_left fun z u => congrArg₂ F (h z (List.mem_of_mem_take u)).1.1 (h z (List.mem_of_mem_take u)).1.2.1
  have a1 := a l.length fun κ s => H (frame 30 (2 ^ 32) (κ ++ s))
  rw [List.take_of_length_le (List.length_map _).le, List.take_of_length_le (List.length_map _).le] at a1
  have tk := fun p => @snoc_take _ _ (fun l i => (L.ans i (if B.plain fl x (l ++ [(L.ans i 0).out 32704 1]) then 0 else 1)).out 32704 1) p (List.finRange 7)
  unfold Lot.co at h
  generalize hc : List.foldl _ [] (List.finRange 7) = co at h tk
  unfold relG
  dsimp only
  rw [a1, a 1 fun _ s => H (frame 30 (2 ^ 32) (L.key'.1 ++ s))]
  refine foldr_rel (fun p (f f' : List Str → Str → Str → Str → List Str → Q α) => ∀ w l ds ns, f w l ds ns (co.take p.length) = f' w l ds ns (co.take p.length))
    (fun w l ds ns => ?_) (fun p i f f' o r w l ds ns => ?_) _ [] rfl _ _ _ _
  · rw [List.nil_append, ← tk _ (List.prefix_refl _), hc, List.flatMap_map, List.flatMap_map]
    refine congrArg (e <| _ :: _ :: ·) (List.flatMap_congr fun z m => ?_)
    rw [(h z m).1.1, (h z m).1.2.2, List.map_congr_left fun i _ => (h z m).2.2 i, List.map_congr_left fun p o => (h z m).2.1 p (of_decide_eq_true (List.mem_filter.1 o).2)]
  · have q := tk _ o
    rw [List.foldl_append, tk _ ((List.prefix_append ..).trans o), List.foldl_cons, List.foldl_nil] at q
    refine tries_congr (y := (L.ans i (if B.plain fl x (co.take p.length ++ [(L.ans i 0).out 32704 1]) then 0 else 1)).out 32704 1) (by rfl) (fun no l => ?_) (fun a n a z m => ?_) _ _ _ fun a z m => ?_ <;>
      simp only [Option.elim, Option.mem_def, Option.filter_eq_some_iff, Option.some.injEq, Nat.reduceLT, if_false, List.zip_map_right, List.map_map] at *
    · rw [q, r, List.length_append]
      exact congrArg (f' · _ _ _ _) (List.map_congr_left fun z m => congrArg (fun t => H (two _ _ _ (H (frame _ _ (_ ++ t))))) ((h _ (List.of_mem_zip m).2).2.2 _))
    · rw [if_neg (by simpa using n), m.1]
    · rw [if_pos (m.1 ▸ m.2), m.1]
theorem relG_sy (L : Lot) (s G) (e : List Str → Q α) : relG B 3 fl x {L with sy := s} e G = relG B 2 fl x L e G := by
  simp only [relG, Nat.reduceLT, if_false]
theorem release23 {J : List Grp} (L : Lot) (s) (e : List Str → Q α) (h : let co := Lot.co B fl ((J.map (·.x)).headD default) L.ans
    ∀ z ∈ J.zipIdx, let a := B.core c fl z.1 (L.sy (.ofNat 8 z.2)); let b := B.sim fl z.1.x z.1.po co (s (.ofNat 8 z.2))
      (∀ p ∈ B.places co[6]!, a.1 p = b.1 p) ∧ ∀ i, a.2 (co.take (i + 1)) = b.2 (co.take (i + 1))) :
    release B 2 c fl L J e = release B 3 c fl {L with sy := s} J e := by
  rw [release_gp, release_gp, relG_sy]
  exact relG_congr L e fun z m => ⟨gp_same (funext fun p => if_ctx_congr (by simp) (fun o => congrArg (H <| frame 28 0 <| _ ++ ·) ((h z m).1 p (o.resolve_left (by decide)))) fun _ => rfl),
    fun p o => congrArg (_ ++ ·) ((h z m).1 p o), (h z m).2⟩
end ByteValidator
