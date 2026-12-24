import Validator.ValidatorParts.Setup
import Validator.ValidatorProofs.SidBindsKit
import Validator.ValidatorProofs.Glue
/-! fd binds every byte of a kit. -/
set_option linter.deprecated false
namespace ByteValidator
open SealLevels Tm
def ofS (s : Str) : ByteArray := ⟨(s.map .ofFin).toArray⟩
theorem ofS_toS (b : ByteArray) : ofS (toS b) = b := by cases b; simp [ofS, toS, Function.comp_def]
theorem toS_inj : Function.Injective toS := Function.LeftInverse.injective ofS_toS
theorem toS_len (b : ByteArray) : (toS b).length = b.size := by simp [toS]
theorem pend_le (s) : ∀ l o, o ≤ pend s l o
  | [], _ => le_rfl
  | _ :: l, _ => le_trans (by omega) (pend_le s l _)
theorem pend_pre {s t : Str} : ∀ l o, pend s l o ≤ s.length → pend (s ++ t) l o = pend s l o
  | [], _, _ => rfl
  | z :: l, o, h => by
    have := (pend_le s l _).trans h
    rw [pend, show sl (s ++ t) o 8 = sl s o 8 by rw [sl, sl, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]]
    exact pend_pre l _ h
theorem f2_app {α : Type} {R : α → α → Prop} {a a' b b'} (h : List.Forall₂ R (a ++ b) (a' ++ b')) (l : a.length = a'.length) :
    List.Forall₂ R a a' ∧ List.Forall₂ R b b' :=
  ⟨by simpa only [List.take_left', ← l, List.take_left] using List.forall₂_take_append _ _ _ h, by simpa only [← l, List.drop_left] using List.forall₂_drop_append _ _ _ h⟩
variable {g : Pt → Lab → Prop}
section
variable (b : Bij g)
include b
theorem whole_inj {x y} (p : Whole x) (q : Whole y) (e : Eqv g (bytes 7 (toS x)) (bytes 7 (toS y))) : x = y := by
  wlog l : x.size ≤ y.size generalizing x y
  · exact (this q p (e.imp fun _ => And.symm) (by omega)).symm
  obtain ⟨t, u⟩ := bytes_pre b (toS_len y ▸ q.1) (by rwa [toS_len, toS_len]) e
  have := pend_pre (t := t) _ _ (p.2.trans (toS_len x).symm).le
  rw [u, p.2, q.2] at this
  exact toS_inj (List.IsPrefix.eq_of_length ⟨t, u⟩ (by rw [toS_len, toS_len, this]))
theorem progs_inj : ∀ {l l' : List (ByteArray × ByteArray)}, (∀ z ∈ l, Whole z.1 ∧ Whole z.2) → (∀ z ∈ l', Whole z.1 ∧ Whole z.2) → List.Forall₂ (Eqv g)
    ((l.flatMap fun z => [z.1, z.2]).map fun b => bytes 7 (toS b)) ((l'.flatMap fun z => [z.1, z.2]).map fun b => bytes 7 (toS b)) → l = l'
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, p, q, .cons x (.cons y z) => congrArg₂ _ (Prod.ext (whole_inj b (p _ (.head _)).1 (q _ (.head _)).1 x)
      (whole_inj b (p _ (.head _)).2 (q _ (.head _)).2 y)) (progs_inj (fun z m => p z (.tail _ m)) (fun z m => q z (.tail _ m)) z)
theorem kit_inj {k k' : Kit0} (o : k.Ok) (o' : k'.Ok) (e : Eqv g (k.fdOf k.f0T) (k'.fdOf k'.f0T)) : k = k' := by
  obtain ⟨⟨-, n, t⟩, l, w⟩ := o
  obtain ⟨⟨-, n', t'⟩, l', w'⟩ := o'
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at l l'
  obtain ⟨x, y, -⟩ := e.call b
  obtain ⟨y1, y⟩ := List.append_inj (bytes_inj b (by simp only [List.length_append]; omega) y) (by omega)
  obtain ⟨y2, y3⟩ := List.append_inj y (by omega)
  have ps : ∀ k : Kit0, (k.ps.map fun b => bytes 7 (toS b)).length = 2 * k.ns := fun k => by
    simp [Kit0.ps, Kit0.ns, List.length_flatMap, Nat.mul_comm]
  obtain ⟨s1, s2⟩ := List.append_inj (List.append_cancel_left (raw_inj (by simp) (by simp) (tree_pre b (by
    simp only [List.length_cons, List.length_append, chunks_len, ps]; omega) (by simp only [List.length_cons, List.length_append, chunks_len, ps]; omega)
    x _ (.tail _ (.head _))))) (by simp)
  have s1 := le_inj t t' s1
  have s2 := le_inj (by omega) (by omega) s2
  have m : k.ns = k'.ns := by omega
  obtain _ | ⟨a1, _ | ⟨-, _ | ⟨a2, a⟩⟩⟩ := tree_inj b (by simp only [List.length_cons, List.length_append, chunks_len, ps, m]) x
  obtain ⟨a3, a⟩ := f2_app a (by simp only [chunks_len])
  obtain ⟨a4, a⟩ := f2_app a (by simp only [chunks_len, m])
  obtain ⟨a5, _ | ⟨a6, a7⟩⟩ := f2_app a (by simp only [ps, m])
  rw [← m] at a4
  have := raw_inj (by omega) (by omega) a1
  have := toS_inj (bytes_inj b (by rw [toS_len, toS_len, s1]) a2)
  have := chunks_inj (by omega) (by omega) a3
  have := chunks_inj (by omega) (by omega) a4
  have := progs_inj b w w' a5
  have := raw_inj (by omega) (by omega) a6
  have := chunks_inj (by omega) (by omega) a7
  obtain ⟨⟨⟩⟩ := k
  obtain ⟨⟨⟩⟩ := k'
  congr 2
end
/-- A digest may be replaced by the calls that gave it. -/
def Tm.Imp (g : Pt → Lab → Prop) (t t' : Tm) : Prop := ∀ d, Ev g t d → Ev g t' d
theorem Tm.Imp.call {k h j i a c d a' c' d'} (x : Imp g a a') (y : Imp g c c') (z : Imp g d d') : Imp g (call k h j i a c d) (call k h j i a' c' d') := by
  rintro _ (_ | ⟨p, q, r, e⟩); exact .call (x _ p) (y _ q) (z _ r) e
theorem Tm.Imp.rfl {t} : Imp g t t := fun _ => id
theorem leaves_imp {k} : ∀ {i l l'}, List.Forall₂ (Imp g) l l' → List.Forall₂ (Imp g) (leaves k i l) (leaves k i l')
  | _, _, _, .nil => .nil
  | _, _, _, .cons x .nil => .cons (x.call .rfl .rfl) .nil
  | _, _, _, .cons x (.cons y .nil) => .cons (x.call y .rfl) .nil
  | _, _, _, .cons x (.cons y (.cons z t)) => .cons (x.call y z) (leaves_imp t)
theorem up_imp {k h} : ∀ {i l l'}, List.Forall₂ (Imp g) l l' → List.Forall₂ (Imp g) (Tm.up k h i l) (Tm.up k h i l')
  | _, _, _, .nil => .nil
  | _, _, _, .cons x .nil => .cons (.call .rfl x .rfl) .nil
  | _, _, _, .cons x (.cons y t) => .cons (.call .rfl x y) (up_imp t)
theorem top_imp {k} : ∀ {f h l l'}, List.Forall₂ (Imp g) l l' → Imp g (top k f h l) (top k f h l')
  | _, _, _, _, .nil => .rfl
  | _, _, _, _, .cons x .nil => by simpa only [top] using x
  | 0, _, _, _, .cons _ (.cons _ _) => .rfl
  | f + 1, _, _, _, .cons x (.cons y t) => top_imp (f := f) (up_imp (.cons x (.cons y t)))
theorem tree_imp {k l l'} (h : List.Forall₂ (Imp g) l l') : Imp g (tree k l) (tree k l') := by
  have := leaves_imp (k := k) (i := 0) h
  rw [tree, tree, ← this.length_eq]; exact top_imp this
theorem raw_imp {G : Log} {t : Tm} {s} (h : t.eval G = some s) : Imp (gr G) (.raw s) t := by
  obtain ⟨d, rfl, e⟩ := ev_of h
  exact fun _ x => raw_ev x ▸ e
theorem fd_ev {G : Log} {k : Kit0} {f0 fd} (x : k.f0 G = some f0) (y : (k.fdOf (.raw f0)).eval G = some fd) :
    ∃ d : Lab, d.1 = fd ∧ Ev (gr G) (k.fdOf k.f0T) d := by
  simp only [Kit0.f0, Option.bind_eq_some_iff] at x
  obtain ⟨t, p, u, q, x⟩ := x
  have r : ∀ l, List.Forall₂ (Imp (gr G)) l l := fun _ => List.forall₂_same.2 fun _ _ => .rfl
  refine (ev_of y).imp fun d z => ⟨z.1, Imp.call (fun _ v => tree_imp ?_ _ (raw_imp x _ v)) .rfl .rfl _ z.2⟩
  exact .cons .rfl (.cons .rfl (.cons (raw_imp p) (List.rel_append (r _) (List.rel_append (r _) (List.rel_append
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ((mapO q).flip.imp fun _ _ => raw_imp))) (r _))))))
end ByteValidator
