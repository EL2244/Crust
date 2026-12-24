import Statement.KeyedStatement
import Validator.OuterCodes
/-! A column whose routes are the prefixes of one path is that path. -/
namespace ReadStatement
open List
/-- From the digest d down r through calls u with A u (digest of u); the calls, deepest first. -/
inductive Pth (A : Call → W → Prop) : List (Fin 3) → W → List Call → Prop
  | nil {u d} : A u d → Pth A [] d [u]
  | cons {v d i r l} : A v d → Pth A r [v.k, v.p, v.q][i] l → Pth A (i :: r) d (l ++ [v])
def raw (l : List Call) : List U := l.flatMap fun u => u.t :: u.lf :: [u.k, u.p, u.q].flatMap W.l
variable {A A' : Call → W → Prop} {r : List (Fin 3)} {d : W} {l : List Call} {f : Cf} {C : Set Call}
theorem Pth.len (h : Pth A r d l) : l.length = r.length + 1 := by induction h <;> simp_all
theorem Pth.mem (h : Pth A r d l) : ∀ u ∈ l, ∃ e, A u e := by induction h with | nil a => simpa using ⟨_, a⟩ | cons a _ i => exact forall_mem_append.2 ⟨i, by simpa using ⟨_, a⟩⟩
/-- N: what is known of the digests met -/
theorem Pth.imp {N : W → Prop} (s : ∀ u ∈ l, ∀ e, N e → A u e → A' u e ∧ ∀ i : Fin 3, N [u.k, u.p, u.q][i]) (h : Pth A r d l) (n : N d) : Pth A' r d l := by
  induction h with
  | nil a => exact .nil (s _ (.head _) _ n a).1
  | cons a _ i => have := s _ (by simp) _ n a; exact .cons this.1 (i (fun u m => s u (by simp [m])) (this.2 _))
theorem Pth.mono (s : ∀ u e, A u e → A' u e) (h : Pth A r d l) : Pth A' r d l := h.imp (N := fun _ => True) (fun u _ e _ a => ⟨s u e a, fun _ => trivial⟩) trivial
theorem Pth.one (s : ∀ u v e, A u e → A v e → u = v) (h : Pth A r d l) : ∀ {l'}, Pth A r d l' → l = l' := by
  induction h with
  | nil a => intro _ g; cases g with | nil b => rw [s _ _ _ a b]
  | cons a _ i => intro _ g; cases g with | cons b g => cases s _ _ _ a b; rw [i g]
theorem Pth.app {i u t r' l'} (h : Pth A r d (u :: t)) (g : Pth A r' [u.k, u.p, u.q][i] l') : Pth A (r ++ i :: r') d (l' ++ u :: t) := by
  generalize e : u :: t = m at h; induction h generalizing t with
  | nil a => cases e; exact .cons a g
  | @cons v d j r l a p ih => cases l with
    | nil => cases p.len
    | cons x l => cases e; rw [← append_assoc]; exact .cons a (ih rfl)
theorem Pth.cut {i r'} : ∀ {r d l}, Pth A (r ++ i :: r') d l → ∃ u t l', Pth A r d (u :: t) ∧ Pth A r' [u.k, u.p, u.q][i] l' ∧ l = l' ++ u :: t
  | [], _, _, .cons a p => ⟨_, [], _, .nil a, p, rfl⟩
  | _ :: _, _, _, .cons a p => have ⟨u, t, l', x, y, e⟩ := p.cut; ⟨u, _, l', .cons a x, y, by rw [e, append_assoc]; rfl⟩
theorem pre_cons (i r) : pre (i :: r) = (pre r).map (i :: ·) ++ [[]] := by simp [pre]
theorem col_pth (n : C.InjOn (f · |>.1)) {s} : Col f C d (pre r) s ↔ ∃ l, Pth (fun u e => u ∈ C ∧ (f u).1 = e) r d l ∧ s = raw l := exists_congr fun l => and_congr_left' <| by
  induction r generalizing d l with
  | nil => exact ⟨fun | .cons a .nil => .nil a, fun | .nil a => .cons a .nil⟩
  | cons i r ih =>
    rw [pre_cons]
    refine ⟨fun h => ?_, fun | .cons a p => rel_append (forall₂_map_left_iff.2 ((ih _).2 p |>.imp fun _ _ x => ⟨_, a.1, a.2, x⟩)) (.cons a .nil)⟩
    obtain ⟨l, v, rfl⟩ := (eq_nil_or_concat' l).resolve_left (by rintro rfl; simpa using h.length_eq)
    rw [← forall₂_reverse_iff, reverse_concat, reverse_concat, forall₂_cons, forall₂_reverse_iff, forall₂_map_left_iff] at h
    exact .cons h.1 ((ih _).1 (h.2.imp fun _ _ ⟨_, a, b, x⟩ => n a h.1.1 (b.trans h.1.2.symm) ▸ x))
theorem raw_len (l) : (raw l).length = 14 * l.length := by induction l with | nil => rfl | cons u l i => rw [raw, flatMap_cons, length_append, ← raw, i, length_cons, length_cons (a := u)]; simp [W.l]; omega
theorem raw_app (a b) : raw (a ++ b) = raw a ++ raw b := flatMap_append
theorem raw_at {j} (h : j < 14) : ∀ (l : List Call) i u, l[i]? = some u → (raw l).getD (14 * i + j) 0 = (raw [u]).getD j 0
  | u :: l, 0, _, rfl => by rw [show u :: l = [u] ++ l from rfl, raw_app, getD_append _ _ _ _ (by rw [raw_len]; simpa), Nat.mul_zero, zero_add]
  | u :: l, i + 1, v, e => by rw [show u :: l = [u] ++ l from rfl, raw_app, getD_append_right _ _ _ _ (by rw [raw_len]; simp; omega), raw_len, ← raw_at h l i v e]; congr 1; simp; omega
end ReadStatement
