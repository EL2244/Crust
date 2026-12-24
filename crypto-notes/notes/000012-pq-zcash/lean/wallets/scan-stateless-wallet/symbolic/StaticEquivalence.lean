import SymbolicModel
/-! Static equivalence, generic part. Attacker recipes over common knowledge C and two families of handles. -/
namespace WalletSymbolic
open Tm

def Sub (s : Tm) : Tm → Prop
  | nm n => s = nm n
  | num n => s = num n
  | seed n => s = seed n
  | pair a b => s = pair a b ∨ Sub s a ∨ Sub s b
  | h t x => s = h t x ∨ Sub s x
  | msk a b => s = msk a b ∨ Sub s a ∨ Sub s b
  | siv a b => s = siv a b ∨ Sub s a ∨ Sub s b
  | ek a b => s = ek a b ∨ Sub s a ∨ Sub s b
  | enc a b c d => s = enc a b c d ∨ Sub s a ∨ Sub s b ∨ Sub s c ∨ Sub s d
@[simp] theorem Sub.refl (s : Tm) : Sub s s := by cases s <;> simp [Sub]
theorem Sub.trans {a b c : Tm} (x : Sub a b) (y : Sub b c) : Sub a c := by
  induction c <;> simp only [Sub] at y <;> grind [Sub]

-- Static equivalence is proved without pad recovery: knowing a masked value and its plaintext does not give the attacker the pad (rule D.unp is off).
def w0 : PadLeak := False
inductive Op | fst | snd | unm | uns | dec | lab
/-- partial destructors: failure is visible to the attacker -/
def des : Op → Tm → Tm → Option Tm
  | .fst, pair a _, _ => some a
  | .snd, pair _ b, _ => some b
  | .unm, msk m p, k => if p = k then some m else none
  | .uns, siv p m, k => if p = k then some m else none
  | .dec, enc (ek s _) mu _ _, k => if s = k then some mu else none
  | .lab, enc _ mu d _, k => if mu = k then some d else none
  | _, _, _ => none
inductive Des : Op → Tm → Tm → Tm → Prop
  | fst a b k : Des .fst (pair a b) k a
  | snd a b k : Des .snd (pair a b) k b
  | unm m p : Des .unm (msk m p) p m
  | uns p m : Des .uns (siv p m) p m
  | dec s r mu d q : Des .dec (enc (ek s r) mu d q) s mu
  | lab e mu d q : Des .lab (enc e mu d q) mu d
theorem des_iff {o t k m} : des o t k = some m ↔ Des o t k m := by
  constructor
  · intro e
    unfold des at e
    split at e <;> simp at e
    · subst e; constructor
    · subst e; constructor
    all_goals (obtain ⟨rfl, rfl⟩ := e; constructor)
  · intro d; cases d <;> simp [des]

inductive Rc (C : Tm → Prop) (J : Type)
  | known (t : Tm) (c : C t)
  | var (j : J)
  | pair (a b : Rc C J) | h (t : Tag) (a : Rc C J) | msk (a b : Rc C J) | siv (a b : Rc C J) | ek (a b : Rc C J)
  | enc (a b c d : Rc C J)
  | des (o : Op) (a b : Rc C J)
def Rc.eval {C J} (φ : J → Tm) : Rc C J → Option Tm
  | .known t _ => some t
  | .var j => some (φ j)
  | .pair a b => (a.eval φ).bind fun x => (b.eval φ).bind fun y => some (Tm.pair x y)
  | .h t a => (a.eval φ).bind fun x => some (Tm.h t x)
  | .msk a b => (a.eval φ).bind fun x => (b.eval φ).bind fun y => some (Tm.msk x y)
  | .siv a b => (a.eval φ).bind fun x => (b.eval φ).bind fun y => some (Tm.siv x y)
  | .ek a b => (a.eval φ).bind fun x => (b.eval φ).bind fun y => some (Tm.ek x y)
  | .enc a b c d => (a.eval φ).bind fun x => (b.eval φ).bind fun y => (c.eval φ).bind fun z => (d.eval φ).bind fun u =>
      some (Tm.enc x y z u)
  | .des o a b => (a.eval φ).bind fun x => (b.eval φ).bind fun y => WalletSymbolic.des o x y
/-- no recipe fails on one side only, and every equality test has one answer -/
def SE (C : Tm → Prop) {J : Type} (φ ψ : J → Tm) : Prop :=
  ∀ a b : Rc C J, (a.eval φ = none ↔ a.eval ψ = none) ∧ (a.eval φ = b.eval φ ↔ a.eval ψ = b.eval ψ)

inductive Rel (C : Tm → Prop) {I : Type} (L R : I → Tm) : Tm → Tm → Prop
  | base {t} : C t → Rel C L R t t
  | chal i : Rel C L R (L i) (R i)
  | pair {a b a' b'} : Rel C L R a a' → Rel C L R b b' → Rel C L R (pair a b) (pair a' b')
  | h t {a a'} : Rel C L R a a' → Rel C L R (h t a) (h t a')
  | msk {a b a' b'} : Rel C L R a a' → Rel C L R b b' → Rel C L R (msk a b) (msk a' b')
  | siv {a b a' b'} : Rel C L R a a' → Rel C L R b b' → Rel C L R (siv a b) (siv a' b')
  | ek {a b a' b'} : Rel C L R a a' → Rel C L R b b' → Rel C L R (ek a b) (ek a' b')
  | enc {a b c d a' b' c' d'} : Rel C L R a a' → Rel C L R b b' → Rel C L R c c' → Rel C L R d d' →
      Rel C L R (enc a b c d) (enc a' b' c' d')
theorem Rel.symm {C I} {L R : I → Tm} {t u} (r : Rel C L R t u) : Rel C R L u t := by
  induction r
  case base c => exact .base c
  case chal i => exact .chal i
  all_goals (constructor <;> assumption)

/-- neither constructible nor openable by one who knows only good terms -/
def Opq (H : Tm → Prop) : Tm → Prop
  | h _ x => Bad w0 H x
  | msk _ p => Bad w0 H p
  | siv k _ => Bad w0 H k
  | ek s _ => Bad w0 H s
  | enc e mu _ _ => Bad w0 H mu ∧ Locked w0 H e
  | _ => False
structure Side (H C : Tm → Prop) {I : Type} (L : I → Tm) : Prop where
  cl : ∀ t, D w0 C t → C t
  gc : ∀ t, C t → ¬ Bad w0 H t
  gl : ∀ i, ¬ Bad w0 H (L i)
  clean : ∀ i t, C t → ¬ Sub (L i) t
  opq : ∀ i, Opq H (L i)

section
variable {H C : Tm → Prop} {I : Type} {L R : I → Tm}
theorem Rel.good (S : Side H C L) {t u} (r : Rel C L R t u) : ¬ Bad w0 H t := by
  induction r
  case base c => exact S.gc _ c
  case chal i => exact S.gl i
  all_goals simp_all
theorem Rel.clean (S : Side H C L) {t u} (r : Rel C L R t u) (c : ∀ i, ¬ Sub (L i) t) : u = t ∧ C t := by
  induction r with
  | base c0 => exact ⟨rfl, c0⟩
  | chal i => exact absurd (Sub.refl _) (c i)
  | h t _ a =>
    have a := a fun i x => c i (by simp [Sub, x])
    exact ⟨by rw [a.1], S.cl _ (.h t (.ax a.2))⟩
  | enc _ _ _ _ a b d e =>
    have a := a fun i x => c i (by simp [Sub, x])
    have b := b fun i x => c i (by simp [Sub, x])
    have d := d fun i x => c i (by simp [Sub, x])
    have e := e fun i x => c i (by simp [Sub, x])
    exact ⟨by rw [a.1, b.1, d.1, e.1], S.cl _ (.enc (.ax a.2) (.ax b.2) (.ax d.2) (.ax e.2))⟩
  | pair _ _ a b | msk _ _ a b | siv _ _ a b | ek _ _ a b =>
    have a := a fun i x => c i (by simp [Sub, x])
    have b := b fun i x => c i (by simp [Sub, x])
    refine ⟨by rw [a.1, b.1], S.cl _ ?_⟩
    first | exact .pair (.ax a.2) (.ax b.2) | exact .msk (.ax a.2) (.ax b.2) | exact .siv (.ax a.2) (.ax b.2) | exact .ek (.ax a.2) (.ax b.2)
/-- inversion -/
inductive Con (P : Tm → Tm → Prop) : Tm → Tm → Prop
  | pair {a b a' b'} : P a a' → P b b' → Con P (pair a b) (pair a' b')
  | h t {a a'} : P a a' → Con P (h t a) (h t a')
  | msk {a b a' b'} : P a a' → P b b' → Con P (msk a b) (msk a' b')
  | siv {a b a' b'} : P a a' → P b b' → Con P (siv a b) (siv a' b')
  | ek {a b a' b'} : P a a' → P b b' → Con P (ek a b) (ek a' b')
  | enc {a b c d a' b' c' d'} : P a a' → P b b' → P c c' → P d d' → Con P (enc a b c d) (enc a' b' c' d')
theorem Rel.inv {t u} (r : Rel C L R t u) : (C t ∧ u = t) ∨ (∃ i, t = L i ∧ u = R i) ∨ Con (Rel C L R) t u := by
  cases r
  case base c => exact .inl ⟨c, rfl⟩
  case chal i => exact .inr (.inl ⟨i, rfl, rfl⟩)
  all_goals (refine .inr (.inr ?_); constructor <;> assumption)
theorem con_not_opq (S : Side H C L) {t u} (c : Con (Rel C L R) t u) : ¬ Opq H t := by
  cases c <;> simp only [Opq, not_false_eq_true]
  case h a => exact a.good S
  case msk a b => exact b.good S
  case siv a b => exact a.good S
  case ek a b => exact a.good S
  case enc a b c d => exact fun x => b.good S x.1
theorem Rel.func (S : Side H C L) (pat : ∀ i j, L i = L j → R i = R j) :
    ∀ t u u', Rel C L R t u → Rel C L R t u' → u = u' := by
  intro t
  induction t <;> intro u u' r r' <;>
  (rcases r.inv with ⟨c, e⟩ | ⟨i, e, e2⟩ | x
   · rw [e, (r'.clean S fun i => S.clean i _ c).1]
   · rcases r'.inv with ⟨c, _⟩ | ⟨j, f, f2⟩ | y
     · exact absurd (e ▸ Sub.refl _) (S.clean i _ c)
     · rw [e2, f2]; exact pat _ _ (e.symm.trans f)
     · exact absurd (e ▸ S.opq i) (con_not_opq S y)
   · rcases r'.inv with ⟨c, e⟩ | ⟨j, f, f2⟩ | y
     · rw [e, (r.clean S fun i => S.clean i _ c).1]
     · exact absurd (f ▸ S.opq j) (con_not_opq S x)
     · cases x <;> cases y <;> grind)
theorem Rel.des (S : Side H C L) (pat : ∀ i j, L i = L j → R i = R j) {o t t' k k' m}
    (rt : Rel C L R t t') (rk : Rel C L R k k') (d : Des o t k m) : ∃ m', Des o t' k' m' ∧ Rel C L R m m' := by
  have gk := rk.good S
  rcases rt.inv with ⟨c, e⟩ | ⟨i, e, _⟩ | x
  · subst e
    have key : Sub k t' → k' = k ∧ C k := fun x => rk.clean S fun i y => S.clean i _ c (y.trans x)
    cases d
    · exact ⟨_, .fst .., .base (S.cl _ (.fst (.ax c)))⟩
    · exact ⟨_, .snd .., .base (S.cl _ (.snd (.ax c)))⟩
    · obtain ⟨rfl, ck⟩ := key (by simp [Sub]); exact ⟨_, .unm .., .base (S.cl _ (.unm (.ax c) (.ax ck)))⟩
    · obtain ⟨rfl, ck⟩ := key (by simp [Sub]); exact ⟨_, .uns .., .base (S.cl _ (.uns (.ax c) (.ax ck)))⟩
    · obtain ⟨rfl, ck⟩ := key (by simp [Sub]); exact ⟨_, .dec .., .base (S.cl _ (.dec (.ax c) (.ax ck)))⟩
    · obtain ⟨rfl, ck⟩ := key (by simp [Sub]); exact ⟨_, .lab .., .base (S.cl _ (.lab (.ax c) (.ax ck)))⟩
  · have q := S.opq i
    rw [← e] at q
    cases d <;> simp_all [Opq]
  · cases d <;> cases x
    case fst.pair a b => exact ⟨_, .fst .., a⟩
    case snd.pair a b => exact ⟨_, .snd .., b⟩
    case unm.msk a b => rw [Rel.func S pat _ _ _ rk b]; exact ⟨_, .unm .., a⟩
    case uns.siv a b => rw [Rel.func S pat _ _ _ rk a]; exact ⟨_, .uns .., b⟩
    case lab.enc a b c d => rw [Rel.func S pat _ _ _ rk b]; exact ⟨_, .lab .., c⟩
    case dec.enc a b c d =>
      rcases a.inv with ⟨c, e⟩ | ⟨i, e, _⟩ | x
      · obtain ⟨rfl, _⟩ := rk.clean S fun i y => S.clean i _ c (by simp [Sub, y])
        subst e; exact ⟨_, .dec .., b⟩
      · have q := S.opq i
        rw [← e] at q; exact (gk q).elim
      · cases x; rename_i x y; rw [Rel.func S pat _ _ _ rk x]; exact ⟨_, .dec .., b⟩
theorem eval_rel (S : Side H C L) (pat : ∀ i j, L i = L j → R i = R j) {J} {φ ψ : J → Tm}
    (fr : ∀ j, Rel C L R (φ j) (ψ j)) (a : Rc C J) : ∀ t, a.eval φ = some t → ∃ u, a.eval ψ = some u ∧ Rel C L R t u := by
  induction a with
  | known t c => intro t e; cases e; exact ⟨_, rfl, .base c⟩
  | var j => intro t e; cases e; exact ⟨_, rfl, fr j⟩
  | h tg a x =>
    intro t e; simp only [Rc.eval, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, e⟩ := e; cases e
    obtain ⟨_, f1, g1⟩ := x _ e1
    exact ⟨_, by simp only [Rc.eval, f1]; rfl, .h _ g1⟩
  | enc a b c d x y z v =>
    intro t e; simp only [Rc.eval, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, _, e3, _, e4, e⟩ := e; cases e
    obtain ⟨_, f1, g1⟩ := x _ e1; obtain ⟨_, f2, g2⟩ := y _ e2; obtain ⟨_, f3, g3⟩ := z _ e3; obtain ⟨_, f4, g4⟩ := v _ e4
    exact ⟨_, by simp only [Rc.eval, f1, f2, f3, f4]; rfl, .enc g1 g2 g3 g4⟩
  | des o a b x y =>
    intro t e; simp only [Rc.eval, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, e⟩ := e
    obtain ⟨_, f1, g1⟩ := x _ e1; obtain ⟨_, f2, g2⟩ := y _ e2
    obtain ⟨m, d, g⟩ := Rel.des S pat g1 g2 (des_iff.1 e)
    exact ⟨m, by simp only [Rc.eval, f1, f2]; exact des_iff.2 d, g⟩
  | pair a b x y | msk a b x y | siv a b x y | ek a b x y =>
    intro t e; simp only [Rc.eval, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, e⟩ := e; cases e
    obtain ⟨_, f1, g1⟩ := x _ e1; obtain ⟨_, f2, g2⟩ := y _ e2
    refine ⟨_, by simp only [Rc.eval, f1, f2]; rfl, ?_⟩
    first | exact .pair g1 g2 | exact .msk g1 g2 | exact .siv g1 g2 | exact .ek g1 g2

theorem half (S : Side H C L) (S' : Side H C R) (pat : ∀ i j, L i = L j ↔ R i = R j) {J} {φ ψ : J → Tm}
    (fr : ∀ j, Rel C L R (φ j) (ψ j)) (a b : Rc C J) :
    (a.eval φ = none → a.eval ψ = none) ∧ (a.eval φ = b.eval φ → a.eval ψ = b.eval ψ) := by
  have n : ∀ a : Rc C J, a.eval φ = none → a.eval ψ = none := fun a e => by
    cases f : a.eval ψ with
    | none => rfl
    | some u =>
      obtain ⟨_, x, _⟩ := eval_rel S' (fun i j => (pat i j).2) (fun j => (fr j).symm) a u f
      simp [e] at x
  refine ⟨n a, fun e => ?_⟩
  cases f : a.eval φ with
  | none => rw [n a f, n b (e ▸ f)]
  | some t =>
    obtain ⟨u, x, y⟩ := eval_rel S (fun i j => (pat i j).1) fr a t f
    obtain ⟨u', x', y'⟩ := eval_rel S (fun i j => (pat i j).1) fr b t (e ▸ f)
    rw [x, x', Rel.func S (fun i j => (pat i j).1) _ _ _ y y']
theorem static_equiv (S : Side H C L) (S' : Side H C R) (pat : ∀ i j, L i = L j ↔ R i = R j) {J} {φ ψ : J → Tm}
    (fr : ∀ j, Rel C L R (φ j) (ψ j)) : SE C φ ψ := fun a b =>
  have x := half S S' pat fr a b
  have y := half S' S (fun i j => (pat i j).symm) (fun j => (fr j).symm) a b
  ⟨⟨x.1, y.1⟩, ⟨x.2, y.2⟩⟩
end
abbrev Bd (H : Tm → Prop) (t : Tm) : Prop := Bad w0 H t
/-- Common knowledge, maximal: every good term that holds no member of U (U = the hedged coins r of the challenge builds
and the real nullifiers first shown in them). -/
def Com (H U : Tm → Prop) (t : Tm) : Prop := ¬ Bd H t ∧ ∀ s, U s → ¬ Sub s t
theorem com_closed {H U : Tm → Prop} (hU : ∀ s, U s → ∃ g x, s = h g x ∧ Bd H x) (t) (d : D w0 (Com H U) t) : Com H U t := by
  refine ⟨closed (fun _ c => c.1) d, fun s u => ?_⟩
  obtain ⟨g, x, rfl, b⟩ := hU s u
  induction d
  case ax c => exact c.2 _ u
  case h t y d ih =>
    have := closed (fun _ c => c.1) d
    simp only [Sub, not_or]; exact ⟨fun e => by cases e; exact this b, ih⟩
  all_goals simp_all [Sub, w0]

end WalletSymbolic
