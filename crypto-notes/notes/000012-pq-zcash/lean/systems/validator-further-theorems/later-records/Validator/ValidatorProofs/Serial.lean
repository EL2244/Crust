import Validator.ValidatorParts.Setup
/-! V reads G one point after another. -/
namespace ByteValidator
theorem Q.run_bind {α β : Type} (g : Log) (f : α → Q β) : ∀ t : Q α, (t.bind f).run g = (t.run g).bind fun a => (f a).run g
  | done _ => rfl
  | ask p _ k => by simp only [bind, run, Option.bind_assoc, run_bind g f (k _)]
namespace Sq
variable {α β : Type}
structure Tr (f : Log → Option α) : Prop where
  ex : ∃ t : Q (Option α), ∀ g, f g = (t.run g).join
structure Te (f : Log → Except String α) : Prop where
  tr : Tr fun g => (f g).toOption
theorem const (a : Option α) : Tr fun _ => a := ⟨.done a, fun _ => rfl⟩
theorem one (p) : Tr fun g => g p := ⟨.ask p none fun a => .done (some a), fun g => by cases h : g p <;> simp [Q.run, h]⟩
theorem bind {f : Log → Option α} {k : α → Log → Option β} (h : Tr f) (u : ∀ a, Tr (k a)) : Tr fun g => (f g).bind fun a => k a g :=
  let ⟨t, e⟩ := h; ⟨t.bind (·.elim (.done none) fun a => (u a).1.choose), fun g => by
    rw [Q.run_bind, e]
    rcases t.run g with _ | _ | a
    · rfl
    · rfl
    · exact (u a).1.choose_spec g⟩
theorem bind' {f : Log → Option α} {k : α → Log → Option β} (h : Tr f) (u : ∀ a, Tr (k a)) : Tr fun g => f g >>= fun a => k a g := bind h u
theorem map {f : Log → Option α} (k : α → β) (h : Tr f) : Tr fun g => (f g).map k := by
  simp only [Option.map_eq_bind]; exact bind h fun _ => const _
theorem ite {c : Prop} [Decidable c] {f f' : Log → Option α} (h : Tr f) (h' : Tr f') : Tr fun g => if c then f g else f' g := by
  by_cases x : c <;> simp only [x, ite_true, ite_false] <;> assumption
theorem fold {f : Log → β → α → Option β} (h : ∀ b a, Tr (f · b a)) : ∀ (l : List α) b, Tr fun g => l.foldlM (f g) b
  | [], _ => const _
  | _ :: l, _ => bind' (h _ _) (fold h l)
theorem mapM {f : Log → α → Option β} (h : ∀ a, Tr (f · a)) : ∀ l : List α, Tr fun g => l.mapM (f g)
  | [] => const _
  | _ :: l => by simp only [List.mapM_cons]; exact bind' (h _) fun _ => bind' (mapM h l) fun _ => const _
theorem constE (a : Except String α) : Te fun _ => a := ⟨const _⟩
theorem bindE {f : Log → Except String α} {k : α → Log → Except String β} (h : Te f) (u : ∀ a, Te (k a)) : Te fun g => f g >>= fun a => k a g :=
  ⟨(congrArg Tr (funext fun g => by cases f g <;> rfl)).mp (bind h.1 fun a => (u a).1)⟩
theorem orE' (e) {f : Log → Option α} (h : Tr f) : Te fun g => orE e (f g) := ⟨(congrArg Tr (funext fun g => by cases f g <;> rfl)).mp h⟩
theorem needE (e) (x : Str) {f : Log → Option Str} (h : Tr f) : Te fun g => need (decide (some x = f g)) e :=
  ⟨(congrArg Tr (funext fun g => by cases f g <;> rfl)).mp (bind h fun y => const (need (decide (some x = some y)) e).toOption)⟩
theorem foldE {f : Log → β → α → Except String β} (h : ∀ b a, Te (f · b a)) : ∀ (l : List α) b, Te fun g => l.foldlM (f g) b
  | [], _ => constE _
  | _ :: l, _ => bindE (h _ _) (foldE h l)
theorem mapE {f : Log → α → Except String β} (h : ∀ a, Te (f · a)) : ∀ l : List α, Te fun g => l.mapM (f g)
  | [] => constE _
  | _ :: l => by simp only [List.mapM_cons]; exact bindE (h _) fun _ => bindE (mapE h l) fun _ => constE _
theorem go (a) : ∀ k i f r c p d o, Tr (gbGo · a k i f r c p d o)
  | 0, _, _, _, _, _, _, _ => const _
  | k + 1, _, _, _, _, _, _, _ => bind (one _) fun _ => go a k _ _ _ _ _ _ _
theorem gb' (a ro d) : Tr (gb · a ro d) := go _ _ _ _ _ _ _ _ _
theorem dig' (a ro d n) : Tr (dig · a ro d n) := bind (gb' _ _ _) fun _ => map _ (one _)
theorem zc' (r p d) : Tr (zc · r p d) := map _ (dig' _ _ _ _)
theorem zid' (l a b) : Tr (zid · l a b) := map _ (zc' _ _ _)
theorem add' (F r w n) : Tr (FS.add · F r w n) := ite (const _) (map _ (bind (dig' _ _ _ _) fun _ => map _ (dig' _ _ _ _)))
theorem zf2' (f) : ∀ i w l, Tr (zf2 · f i w l)
  | _, _, _ :: _ :: l => bind (zc' _ _ _) fun _ => zf2' f _ _ l
  | _, _, [_] => zc' _ _ _
  | _, _, [] => const _
theorem push' (a) {f : FS → Log → Option FS} (h : ∀ x, Tr (f x)) : Tr fun g => push a fun x => f x g := map _ (bind (const _) h)
variable (c : Cfg) (net : Net)
theorem init' : Tr (LS.init c) := bind' (const _) fun _ => bind' (map _ (dig' _ _ _ _)) fun _ => const _
theorem mines' (s) : ∀ fs xs, Tr (mines c net · s fs xs)
  | [], _ | _ :: _, [] => const _
  | _ :: fs, _ :: xs => bind (bind' (const _) fun _ => bind' (const _) fun _ => bind' (const _) fun _ => bind' (zid' _ _ _) fun _ =>
      bind' (dig' _ _ _ _) fun _ => const _) fun _ => map _ (mines' s fs xs)
theorem step' (s b) : Tr (LS.step c net · s b) := bind' (const _) fun _ => bind' (const _) fun _ => bind' (const _) fun _ => bind' (const _) fun _ =>
  bind' (const _) fun _ => bind' (mines' _ _ _ _ _) fun _ => bind' (const _) fun _ =>
  bind' (ite (const _) (bind' (fold (fun _ _ => zc' _ _ _) _ _) fun _ => const _)) fun _ =>
  bind' (ite (push' _ fun _ => bind' (zc' _ _ _) fun _ => bind' (zf2' _ _ _ _) fun _ => add' _ _ _ _) (const _)) fun _ => const _
theorem more' (ru s s' m b k) : Te (more c net ru · s s' m b k) := by
  unfold more
  dsimp only
  cases s'.anc.head? <;> cases s'.files[min (c.ix (s.len + 1)) 1023]? <;> dsimp only <;>
  repeat first | exact constE _ | refine bindE (constE _) fun _ => ?_ | refine bindE (needE _ _ (map _ (zid' _ _ _))) fun _ => ?_
theorem rnds' (hd stub no d0) : ∀ n, Tr (rnds · hd stub no d0 n)
  | 0 => const _
  | n + 1 => bind (rnds' hd stub no d0 n) fun _ => bind (gb' _ _ _) fun _ => bind (one _) fun _ => const _
open SealLevels
theorem sd (p) : Tr (SealLevels.dig · p) := map _ (one _)
theorem tm : ∀ t : Tm, Tr t.eval
  | .raw _ => const _
  | .call _ _ _ _ a b c => bind (tm a) fun _ => bind (tm b) fun _ => bind (tm c) fun _ => sd _
theorem drain' : ∀ n st ix b, Tr (drain · n st ix b)
  | 0, _, _, _ => const _
  | n + 1, _, _, _ => bind (sd _) fun _ => drain' n _ _ _
theorem grind' (b n f0 f1 ix st buf) : ∀ m c, Tr (grind · b n f0 f1 ix st buf m c)
  | 0, _ => const _
  | m + 1, _ => bind (one _) fun _ => ite (const _) (grind' b n f0 f1 ix st buf m _)
variable (sid : Str) (l : Nat)
theorem col' (q) : ∀ n f h c, Tr (colDig · l q n f h c)
  | 0, _, _, _ => const _
  | n + 1, _, _, _ => bind (sd _) fun _ => col' q n _ _ _
theorem cols' (nb) : ∀ qs s, Tr (readCols · sid l nb qs s)
  | [], _ => const _
  | _ :: qs, _ => ite (bind (col' _ _ _ _ _ _) fun _ => map _ (cols' nb qs _)) (const _)
theorem alone' (ht wd x h s) : Tr (alone · sid l ht wd x h s) := ite (map _ (ite (sd _) (sd _))) (const _)
theorem climb1' (ht wd) : ∀ d s, Tr (climb1 · sid l ht wd d s)
  | [], _ => by simp only [climb1]; exact const _
  | [(_, _)], _ => by simp only [climb1]; exact map _ (alone' _ _ _ _ _ _ _)
  | (_, _) :: (y, h) :: d, _ => by
    simp only [climb1]
    exact ite (bind (sd _) fun _ => map _ (climb1' ht wd d _)) (bind (alone' _ _ _ _ _ _ _) fun _ => map _ (climb1' ht wd ((y, h) :: d) _))
theorem climb' : ∀ n ht wd d s, Tr (climb · sid l n ht wd d s)
  | 0, _, _, _, _ => const _
  | n + 1, _, _, _, _ => bind (climb1' _ _ _ _ _ _) fun _ => climb' n _ _ _ _
theorem run' (e : XP α) : ∀ c, Tr (e.run · sid c) := by
  induction e with
  | pure | fail => exact fun _ => const _
  | send _ _ _ ih => exact fun _ => ite (bind (drain' _ _ _ _) fun _ => ih _ _) (const _)
  | round _ _ _ _ _ ih => exact fun _ => ite (bind (const _) fun _ => bind (grind' _ _ _ _ _ _ _ _ _) fun _ => ih _ _) (const _)
  | root _ _ _ ih => exact fun _ => ite (bind (drain' _ _ _ _) fun _ => bind (sd _) fun _ => ih _ _) (const _)
  | cols _ _ _ _ _ _ ih =>
    exact fun _ => bind (const _) fun _ => bind (bind (cols' _ _ _ _ _) fun _ => bind (climb' _ _ _ _ _ _ _) fun _ => const _) fun _ => ih _ _
variable {X : Type} (M : Mods X) (fl : Files X)
theorem item' (s co x) : Tr (mkItem c fl · s co x) :=
  ite (map _ (ite (map _ (fold (fun _ _ => bind' (gb' _ _ _) fun _ => bind' (one _) fun _ => const _) _ _)) (const _))) (const _)
theorem arnds' (aty x) : ∀ n, Tr (arnds · aty x n)
  | 0 => const _
  | n + 1 => bind (arnds' aty x n) fun _ => bind (gb' _ _ _) fun _ => map _ (one _)
theorem seal' (its z) : Te (sealV M fl · its z) := bindE (constE _) fun _ => bindE (orE' _ (tm _)) fun _ =>
  bindE (orE' _ (ite (map _ (run' _ _ _)) (const _))) fun _ => constE _
theorem proofs' (k) : Te (proofs M c fl · k) := bindE (orE' _ (mapM (fun _ => mapM (fun _ => ite (map _ (rnds' _ _ _ _ _)) (const _)) _) _)) fun _ =>
  bindE (orE' _ (mapM (fun _ => bind (const _) fun _ => bind (const _) fun _ => map _ (mapM (item' c fl _ _) _)) _)) fun _ => bindE (constE _) fun _ =>
  bindE (mapE (seal' M fl _) _) fun _ => bindE (orE' _ (mapM (fun _ => map _ (arnds' _ _ _)) _)) fun _ => constE _
theorem all (nf r bs) : Tr fun g => (mkV M).run c nf r g bs := map _ (bind (ite (map _ (init' _)) (const _)) fun _ => (foldE (fun _ _ =>
  bindE (orE' _ (step' _ _ _ _)) fun _ => bindE (constE _) fun _ => bindE (more' _ _ _ _ _ _ _ _) fun _ => bindE (proofs' c M _ _) fun _ => constE _) _ _).1)
theorem check' (f : Raws) : Tr (f.check c) := bind (dig' _ _ _ _) fun _ => ite (mapM (fun _ => ite (bind (bind (tm _) fun _ => bind (mapM (fun _ => tm _) _) fun _ => tm _)
  fun _ => bind (tm _) fun _ => bind (gb' _ _ _) fun _ => bind (one _) fun _ => bind (dig' _ _ _ _) fun _ => bind (dig' _ _ _ _) fun _ =>
    ite (map _ (mapM (fun _ => bind (dig' _ _ _ _) fun _ => bind (dig' _ _ _ _) fun _ => const _) _)) (const _)) (const _)) _) (const _)
theorem allU (f : Raws) (r bs) : Tr fun g => theU.run c f r g bs := bind (check' c f) fun _ => map _ (all c theM f.load r bs)
end Sq
end ByteValidator
