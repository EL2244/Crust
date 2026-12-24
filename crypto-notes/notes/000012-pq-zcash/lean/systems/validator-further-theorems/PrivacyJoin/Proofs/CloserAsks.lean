import PrivacyJoin.JoinStatement
import Validator.ValidatorProofs.Seals
/-! What the tests and the closer ask. -/
set_option linter.deprecated false
namespace ByteValidator
variable {α β : Type} {S S' : Pt → Prop} {P : α → Prop} {R : β → Prop}
theorem Pg.Only.mono (h : ∀ p, S p → S' p) : ∀ {t : Pg 0 α}, t.Only S P → t.Only S' P
  | .out _, x => x
  | .ask _ _, x => ⟨h _ x.1, fun a => mono h (x.2 a)⟩
theorem Pg.Only.bind {f : α → Pg 0 β} (u : ∀ a, P a → (f a).Only S R) : ∀ {t : Pg 0 α}, t.Only S P → (t.bind f).Only S R
  | .out _, x => u _ x
  | .ask _ _, x => ⟨x.1, fun a => bind u (x.2 a)⟩
theorem Q.only {f : α → Q β} (u : ∀ a, (f a).pg.Only S R) : ∀ {t : Q α}, t.pg.Only S (fun _ => True) → (t.bind f).pg.Only S R
  | .done _, _ => u _
  | .ask .., x => ⟨x.1, fun a => only u (x.2 a)⟩
theorem role_at {ρ f r i c p} (h : f < 4) (u : f % 2 = 1 → c = role ρ ∧ c.length = 40) : Role ρ (gpt 4 f r i c p) := ⟨rfl, fun e => by
  obtain ⟨rfl, l⟩ := u (by interval_cases f <;> first | rfl | cases e)
  simp only [gpt, List.append_assoc]; exact List.take_left' l⟩
theorem chain_only {ρ} {e : Ans → Q α} (u : ∀ y, (e y).pg.Only (Role ρ) P) : ∀ k i f r c p d, f < 2 → (f = 1 → c = role ρ ∧ c.length = 40) → (chainQ 4 none e k i f r c p d).pg.Only (Role ρ) P
  | 0, _, _, _, _, _, _, h, v => ⟨role_at (by omega) fun _ => v (by omega), u⟩
  | k + 1, _, _, _, _, _, _, h, v => ⟨role_at (by omega) fun _ => v (by omega), fun _ => chain_only u k _ _ _ _ _ _ (by decide) nofun⟩
theorem rnd_only (hd s no) : ∀ n, (rndQ hd s no n).pg.Only (Role "q") fun _ => True
  | 0 => trivial
  | n + 1 => Q.only (by rintro (_ | _); exacts [trivial, chain_only (fun _ => by exact trivial) _ _ _ _ _ _ _ (by decide) fun _ => ⟨rfl, by decide⟩]) (rnd_only hd s no n)
theorem co_only (T x) : (coQ T x).pg.Only (Role "q") fun _ => True := Q.only (fun _ => by exact trivial) (rnd_only ..)
theorem ac_only (t m g s) : (acT t m g s).pg.Only (Role "q a") fun _ => True :=
  have k := fun {e : Ans → Q Str} u d => (chain_only (P := fun _ => True) u _ _ _ _ _ _ _ (by decide) fun _ => ⟨rfl, by decide⟩ : (callQ 4 "q a" d none e).pg.Only _ _)
  k (fun _ => k (fun _ => k (fun _ => by exact trivial) _) _) _
/-- Rounds have under 32 ground bits. -/
def XP.Lo : XP α → Prop
  | pure _ | fail => True
  | send _ _ k => ∀ w, (k w).Lo
  | round b _ _ _ k => b < 32 ∧ ∀ c, (k c).Lo
  | root _ _ k => (k ()).Lo
  | cols _ _ _ _ _ k => ∀ cs, (k cs).Lo
namespace XP.Lo
theorem bind {e : XP α} {f : α → XP β} (x : e.Lo) (t : ∀ a, (f a).Lo) : (e.bind f).Lo := by
  induction e with
  | pure => exact t _
  | fail => trivial
  | send _ _ _ ih | cols _ _ _ _ _ _ ih => exact fun w => ih _ (x w)
  | round _ _ _ _ _ ih => exact ⟨x.1, fun c => ih _ (x.2 c)⟩
  | root _ _ _ ih => exact ih _ x
theorem test {c : Bool} {k : Unit → XP α} (x : (k ()).Lo) : (test c k).Lo := by unfold XP.test; split; exacts [x, trivial]
theorem fin {e : XP α} (x : e.Lo) (f : α → β) : (e.bind fun a => .pure (f a)).Lo := x.bind fun _ => trivial
theorem sumr (io v) : (sumr io v).Lo := fun _ => ⟨by decide, fun _ => trivial⟩
theorem eqr (io r v) : (eqr io r v).Lo := fun _ => ⟨by decide, fun _ => trivial⟩
theorem rounds {f} (h : ∀ i v, Lo (f i v)) : ∀ n i v, (rounds f n i v).Lo
  | 0, _, _ => trivial
  | n + 1, _, _ => (h _ _).bind fun _ => (rounds h n _ _).fin _
open SealFront SealLevels
variable {ι : Type}
theorem eqs : ∀ r v, (eqs r v).Lo
  | [], _ => trivial
  | _ :: r, _ => (eqr _ _ _).bind fun _ => (eqs r _).fin _
theorem cross : ∀ k n p v, (cross k n p v).Lo
  | 0, _, _, _ => fun _ => ⟨by decide, fun _ => trivial⟩
  | k + 1, _, _, _ => fun _ => ⟨by decide, fun _ => (cross k _ _ _).fin _⟩
theorem downs (d) : ∀ (l : List (Dy ι)) v, (downs d l v).Lo
  | [], _ => trivial
  | ⟨_, _, r, _, _⟩ :: l, _ => bind (by rw [down1]; split; exacts [trivial, (eqs r _).fin _]) fun _ => (downs d l _).fin _
theorem levels : ∀ d (l : List (Dy ι)) v, (levels d l v).Lo
  | 0, _, _ => trivial
  | d + 1, l, v => bind ((downs d l v).bind fun _ => test (by split; exacts [trivial, (cross ..).fin _])) fun _ => levels d _ _
theorem front (wd) (gs : List (SealFront.Grp ι)) (L) : (front wd gs L).Lo := by
  unfold SealFront.front
  exact test <| by exact ⟨by decide, fun _ => (levels ..).bind fun _ => test ((rounds (fun _ _ => sumr _ _) _ _ _).fin _)⟩
theorem tower (l) : ∀ d a, (tower l d a).Lo
  | 0, _ => trivial
  | d + 1, _ => have s : ∀ r v, (stage l r v).Lo := fun _ _ => (rounds (fun _ _ => eqr _ _ _) _ _ _).bind fun _ =>
      (rounds (fun _ _ => sumr _ _) _ _ _).bind fun _ => by exact fun _ => ⟨by decide, fun _ => trivial⟩
    (s _ _).bind fun _ => (s _ _).bind fun _ => tower l d _
theorem switch : ∀ m e v, (switch m e v).Lo
  | 0, _, _ => trivial
  | m + 1, _, _ => fun _ => ⟨by decide, fun _ => (switch m _ _).fin _⟩
theorem sums (n v) : (XL.sums n v).Lo := (rounds (fun _ _ => sumr _ _) _ _ _).fin _
theorem folds {L : XL} (a : L.gf < 32) (co) : ∀ h i m a b v, (L.folds co h i m a b v).Lo
  | 0, _, _, _, _, _ => ⟨a, fun _ => trivial⟩
  | h + 1, _, _, _, _, _ => ⟨a, fun _ _ _ => (folds a co h _ _ _ _ _).fin _⟩
abbrev Sm (L : XL) := L.gf < 32 ∧ L.gz < 32 ∧ L.gq < 32
theorem lev {top : XL} (t : Sm top ∧ top.gg < 32) : ∀ l : List XL, (∀ v ∈ l, Sm v) → ∀ j cl, Lo cl → (XL.levels top l j cl).Lo
  | [], _, _, _, x => fin (e := top.last _ _) ⟨t.1.1, fun _ _ => x.bind fun _ => (sums _ _).bind fun _ => (sums _ _).bind fun _ _ =>
      test ⟨t.1.2.1, fun _ _ => test ⟨t.2, fun _ _ => ⟨t.1.2.2, fun _ _ => test trivial⟩⟩⟩⟩ _
  | v :: l, h, _, _, x => have a := h v (.head _); ⟨a.1, fun _ _ _ => x.bind fun _ _ => (folds a.1 _ _ _ _ _ _ _).bind fun _ => bind (fun _ => ⟨by decide, fun _ => (sums _ _).bind fun _ _ =>
      test ⟨a.2.1, fun _ => trivial⟩⟩) fun _ => (lev t l (fun u y => h u (.tail _ y)) _ _ (by exact ⟨a.2.2, fun _ _ => (switch ..).fin _⟩)).fin _⟩
theorem ents : ∀ E ∈ xents, (Sm E.top ∧ E.top.gg < 32) ∧ ∀ v ∈ E.ins, Sm v := by decide +kernel
theorem back {s fr} (h : ∀ L, Lo (fr L)) : (back s fr).Lo := by
  unfold SealLevels.back
  split
  · trivial
  obtain ⟨a, b⟩ := ents _ (List.mem_of_find?_eq_some ‹_›)
  exact (lev a _ b _ _ ((h _).bind fun _ => (tower _ _ _).bind fun _ => (switch _ _ _).fin _)).fin _
end XP.Lo
namespace SealLevels
abbrev Hi (t : PS) := t.Only (fun p : Pt => 32 ≤ p[0]!) fun _ => True
theorem hi_dig {n h j i C D k} (u : ∀ s, Hi (k s)) : Hi (digK (gp n h j 0 i C D) k) := ⟨le_rfl, fun _ => u _⟩
theorem hi_drain {k} (u : ∀ s, Hi (k s)) : ∀ n a b d, Hi (drainK k n a b d)
  | 0, _, _, _ => u _
  | n + 1, _, _, _ => hi_dig fun _ => hi_drain u n ..
theorem hi_col {l q k} (u : ∀ s, Hi (k s)) : ∀ n a b d, Hi (colK l q k n a b d)
  | 0, _, _, _ => u _
  | n + 1, _, _, _ => hi_dig fun _ => hi_col u n ..
theorem hi_many {σ : Type} {f : ℕ → σ → (Str → σ → PS) → PS} {k} (v : ∀ i c e, (∀ s c, Hi (e s c)) → Hi (f i c e)) (u : ∀ s, Hi (k s)) : ∀ n c o, Hi (manyK f k n c o)
  | 0, _, _ => u _
  | n + 1, _, _ => v _ _ _ fun _ _ => hi_many v u n ..
theorem hi_up {sid l} : ∀ n h a k, (∀ x y, Hi (k x y)) → Hi (upK sid l n h a k)
  | 0, _, _, _, u => u _ _
  | n + 1, _, _, _, u => hi_many (fun _ _ _ v => hi_dig fun _ => v _ _) (fun _ => hi_up n _ _ _ fun _ => u _) ..
theorem hi_grind {b n f0 f1 ix st buf k} (l : b < 32) (u : ∀ j a, Hi (k j a)) : ∀ m j, Hi (grindK b n f0 f1 ix st buf k m j)
  | 0, _ => trivial
  | m + 1, _ => ⟨show 32 ≤ (b + 32) % 256 by omega, fun _ => iteInduction (fun _ => u _ _) fun _ => hi_grind l u m _⟩
theorem hi_walk {sid} {e : XP α} : ∀ {p : PP β} {a b i T k}, e.Lo → (∀ x y, Hi (k x y)) → Hi (walk sid e p a b i T k) := by
  induction e with
  | pure => intro p _ _ _ _ _ _ u; cases p <;> exact u _ _
  | fail => intro p _ _ _ _ _ _ _; cases p <;> trivial
  | send _ _ _ ih => intro p _ _ _ _ _ x u; cases p; exacts [trivial, hi_drain (fun _ => ih _ (x _) fun _ => u _) .., trivial, trivial]
  | round _ _ _ _ _ ih => intro p _ _ _ _ _ x u; cases p; exacts [trivial, trivial, hi_grind x.1 (fun _ _ => ih _ (x.2 _) fun _ _ => u _ _) .., trivial]
  | root _ _ _ ih =>
    intro p _ _ _ _ _ x u; cases p
    exacts [trivial, trivial, trivial, hi_many (fun _ _ _ v => hi_col (fun _ => v _ _) ..) (fun _ => hi_up _ _ _ _ fun _ _ => hi_drain (fun _ => hi_dig fun _ => ih _ x fun _ => u _) ..) ..]
  | cols j _ _ _ _ _ ih => intro p _ _ _ T _ x u; rw [walk]; cases T[j]?; exacts [trivial, ih _ (x _) fun _ => u _]
theorem hi_tm : ∀ (t : Tm) {e}, (∀ s, Hi (e s)) → Hi (t.k e)
  | .raw _, _, u => u _
  | .call _ _ _ _ a b c, _, u => hi_tm a fun _ => hi_tm b fun _ => hi_tm c fun _ => hi_dig u
end SealLevels
theorem each_only {γ : Type} {f : γ → Pg 0 α} (h : ∀ a, (f a).Only S fun _ => True) : ∀ l {e : _ → Pg 0 β}, (∀ r, (e r).Only S R) → (eachP f l e).Only S R
  | [], _, u => u _
  | a :: l, _, u => (h a).bind fun _ _ => each_only h l fun _ => u _
attribute [local irreducible] SealLevels.back Tm.sid PP.backP SealFront.front Tm.k SealLevels.walk coQ acT in
theorem close_only (f o) : (closeB f o).Only (fun p => Role "q" p ∨ Role "q a" p ∨ 32 ≤ p[0]!) fun _ => True :=
  each_only (fun _ => Q.only (fun _ => Q.only (fun _ => by exact trivial) (by split; exacts [(ac_only ..).mono fun _ => .inr ∘ .inl, trivial])) ((co_only ..).mono fun _ => .inl)) _ fun _ =>
  each_only (fun _ => (SealLevels.hi_tm _ fun _ => SealLevels.hi_walk (.back (.front _ _)) fun _ _ => by exact trivial).mono fun _ => .inr ∘ .inr) _ fun _ => trivial
end ByteValidator
