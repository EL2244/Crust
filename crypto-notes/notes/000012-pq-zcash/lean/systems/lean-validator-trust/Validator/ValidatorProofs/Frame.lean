import Validator.ValidatorProofs.Trans
/-! The tree as an oracle proof with its format; the interpreter plays it; the invariant of the log. -/
open Finset PolyMultLevels PolyMultLevels.Iop TapeTheorems
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
variable {Sh α : Type} (x : Sh)
abbrev IP (Sh α : Type) := Iop (ℕ × ℕ × ℕ) (Option Str) (Sh × Option α)
def reads (j a b : ℕ) : List ℕ → (List Str → IP Sh α) → IP Sh α
  | [], k => k []
  | q :: qs, k => .read j (a, b, q) fun c => match c with
    | none => .done (x, none)
    | some c => reads j a b qs fun cs => k (c :: cs)
def readsF (j a b : ℕ) : ∀ qs (k : List Str → IP Sh α), (∀ cs, (k cs).Format (Option Sh × Str) Ans) → (reads x j a b qs k).Format (Option Sh × Str) Ans
  | [], _, f => f []
  | _ :: qs, _, f => fun c => match c with
    | none => ()
    | some c => readsF j a b qs _ fun cs => f (c :: cs)
noncomputable def toIop : XP α → IP Sh α
  | .pure a => .done (x, some a)
  | .fail => .done (x, none)
  | .send n _ k => .send {w : V // w.size = n} fun w => toIop (k w)
  | .round _ n _ _ k => .coin 0 (Fin n → F) fun c => toIop (k (.ofFn c))
  | .root _ _ k => .commit (toIop (k ()))
  | .cols j _ nb N qs k => reads x j (lg N) ((nb + 87) / 88) qs fun cs => toIop (k cs)
theorem wl_len : ∀ n s, (wl n s).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (wl_len n _)
theorem wl_app : ∀ n (s t : Str), s.length = 16 * n → wl n (s ++ t) = wl n s
  | 0, _, _, _ => rfl
  | n + 1, s, t, h => by
    rw [wl, wl, List.drop_append_of_le_length (by omega), wl_app n _ _ (by simp; omega), word_take, word_take s, List.drop_zero, List.drop_zero,
      List.take_append_of_le_length (by omega)]
noncomputable def fmt : (e : XP α) → ℕ → (toIop x e).Format (Option Sh × Str) Ans
  | .pure _, _ => ()
  | .fail, _ => ()
  | .send n _ k, o => (fun s => some ⟨(wl n (s.2.drop o)).toArray, wl_len _ _⟩, fun w => fmt (k w.1) (o + 16 * n))
  | .round b n f0 f1 k, _ => (fun a => if (b < 32 ∧ n < 1022) ∧ ground a b ∧ offSub (coins a n) f0 f1 then some fun i => (coins a n)[i.1]! else none,
      fun c => fmt (k (.ofFn c)) 0)
  | .root _ _ k, o => fmt (k ()) (64 * ((o + 63) / 64))
  | .cols j _ nb N qs k, o => readsF x j (lg N) ((nb + 87) / 88) qs _ fun cs => fmt (k cs) o
variable {x} {good : Sh → α → List Orc → Prop}
def Good (good : Sh → α → List Orc → Prop) (o : (Sh × Option α) × List Orc) : Prop := ∀ a ∈ o.1.2, good o.1.1 a o.2
theorem safe_reads {ν ε} {j a b : ℕ} {Us : List Orc} : ∀ qs k f, (∀ cs, List.Forall₂ (fun q c => Us[j]?.getD default (a, b, q) = some c) qs cs →
    Safe ν ε (Good good) (k cs) (f cs) Us) → Safe ν ε (Good good) (reads x j a b qs k) (readsF x j a b qs k f) Us
  | [], _, _, h => h [] .nil
  | q :: qs, k, f, h => by
    have : ∀ c, Us[j]?.getD default (a, b, q) = c → Safe ν ε (Good good) _ (readsF x j a b (q :: qs) k f c) Us := by
      rintro (_ | c) e
      exacts [nofun, safe_reads qs _ _ fun cs t => h _ (.cons e t)]
    exact this _ rfl
theorem safe_of (e : XP α) : ∀ o Us, e.Safe (good x) Us → Safe (.uniform Ans) (1 / 2 ^ 133) (Good good) (toIop x e) (fmt x e o) Us := by
  induction e with
  | pure a => rintro _ _ h _ ⟨⟩; exact h
  | fail => exact fun _ _ _ => nofun
  | send _ _ _ ih => exact fun _ _ h w => ih _ _ _ (h _ w.2)
  | root _ _ _ ih => exact fun _ _ h U => ih _ _ _ (h U)
  | cols _ _ _ _ _ _ ih => exact fun _ _ h => safe_reads _ _ _ fun cs t => ih _ _ _ (h cs t)
  | round b n f0 f1 k ih =>
    intro o Us h
    refine (P_unif fun a : Ans => ∃ c : Fin n → F, (if (b < 32 ∧ n < 1022) ∧ ground a b ∧ offSub (coins a n) f0 f1 then some fun i => (coins a n)[i.1]!
      else none) = some c ∧ ¬ Safe (.uniform Ans) (1 / 2 ^ 133) (Good good) (toIop x (k (.ofFn c))) (fmt x (k (.ofFn c)) 0) Us).trans_le ?_
    by_cases p : b < 32 ∧ n < 1022
    · refine (Pr_mono fun a ⟨c, u, v⟩ => ?_).trans ((coin_law p.1 p.2 _).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)))
      split_ifs at u with t
      cases u
      exact ⟨t.2.1, coins_eq a n ▸ t.2.2, fun z => v (ih _ _ _ z)⟩
    · exact (Pr_false fun a ⟨c, u, _⟩ => by rw [if_neg fun t => p t.1] at u; cases u).trans_le (by positivity)
variable {S : Sid Sh} {G : Log} {sid : Str}
theorem drain_ok {l rs o} : ∀ n {ix b r ws} {k : Lab}, drain G n k.1 ix b = some r → 64 * n ≤ b.length → Back (gr G) S k l rs (o, ws) →
    ∃ k' : Lab, k'.1 = r.1 ∧ Back (gr G) S k' l rs (o, ws ++ b.take (64 * n)) ∧ r.2.2 = b.drop (64 * n)
  | 0, _, _, _, _, k, e, _, h => by cases e; exact ⟨k, rfl, by simpa, rfl⟩
  | n + 1, _, b, _, _, k, e, t, h => by
    obtain ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k', rfl, z⟩ := gr_of u
    have := drain_ok n v (by simp; omega) (.abs z gp_kd (gp_C k) h)
    rwa [gp_40, ← (b.take 64).append_nil, fit_take (by simp; omega) (by decide), List.append_assoc, ← List.take_add, List.drop_drop,
      show 64 + 64 * n = 64 * (n + 1) by omega] at this
theorem grind_ok {b n f0 f1 ix st buf a} : ∀ m c, grind G b n f0 f1 ix st buf m c = some a →
    ∃ c, G (rpt b ix st buf c) = some a ∧ ground a b ∧ offSub (coins a n) f0 f1
  | 0, _, e => nomatch e
  | m + 1, c, e => by
    obtain ⟨a', u, v⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at v with p
    exacts [⟨c, Option.some.inj v ▸ ⟨u, Bool.and_eq_true_iff.1 p⟩⟩, grind_ok m _ v]
section
variable {op : Lab → ℕ × ℕ × ℕ → Option Str → Prop} {s : Option Sh × Str} {rs : List Lab} {j a b : ℕ} {rt : Lab} (h : rs[j]? = some rt)
include h
theorem step_reads {r y p} : ∀ {qs cs k f}, List.Forall₂ (fun q c => op rt (a, b, q) (some c)) qs cs → Step op s r y p (k cs) (f cs) rs →
    Step op s r y p (reads (α := α) x j a b qs k) (readsF x j a b qs k f) rs
  | _, _, _, _, .nil, t => t
  | _, _, _, _, .cons u v, t => ⟨rt, _, h, u, step_reads v t⟩
theorem ends_reads {y} : ∀ {qs cs k f}, List.Forall₂ (fun q c => op rt (a, b, q) (some c)) qs cs → Ends op s rs y (k cs) (f cs) →
    Ends op s rs y (reads (α := α) x j a b qs k) (readsF x j a b qs k f)
  | _, _, _, _, .nil, t => t
  | _, _, _, _, .cons u v, t => ⟨rt, _, h, u, ends_reads v t⟩
end
variable {π : IP Sh α} {f : π.Format (Option Sh × Str) Ans}
local notation "op" => Wires.Opens (wires S) (gr G)
theorem run_ok (e : XP α) : ∀ (c : Ch) r, e.run G sid c = some r → ∀ l p (k : Lab) rs o ws (roots : List Lab),
    (wires S).Chain π f G op l p → Back (gr G) S k l rs (o, ws) → c.st = k.1 → c.roots = roots.map (·.1) → 64 ∣ ws.length →
    (c.rooted = false → rs = []) →
    (∀ tl rt a p', (∀ y ∈ rs.head?, rt = y) → Step op (o, ws ++ c.buf ++ tl) rt a p' _ (fmt x e (ws ++ c.buf).length) roots →
      Step op (o, ws ++ c.buf ++ tl) rt a p' p.1 p.2.1 p.2.2) →
    (rs = [] → p.2.2 = roots ∧ ∀ tl y, Ends op (o, ws ++ c.buf ++ tl) roots y _ (fmt x e (ws ++ c.buf).length) →
      Ends op (o, ws ++ c.buf ++ tl) roots y p.1 p.2.1) →
    ∃ roots' : List Lab, r.2.roots = roots'.map (·.1) ∧ (wires S).Holds π f G (x, some r.1) roots' := by
  induction e with
  | pure a =>
    intro c r e l p k rs o ws roots ch bk h1 h2 h3 h4 _ en
    rw [XP.run] at e; split_ifs at e with t; cases e
    obtain ⟨rfl, en⟩ := en (h4 t.2.2.1)
    exact ⟨_, h2, l, p, _, ch, en [] _ rfl, rfl⟩
  | fail => exact fun _ _ e => nomatch e
  | send n cut K ih =>
    intro c r e l p k rs o ws roots ch bk h1 h2 h3 h4 st en
    rw [XP.run] at e
    generalize c.s.take (16 * n - cut) ++ zero cut = t at e
    split_ifs at e with ht
    obtain ⟨d, u, v⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k', a1, a2, a3⟩ := drain_ok _ (h1 ▸ u) (by omega) bk
    have q : ws ++ (c.buf ++ t).take (64 * ((c.buf ++ t).length / 64)) ++ d.2.2 = ws ++ c.buf ++ t := by
      rw [a3, List.append_assoc, List.take_append_drop, List.append_assoc]
    have w : ∀ tl, (fmt x (.send n cut K) (ws ++ c.buf).length).1 (o, ws ++ c.buf ++ (t ++ tl)) = some ⟨(wl n t).toArray, wl_len _ _⟩ := fun tl =>
      congrArg some (Subtype.ext (congrArg List.toArray (by dsimp only; rw [List.drop_left, wl_app _ _ _ ht])))
    refine ih _ _ r v l p k' rs o _ roots ch a2 a1.symm h2 (by rw [List.length_append, List.length_take]; omega) h4 ?_ fun z => ⟨(en z).1, ?_⟩
      <;> dsimp only <;> rw [q, List.length_append (bs := t), ht] <;> simp only [List.append_assoc _ t]
    exacts [fun tl rt a p' y z => st _ _ _ _ y ⟨_, w tl, z⟩, fun tl y u => (en z).2 _ _ ⟨_, w tl, u⟩]
  | round b n f0 f1 K ih =>
    intro c r e l p k rs o ws roots ch bk h1 h2 h3 h4 st en
    rw [XP.run] at e
    split_ifs at e with t
    obtain ⟨d, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨a, u, v⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨nc, g1, g2⟩ := grind_ok _ _ u
    have sy : Says (gr G) S (rpt b c.ix c.st c.buf nc) l (rs.headD k) _ := .mk (h1 ▸ gp_C k) bk
    rw [show ((rpt b c.ix c.st c.buf nc).drop 40).take 48 = c.buf ++ zero (48 - c.buf.length) by
      rw [rpt, gp_40, fit_take (fit_len _ _) (by decide), fit_eq t.2.2], ← List.append_assoc] at sy
    have c2 := ch.step sy g1 (st _ _ a _ (by cases rs <;> simp) ⟨_, if_pos ⟨⟨t.1, t.2.1⟩, g2⟩, rfl⟩)
    rw [coins_eq] at v
    exact ih _ _ r v _ _ (labW a) [] none [] roots c2 (.rnd ⟨a, g1, rfl⟩ gp_kd) rfl h2 (dvd_zero _) (fun _ => rfl) (fun _ _ _ _ _ => id)
      fun _ => ⟨rfl, fun _ _ => id⟩
  | root l0 lN K ih =>
    intro c r e l p k rs o ws roots ch bk h1 h2 h3 h4 st en
    rw [XP.run] at e
    split_ifs at e with t
    obtain ⟨d, u, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, v, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k', a1, a2, -⟩ := drain_ok _ (h1 ▸ u) (fit_len _ _).ge bk
    obtain ⟨k2, rfl, z⟩ := gr_of v
    rw [List.take_of_length_le (fit_len _ _).le, fit_eq (by omega), ← List.append_assoc] at a2
    cases h4 t.2
    have ln : (ws ++ c.buf ++ zero (64 * ((c.buf.length + 63) / 64) - c.buf.length)).length = 64 * (((ws ++ c.buf).length + 63) / 64) := by
      simp only [List.length_append, zero_len]; omega
    refine ih _ _ r e l p k2 [⟨_, t.1⟩] o _ (roots ++ [⟨_, t.1⟩]) ch (.root z gp_kd (a1 ▸ gp_C k') (by
      rw [At, gp_40, fit_take t.1 (by decide)]) a2) rfl (by simp [h2]) (ln ▸ dvd_mul_right _ _) nofun (fun tl rt a p' y => ?_) nofun
    cases y _ rfl
    dsimp only
    rw [List.append_nil, ln, List.append_assoc _ _ tl]
    exact st _ _ _ _ nofun
  | cols j l0 nb N qs K ih =>
    intro c r e l p k rs o ws roots ch bk h1 h2 h3 h4 st en
    obtain ⟨rt, u, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, v, e2⟩ := Option.bind_eq_some_iff.1 e
    rw [h2, List.getElem?_map] at u
    obtain ⟨rt, u2, rfl⟩ := Option.map_eq_some_iff.1 u
    have w : List.Forall₂ (fun q c => op rt (lg N, (nb + 87) / 88, q) (some c)) qs d.1 := (openc_ok v).imp fun _ _ y => ⟨_, rfl, y⟩
    exact ih _ _ r e2 l p k rs o ws roots ch bk h1 h2 h3 h4 (fun tl rt a p' y z => st _ _ _ _ y (step_reads u2 w z))
      fun z => ⟨(en z).1, fun tl y u => (en z).2 _ _ (ends_reads u2 w u)⟩
/-- The column under a root, if the log holds one. -/
noncomputable def found (G : Log) (rt : Str) : Orc := fun z => if h : ∃ c, Col (gr G) (dirs z.1 z.2.2) z.2.1 rt c then some h.choose else none
variable (S) in
/-- **The frame.** P x is the verifier of the list x. An invariant of the log, broken by a new point with chance 2^-133 + (4n + 3)/2^256,
under which digests are distinct and every accepted seal ends in good, on the columns that the log holds. -/
theorem frame (P : Sh → XP α) (safe : ∀ x, (P x).Safe (good x) []) : ∃ I : ℕ → Log → Prop, I 0 (fun _ => none) ∧ (∀ n g, I n g → I (n + 1) g) ∧
    (∀ n g p, I n g → g p = none → (Law.uniform Ans).P (fun a => ¬ I (n + 1) (@Function.update _ _ (fun _ _ => Classical.propDecidable _) g p (some a))) ≤
      1 / 2 ^ 133 + (4 * n + 3) / 2 ^ 256) ∧
    ∀ n g, I n g → Bij (gr g) ∧ ∀ x (sid : Lab) s r, S.Ev (gr g) x sid → (P x).verify g sid.1 s = some r → good x r.1 (r.2.1.map (found g)) := by
  let π : IP Sh α := .send Sh fun x => toIop x (P x)
  let f : π.Format (Option Sh × Str) Ans := ((·.1), fun x => fmt x (P x) 0)
  refine ⟨fun n g => ∃ seen : List Lab, seen.length ≤ 4 * n ∧ (wires S).Inv π f (1 / 2 ^ 133) (Good good) seen g,
    ⟨[], le_rfl, Wires.start fun x => safe_of _ _ _ (safe x)⟩, fun n g => .imp fun _ => .imp_left fun h => by omega, ?_, ?_⟩
  · rintro n g p ⟨seen, l, h⟩ e
    refine (Law.P_mono _ fun a u v => u ⟨_, ?_, v⟩).trans ((h.fresh (by positivity) e).trans ?_)
    swap
    · show (flds p ++ seen).length + 1 ≤ _
      simp [flds]; omega
    · show _ + ((flds p ++ seen).length : ℝ) / Fintype.card (Wd 32) ≤ _
      have : ((flds p ++ seen).length : ℝ) ≤ 4 * n + 3 := by norm_cast; simp [flds]; omega
      rw [wd_card, show ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 by norm_num]
      gcongr
  · rintro n g ⟨seen, -, h⟩
    refine ⟨h.bij, fun x sid s r ev e => ?_⟩
    rw [XP.verify] at e
    split_ifs at e
    obtain ⟨r', e2, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rs, a, b⟩ := run_ok (π := π) (f := f) (P x) _ _ e2 none _ sid [] (some x) [] [] .init (.sid ev) rfl rfl (dvd_zero _) (fun _ => rfl)
      (fun _ _ _ _ _ z => ⟨x, rfl, z⟩) fun _ => ⟨rfl, fun _ _ z => ⟨x, rfl, z⟩⟩
    have := h.sound b _ rfl
    dsimp only at this ⊢
    rw [a, List.map_map]
    refine (congrArg (good x r'.1 <| List.map · rs) (funext fun k => funext fun z => ?_)).mpr this
    show found g k.1 z = (wires S).desc g k z
    unfold found Wires.desc
    split_ifs with u v v
    · obtain ⟨c, w, y⟩ := v.choose_spec
      exact (congrArg some (u.choose_spec.uniq h.bij y)).trans w.symm
    · exact absurd ⟨_, _, rfl, u.choose_spec⟩ v
    · exact absurd (v.elim fun _ ⟨c, _, y⟩ => ⟨c, y⟩) u
    · rfl
end ByteValidator.SealLevels
